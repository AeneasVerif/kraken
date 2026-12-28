/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalSsiWp
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalSsiChainHelpersWp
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
# FrameCalc V2.10 Layer 2 SSI Monotone Chain & Bezier AABB Certifier WP Proof (`15`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalSsiChainWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proof for Fn `15`:
15. `vkce_certify_ssi_monotone_chain_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 4. Helper 15e & Function `15`: `brep_vkce_certify_ssi_monotone_chain` WP Proof -/

/-- Helper 15e: Loop 1's 6 `floor_div` calls + AABB update for sample `pts[kB]`. -/
private theorem vkce_ssi_loop1_fc_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pPts kB : BitVec 64} {pt : VkceSsiSampleModel}
    {mnX mnY mnZ mxX mxY mxZ : Int}
    {cont : Tup Val [i64, i64, i64, i64, i64, i64] → Expr Val Cont [i64]}
    (hFloor : Γ.Has "brep_vkce_floor_div" vkceFloorDivSpec)
    (hPtAt : VkceSsiSampleRoAt (pPts + kB * 64#64) pt m)
    (hq1 : 1 ≤ pt.q) (hqM : pt.q ≤ 256)
    (hxIn : vkceInScaledQ pt.q pt.xQ) (hyIn : vkceInScaledQ pt.q pt.yQ)
    (hzIn : vkceInScaledQ pt.q pt.zQ)
    (hBnd : -(16385 : Int) ≤ mnX ∧ mnX ≤ 16385 ∧ -(16385 : Int) ≤ mnY ∧ mnY ≤ 16385 ∧
      -(16385 : Int) ≤ mnZ ∧ mnZ ≤ 16385 ∧ -(16385 : Int) ≤ mxX ∧ mxX ≤ 16385 ∧
      -(16385 : Int) ≤ mxY ∧ mxY ≤ 16385 ∧ -(16385 : Int) ≤ mxZ ∧ mxZ ≤ 16385)
    (hCont :
      (-(16385 : Int) ≤ vkceFloorDiv pt.xQ pt.q ∧ vkceFloorDiv pt.xQ pt.q ≤ 16385) ∧
      (-(16385 : Int) ≤ vkceFloorDiv pt.yQ pt.q ∧ vkceFloorDiv pt.yQ pt.q ≤ 16385) ∧
      (-(16385 : Int) ≤ vkceFloorDiv pt.zQ pt.q ∧ vkceFloorDiv pt.zQ pt.q ≤ 16385) ∧
      (-(16385 : Int) ≤ -vkceFloorDiv (-pt.xQ) pt.q ∧ -vkceFloorDiv (-pt.xQ) pt.q ≤ 16385) ∧
      (-(16385 : Int) ≤ -vkceFloorDiv (-pt.yQ) pt.q ∧ -vkceFloorDiv (-pt.yQ) pt.q ≤ 16385) ∧
      (-(16385 : Int) ≤ -vkceFloorDiv (-pt.zQ) pt.q ∧ -vkceFloorDiv (-pt.zQ) pt.q ≤ 16385) →
      wp Γ Q X (cont (
        BitVec.ofInt 64 (if kB.toNat =
          0 then vkceFloorDiv pt.xQ pt.q else if vkceFloorDiv pt.xQ pt.q <
            mnX then vkceFloorDiv pt.xQ pt.q else mnX),
        BitVec.ofInt 64 (if kB.toNat =
          0 then vkceFloorDiv pt.yQ pt.q else if vkceFloorDiv pt.yQ pt.q <
            mnY then vkceFloorDiv pt.yQ pt.q else mnY),
        BitVec.ofInt 64 (if kB.toNat =
          0 then vkceFloorDiv pt.zQ pt.q else if vkceFloorDiv pt.zQ pt.q <
            mnZ then vkceFloorDiv pt.zQ pt.q else mnZ),
        BitVec.ofInt 64 (if kB.toNat = 0 then -vkceFloorDiv (-pt.xQ) pt.q else if mxX <
          -vkceFloorDiv (-pt.xQ) pt.q then -vkceFloorDiv (-pt.xQ) pt.q else mxX),
        BitVec.ofInt 64 (if kB.toNat = 0 then -vkceFloorDiv (-pt.yQ) pt.q else if mxY <
          -vkceFloorDiv (-pt.yQ) pt.q then -vkceFloorDiv (-pt.yQ) pt.q else mxY),
        BitVec.ofInt 64 (if kB.toNat = 0 then -vkceFloorDiv (-pt.zQ) pt.q else if mxZ <
          -vkceFloorDiv (-pt.zQ) pt.q then -vkceFloorDiv (-pt.zQ) pt.q else mxZ), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
        ()) } fun o0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o0.1,
         ()) } fun a0 =>
       Expr.load i64 (Arg.var a0.1) fun x0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o1.1,
         ()) } fun a1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a1.1, Arg.imm 24,
         ()) } fun aq1 =>
       Expr.load i64 (Arg.var aq1.1) fun q1 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var x0, Arg.var q1,
         ()) fun fx =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o2.1,
         ()) } fun a2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a2.1, Arg.imm 8,
         ()) } fun ay2 =>
       Expr.load i64 (Arg.var ay2.1) fun y2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o3.1,
         ()) } fun a3 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a3.1, Arg.imm 24,
         ()) } fun aq3 =>
       Expr.load i64 (Arg.var aq3.1) fun q3 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var y2, Arg.var q3,
         ()) fun fy =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o4.1,
         ()) } fun a4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a4.1, Arg.imm 16,
         ()) } fun az4 =>
       Expr.load i64 (Arg.var az4.1) fun z4 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o5 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o5.1,
         ()) } fun a5 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a5.1, Arg.imm 24,
         ()) } fun aq5 =>
       Expr.load i64 (Arg.var aq5.1) fun q5 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var z4, Arg.var q5,
         ()) fun fz =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o6 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o6.1,
         ()) } fun a6 =>
       Expr.load i64 (Arg.var a6.1) fun x6 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0, Arg.var x6,
         ()) } fun nx6 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o7 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o7.1,
         ()) } fun a7 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a7.1, Arg.imm 24,
         ()) } fun aq7 =>
       Expr.load i64 (Arg.var aq7.1) fun q7 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var nx6.1, Arg.var q7,
         ()) fun ncx =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0, Arg.var ncx.1,
         ()) } fun cx =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o8 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o8.1,
         ()) } fun a8 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a8.1, Arg.imm 8,
         ()) } fun ay8 =>
       Expr.load i64 (Arg.var ay8.1) fun y8 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0, Arg.var y8,
         ()) } fun ny8 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o9 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o9.1,
         ()) } fun a9 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a9.1, Arg.imm 24,
         ()) } fun aq9 =>
       Expr.load i64 (Arg.var aq9.1) fun q9 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var ny8.1, Arg.var q9,
         ()) fun ncy =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0, Arg.var ncy.1,
         ()) } fun cy =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o10 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o10.1,
         ()) } fun a10 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a10.1, Arg.imm 16,
         ()) } fun az10 =>
       Expr.load i64 (Arg.var az10.1) fun z10 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0, Arg.var z10,
         ()) } fun nz10 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
         ()) } fun o11 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts, Arg.var o11.1,
         ()) } fun a11 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a11.1, Arg.imm 24,
         ()) } fun aq11 =>
       Expr.load i64 (Arg.var aq11.1) fun q11 =>
       Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkce_floor_div" (Arg.var nz10.1,
         Arg.var q11, ()) fun ncz =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.imm 0, Arg.var ncz.1,
         ()) } fun cz =>
       Expr.group (sig := [[i64, i64, i64, i64, i64, i64]])
         (fun _ => Blocks.cons cont Blocks.nil)
         (fun Jo =>
           Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                       args := (Arg.var kB, Arg.imm 0, ()) } fun c0 =>
           Expr.jnz (Arg.var c0.1)
             (Expr.jump Jo.1 (Arg.var fx.1, Arg.var fy.1, Arg.var fz.1,
               Arg.var cx.1, Arg.var cy.1, Arg.var cz.1, ()))
             (Expr.group (sig := [[i64]])
               (fun _ => Blocks.cons (fun bx0 =>
                 Expr.group (sig := [[i64]])
                   (fun _ => Blocks.cons (fun by0 =>
                     Expr.group (sig := [[i64]])
                       (fun _ => Blocks.cons (fun bz0 =>
                         Expr.group (sig := [[i64]])
                           (fun _ => Blocks.cons (fun bx1 =>
                             Expr.group (sig := [[i64]])
                               (fun _ => Blocks.cons (fun by1 =>
                                 Expr.group (sig := [[i64]])
                                   (fun _ => Blocks.cons (fun bz1 =>
                                     Expr.jump Jo.1 (Arg.var bx0.1, Arg.var by0.1, Arg.var bz0.1,
                                       Arg.var bx1.1, Arg.var by1.1, Arg.var bz1.1, ())) Blocks.nil)
                                   (fun J => Expr.let_
                                     { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                       args := (Arg.var cz.1, Arg.var (BitVec.ofInt 64 mxZ),
                                         ()) } fun c =>
                                     Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var cz.1, ()))
                                       (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxZ),
                                         ())))) Blocks.nil)
                               (fun J => Expr.let_
                                 { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                   args := (Arg.var cy.1, Arg.var (BitVec.ofInt 64 mxY),
                                     ()) } fun c =>
                                 Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var cy.1, ()))
                                   (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxY), ())))) Blocks.nil)
                           (fun J => Expr.let_
                             { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                               args := (Arg.var cx.1, Arg.var (BitVec.ofInt 64 mxX), ()) } fun c =>
                             Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var cx.1, ()))
                               (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mxX), ())))) Blocks.nil)
                       (fun J => Expr.let_
                         { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                           args := (Arg.var fz.1, Arg.var (BitVec.ofInt 64 mnZ), ()) } fun c =>
                         Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var fz.1, ()))
                           (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnZ), ())))) Blocks.nil)
                   (fun J => Expr.let_
                     { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                       args := (Arg.var fy.1, Arg.var (BitVec.ofInt 64 mnY), ()) } fun c =>
                     Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var fy.1, ()))
                       (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnY), ())))) Blocks.nil)
               (fun J => Expr.let_
                 { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                   args := (Arg.var fx.1, Arg.var (BitVec.ofInt 64 mnX), ()) } fun c =>
                 Expr.jnz (Arg.var c.1) (Expr.jump J.1 (Arg.var fx.1, ()))
                   (Expr.jump J.1 (Arg.var (BitVec.ofInt 64 mnX), ())))))) m := by
  have hq16 : (16384 : Int) * (pt.q : Int) ≤ 16384 * 256 :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
  have hNegBv : ∀ v : Int, (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (-v) := fun v => by
    change BitVec.ofInt 64 0 - BitVec.ofInt 64 v = _; rw [vkce_bv64_ofInt_sub, Int.zero_sub]
  have hxI60 : VkceSsiHold (-(2 ^ 60 : Int) ≤ pt.xQ ∧ pt.xQ ≤ 2 ^ 60) :=
    ⟨by unfold vkceInScaledQ vkceCoordBound at hxIn; omega⟩
  have hyI60 : VkceSsiHold (-(2 ^ 60 : Int) ≤ pt.yQ ∧ pt.yQ ≤ 2 ^ 60) :=
    ⟨by unfold vkceInScaledQ vkceCoordBound at hyIn; omega⟩
  have hzI60 : VkceSsiHold (-(2 ^ 60 : Int) ≤ pt.zQ ∧ pt.zQ ≤ 2 ^ 60) :=
    ⟨by unfold vkceInScaledQ vkceCoordBound at hzIn; omega⟩
  have hFxB : VkceSsiHold _ := ⟨vkce_ssi_floor_bound hq1 hqM hxIn⟩
  have hFyB : VkceSsiHold _ := ⟨vkce_ssi_floor_bound hq1 hqM hyIn⟩
  have hFzB : VkceSsiHold _ := ⟨vkce_ssi_floor_bound hq1 hqM hzIn⟩
  have hCxB : VkceSsiHold _ := ⟨vkce_ssi_ceil_bound hq1 hqM hxIn⟩
  have hCyB : VkceSsiHold _ := ⟨vkce_ssi_ceil_bound hq1 hqM hyIn⟩
  have hCzB : VkceSsiHold _ := ⟨vkce_ssi_ceil_bound hq1 hqM hzIn⟩
  have hPtH : VkceSsiHold _ := ⟨hPtAt⟩; clear hPtAt
  have hBndH : VkceSsiHold _ := ⟨hBnd⟩; clear hBnd
  sym =>
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFloor
      dsimp only [vals, Arg.val, vkceFloorDivSpec]
      rw [vkce_bv64_ofNat_toNat hPtH.val.2.2.2.1, vkce_bv64_ofInt_toInt hPtH.val.1]
      refine ⟨hq1, hqM, hxI60.val.1, hxI60.val.2, ?_⟩
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFloor
      dsimp only [vals, Arg.val, vkceFloorDivSpec]
      rw [vkce_bv64_ofNat_toNat hPtH.val.2.2.2.1, vkce_bv64_ofInt_toInt hPtH.val.2.1]
      refine ⟨hq1, hqM, hyI60.val.1, hyI60.val.2, ?_⟩
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFloor
      dsimp only [vals, Arg.val, vkceFloorDivSpec]
      rw [vkce_bv64_ofNat_toNat hPtH.val.2.2.2.1, vkce_bv64_ofInt_toInt hPtH.val.2.2.1]
      refine ⟨hq1, hqM, hzI60.val.1, hzI60.val.2, ?_⟩
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFloor
      dsimp only [vals, Arg.val, vkceFloorDivSpec]
      rw [hNegBv, vkce_bv64_ofNat_toNat hPtH.val.2.2.2.1,
        vkce_bv64_ofInt_toInt ⟨by have := hxI60.val; omega, by have := hxI60.val; omega⟩]
      refine ⟨hq1, hqM, by have := hxI60.val; omega, by have := hxI60.val; omega, ?_⟩
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFloor
      dsimp only [vals, Arg.val, vkceFloorDivSpec]
      rw [hNegBv, vkce_bv64_ofNat_toNat hPtH.val.2.2.2.1,
        vkce_bv64_ofInt_toInt ⟨by have := hyI60.val; omega, by have := hyI60.val; omega⟩]
      refine ⟨hq1, hqM, by have := hyI60.val; omega, by have := hyI60.val; omega, ?_⟩
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtH.val.2.2.2.2.2.2.2.2.2.2.2.1
    fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFloor
      dsimp only [vals, Arg.val, vkceFloorDivSpec]
      rw [hNegBv, vkce_bv64_ofNat_toNat hPtH.val.2.2.2.1,
        vkce_bv64_ofInt_toInt ⟨by have := hzI60.val; omega, by have := hzI60.val; omega⟩]
      refine ⟨hq1, hqM, by have := hzI60.val; omega, by have := hzI60.val; omega, ?_⟩
    fsteps_nogrp; ftactic =>
      rw [hNegBv, hNegBv, hNegBv]
      rcases hBndH.val with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
      exact vkce_ssi_aabb_update_wp
        (vkce_ssi_in_i64_of_16385 ⟨r0, r1⟩) (vkce_ssi_in_i64_of_16385 ⟨r2, r3⟩)
        (vkce_ssi_in_i64_of_16385 ⟨r4, r5⟩) (vkce_ssi_in_i64_of_16385 ⟨r6, r7⟩)
        (vkce_ssi_in_i64_of_16385 ⟨r8, r9⟩) (vkce_ssi_in_i64_of_16385 ⟨r10, r11⟩)
        (vkce_ssi_in_i64_of_16385 hFxB.val) (vkce_ssi_in_i64_of_16385 hFyB.val)
        (vkce_ssi_in_i64_of_16385 hFzB.val) (vkce_ssi_in_i64_of_16385 hCxB.val)
        (vkce_ssi_in_i64_of_16385 hCyB.val) (vkce_ssi_in_i64_of_16385 hCzB.val)
        (hCont ⟨hFxB.val, hFyB.val, hFzB.val, hCxB.val, hCyB.val, hCzB.val⟩)

/-- Helper 15f: Loop 1's `if (k > 0ULL)` monotonicity & chord-step check
(continuation-parameterized). -/
private theorem vkce_ssi_loop1_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {pPts pCfg kB : BitVec 64} {pts : List VkceSsiSampleModel} {maxStepSq : Nat}
    {cont : Expr Val Cont [i64]}
    (hkLt : kB.toNat < pts.length)
    (hPtsArr : VkceSsiSampleRoArrayAt pPts pts m)
    (hPtk : VkceSsiSampleRoAt (pPts + kB * 64#64) (pts[kB.toNat]'hkLt) m)
    (lmsq : loadVal m i64 (pCfg + 40#64) = some (BitVec.ofNat 64 maxStepSq))
    (hmsqLe : maxStepSq ≤ 1073741824)
    (hCurOk : 1 ≤ (pts[kB.toNat]'hkLt).q ∧ (pts[kB.toNat]'hkLt).q ≤ 256 ∧
      vkceInScaledQ (pts[kB.toNat]'hkLt).q (pts[kB.toNat]'hkLt).xQ ∧
      vkceInScaledQ (pts[kB.toNat]'hkLt).q (pts[kB.toNat]'hkLt).yQ ∧
      vkceInScaledQ (pts[kB.toNat]'hkLt).q (pts[kB.toNat]'hkLt).zQ)
    (hPrevOk : ∀ hPos : 0 < kB.toNat,
      1 ≤ (pts[kB.toNat - 1]'(by omega)).q ∧ (pts[kB.toNat - 1]'(by omega)).q ≤ 256 ∧
      vkceInScaledQ (pts[kB.toNat - 1]'(by omega)).q (pts[kB.toNat - 1]'(by omega)).xQ ∧
      vkceInScaledQ (pts[kB.toNat - 1]'(by omega)).q (pts[kB.toNat - 1]'(by omega)).yQ ∧
      vkceInScaledQ (pts[kB.toNat - 1]'(by omega)).q (pts[kB.toNat - 1]'(by omega)).zQ)
    (hFail : (∃ hPos : 0 < kB.toNat, ¬ ((pts[kB.toNat - 1]'(by omega)).t < (pts[kB.toNat]'hkLt).t ∧
        VkceStepChordOk (pts[kB.toNat - 1]'(by omega)) (pts[kB.toNat]'hkLt) maxStepSq)) → Q (6#64,
          ()) m)
    (hCont : (∀ hPos : 0 < kB.toNat,
        (pts[kB.toNat - 1]'(by omega)).t < (pts[kB.toNat]'hkLt).t ∧
        VkceStepChordOk (pts[kB.toNat - 1]'(by omega)) (pts[kB.toNat]'hkLt) maxStepSq) →
      wp Γ Q X cont m) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => cont) Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args := (Arg.var kB,
            Arg.imm 0, ()) } fun cpos =>
          Expr.jnz (Arg.var cpos.1)
            (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB, Arg.imm 64,
              ()) } fun o0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
               Arg.var o0.1, ()) } fun p0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p0.1,
               Arg.imm 48, ()) } fun pt0 =>
             Expr.load i64 (Arg.var pt0.1) fun tk =>
             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var kB, Arg.imm 1,
               ()) } fun km0 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var km0.1,
               Arg.imm 64, ()) } fun o1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
               Arg.var o1.1, ()) } fun p1 =>
             Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p1.1,
               Arg.imm 48, ()) } fun pt1 =>
             Expr.load i64 (Arg.var pt1.1) fun tp =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl, args :=
               (Arg.var tk, Arg.var tp, ()) } fun ct =>
             Expr.jnz (Arg.var ct.1) (Expr.ret (Arg.imm 6, ()))
               (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var kB,
                 Arg.imm 1, ()) } fun km1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var km1.1,
                  Arg.imm 64, ()) } fun o2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var o2.1, ()) } fun p2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p2.1,
                  Arg.imm 24, ()) } fun pq0 =>
                Expr.load i64 (Arg.var pq0.1) fun q0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB,
                  Arg.imm 64, ()) } fun o3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var o3.1, ()) } fun p3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p3.1,
                  Arg.imm 24, ()) } fun pq1 =>
                Expr.load i64 (Arg.var pq1.1) fun q1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB,
                  Arg.imm 64, ()) } fun ox0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var ox0.1, ()) } fun px0 =>
                Expr.load i64 (Arg.var px0.1) fun x1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var x1,
                  Arg.var q0, ()) } fun mx1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var kB,
                  Arg.imm 1, ()) } fun km2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var km2.1,
                  Arg.imm 64, ()) } fun ox1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var ox1.1, ()) } fun px1 =>
                Expr.load i64 (Arg.var px1.1) fun x0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var x0,
                  Arg.var q1, ()) } fun mx0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var mx1.1,
                  Arg.var mx0.1, ()) } fun dx =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB,
                  Arg.imm 64, ()) } fun oy0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var oy0.1, ()) } fun py0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var py0.1,
                  Arg.imm 8, ()) } fun py0o =>
                Expr.load i64 (Arg.var py0o.1) fun y1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var y1,
                  Arg.var q0, ()) } fun my1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var kB,
                  Arg.imm 1, ()) } fun km3 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var km3.1,
                  Arg.imm 64, ()) } fun oy1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var oy1.1, ()) } fun py1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var py1.1,
                  Arg.imm 8, ()) } fun py1o =>
                Expr.load i64 (Arg.var py1o.1) fun y0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var y0,
                  Arg.var q1, ()) } fun my0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var my1.1,
                  Arg.var my0.1, ()) } fun dy =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB,
                  Arg.imm 64, ()) } fun oz0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var oz0.1, ()) } fun pz0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pz0.1,
                  Arg.imm 16, ()) } fun pz0o =>
                Expr.load i64 (Arg.var pz0o.1) fun z1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var z1,
                  Arg.var q0, ()) } fun mz1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var kB,
                  Arg.imm 1, ()) } fun km4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var km4.1,
                  Arg.imm 64, ()) } fun oz1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var oz1.1, ()) } fun pz1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pz1.1,
                  Arg.imm 16, ()) } fun pz1o =>
                Expr.load i64 (Arg.var pz1o.1) fun z0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var z0,
                  Arg.var q1, ()) } fun mz0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var mz1.1,
                  Arg.var mz0.1, ()) } fun dz =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var dx.1,
                  Arg.var dx.1, ()) } fun dx2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var dy.1,
                  Arg.var dy.1, ()) } fun dy2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var dx2.1,
                  Arg.var dy2.1, ()) } fun dxy2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var dz.1,
                  Arg.var dz.1, ()) } fun dz2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var dxy2.1,
                  Arg.var dz2.1, ()) } fun d2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var kB,
                  Arg.imm 64, ()) } fun oq0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var oq0.1, ()) } fun ppq0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ppq0.1,
                  Arg.imm 24, ()) } fun ppq0o =>
                Expr.load i64 (Arg.var ppq0o.1) fun qq1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var kB,
                  Arg.imm 1, ()) } fun km5 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var km5.1,
                  Arg.imm 64, ()) } fun oq1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pPts,
                  Arg.var oq1.1, ()) } fun ppq1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ppq1.1,
                  Arg.imm 24, ()) } fun ppq1o =>
                Expr.load i64 (Arg.var ppq1o.1) fun qq0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var qq1,
                  Arg.var qq0, ()) } fun qq =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pCfg,
                  Arg.imm 40, ()) } fun pmsq =>
                Expr.load i64 (Arg.var pmsq.1) fun msq =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var qq.1,
                  Arg.var qq.1, ()) } fun qq2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var msq,
                  Arg.var qq2.1, ()) } fun lim =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl, args :=
                  (Arg.var d2.1, Arg.imm 0, ()) } fun c0 =>
                Expr.jnz (Arg.var c0.1) (Expr.ret (Arg.imm 6, ()))
                  (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 .bool rfl, args :=
                    (Arg.var d2.1, Arg.var lim.1, ()) } fun c1 =>
                   Expr.jnz (Arg.var c1.1) (Expr.ret (Arg.imm 6, ())) (Expr.jump Js.1 ()))))
            (Expr.jump Js.1 ()))) m := by
  have hPtkH : VkceSsiHold _ := ⟨hPtk⟩; clear hPtk
  have hCurH : VkceSsiHold _ := ⟨hCurOk⟩; clear hCurOk
  have hFailH : VkceSsiHold _ := ⟨hFail⟩; clear hFail
  have hContH : VkceSsiHold _ := ⟨hCont⟩; clear hCont
  apply wp_join_group (ts := [])
    (P := fun () ml => m = ml ∧
      (∀ hPos : 0 < kB.toNat,
        (pts[kB.toNat - 1]'(by omega)).t < (pts[kB.toNat]'hkLt).t ∧
        VkceStepChordOk (pts[kB.toNat - 1]'(by omega)) (pts[kB.toNat]'hkLt) maxStepSq))
  · rintro _ ⟨⟩ _ ⟨rfl, hOk⟩; exact hContH.val hOk
  · intro _ _
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hPos : 0 < kB.toNat := by
            rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc;
            exact hc
          have hKm1Bv : kB - 1#64 = BitVec.ofNat 64 (kB.toNat - 1) := by
            apply BitVec.eq_of_toNat_eq; have := kB.isLt
            rw [BitVec.toNat_sub, vkce_bv64_ofNat_toNat (by omega)]; simp; omega
          have hPtP := hPtsArr (kB.toNat - 1) (by omega)
          have hOffP : pPts + (kB - 1#64) * 64#64 = pPts + BitVec.ofNat 64 (64 * (kB.toNat - 1)) :=
            by
            rw [hKm1Bv, vkce_bv64_mul_off, vkce_bv64_ofNat_toNat (by omega)]
          rw [← hOffP] at hPtP
          have hPtPH : VkceSsiHold _ := ⟨hPtP⟩; clear hPtP
          have hPrevH : VkceSsiHold _ := ⟨hPrevOk hPos⟩
        fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtkH.val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtPH.val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        fsteps_nogrp
        · ftactic =>
            have hLeT : (pts[kB.toNat]'hkLt).t ≤ (pts[kB.toNat - 1]'(by omega)).t := by
              simpa [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hPtkH.val.2.2.2.2.2.2.1,
                vkce_bv64_ofInt_toInt hPtPH.val.2.2.2.2.2.2.1] using hc
            exact hFailH.val ⟨hPos, fun h => by omega⟩
        · ftactic =>
            have hLtT : (pts[kB.toNat - 1]'(by omega)).t < (pts[kB.toNat]'hkLt).t := by
              by_cases hle : (pts[kB.toNat]'hkLt).t ≤ (pts[kB.toNat - 1]'(by omega)).t
              · have hT : (BitVec.ofInt 64 (pts[kB.toNat]'hkLt).t).sle (BitVec.ofInt 64
                  (pts[kB.toNat - 1]'(by omega)).t) = true := by
                  rw [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hPtkH.val.2.2.2.2.2.2.1,
                    vkce_bv64_ofInt_toInt hPtPH.val.2.2.2.2.2.2.1]; exact hle
                rw [hT] at hc; cases hc
              · omega
            have hSc : VkceSsiHold _ := ⟨vkce_ssi_step_chord_bv ⟨hPrevH.val.1,
              hPrevH.val.2.1⟩ ⟨hCurH.val.1, hCurH.val.2.1⟩
              hPrevH.val.2.2.1 hPrevH.val.2.2.2.1 hPrevH.val.2.2.2.2
              hCurH.val.2.2.1 hCurH.val.2.2.2.1 hCurH.val.2.2.2.2 hmsqLe⟩
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtPH.val.2.2.2.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtkH.val.2.2.2.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtkH.val.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtPH.val.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtkH.val.2.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtPH.val.2.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtkH.val.2.2.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtPH.val.2.2.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtkH.val.2.2.2.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 hPtPH.val.2.2.2.2.2.2.2.2.2.2.2.1
          fsteps_nogrp; ftactic => apply vkce_wp_load64 lmsq
          fsteps_nogrp
          · ftactic =>
              rw [hSc.val.1] at hc
              have h0 := congrArg BitVec.toNat hc
              rw [vkce_bv64_ofNat_toNat hSc.val.2.1, show (0 : BitVec 64).toNat = 0 from rfl] at h0
              exact hFailH.val ⟨hPos, fun h => by have := h.2.1; omega⟩
          · ftactic =>
              have hD2Nat := congrArg BitVec.toNat hSc.val.1
              have hLimNat := congrArg BitVec.toNat hSc.val.2.2.1
              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat,
                Nat.mod_add_mod, Nat.add_mod_mod] at hD2Nat hLimNat
              rw [hD2Nat, hLimNat, Nat.mod_eq_of_lt hSc.val.2.1,
                Nat.mod_eq_of_lt hSc.val.2.2.2] at hc
              exact hFailH.val ⟨hPos, fun h => by have := h.2.2; omega⟩
          · ftactic =>
              rename_i hdNe0
              rw [hSc.val.1] at hdNe0
              have hD2Nat := congrArg BitVec.toNat hSc.val.1
              have hLimNat := congrArg BitVec.toNat hSc.val.2.2.1
              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat,
                Nat.mod_add_mod, Nat.add_mod_mod] at hD2Nat hLimNat
              rw [hD2Nat, hLimNat, Nat.mod_eq_of_lt hSc.val.2.1,
                Nat.mod_eq_of_lt hSc.val.2.2.2] at hc
              refine ⟨rfl, fun _ => ⟨hLtT, ?_, by omega⟩⟩
              have hSqNn : ∀ z : Int, 0 ≤ z * z := fun z => by
                by_cases h : 0 ≤ z
                · exact Int.mul_nonneg h h
                · have := Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -z)
                  rwa [Int.neg_mul_neg] at this
              have hx2 :=
                hSqNn ((pts[kB.toNat]'hkLt).xQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                  (pts[kB.toNat - 1]'(by omega)).xQ * ((pts[kB.toNat]'hkLt).q : Int))
              have hy2 :=
                hSqNn ((pts[kB.toNat]'hkLt).yQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                  (pts[kB.toNat - 1]'(by omega)).yQ * ((pts[kB.toNat]'hkLt).q : Int))
              have hz2 :=
                hSqNn ((pts[kB.toNat]'hkLt).zQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                  (pts[kB.toNat - 1]'(by omega)).zQ * ((pts[kB.toNat]'hkLt).q : Int))
              by_cases h0 : (((pts[kB.toNat]'hkLt).xQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                (pts[kB.toNat - 1]'(by omega)).xQ * ((pts[kB.toNat]'hkLt).q : Int)) *
                  ((pts[kB.toNat]'hkLt).xQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                    (pts[kB.toNat - 1]'(by omega)).xQ * ((pts[kB.toNat]'hkLt).q : Int)) +
                ((pts[kB.toNat]'hkLt).yQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                  (pts[kB.toNat - 1]'(by omega)).yQ * ((pts[kB.toNat]'hkLt).q : Int)) *
                  ((pts[kB.toNat]'hkLt).yQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                    (pts[kB.toNat - 1]'(by omega)).yQ * ((pts[kB.toNat]'hkLt).q : Int)) +
                ((pts[kB.toNat]'hkLt).zQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                  (pts[kB.toNat - 1]'(by omega)).zQ * ((pts[kB.toNat]'hkLt).q : Int)) *
                  ((pts[kB.toNat]'hkLt).zQ * ((pts[kB.toNat - 1]'(by omega)).q : Int) -
                    (pts[kB.toNat - 1]'(by omega)).zQ * ((pts[kB.toNat]'hkLt).q : Int))).toNat = 0
              · exfalso; exact hdNe0 (by rw [h0]; rfl)
              · omega
      · ftactic =>
          exact ⟨rfl, fun hPos => by
            rw [show (0 : BitVec 64).toNat = 0 from rfl] at hc; omega⟩

private theorem vkce_ssi_cfg_ne0 {x : Nat} (_hx : x < 2 ^ 64)
    (hc : BitVec.ofNat 64 x ≠ 0#64) : 1 ≤ x := by
  by_cases h0 : x = 0
  · exfalso; exact hc (by rw [h0])
  · omega

private theorem vkce_ssi_cfg_eq0 {x : Nat} (hx : x < 2 ^ 64)
    (hc : BitVec.ofNat 64 x = 0#64) : x = 0 := by
  have := congrArg BitVec.toNat hc; rw [vkce_bv64_ofNat_toNat hx] at this; exact this

private theorem vkce_ssi_cfg_le {x b : Nat} (hx : x < 2 ^ 64) (hb : b < 2 ^ 64)
    (hc : ¬ (BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 x).toNat) : x ≤ b := by
  rw [vkce_bv64_ofNat_toNat hx, vkce_bv64_ofNat_toNat hb] at hc; omega

private theorem vkce_ssi_cfg_gt {x b : Nat} (hx : x < 2 ^ 64) (hb : b < 2 ^ 64)
    (hc : (BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 x).toNat) : b < x := by
  rw [vkce_bv64_ofNat_toNat hx, vkce_bv64_ofNat_toNat hb] at hc; omega

private theorem vkce_ssi_loop1_exit_prep {sa sb : VkabSurfModel}
    {pts : List VkceSsiSampleModel} {cfg : VkceSsiCertCfgModel}
    (hLen : 2 ≤ pts.length)
    (hPrevPt : ∀ i, i < pts.length →
      let p := pts.getD i default
      vkceInUv p.u ∧ vkceInUv p.v ∧ vkceInUv p.t ∧
      VkcbSurfTolOkQ sa (vkceSampleToVkcb p) cfg.tolANum cfg.tolADen ∧
      VkcbSurfTolOkQ sb (vkceSampleToVkcb p) cfg.tolBNum cfg.tolBDen)
    (hPrevSt : ∀ i, i + 1 < pts.length →
      (pts.getD i default).t < (pts.getD (i + 1) default).t ∧
      VkceStepChordOk (pts.getD i default) (pts.getD (i + 1) default) cfg.maxStepSq) :
    (1 ≤ pts[0]!.q ∧ pts[0]!.q ≤ 256 ∧
      vkceInScaledQ pts[0]!.q pts[0]!.xQ ∧ vkceInScaledQ pts[0]!.q pts[0]!.yQ ∧
      vkceInScaledQ pts[0]!.q pts[0]!.zQ) ∧
    (1 ≤ pts[pts.length - 1]!.q ∧ pts[pts.length - 1]!.q ≤ 256 ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.xQ ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.yQ ∧
      vkceInScaledQ pts[pts.length - 1]!.q pts[pts.length - 1]!.zQ) ∧
    (∀ k, (hk : k < pts.length) →
      vkceInUv pts[k].u ∧ vkceInUv pts[k].v ∧ vkceInUv pts[k].t ∧
      VkcbSurfTolOkQ sa (vkceSampleToVkcb pts[k]) cfg.tolANum cfg.tolADen ∧
      VkcbSurfTolOkQ sb (vkceSampleToVkcb pts[k]) cfg.tolBNum cfg.tolBDen) ∧
    (∀ k, (hk : k + 1 < pts.length) →
      pts[k].t < pts[k + 1].t ∧ VkceStepChordOk pts[k] pts[k + 1] cfg.maxStepSq) := by
  have hPt0TA := (hPrevPt 0 (by omega)).2.2.2.1
  have hPtLTA := (hPrevPt (pts.length - 1) (by omega)).2.2.2.1
  simp only [List.getD_eq_getElem?_getD, show 0 < pts.length by omega,
    show pts.length - 1 < pts.length by omega, getElem?_pos, Option.getD_some] at hPt0TA hPtLTA
  have h0B : pts[0]! = pts[0]'(by omega) := by simp [show 0 < pts.length by omega]
  have hLB : pts[pts.length - 1]! = pts[pts.length - 1]'(by omega) := by
    simp [show pts.length - 1 < pts.length by omega]
  refine ⟨by rw [h0B]; exact ⟨hPt0TA.1, hPt0TA.2.1, hPt0TA.2.2.2.1, hPt0TA.2.2.2.2.1,
      hPt0TA.2.2.2.2.2.1⟩,
    by rw [hLB]; exact ⟨hPtLTA.1, hPtLTA.2.1, hPtLTA.2.2.2.1, hPtLTA.2.2.2.2.1,
      hPtLTA.2.2.2.2.2.1⟩,
    fun k hk => by have h := hPrevPt k hk; simpa [List.getD_eq_getElem?_getD, hk] using h,
    fun k hk => by
      have h := hPrevSt k hk
      simpa [List.getD_eq_getElem?_getD, show k < pts.length by omega, hk] using h⟩

private theorem vkce_ssi_loop1_step_inv {sa sb : VkabSurfModel}
    {pts : List VkceSsiSampleModel} {cfg : VkceSsiCertCfgModel}
    {mnX mnY mnZ mxX mxY mxZ : Int} {kN : Nat} (hkLt : kN < pts.length)
    (hPk : vkceSamplesAabb (pts.take kN) = (mnX, mnY, mnZ, mxX, mxY, mxZ))
    (hBnd : -(16385 : Int) ≤ mnX ∧ mnX ≤ 16385 ∧ -(16385 : Int) ≤ mnY ∧ mnY ≤ 16385 ∧
      -(16385 : Int) ≤ mnZ ∧ mnZ ≤ 16385 ∧ -(16385 : Int) ≤ mxX ∧ mxX ≤ 16385 ∧
      -(16385 : Int) ≤ mxY ∧ mxY ≤ 16385 ∧ -(16385 : Int) ≤ mxZ ∧ mxZ ≤ 16385)
    (hPrevPt : ∀ i, i < kN → let p := pts.getD i default
      vkceInUv p.u ∧ vkceInUv p.v ∧ vkceInUv p.t ∧
      VkcbSurfTolOkQ sa (vkceSampleToVkcb p) cfg.tolANum cfg.tolADen ∧
      VkcbSurfTolOkQ sb (vkceSampleToVkcb p) cfg.tolBNum cfg.tolBDen)
    (hPrevSt : ∀ i, i + 1 < kN → (pts.getD i default).t < (pts.getD (i + 1) default).t ∧
      VkceStepChordOk (pts.getD i default) (pts.getD (i + 1) default) cfg.maxStepSq)
    (hCurPt : vkceInUv (pts[kN]'hkLt).u ∧ vkceInUv (pts[kN]'hkLt).v ∧ vkceInUv (pts[kN]'hkLt).t ∧
      VkcbSurfTolOkQ sa (vkceSampleToVkcb (pts[kN]'hkLt)) cfg.tolANum cfg.tolADen ∧
      VkcbSurfTolOkQ sb (vkceSampleToVkcb (pts[kN]'hkLt)) cfg.tolBNum cfg.tolBDen)
    (hStepOk : 0 < kN → (pts[kN - 1]'(by omega)).t < (pts[kN]'hkLt).t ∧
      VkceStepChordOk (pts[kN - 1]'(by omega)) (pts[kN]'hkLt) cfg.maxStepSq)
    (hFcB :
      (-(16385 : Int) ≤ vkceFloorDiv (pts[kN]'hkLt).xQ (pts[kN]'hkLt).q ∧
        vkceFloorDiv (pts[kN]'hkLt).xQ (pts[kN]'hkLt).q ≤ 16385) ∧
      (-(16385 : Int) ≤ vkceFloorDiv (pts[kN]'hkLt).yQ (pts[kN]'hkLt).q ∧
        vkceFloorDiv (pts[kN]'hkLt).yQ (pts[kN]'hkLt).q ≤ 16385) ∧
      (-(16385 : Int) ≤ vkceFloorDiv (pts[kN]'hkLt).zQ (pts[kN]'hkLt).q ∧
        vkceFloorDiv (pts[kN]'hkLt).zQ (pts[kN]'hkLt).q ≤ 16385) ∧
      (-(16385 : Int) ≤ -vkceFloorDiv (-(pts[kN]'hkLt).xQ) (pts[kN]'hkLt).q ∧
        -vkceFloorDiv (-(pts[kN]'hkLt).xQ) (pts[kN]'hkLt).q ≤ 16385) ∧
      (-(16385 : Int) ≤ -vkceFloorDiv (-(pts[kN]'hkLt).yQ) (pts[kN]'hkLt).q ∧
        -vkceFloorDiv (-(pts[kN]'hkLt).yQ) (pts[kN]'hkLt).q ≤ 16385) ∧
      (-(16385 : Int) ≤ -vkceFloorDiv (-(pts[kN]'hkLt).zQ) (pts[kN]'hkLt).q ∧
        -vkceFloorDiv (-(pts[kN]'hkLt).zQ) (pts[kN]'hkLt).q ≤ 16385)) :
    let pt := pts[kN]'hkLt
    let nMnX := if kN = 0 then vkceFloorDiv pt.xQ pt.q else
      if vkceFloorDiv pt.xQ pt.q < mnX then vkceFloorDiv pt.xQ pt.q else mnX
    let nMnY := if kN = 0 then vkceFloorDiv pt.yQ pt.q else
      if vkceFloorDiv pt.yQ pt.q < mnY then vkceFloorDiv pt.yQ pt.q else mnY
    let nMnZ := if kN = 0 then vkceFloorDiv pt.zQ pt.q else
      if vkceFloorDiv pt.zQ pt.q < mnZ then vkceFloorDiv pt.zQ pt.q else mnZ
    let nMxX := if kN = 0 then -vkceFloorDiv (-pt.xQ) pt.q else
      if mxX < -vkceFloorDiv (-pt.xQ) pt.q then -vkceFloorDiv (-pt.xQ) pt.q else mxX
    let nMxY := if kN = 0 then -vkceFloorDiv (-pt.yQ) pt.q else
      if mxY < -vkceFloorDiv (-pt.yQ) pt.q then -vkceFloorDiv (-pt.yQ) pt.q else mxY
    let nMxZ := if kN = 0 then -vkceFloorDiv (-pt.zQ) pt.q else
      if mxZ < -vkceFloorDiv (-pt.zQ) pt.q then -vkceFloorDiv (-pt.zQ) pt.q else mxZ
    (∀ i, i < kN + 1 → let p := pts.getD i default
      vkceInUv p.u ∧ vkceInUv p.v ∧ vkceInUv p.t ∧
      VkcbSurfTolOkQ sa (vkceSampleToVkcb p) cfg.tolANum cfg.tolADen ∧
      VkcbSurfTolOkQ sb (vkceSampleToVkcb p) cfg.tolBNum cfg.tolBDen) ∧
    (∀ i, i + 1 < kN + 1 → (pts.getD i default).t < (pts.getD (i + 1) default).t ∧
      VkceStepChordOk (pts.getD i default) (pts.getD (i + 1) default) cfg.maxStepSq) ∧
    vkceSamplesAabb (pts.take (kN + 1)) = (nMnX, nMnY, nMnZ, nMxX, nMxY, nMxZ) ∧
    (-(16385 : Int) ≤ nMnX ∧ nMnX ≤ 16385 ∧ -(16385 : Int) ≤ nMnY ∧ nMnY ≤ 16385 ∧
     -(16385 : Int) ≤ nMnZ ∧ nMnZ ≤ 16385 ∧ -(16385 : Int) ≤ nMxX ∧ nMxX ≤ 16385 ∧
     -(16385 : Int) ≤ nMxY ∧ nMxY ≤ 16385 ∧ -(16385 : Int) ≤ nMxZ ∧ nMxZ ≤ 16385) := by
  intro pt nMnX nMnY nMnZ nMxX nMxY nMxZ
  have hStep := vkce_ssi_aabb_take_succ pts hkLt
  rw [hPk] at hStep
  rcases hBnd with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩
  rcases hFcB with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases heq : i = kN
    · subst heq; simp only [List.getD_eq_getElem?_getD, hkLt, getElem?_pos, Option.getD_some]
      exact hCurPt
    · exact hPrevPt i (by omega)
  · intro i hi
    by_cases heq : i + 1 = kN
    · have hPos : 0 < kN := by omega
      have hiEq : i = kN - 1 := by omega
      have hLtP : kN - 1 < pts.length := by omega
      simpa [hiEq, show kN - 1 + 1 = kN by omega, List.getD_eq_getElem?_getD, hLtP, hkLt] using
        hStepOk hPos
    · exact hPrevSt i (by omega)
  · rw [hStep]
    by_cases h0 : kN = 0
    · simp only [nMnX, nMnY, nMnZ, nMxX, nMxY, nMxZ, pt, h0, ↓reduceIte, vkceCeilDiv]
    · simp only [nMnX, nMnY, nMnZ, nMxX, nMxY, nMxZ, pt, h0, ↓reduceIte, vkceCeilDiv]; rfl
  · dsimp only [nMnX, nMnY, nMnZ, nMxX, nMxY, nMxZ]
    by_cases h0 : kN = 0
    · simp only [h0, ↓reduceIte]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega⟩
    · simp only [h0, ↓reduceIte]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (split <;> omega)

private theorem vkce_ssi_get_pt {sa sb : VkabSurfModel} {pts eps bz : List VkceSsiSampleModel}
    {cfg : VkceSsiCertCfgModel} (h : VkceSsiChainCertOk sa sb pts cfg eps bz)
    {j : Nat} (hj : j < pts.length) :
    vkceInUv pts[j].u ∧ vkceInUv pts[j].v ∧ vkceInUv pts[j].t ∧
    VkcbSurfTolOkQ sa (vkceSampleToVkcb pts[j]) cfg.tolANum cfg.tolADen ∧
    VkcbSurfTolOkQ sb (vkceSampleToVkcb pts[j]) cfg.tolBNum cfg.tolBDen :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj

private theorem vkce_ssi_get_step {sa sb : VkabSurfModel} {pts eps bz : List VkceSsiSampleModel}
    {cfg : VkceSsiCertCfgModel} (h : VkceSsiChainCertOk sa sb pts cfg eps bz)
    {j : Nat} (hj : j + 1 < pts.length) :
    pts[j].t < pts[j + 1].t ∧ VkceStepChordOk pts[j] pts[j + 1] cfg.maxStepSq :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j hj

/-- 15. `brep_vkce_certify_ssi_monotone_chain`: exact SSI chain + 5-surface residual + Bezier AABB
WP. -/
public theorem vkce_certify_ssi_monotone_chain_wp (Γ : Env)
    (hChkSurf : Γ.Has "brep_vkce_check_surf" vkceCheckSurfSpec)
    (hSurfTol : Γ.Has "brep_vkce_surf_tol_ok_q" vkceSurfTolOkQSpec)
    (hFloor : Γ.Has "brep_vkce_floor_div" vkceFloorDivSpec) :
    ∀ xs m Q X, vkceCertifySsiMonotoneChainSpec xs m Q X →
      Func.wp Γ brep_vkce_certify_ssi_monotone_chain.body xs m Q X := by
  dsimp [brep_vkce_certify_ssi_monotone_chain, vkceCertifySsiMonotoneChainSpec]
  rintro ⟨pSa, pSb, pPts, pCfg, pOut, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pSa = 0#64 ∨ pSb = 0#64 ∨ pPts = 0#64 ∨ pCfg = 0#64 ∨ pOut = 0#64
  · simp only [hNull, ↓reduceIte] at hPre
    unfold Func.wp brep_vkce_certify_ssi_monotone_chain_body
    rcases hNull with rfl | rfl | rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  · simp only [hNull, ↓reduceIte] at hPre
    have hSaNe : pSa ≠ 0#64 := fun h => hNull (Or.inl h)
    have hSbNe : pSb ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    obtain ⟨sa, sb, pts, eps, bz, cfg, epPtr, bzPtr, R, mR, hRmR,
      hSaRo, hSbRo, hCfgRo, hPtsCond, hEpsCond, hBzCond, hSlots, hPost⟩ := hPre
    have hSaM := vkce_ssi_frame_surf hSlots hSaRo; have hSbM := vkce_ssi_frame_surf hSlots hSbRo
    have hCfgM := vkce_ssi_frame_cfg hSlots hCfgRo; have hCfgM' := hCfgM
    have hPtsM : 2 ≤ cfg.nPts ∧ cfg.nPts ≤ vkceMaxSamples →
        pts.length = cfg.nPts ∧ VkceSsiSampleRoArrayAt pPts pts m := fun h =>
      let ⟨hl, ha⟩ := hPtsCond h; ⟨hl, vkce_ssi_frame_arr hSlots ha⟩
    have hEpsM : cfg.hasEndpoints = 1 ∧ epPtr ≠ 0#64 →
        2 ≤ eps.length ∧ VkceSsiSampleRoArrayAt epPtr eps m := fun h =>
      let ⟨hl, ha⟩ := hEpsCond h; ⟨hl, vkce_ssi_frame_arr hSlots ha⟩
    have hBzM : cfg.hasBezier = 1 ∧ bzPtr ≠ 0#64 →
        4 ≤ bz.length ∧ VkceSsiSampleRoArrayAt bzPtr bz m := fun h =>
      let ⟨hl, ha⟩ := hBzCond h; ⟨hl, vkce_ssi_frame_arr hSlots ha⟩
    have hSlotsH : VkceSsiHold ((VkceWord64Slots pOut 8 ⋆ Eq mR) m) := ⟨hSlots⟩
    clear hSlots hSaRo hSbRo hCfgRo hPtsCond hEpsCond hBzCond
    let FullOk : Prop := (cfg.hasEndpoints = 1 → epPtr ≠ 0#64) ∧
      (cfg.hasBezier = 1 → bzPtr ≠ 0#64) ∧ VkceSsiChainCertOk sa sb pts cfg eps bz
    have hFailH : VkceSsiHold (¬ FullOk → Q (6#64, ()) m) := ⟨fun hNot => by
      rcases hPost with ⟨h1, h2, h3, _⟩ | ⟨_, hQ⟩; exact absurd ⟨h1, h2, h3⟩ hNot; exact hQ⟩
    have hOkH : VkceSsiHold (FullOk →
        ∀ m', (VkceSsiCertOutAt pOut (vkceSsiChainCertOut pts cfg bz) ⋆ Eq mR) m' →
          Q (1#64, ()) m') := ⟨fun hF m' hm' => by
      rcases hPost with ⟨_, _, _, hQ⟩ | ⟨hNot, _⟩
      · obtain ⟨ma, mb, hu, hdj, hO, rfl⟩ := sep_iff.mp hm'
        exact hQ m' (sep_iff.mpr ⟨ma, mR, hu, hdj, hO, hRmR⟩)
      · exact absurd hF hNot⟩
    clear hPost; rcases hCfgM with ⟨rnPts, rtaN, rtaD, rtbN, rtbD, rmsq, rhep, rhbz,
      lnPts, ltaN, ltaD, ltbN, ltbD, lmsq, lhep, lhbz, lepP, lbzP⟩
    unfold Func.wp brep_vkce_certify_ssi_monotone_chain_body; dsimp only
    sym =>
      fsteps_nogrp; ftactic => apply vkce_wp_load64 lnPts
      fsteps_nogrp
      · ftactic =>
          rw [Nat.mod_eq_of_lt rnPts, show (2 : BitVec 64).toNat = 2 from rfl] at hc
          exact hFailH.val fun h => by have := h.2.2.1; omega
      · ftactic =>
          have := vkce_ssi_cfg_gt rnPts (by decide : 4096 < 2 ^ 64) hc
          exact hFailH.val fun h => by have := h.2.2.2.1; unfold vkceMaxSamples at this; omega
      · ftactic =>
          rename_i hnpLoB
          have hNP2 : 2 ≤ cfg.nPts := by
            rw [Nat.mod_eq_of_lt rnPts, show (2 : BitVec 64).toNat = 2 from rfl] at hnpLoB; omega
          have hNPM : cfg.nPts ≤ 4096 := vkce_ssi_cfg_le rnPts (by decide) hc
        fsteps_nogrp; ftactic => apply vkce_wp_load64 ltaN
        fsteps_nogrp
        · ftactic =>
            have := vkce_ssi_cfg_gt rtaN (by decide : 1048576 < 2 ^ 64) hc
            exact hFailH.val fun h => by have := h.2.2.2.2.2.1; unfold vkceMaxTol at this; omega
        · ftactic => have htaNLe : cfg.tolANum ≤ 1048576 := vkce_ssi_cfg_le rtaN (by decide) hc
          fsteps_nogrp; ftactic => apply vkce_wp_load64 ltaD
          fsteps_nogrp
          · ftactic =>
              have h0 := vkce_ssi_cfg_eq0 rtaD hc
              exact hFailH.val fun h => by have := h.2.2.2.2.2.2.1; omega
          · fsteps_nogrp; ftactic => apply vkce_wp_load64 ltaD
            fsteps_nogrp
            · ftactic =>
                have := vkce_ssi_cfg_gt rtaD (by decide : 1048576 < 2 ^ 64) hc
                exact hFailH.val fun h => by
                  have := h.2.2.2.2.2.2.2.1; unfold vkceMaxTol at this; omega
            · ftactic =>
                rename_i htaDNeB
                have htaD1 : 1 ≤ cfg.tolADen := vkce_ssi_cfg_ne0 rtaD htaDNeB
                have htaDLe : cfg.tolADen ≤ 1048576 := vkce_ssi_cfg_le rtaD (by decide) hc
              fsteps_nogrp; ftactic => apply vkce_wp_load64 ltbN
              fsteps_nogrp
              · ftactic =>
                  have := vkce_ssi_cfg_gt rtbN (by decide : 1048576 < 2 ^ 64) hc
                  exact hFailH.val fun h => by
                    have := h.2.2.2.2.2.2.2.2.1; unfold vkceMaxTol at this; omega
              · ftactic => have htbNLe : cfg.tolBNum ≤ 1048576 :=
                  vkce_ssi_cfg_le rtbN (by decide) hc
                fsteps_nogrp; ftactic => apply vkce_wp_load64 ltbD
                fsteps_nogrp
                · ftactic =>
                    have h0 := vkce_ssi_cfg_eq0 rtbD hc
                    exact hFailH.val fun h => by have := h.2.2.2.2.2.2.2.2.2.1; omega
                · fsteps_nogrp; ftactic => apply vkce_wp_load64 ltbD
                  fsteps_nogrp
                  · ftactic =>
                      have := vkce_ssi_cfg_gt rtbD (by decide : 1048576 < 2 ^ 64) hc
                      exact hFailH.val fun h => by
                        have := h.2.2.2.2.2.2.2.2.2.2.1; unfold vkceMaxTol at this; omega
                  · ftactic =>
                      rename_i htbDNeB
                      have htbD1 : 1 ≤ cfg.tolBDen := vkce_ssi_cfg_ne0 rtbD htbDNeB
                      have htbDLe : cfg.tolBDen ≤ 1048576 := vkce_ssi_cfg_le rtbD (by decide) hc
                    fsteps_nogrp; ftactic => apply vkce_wp_load64 lmsq
                    fsteps_nogrp
                    · ftactic =>
                        have h0 := vkce_ssi_cfg_eq0 rmsq hc
                        exact hFailH.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.1; omega
                    · fsteps_nogrp; ftactic => apply vkce_wp_load64 lmsq
                      fsteps_nogrp
                      · ftactic =>
                          have := vkce_ssi_cfg_gt rmsq (by decide : 1073741824 < 2 ^ 64) hc
                          exact hFailH.val fun h => by
                            have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold vkceMaxStepSq at this; omega
                      · ftactic =>
                          rename_i hmsqNeB
                          have hmsq1 : 1 ≤ cfg.maxStepSq := vkce_ssi_cfg_ne0 rmsq hmsqNeB
                          have hmsqLe : cfg.maxStepSq ≤ 1073741824 :=
                            vkce_ssi_cfg_le rmsq (by decide) hc
                        fsteps_nogrp; ftactic => apply vkce_wp_load64 lhep
                        fsteps_nogrp
                        · ftactic =>
                            have := vkce_ssi_cfg_gt rhep (by decide : 1 < 2 ^ 64) hc
                            exact hFailH.val fun h => by
                              have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
                        · ftactic => have hHasEpLe : cfg.hasEndpoints ≤ 1 :=
                            vkce_ssi_cfg_le rhep (by decide) hc
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lhbz
                          fsteps_nogrp
                          · ftactic =>
                              have := vkce_ssi_cfg_gt rhbz (by decide : 1 < 2 ^ 64) hc
                              exact hFailH.val fun h => by
                                have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
                          · ftactic =>
                              have hHasBzLe : cfg.hasBezier ≤ 1 :=
                                vkce_ssi_cfg_le rhbz (by decide) hc
                              apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
                                (cfg.hasEndpoints = 1 → epPtr ≠ 0#64))
                              · rintro _ ⟨⟩ _ ⟨rfl, hEpPtrOk⟩
                                apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
                                  (cfg.hasBezier = 1 → bzPtr ≠ 0#64))
                                · rintro _ ⟨⟩ _ ⟨rfl, hBzPtrOk⟩
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                      apply wp_call_of_spec; apply hChkSurf
                                      dsimp only [vals, Arg.val, vkceCheckSurfSpec]
                                      rw [ite_eq_right hSaNe]
                                      refine ⟨sa, hSaM, fun rca hRca hIffA => ?_⟩
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hFailH.val fun h =>
                                          hc (hIffA.mpr h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                    · ftactic => have hSaV : VkabSurfValid sa := hIffA.mp hc
                                      fsteps_nogrp; ftactic =>
                                        apply wp_call_of_spec; apply hChkSurf
                                        dsimp only [vals, Arg.val, vkceCheckSurfSpec]
                                        rw [ite_eq_right hSbNe]
                                        refine ⟨sb, hSbM, fun rcb hRcb hIffB => ?_⟩
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact hFailH.val fun h =>
                                            hc (hIffB.mpr h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                      · ftactic =>
                                          have hSbV : VkabSurfValid sb := hIffB.mp hc
                                          obtain ⟨hPtsLen, hPtsArr⟩ := hPtsM ⟨hNP2, hNPM⟩
                                          apply vkce_wp_while_nat (ts := [i64, i64, i64, i64, i64,
                                            i64, i64])
                                            (I := fun (m0, m1, m2, m3, m4, m5, kB, ()) ml =>
                                              m = ml ∧ kB.toNat ≤ pts.length ∧
                                              (∀ i, i < kB.toNat →
                                                let p := pts.getD i default
                                                vkceInUv p.u ∧ vkceInUv p.v ∧ vkceInUv p.t ∧
                                                VkcbSurfTolOkQ sa (vkceSampleToVkcb p) cfg.tolANum
                                                  cfg.tolADen ∧
                                                VkcbSurfTolOkQ sb (vkceSampleToVkcb p) cfg.tolBNum
                                                  cfg.tolBDen) ∧
                                              (∀ i, i + 1 < kB.toNat →
                                                (pts.getD i default).t < (pts.getD (i +
                                                  1) default).t ∧
                                                VkceStepChordOk (pts.getD i default) (pts.getD (i +
                                                  1) default) cfg.maxStepSq) ∧
                                              ∃ mnX mnY mnZ mxX mxY mxZ,
                                                vkceSamplesAabb (pts.take kB.toNat) = (mnX, mnY,
                                                  mnZ, mxX, mxY, mxZ) ∧
                                                m0 = BitVec.ofInt 64 mnX ∧
                                                  m1 = BitVec.ofInt 64 mnY ∧
                                                m2 = BitVec.ofInt 64 mnZ ∧
                                                  m3 = BitVec.ofInt 64 mxX ∧
                                                m4 = BitVec.ofInt 64 mxY ∧
                                                  m5 = BitVec.ofInt 64 mxZ ∧
                                                -(16385 : Int) ≤ mnX ∧ mnX ≤ 16385 ∧
                                                  -(16385 : Int) ≤ mnY ∧ mnY ≤ 16385 ∧
                                                -(16385 : Int) ≤ mnZ ∧ mnZ ≤ 16385 ∧
                                                  -(16385 : Int) ≤ mxX ∧ mxX ≤ 16385 ∧
                                                -(16385 : Int) ≤ mxY ∧ mxY ≤ 16385 ∧
                                                  -(16385 : Int) ≤ mxZ ∧ mxZ ≤ 16385)
                                            (V := fun (_, _, _, _, _, _, kB, ()) _ =>
                                              pts.length - kB.toNat)
                                          · refine ⟨rfl, by simp [Arg.val],
                                              fun _ hi => by simp [Arg.val] at hi,
                                              fun _ hi => by simp [Arg.val] at hi,
                                              0, 0, 0, 0, 0, 0,
                                              by simp [Arg.val, vkceSamplesAabb],
                                              rfl, rfl, rfl, rfl, rfl, rfl,
                                              by decide, by decide, by decide, by decide,
                                              by decide, by decide, by decide, by decide,
                                              by decide, by decide, by decide, by decide⟩
                                          · rintro _J1 ⟨m0, m1, m2, m3, m4, m5, kB, ⟨⟩⟩ _
                                              ⟨rfl, hkLe, hPrevPt, hPrevSt, mnX, mnY, mnZ, mxX, mxY,
                                                mxZ, hPk,
                                               hM0, hM1, hM2, hM3, hM4, hM5,
                                               r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ ih1
                                            subst hM0 hM1 hM2 hM3 hM4 hM5
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hkLt : kB.toNat < pts.length := by
                                                    rw [Nat.mod_eq_of_lt rnPts] at hc; omega
                                                  have hPtk := hPtsArr kB.toNat hkLt
                                                  rw [← vkce_bv64_mul_off pPts kB 64] at hPtk
                                                  have hPtkH : VkceSsiHold (VkceSsiSampleRoAt (pPts
                                                    + kB * 64#64) (pts[kB.toNat]'hkLt) m) := ⟨hPtk⟩
                                                  clear hPtk
                                                fsteps_nogrp; ftactic =>
                                                  apply vkce_wp_load64
                                                    hPtkH.val.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                fsteps_nogrp
                                                · ftactic =>
                                                    exact hFailH.val fun h =>
                                                      vkce_bv64_shift_fail hPtkH.val.2.2.2.2.1
                                                        (B := 268435456) (by decide) hc
                                                        (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                          kB.toNat hkLt).1
                                                · ftactic =>
                                                    have huOk : VkceSsiHold _ :=
                                                      ⟨vkce_bv64_shift_ok hPtkH.val.2.2.2.2.1
                                                        (B := 268435456) (by decide) hc⟩
                                                  fsteps_nogrp; ftactic =>
                                                    apply vkce_wp_load64
                                                      hPtkH.val.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      exact hFailH.val fun h =>
                                                        vkce_bv64_shift_fail hPtkH.val.2.2.2.2.2.1
                                                          (B := 268435456) (by decide) hc
                                                          (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                            kB.toNat hkLt).2.1
                                                  · ftactic =>
                                                      have hvOk : VkceSsiHold _ :=
                                                        ⟨vkce_bv64_shift_ok hPtkH.val.2.2.2.2.2.1
                                                          (B := 268435456) (by decide) hc⟩
                                                    fsteps_nogrp; ftactic =>
                                                      apply vkce_wp_load64
                                                        hPtkH.val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        exact hFailH.val fun h =>
                                                          vkce_bv64_shift_fail
                                                            hPtkH.val.2.2.2.2.2.2.1
                                                            (B := 268435456) (by decide) hc
                                                            (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                              kB.toNat hkLt).2.2.1
                                                    · ftactic =>
                                                        have htOk : VkceSsiHold _ :=
                                                          ⟨vkce_bv64_shift_ok
                                                            hPtkH.val.2.2.2.2.2.2.1
                                                            (B := 268435456) (by decide) hc⟩
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkce_wp_load64 ltaN
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkce_wp_load64 ltaD
                                                      fsteps_nogrp; ftactic =>
                                                        apply wp_call_of_spec; apply hSurfTol
                                                        dsimp only [vals, Arg.val,
                                                          vkceSurfTolOkQSpec]
                                                        refine ⟨sa, pts[kB.toNat]'hkLt, hSaM,
                                                          hPtkH.val, hSaV,
                                                          by rwa [vkce_bv64_ofNat_toNat rtaN],
                                                          by rwa [vkce_bv64_ofNat_toNat rtaD],
                                                          by rwa [vkce_bv64_ofNat_toNat rtaD],
                                                          fun ra hRa hIffTolA => ?_⟩
                                                        rw [vkce_bv64_ofNat_toNat rtaN,
                                                          vkce_bv64_ofNat_toNat rtaD] at hIffTolA
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          exact hFailH.val fun h => by
                                                            have := hIffTolA.mpr
                                                              (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                                                kB.toNat hkLt).2.2.2.1
                                                            rw [hc] at this; cases this
                                                      · ftactic =>
                                                          have hTolAH : VkceSsiHold (VkcbSurfTolOkQ
                                                            sa (vkceSampleToVkcb
                                                              (pts[kB.toNat]'hkLt)) cfg.tolANum
                                                                cfg.tolADen) := ⟨by
                                                            rcases hRa with rfl | rfl
                                                            · exact hIffTolA.mp rfl
                                                            · exfalso; exact hc rfl⟩
                                                        fsteps_nogrp; ftactic =>
                                                          apply vkce_wp_load64 ltbN
                                                        fsteps_nogrp; ftactic =>
                                                          apply vkce_wp_load64 ltbD
                                                        fsteps_nogrp; ftactic =>
                                                          apply wp_call_of_spec; apply hSurfTol
                                                          dsimp only [vals, Arg.val,
                                                            vkceSurfTolOkQSpec]
                                                          refine ⟨sb, pts[kB.toNat]'hkLt, hSbM,
                                                            hPtkH.val, hSbV,
                                                            by rwa [vkce_bv64_ofNat_toNat rtbN],
                                                            by rwa [vkce_bv64_ofNat_toNat rtbD],
                                                            by rwa [vkce_bv64_ofNat_toNat rtbD],
                                                            fun rb hRb hIffTolB => ?_⟩
                                                          rw [vkce_bv64_ofNat_toNat rtbN,
                                                            vkce_bv64_ofNat_toNat rtbD] at hIffTolB
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            exact hFailH.val fun h => by
                                                              have hB := vkce_ssi_get_pt h.2.2 hkLt
                                                              have := hIffTolB.mpr hB.2.2.2.2
                                                              rw [hc] at this; cases this
                                                        · ftactic =>
                                                            have hTolBH : VkceSsiHold
                                                              (VkcbSurfTolOkQ sb (vkceSampleToVkcb
                                                                (pts[kB.toNat]'hkLt)) cfg.tolBNum
                                                                  cfg.tolBDen) := ⟨by
                                                              rcases hRb with rfl | rfl
                                                              · exact hIffTolB.mp rfl
                                                              · exfalso; exact hc rfl⟩
                                                            have hq1 := hTolAH.val.1
                                                            have hqM := hTolAH.val.2.1
                                                            have hxS := hTolAH.val.2.2.2.1
                                                            have hyS := hTolAH.val.2.2.2.2.1
                                                            have hzS := hTolAH.val.2.2.2.2.2.1
                                                            apply vkce_ssi_loop1_step_wp hkLt
                                                              hPtsArr hPtkH.val lmsq hmsqLe ⟨hq1,
                                                                hqM, hxS, hyS, hzS⟩
                                                              (fun hPos => by
                                                                have hPrev :=
                                                                  hPrevPt (kB.toNat - 1) (by omega)
                                                                have hLtP :
                                                                  kB.toNat - 1 < pts.length :=
                                                                  by omega
                                                                simp only
                                                                  [List.getD_eq_getElem?_getD,
                                                                    hLtP, getElem?_pos,
                                                                    Option.getD_some] at hPrev
                                                                exact ⟨hPrev.2.2.2.1.1,
                                                                  hPrev.2.2.2.1.2.1,
                                                                  hPrev.2.2.2.1.2.2.2.1,
                                                                  hPrev.2.2.2.1.2.2.2.2.1,
                                                                  hPrev.2.2.2.1.2.2.2.2.2.1⟩)
                                                              (fun ⟨_, hBad⟩ => hFailH.val fun h =>
                                                                hBad (by
                                                                  have hS := vkce_ssi_get_step h.2.2
                                                                    (j := kB.toNat - 1) (by omega)
                                                                  simpa [show kB.toNat - 1 + 1 =
                                                                    kB.toNat by omega] using hS))
                                                            intro hStepOk
                                                            have hBnd := And.intro r0 (And.intro r1
                                                              (And.intro r2 (And.intro r3 (And.intro
                                                                r4 (And.intro r5 (And.intro r6
                                                                  (And.intro r7 (And.intro r8
                                                                    (And.intro r9 (And.intro r10
                                                                      r11))))))))))
                                                            apply vkce_ssi_loop1_fc_wp hFloor
                                                              hPtkH.val hq1 hqM hxS hyS hzS hBnd
                                                            rintro hFcB
                                                            have hStInv := vkce_ssi_loop1_step_inv
                                                              hkLt hPk hBnd hPrevPt hPrevSt
                                                              ⟨huOk.val, hvOk.val, htOk.val,
                                                                hTolAH.val, hTolBH.val⟩
                                                              hStepOk hFcB
                                                            sym =>
                                                              fsteps_nogrp; ftactic =>
                                                                have hk1 := vkce_bv64_add1_toNat
                                                                  (x := kB) (by omega)
                                                                refine ⟨⟨rfl,
                                                                  by rw [hk1]; exact hkLt,
                                                                  by rw [hk1]; exact hStInv.1,
                                                                  by rw [hk1]; exact hStInv.2.1,
                                                                  _, _, _, _, _, _,
                                                                  by rw [hk1]; exact hStInv.2.2.1,
                                                                  rfl, rfl, rfl, rfl, rfl, rfl,
                                                                  hStInv.2.2.2⟩,
                                                                  by
                                                                    rw [hk1]
                                                                    exact Nat.sub_succ_lt_self
                                                                      pts.length kB.toNat hkLt⟩
                                              · ftactic =>
                                                  have hkEq : kB.toNat = pts.length := by
                                                    rw [Nat.mod_eq_of_lt rnPts] at hc; omega
                                                  rw [hkEq, List.take_length] at hPk
                                                  rw [hkEq] at hPrevPt hPrevSt
                                                  obtain ⟨hPt0Ok, hPtLOk, hPrevPt', hPrevSt'⟩ :=
                                                    vkce_ssi_loop1_exit_prep (by omega)
                                                      hPrevPt hPrevSt
                                                  dsimp only
                                                  apply vkce_ssi_endpoints_wp hPtsLen hNP2 hNPM
                                                    hCfgM' hPtsArr
                                                    (fun h => hEpsM ⟨h, hEpPtrOk h⟩) hPt0Ok hPtLOk
                                                    (fun hBadE => hFailH.val fun hF =>
                                                      hBadE
                                                        hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                                                  intro hEpOk
                                                  exact vkce_ssi_bezier_wp hFloor hPtsLen hNP2 hNPM
                                                    hHasBzLe hCfgM' hPtsArr
                                                    (fun h => hBzM ⟨h,
                                                      hBzPtrOk h⟩) hPt0Ok hPtLOk hPk
                                                    ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
                                                      r11⟩ hSlotsH.val
                                                    (fun hBadB => hFailH.val fun hF =>
                                                      hBadB fun h1 => by
                                                      have hB :=
                                                        hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                                          h1; rw [hPk] at hB; exact hB)
                                                    (fun hBzOk => hOkH.val ⟨hEpPtrOk, hBzPtrOk,
                                                      hNP2, hNPM, hPtsLen.symm, htaNLe, htaD1,
                                                        htaDLe,
                                                      htbNLe, htbD1, htbDLe, hmsq1, hmsqLe,
                                                        hHasEpLe, hHasBzLe,
                                                      hSaV, hSbV, hPrevPt', hPrevSt', hEpOk,
                                                      fun h1 => by rw [hPk]; exact hBzOk h1⟩)
                                · intro _ _; sym =>
                                    fsteps_nogrp; ftactic => apply vkce_wp_load64 lhbz
                                    fsteps_nogrp
                                    · fsteps_nogrp; ftactic => apply vkce_wp_load64 lbzP
                                      fsteps_nogrp
                                      · ftactic =>
                                          rename_i hBz1B
                                          have hBz1 : cfg.hasBezier = 1 := by
                                            have := congrArg BitVec.toNat hBz1B
                                            rwa [vkce_bv64_ofNat_toNat rhbz] at this
                                          exact hFailH.val fun h => h.2.1 hBz1 hc
                                      · ftactic => exact ⟨rfl, fun _ => hc⟩
                                    · ftactic => exact ⟨rfl, fun h1 => absurd (by rw [h1]; rfl) hc⟩
                              · intro _ _; sym =>
                                  fsteps_nogrp; ftactic => apply vkce_wp_load64 lhep
                                  fsteps_nogrp
                                  · fsteps_nogrp; ftactic => apply vkce_wp_load64 lepP
                                    fsteps_nogrp
                                    · ftactic =>
                                        rename_i hEp1B
                                        have hEp1 : cfg.hasEndpoints = 1 := by
                                          have := congrArg BitVec.toNat hEp1B
                                          rwa [vkce_bv64_ofNat_toNat rhep] at this
                                        exact hFailH.val fun h => h.1 hEp1 hc
                                    · ftactic => exact ⟨rfl, fun _ => hc⟩
                                  · ftactic => exact ⟨rfl, fun h1 => absurd (by rw [h1]; rfl) hc⟩

#assert_std3 vkce_certify_ssi_monotone_chain_wp

end LeanQbe.T.Examples.BRep.Proofs
