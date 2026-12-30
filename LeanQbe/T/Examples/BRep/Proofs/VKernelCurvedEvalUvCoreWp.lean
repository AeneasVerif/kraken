/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCoreWp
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
# FrameCalc V2.10 Layer 1 Multi-Ring UV Point-Winding WP Proof (`12`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedEvalUvCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `<= 450` L/decl, `100%` `#assert_std3`) WP proof for Fn `12`:
12. `vkce_uv_point_winding_wp`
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

/-! ## 1. Shared 2D Orientation & Winding Helpers -/

private theorem vkce_uv_diff_i64 {a b : Int} (ha : vkceInUv a) (hb : vkceInUv b) :
    vkceInI64 (a - b) := by
  change -268435456 ≤ a ∧ a ≤ 268435456 at ha
  change -268435456 ≤ b ∧ b ≤ 268435456 at hb
  constructor <;> omega

private theorem vkce_cmpMul_cases (a b c d : Int) :
    vkceCmpMul128 a b c d = -1 ∨ vkceCmpMul128 a b c d = 0 ∨ vkceCmpMul128 a b c d = 1 := by
  unfold vkceCmpMul128 vkceIntSign; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

private theorem vkce_sgn_mul_slt0 {a b : Int}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) :
    (BitVec.ofInt 64 a * BitVec.ofInt 64 b).slt (0 : BitVec 64) = decide (a * b < 0) := by
  rw [vkce_bv64_ofInt_mul, BitVec.slt, vkce_bv64_ofInt_toInt (by
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide)]
  rfl

public theorem vkce_ringWind_go_step (pts : List VkceUvPtModel) (r : VkceUvRingSpanModel)
    (q : VkceUvPtModel) (k : Nat) (hk : k < r.count) (w : Int) :
    vkceRingWindEval.go pts r q (r.count - k) k w =
      let nxt := if k + 1 = r.count then 0 else k + 1
      let a := pts.getD (r.start + k) default
      let b := pts.getD (r.start + nxt) default
      if vkcePtOnClosedSegB a.u a.v b.u b.v q.u q.v then none
      else vkceRingWindEval.go pts r q (r.count - (k + 1)) (k + 1)
        (w + vkceEdgeWindDelta a.u a.v b.u b.v q.u q.v) := by
  have hSub : r.count - k = (r.count - (k + 1)) + 1 := by omega
  rw [hSub]; rfl

public theorem vkce_ringWind_go_add (pts : List VkceUvPtModel) (r : VkceUvRingSpanModel)
    (q : VkceUvPtModel) (fuel k : Nat) (w0 w : Int) :
    vkceRingWindEval.go pts r q fuel k (w0 + w) =
      (vkceRingWindEval.go pts r q fuel k w).map (w0 + ·) := by
  induction fuel generalizing k w with
  | zero => simp [vkceRingWindEval.go]
  | succ f ih =>
    dsimp only [vkceRingWindEval.go]
    split <;> split <;> first | rfl | rw [Int.add_assoc, ih]

public theorem vkce_multiRingWind_drop_step (pts : List VkceUvPtModel)
    (rings : List VkceUvRingSpanModel) (q : VkceUvPtModel)
    (r : Nat) (hr : r < rings.length) (acc : Int) :
    (rings.drop r).foldlM (fun a rg =>
      match vkceRingWindEval pts rg q with
      | none => none
      | some dw => some (a + dw)) acc =
    match vkceRingWindEval pts (rings[r]'hr) q with
    | none => none
    | some dw =>
      (rings.drop (r + 1)).foldlM (fun a rg =>
        match vkceRingWindEval pts rg q with
        | none => none
        | some dw => some (a + dw)) (acc + dw) := by
  rw [List.drop_eq_getElem_cons hr]
  simp only [List.foldlM_cons]
  cases vkceRingWindEval pts (rings[r]'hr) q <;> rfl

public theorem vkce_edgeWindDelta_bound (au av bu bv qu qv : Int) :
    -1 ≤ vkceEdgeWindDelta au av bu bv qu qv ∧ vkceEdgeWindDelta au av bu bv qu qv ≤ 1 := by
  unfold vkceEdgeWindDelta; dsimp only; split <;> split <;> omega

/-! ## 2. Function `12`: `brep_vkce_uv_point_winding` WP Proof (Modular Helpers) -/

/-- Helper 12a: winding-delta `if (av <= qv) ... else ...` block for one edge. -/
private theorem vkce_uv_wind_edge_delta_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {pa pb q : VkceUvPtModel} {wkBv : BitVec 64} {oInt : Int}
    {kCont : Tup Val [i64] → Expr Val Cont rs}
    (havR : vkceInI64 pa.v) (hbvR : vkceInI64 pb.v) (hqvR : vkceInI64 q.v) (hoIn : vkceInI64 oInt)
    (hoEq : oInt = vkceCmpMul128 (pb.u - pa.u) (q.v - pa.v) (pb.v - pa.v) (q.u - pa.u))
    (hkCont : wp Γ Q X (kCont (BitVec.ofInt 64
      (wkBv.toInt + vkceEdgeWindDelta pa.u pa.v pb.u pb.v q.u q.v), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons kCont Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                      args := (Arg.var (BitVec.ofInt 64 pa.v),
                               Arg.var (BitVec.ofInt 64 q.v), ()) } fun c1 =>
          Expr.jnz (Arg.var c1.1)
            (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
              (fun Js2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                            args := (Arg.var (BitVec.ofInt 64 pb.v),
                                     Arg.var (BitVec.ofInt 64 q.v), ()) } fun c2 =>
                Expr.jnz (Arg.var c2.1)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                               args := (Arg.var (BitVec.ofInt 64 oInt), Arg.imm 0, ()) } fun c3 =>
                   Expr.jnz (Arg.var c3.1)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var wkBv, Arg.imm 1, ()) } fun w1 =>
                      Expr.jump Js2.1 (Arg.var w1.1, ()))
                     (Expr.jump Js2.1 (Arg.var wkBv, ())))
                  (Expr.jump Js2.1 (Arg.var wkBv, ()))))
            (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
              (fun Js2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                            args := (Arg.var (BitVec.ofInt 64 pb.v),
                                     Arg.var (BitVec.ofInt 64 q.v), ()) } fun c2 =>
                Expr.jnz (Arg.var c2.1)
                  (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                               args := (Arg.var (BitVec.ofInt 64 oInt), Arg.imm 0, ()) } fun c3 =>
                   Expr.jnz (Arg.var c3.1)
                     (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                  args := (Arg.var wkBv, Arg.imm 1, ()) } fun w1 =>
                      Expr.jump Js2.1 (Arg.var w1.1, ()))
                     (Expr.jump Js2.1 (Arg.var wkBv, ())))
                  (Expr.jump Js2.1 (Arg.var wkBv, ())))))) m := by
  have h1Eq : wkBv + (1 : BitVec 64) = BitVec.ofInt 64 (wkBv.toInt + 1) := by
    have h := vkce_bv64_ofInt_add wkBv.toInt 1; rwa [BitVec.ofInt_toInt] at h
  have hm1Eq : wkBv - (1 : BitVec 64) = BitVec.ofInt 64 (wkBv.toInt - 1) := by
    have h := vkce_bv64_ofInt_sub wkBv.toInt 1; rwa [BitVec.ofInt_toInt] at h
  have h0Eq : wkBv = BitVec.ofInt 64 (wkBv.toInt + 0) := by rw [Int.add_zero, BitVec.ofInt_toInt]
  apply wp_join_group (ts := [i64])
    (P := fun (wNext, ()) ml => ml = m ∧
      wNext = BitVec.ofInt 64 (wkBv.toInt + vkceEdgeWindDelta pa.u pa.v pb.u pb.v q.u q.v))
  · rintro _Jw ⟨wNext, ⟨⟩⟩ ml ⟨rfl, rfl⟩; exact hkCont
  · intro _Jw _hJw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hAvLe : pa.v ≤ q.v := by
            simpa [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt havR,
              vkce_bv64_ofInt_toInt hqvR] using hc
          apply wp_join_group (ts := [i64])
            (P := fun (wN, ()) ml2 => ml2 = m ∧
              wN = BitVec.ofInt 64 (wkBv.toInt + vkceEdgeWindDelta pa.u pa.v pb.u pb.v q.u q.v))
          · rintro _ _ _ h; exact _hJw _ _ h
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hbvGt
                  have h1 : q.v < pb.v := (vkce_bv64_slt_iff hqvR hbvR).mp hbvGt
                  have h2 : 0 < oInt := (vkce_bv64_slt_iff ⟨by decide, by decide⟩ hoIn).mp hc
                  refine ⟨rfl, ?_⟩
                  unfold vkceEdgeWindDelta; dsimp only; rw [← hoEq]
                  rw [ite_eq_left hAvLe, ite_eq_left ⟨h1, h2⟩, h1Eq]
              · ftactic =>
                  rename_i hbvGt
                  have h2 : ¬ 0 < oInt := fun h => by
                    have hT := (vkce_bv64_slt_iff ⟨by decide, by decide⟩ hoIn).mpr h
                    change (0 : BitVec 64).slt (BitVec.ofInt 64 oInt) = true at hT
                    rw [hT] at hc; cases hc
                  refine ⟨rfl, ?_⟩
                  unfold vkceEdgeWindDelta; dsimp only; rw [← hoEq]
                  rw [ite_eq_left hAvLe, ite_eq_right (fun h => h2 h.2)]
                  exact h0Eq
              · ftactic =>
                  have h1 : ¬ q.v < pb.v := fun h => by
                    have := (vkce_bv64_slt_iff hqvR hbvR).mpr h
                    rw [this] at hc; cases hc
                  refine ⟨rfl, ?_⟩
                  unfold vkceEdgeWindDelta; dsimp only; rw [← hoEq]
                  rw [ite_eq_left hAvLe, ite_eq_right (fun h => h1 h.1)]
                  exact h0Eq
      · ftactic =>
          have hAvGt : ¬ pa.v ≤ q.v := fun h => by
            have hT : (BitVec.ofInt 64 pa.v).sle (BitVec.ofInt 64 q.v) = true := by
              rw [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt havR,
                vkce_bv64_ofInt_toInt hqvR]; exact h
            rw [hT] at hc; cases hc
          apply wp_join_group (ts := [i64])
            (P := fun (wN, ()) ml2 => ml2 = m ∧
              wN = BitVec.ofInt 64 (wkBv.toInt + vkceEdgeWindDelta pa.u pa.v pb.u pb.v q.u q.v))
          · rintro _ _ _ h; exact _hJw _ _ h
          · intro _ _
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hbvLe
                  have h1 : pb.v ≤ q.v := by
                    simpa [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hbvR,
                      vkce_bv64_ofInt_toInt hqvR] using hbvLe
                  have h2 : oInt < 0 := (vkce_bv64_slt_iff hoIn ⟨by decide, by decide⟩).mp hc
                  refine ⟨rfl, ?_⟩
                  unfold vkceEdgeWindDelta; dsimp only; rw [← hoEq]
                  rw [ite_eq_right hAvGt, ite_eq_left ⟨h1, h2⟩, hm1Eq]; rfl
              · ftactic =>
                  rename_i hbvLe
                  have h2 : ¬ oInt < 0 := fun h => by
                    have hT := (vkce_bv64_slt_iff hoIn ⟨by decide, by decide⟩).mpr h
                    change (BitVec.ofInt 64 oInt).slt (0 : BitVec 64) = true at hT
                    rw [hT] at hc; cases hc
                  refine ⟨rfl, ?_⟩
                  unfold vkceEdgeWindDelta; dsimp only; rw [← hoEq]
                  rw [ite_eq_right hAvGt, ite_eq_right (fun h => h2 h.2)]
                  exact h0Eq
              · ftactic =>
                  have h1 : ¬ pb.v ≤ q.v := fun h => by
                    have hT : (BitVec.ofInt 64 pb.v).sle (BitVec.ofInt 64 q.v) = true := by
                      rw [BitVec.sle_iff_toInt_le, vkce_bv64_ofInt_toInt hbvR,
                        vkce_bv64_ofInt_toInt hqvR]; exact h
                    rw [hT] at hc; cases hc
                  refine ⟨rfl, ?_⟩
                  unfold vkceEdgeWindDelta; dsimp only; rw [← hoEq]
                  rw [ite_eq_right hAvGt, ite_eq_right (fun h => h1 h.1)]
                  exact h0Eq

/-- Helper 12b: on-segment check (`if (o == 0 && min_u <= qu && ...) return 2;`) + edge winding
update for one edge `(pa, pb)` against `q`. -/
private theorem vkce_uv_wind_edge_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {pOutW w0 wkBv : BitVec 64} {pa pb q : VkceUvPtModel} {oInt : Int}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hauR : vkceInI64 pa.u) (havR : vkceInI64 pa.v)
    (hbuR : vkceInI64 pb.u) (hbvR : vkceInI64 pb.v)
    (hquR : vkceInI64 q.u) (hqvR : vkceInI64 q.v) (hoIn : vkceInI64 oInt)
    (hoEq : oInt = vkceCmpMul128 (pb.u - pa.u) (q.v - pa.v) (pb.v - pa.v) (q.u - pa.u))
    (hCellOut : (cell64 pOutW w0 ⋆ Eq mR) m)
    (hHit : vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v = true →
      ∀ m', (cell64 pOutW 0#64 ⋆ Eq mR) m' → Q (2#64, ()) m')
    (hMiss : vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v = false →
      wp Γ Q X (kCont (BitVec.ofInt 64
        (wkBv.toInt + vkceEdgeWindDelta pa.u pa.v pb.u pb.v q.u q.v), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun _ => Blocks.cons (fun pu =>
          Expr.group (sig := [[i64, i64]])
            (fun _ => Blocks.cons (fun pv =>
              Expr.group (sig := [[]])
                (fun _ => Blocks.cons (fun _ =>
                  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons kCont Blocks.nil)
                    (fun Js =>
                      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                  args := (Arg.var (BitVec.ofInt 64 pa.v),
                                           Arg.var (BitVec.ofInt 64 q.v), ()) } fun d1 =>
                      Expr.jnz (Arg.var d1.1)
                        (Expr.group (sig := [[i64]])
                          (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1,
                            ())) Blocks.nil)
                          (fun Js2 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                        args := (Arg.var (BitVec.ofInt 64 pb.v),
                                                 Arg.var (BitVec.ofInt 64 q.v), ()) } fun d2 =>
                            Expr.jnz (Arg.var d2.1)
                              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sgt i64 .bool rfl,
                                           args := (Arg.var (BitVec.ofInt 64 oInt), Arg.imm 0,
                                             ()) } fun d3 =>
                               Expr.jnz (Arg.var d3.1)
                                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var wkBv, Arg.imm 1, ()) } fun w1 =>
                                  Expr.jump Js2.1 (Arg.var w1.1, ()))
                                 (Expr.jump Js2.1 (Arg.var wkBv, ())))
                              (Expr.jump Js2.1 (Arg.var wkBv, ()))))
                        (Expr.group (sig := [[i64]])
                          (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1,
                            ())) Blocks.nil)
                          (fun Js2 =>
                            Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                        args := (Arg.var (BitVec.ofInt 64 pb.v),
                                                 Arg.var (BitVec.ofInt 64 q.v), ()) } fun d2 =>
                            Expr.jnz (Arg.var d2.1)
                              (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                           args := (Arg.var (BitVec.ofInt 64 oInt), Arg.imm 0,
                                             ()) } fun d3 =>
                               Expr.jnz (Arg.var d3.1)
                                 (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                              args := (Arg.var wkBv, Arg.imm 1, ()) } fun w1 =>
                                  Expr.jump Js2.1 (Arg.var w1.1, ()))
                                 (Expr.jump Js2.1 (Arg.var wkBv, ())))
                              (Expr.jump Js2.1 (Arg.var wkBv, ())))))) Blocks.nil)
                (fun Joff =>
                  Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                              args := (Arg.var (BitVec.ofInt 64 oInt), Arg.imm 0, ()) } fun c0 =>
                  Expr.jnz (Arg.var c0.1)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                 args := (Arg.var pu.1, Arg.var (BitVec.ofInt 64 q.u),
                                   ()) } fun c1 =>
                     Expr.jnz (Arg.var c1.1)
                       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                    args := (Arg.var (BitVec.ofInt 64 q.u), Arg.var pu.2.1,
                                      ()) } fun c2 =>
                        Expr.jnz (Arg.var c2.1)
                          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                       args := (Arg.var pv.1, Arg.var (BitVec.ofInt 64 q.v),
                                         ()) } fun c3 =>
                           Expr.jnz (Arg.var c3.1)
                             (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .sle i64 .bool rfl,
                                          args := (Arg.var (BitVec.ofInt 64 q.v), Arg.var pv.2.1,
                                            ()) } fun c4 =>
                              Expr.jnz (Arg.var c4.1)
                                (Expr.store (t := i64) (Arg.imm 0) (Arg.var pOutW)
                                  (Expr.ret (Arg.imm 2, ())))
                                (Expr.jump Joff.1 ()))
                             (Expr.jump Joff.1 ()))
                          (Expr.jump Joff.1 ()))
                       (Expr.jump Joff.1 ()))
                    (Expr.jump Joff.1 ()))) Blocks.nil)
            (fun Jmv =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                          args := (Arg.var (BitVec.ofInt 64 pb.v),
                                   Arg.var (BitVec.ofInt 64 pa.v), ()) } fun cv =>
              Expr.jnz (Arg.var cv.1)
                (Expr.jump Jmv.1 (Arg.var (BitVec.ofInt 64 pb.v),
                                  Arg.var (BitVec.ofInt 64 pa.v), ()))
                (Expr.jump Jmv.1 (Arg.var (BitVec.ofInt 64 pa.v),
                                  Arg.var (BitVec.ofInt 64 pb.v), ())))) Blocks.nil)
        (fun Jmu =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                      args := (Arg.var (BitVec.ofInt 64 pb.u),
                               Arg.var (BitVec.ofInt 64 pa.u), ()) } fun cu =>
          Expr.jnz (Arg.var cu.1)
            (Expr.jump Jmu.1 (Arg.var (BitVec.ofInt 64 pb.u), Arg.var (BitVec.ofInt 64 pa.u), ()))
            (Expr.jump Jmu.1 (Arg.var (BitVec.ofInt 64 pa.u),
                              Arg.var (BitVec.ofInt 64 pb.u), ())))) m := by
  apply wp_join_group (ts := [i64, i64])
    (P := fun (mnU, mxU, ()) ml1 => ml1 = m ∧
      mnU = BitVec.ofInt 64 (if pb.u < pa.u then pb.u else pa.u) ∧
      mxU = BitVec.ofInt 64 (if pb.u < pa.u then pa.u else pb.u))
  · rintro _Jmu ⟨mnU, mxU, ⟨⟩⟩ m ⟨rfl, rfl, rfl⟩
    apply wp_join_group (ts := [i64, i64])
      (P := fun (mnV, mxV, ()) ml2 => ml2 = m ∧
        mnV = BitVec.ofInt 64 (if pb.v < pa.v then pb.v else pa.v) ∧
        mxV = BitVec.ofInt 64 (if pb.v < pa.v then pa.v else pb.v))
    · rintro _Jmv ⟨mnV, mxV, ⟨⟩⟩ m ⟨rfl, rfl, rfl⟩
      have hmnUI : vkceInI64 (if pb.u < pa.u then pb.u else pa.u) := by split <;> assumption
      have hmxUI : vkceInI64 (if pb.u < pa.u then pa.u else pb.u) := by split <;> assumption
      have hmnVI : vkceInI64 (if pb.v < pa.v then pb.v else pa.v) := by split <;> assumption
      have hmxVI : vkceInI64 (if pb.v < pa.v then pa.v else pb.v) := by split <;> assumption
      have hOnSeg :
          (BitVec.ofInt 64 oInt = 0 ∧
           (BitVec.ofInt 64 (if pb.u < pa.u then pb.u else pa.u)).sle (BitVec.ofInt 64 q.u) = true ∧
           (BitVec.ofInt 64 q.u).sle (BitVec.ofInt 64 (if pb.u < pa.u then pa.u else pb.u)) = true ∧
           (BitVec.ofInt 64 (if pb.v < pa.v then pb.v else pa.v)).sle (BitVec.ofInt 64 q.v) = true ∧
           (BitVec.ofInt 64 q.v).sle (BitVec.ofInt 64 (if pb.v < pa.v then pa.v else pb.v)) =
             true) ↔
          vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v = true := by
        unfold vkcePtOnClosedSegB; dsimp only; rw [← hoEq]
        simp only [BitVec.sle_iff_toInt_le,
          vkce_bv64_ofInt_toInt hmnUI, vkce_bv64_ofInt_toInt hmxUI,
          vkce_bv64_ofInt_toInt hmnVI, vkce_bv64_ofInt_toInt hmxVI,
          vkce_bv64_ofInt_toInt hquR, vkce_bv64_ofInt_toInt hqvR,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        have h0I : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
        rw [h0I, vkce_bv64_ofInt_eq_iff hoIn ⟨by decide, by decide⟩]
        exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩,
               fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩⟩
      have hHitH : VkceHold (vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v = true →
          ∀ m', (cell64 pOutW 0#64 ⋆ Eq mR) m' → Q (2#64, ()) m') := ⟨hHit⟩
      clear hHit
      apply wp_join_group (ts := [])
        (P := fun () ml3 => ml3 = m ∧ vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v = false)
      · rintro _Joff ⟨⟩ ml3 ⟨rfl, hOff⟩
        exact vkce_uv_wind_edge_delta_wp havR hbvR hqvR hoIn hoEq (hMiss hOff)
      · intro _Joff _hJoff
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i h0 h1 h2 h3 m' hm'
              exact hHitH.val (hOnSeg.mp ⟨h0, h1, h2, h3, hc⟩) m' hm'
          · ftactic =>
              rename_i h1 h2 h3 h4
              refine ⟨rfl, ?_⟩
              cases hB : vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v
              · rfl
              · have := (hOnSeg.mpr hB).2.2.2.2; rw [hc] at this; cases this
          · ftactic =>
              rename_i h1 h2 h3
              refine ⟨rfl, ?_⟩
              cases hB : vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v
              · rfl
              · have := (hOnSeg.mpr hB).2.2.2.1; rw [hc] at this; cases this
          · ftactic =>
              rename_i h1 h2
              refine ⟨rfl, ?_⟩
              cases hB : vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v
              · rfl
              · have := (hOnSeg.mpr hB).2.2.1; rw [hc] at this; cases this
          · ftactic =>
              rename_i h1
              refine ⟨rfl, ?_⟩
              cases hB : vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v
              · rfl
              · have := (hOnSeg.mpr hB).2.1; rw [hc] at this; cases this
          · ftactic =>
              refine ⟨rfl, ?_⟩
              cases hB : vkcePtOnClosedSegB pa.u pa.v pb.u pb.v q.u q.v
              · rfl
              · exact absurd (hOnSeg.mpr hB).1 hc
    · intro _Jmv _hJmv
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : pb.v < pa.v := (vkce_bv64_slt_iff hbvR havR).mp hc
            exact ⟨rfl, by rw [ite_eq_left hlt], by rw [ite_eq_left hlt]⟩
        · ftactic =>
            have hnlt : ¬ pb.v < pa.v := fun h => by
              rw [(vkce_bv64_slt_iff hbvR havR).mpr h] at hc; cases hc
            exact ⟨rfl, by rw [ite_eq_right hnlt], by rw [ite_eq_right hnlt]⟩
  · intro _Jmu _hJmu
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : pb.u < pa.u := (vkce_bv64_slt_iff hbuR hauR).mp hc
          exact ⟨rfl, by rw [ite_eq_left hlt], by rw [ite_eq_left hlt]⟩
      · ftactic =>
          have hnlt : ¬ pb.u < pa.u := fun h => by
            rw [(vkce_bv64_slt_iff hbuR hauR).mpr h] at hc; cases hc
          exact ⟨rfl, by rw [ite_eq_right hnlt], by rw [ite_eq_right hnlt]⟩

/-- Helper 12c: winding evaluation loop (`r = 0 .. n_rings - 1`) + final `*out_winding` store. -/
private def vkceUvWindEvalLoopExpr
    (pPts pRings nRings pOutW : BitVec 64) (query : VkceUvPtModel) :
    Expr Val Cont [i64] :=
  (Expr.group (sig := [[i64, i64]])
    (fun Jrw => Blocks.cons (fun rw =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                  args := (Arg.var rw.1, Arg.var nRings, ()) } fun cr =>
      Expr.jnz (Arg.var cr.1)
        (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var rw.1, Arg.imm 16, ()) } fun offR =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pRings, Arg.var offR.1, ()) } fun addrR =>
         Expr.load i64 (Arg.var addrR.1) fun stBv =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var rw.1, Arg.imm 16, ()) } fun offR2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var pRings, Arg.var offR2.1, ()) } fun addrR2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var addrR2.1, Arg.imm 8, ()) } fun addrC =>
         Expr.load i64 (Arg.var addrC.1) fun cntBv =>
         Expr.group (sig := [[i64, i64]])
           (fun Jkw => Blocks.cons (fun wk =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                         args := (Arg.var wk.2.1, Arg.var cntBv, ()) } fun ck =>
             Expr.jnz (Arg.var ck.1)
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var wk.2.1, Arg.imm 1, ()) } fun k1 =>
                Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun nxt =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var stBv, Arg.var wk.2.1, ()) } fun ia1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var ia1.1, Arg.imm 16, ()) } fun oa1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pPts, Arg.var oa1.1, ()) } fun pa1 =>
                    Expr.load i64 (Arg.var pa1.1) fun au =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var stBv, Arg.var wk.2.1, ()) } fun ia2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var ia2.1, Arg.imm 16, ()) } fun oa2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pPts, Arg.var oa2.1, ()) } fun pa2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pa2.1, Arg.imm 8, ()) } fun pa2v =>
                    Expr.load i64 (Arg.var pa2v.1) fun av =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var stBv, Arg.var nxt.1, ()) } fun ib1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var ib1.1, Arg.imm 16, ()) } fun ob1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pPts, Arg.var ob1.1, ()) } fun pb1 =>
                    Expr.load i64 (Arg.var pb1.1) fun bu =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var stBv, Arg.var nxt.1, ()) } fun ib2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var ib2.1, Arg.imm 16, ()) } fun ob2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pPts, Arg.var ob2.1, ()) } fun pb2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pb2.1, Arg.imm 8, ()) } fun pb2v =>
                    Expr.load i64 (Arg.var pb2v.1) fun bv =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.var bu, Arg.var au, ()) } fun d1 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.var (BitVec.ofInt 64 query.v), Arg.var av,
                                  ()) } fun d2 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.var bv, Arg.var av, ()) } fun d3 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.var (BitVec.ofInt 64 query.u), Arg.var au,
                                  ()) } fun d4 =>
                    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkce_cmp_mul128"
                      (Arg.var d1.1, Arg.var d2.1, Arg.var d3.1, Arg.var d4.1, ()) fun ro =>
                    Expr.group (sig := [[i64, i64]])
                      (fun _ => Blocks.cons (fun pu =>
                        Expr.group (sig := [[i64, i64]])
                          (fun _ => Blocks.cons (fun pv =>
                            Expr.group (sig := [[]])
                              (fun _ => Blocks.cons (fun _ =>
                                Expr.group (sig := [[i64]])
                                  (fun _ => Blocks.cons (fun wN =>
                                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                                args := (Arg.var wk.2.1, Arg.imm 1,
                                                  ()) } fun kn =>
                                    Expr.jump Jkw.1 (Arg.var wN.1, Arg.var kn.1,
                                      ())) Blocks.nil)
                                  (fun Js =>
                                    Expr.let_ (Op.mk
                                    (OpCode.cmp .sle i64 .bool rfl)
                                    (Arg.var av, Arg.var (BitVec.ofInt 64 query.v), ())) fun s1 =>
                                    Expr.jnz (Arg.var s1.1)
                                      (Expr.group (sig := [[i64]])
                                        (fun _ => Blocks.cons (fun p =>
                                          Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
                                        (fun Js2 =>
                                          Expr.let_ (Op.mk
                                    (OpCode.cmp .sgt i64 .bool rfl)
                                    (Arg.var bv, Arg.var (BitVec.ofInt 64 query.v), ())) fun s2 =>
                                          Expr.jnz (Arg.var s2.1)
                                            (Expr.let_ { sig := [i64, i64],
                                                         code := OpCode.cmp .sgt i64 .bool rfl,
                                                         args := (Arg.var ro.1, Arg.imm 0,
                                                           ()) } fun s3 =>
                                             Expr.jnz (Arg.var s3.1)
                                               (Expr.let_ (Op.mk
                                    (OpCode.add i64)
                                    (Arg.var wk.1, Arg.imm 1, ())) fun w1 =>
                                                Expr.jump Js2.1 (Arg.var w1.1, ()))
                                               (Expr.jump Js2.1 (Arg.var wk.1, ())))
                                            (Expr.jump Js2.1 (Arg.var wk.1, ()))))
                                      (Expr.group (sig := [[i64]])
                                        (fun _ => Blocks.cons (fun p =>
                                          Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
                                        (fun Js2 =>
                                          Expr.let_ (Op.mk
                                    (OpCode.cmp .sle i64 .bool rfl)
                                    (Arg.var bv, Arg.var (BitVec.ofInt 64 query.v), ())) fun s2 =>
                                          Expr.jnz (Arg.var s2.1)
                                            (Expr.let_ (Op.mk
                                    (OpCode.cmp .slt i64 .bool rfl)
                                    (Arg.var ro.1, Arg.imm 0, ())) fun s3 =>
                                             Expr.jnz (Arg.var s3.1)
                                               (Expr.let_ (Op.mk
                                    (OpCode.sub i64)
                                    (Arg.var wk.1, Arg.imm 1, ())) fun w1 =>
                                                Expr.jump Js2.1 (Arg.var w1.1, ()))
                                               (Expr.jump Js2.1 (Arg.var wk.1, ())))
                                            (Expr.jump Js2.1 (Arg.var wk.1, ())))))) Blocks.nil)
                              (fun Joff =>
                                Expr.let_ (Op.mk
                                  (OpCode.cmp .eq i64 .bool rfl)
                                  (Arg.var ro.1, Arg.imm 0, ())) fun c0 =>
                                Expr.jnz (Arg.var c0.1)
                                  (Expr.let_ (Op.mk
                                    (OpCode.cmp .sle i64 .bool rfl)
                                    (Arg.var pu.1, Arg.var (BitVec.ofInt 64 query.u), ())) fun c1 =>
                                   Expr.jnz (Arg.var c1.1)
                                     (Expr.let_ (Op.mk
                                    (OpCode.cmp .sle i64 .bool rfl)
                                    (Arg.var (BitVec.ofInt 64 query.u), Arg.var pu.2.1, ()))
                                    fun c2 =>
                                      Expr.jnz (Arg.var c2.1)
                                        (Expr.let_ (Op.mk
                                    (OpCode.cmp .sle i64 .bool rfl)
                                    (Arg.var pv.1, Arg.var (BitVec.ofInt 64 query.v), ())) fun c3 =>
                                         Expr.jnz (Arg.var c3.1)
                                           (Expr.let_ (Op.mk
                                    (OpCode.cmp .sle i64 .bool rfl)
                                    (Arg.var (BitVec.ofInt 64 query.v), Arg.var pv.2.1, ()))
                                    fun c4 =>
                                            Expr.jnz (Arg.var c4.1)
                                              (Expr.store (t := i64) (Arg.imm 0) (Arg.var pOutW)
                                                (Expr.ret (Arg.imm 2, ())))
                                              (Expr.jump Joff.1 ()))
                                           (Expr.jump Joff.1 ()))
                                        (Expr.jump Joff.1 ()))
                                     (Expr.jump Joff.1 ()))
                                  (Expr.jump Joff.1 ()))) Blocks.nil)
                          (fun Jmv =>
                            Expr.let_ (Op.mk
                              (OpCode.cmp .slt i64 .bool rfl)
                              (Arg.var bv, Arg.var av, ())) fun cv =>
                            Expr.jnz (Arg.var cv.1)
                              (Expr.jump Jmv.1 (Arg.var bv, Arg.var av, ()))
                              (Expr.jump Jmv.1 (Arg.var av, Arg.var bv, ())))) Blocks.nil)
                      (fun Jmu =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.cmp .slt i64 .bool rfl,
                                    args := (Arg.var bu, Arg.var au, ()) } fun cu =>
                        Expr.jnz (Arg.var cu.1)
                          (Expr.jump Jmu.1 (Arg.var bu, Arg.var au, ()))
                          (Expr.jump Jmu.1 (Arg.var au, Arg.var bu, ())))) Blocks.nil)
                  (fun Jn =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .eq i64 .bool rfl,
                                args := (Arg.var k1.1, Arg.var cntBv, ()) } fun ce =>
                    Expr.jnz (Arg.var ce.1) (Expr.jump Jn.1 (Arg.imm 0, ()))
                      (Expr.jump Jn.1 (Arg.var k1.1, ()))))
               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var rw.1, Arg.imm 1, ()) } fun r1 =>
                Expr.jump Jrw.1 (Arg.var r1.1, Arg.var wk.1, ()))) Blocks.nil)
           (fun Jkw => Expr.jump Jkw.1 (Arg.var rw.2.1, Arg.imm 0, ())))
        (Expr.store (t := i64) (Arg.var rw.2.1) (Arg.var pOutW)
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ne i64 .bool rfl,
                       args := (Arg.var rw.2.1, Arg.imm 0, ()) } fun cw =>
           Expr.jnz (Arg.var cw.1) (Expr.ret (Arg.imm 1, ()))
             (Expr.ret (Arg.imm 0, ()))))) Blocks.nil)
    (fun Jrw => Expr.jump Jrw.1 (Arg.imm 0, Arg.imm 0, ())))

private theorem vkce_uv_wind_eval_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    (hCmp : Γ.Has "brep_vkce_cmp_mul128" vkceCmpMul128Spec)
    {pPts pRings nRings pOutW w0 : BitVec 64}
    {pts : List VkceUvPtModel} {rings : List VkceUvRingSpanModel} {query : VkceUvPtModel}
    (hRLen : rings.length = nRings.toNat) (hNLe : nRings.toNat ≤ 256)
    (hquR : vkceInI64 query.u) (hqvR : vkceInI64 query.v)
    (hquB : vkceInUv query.u) (hqvB : vkceInUv query.v)
    (hRingsRoM : VkceUvRingSpanRoArrayAt pRings rings m)
    (hPtsRoM : VkceUvPtRoArrayAt pPts pts m)
    (hCellOut : (cell64 pOutW w0 ⋆ Eq mR) m)
    (hValid : VkceUvWindInputValid pts rings query)
    (hOkCont : VkceHold (VkceUvWindInputValid pts rings query →
      let (rc, w) := vkceUvPointWindingRes pts rings query
      ∀ m', (cell64 pOutW (BitVec.ofInt 64 w) ⋆ Eq mR) m' →
        Q (BitVec.ofNat 64 rc, ()) m')) :
    wp Γ Q X
      (vkceUvWindEvalLoopExpr pPts pRings nRings pOutW query) m := by
  unfold vkceUvWindEvalLoopExpr
  apply vkce_wp_while_nat (ts := [i64, i64])
    (I := fun (rBv, wBv, ()) mlw => mlw = m ∧
      rBv.toNat ≤ rings.length ∧
      -(4096 * (rBv.toNat : Int)) ≤ wBv.toInt ∧
      wBv.toInt ≤ 4096 * (rBv.toNat : Int) ∧
      (rings.drop rBv.toNat).foldlM (fun acc rg =>
        match vkceRingWindEval pts rg query with
        | none => none
        | some dw => some (acc + dw)) wBv.toInt =
      vkceMultiRingWindEval pts rings query)
    (V := fun (rBv, _, ()) _ => rings.length - rBv.toNat)
  · refine ⟨rfl, by simp [Arg.val], by decide, by decide, ?_⟩
    simp only [Arg.val]; rfl
  · rintro _Jrw ⟨rBv, wBv, ⟨⟩⟩ m ⟨rfl, hrLe2, hwLo, hwHi, hFoldEq⟩ _ihrw
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hrLt : rBv.toNat < rings.length := by omega
          have hAddrR := vkce_bv64_mul_off pRings rBv 16
          have hRgRo := hRingsRoM rBv.toNat hrLt
          rw [← hAddrR] at hRgRo
          rcases hRgRo with ⟨hst64, hcnt64, lst, lcnt⟩
          let rg := rings[rBv.toNat]'hrLt
          have hRgV := hValid.2.2.2.2 rg (List.getElem_mem hrLt)
          have hDropStep := vkce_multiRingWind_drop_step
            pts rings query rBv.toNat hrLt wBv.toInt
          rw [hDropStep] at hFoldEq
          sym =>
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lst
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lcnt
            fsteps_nogrp
            ftactic =>
              apply vkce_wp_while_nat (ts := [i64, i64])
                (I := fun (wkBv, kBv, ()) mlk => mlk = m ∧
                  kBv.toNat ≤ rg.count ∧
                  -(4096 * (rBv.toNat : Int) + (kBv.toNat : Int)) ≤ wkBv.toInt ∧
                  wkBv.toInt ≤ 4096 * (rBv.toNat : Int) + (kBv.toNat : Int) ∧
                  (match vkceRingWindEval.go pts rg query
                      (rg.count - kBv.toNat) kBv.toNat wkBv.toInt with
                   | none => none
                   | some wEnd =>
                     (rings.drop (rBv.toNat + 1)).foldlM
                       (fun acc r2 =>
                         match vkceRingWindEval pts r2 query with
                         | none => none
                         | some dw => some (acc + dw)) wEnd) =
                    vkceMultiRingWindEval pts rings query)
                (V := fun (_, kBv, ()) _ => rg.count - kBv.toNat)
              · refine ⟨rfl, by simp [Arg.val], by simp [Arg.val]; omega,
                  by simp [Arg.val]; omega, ?_⟩
                simp only [Arg.val]
                change (match vkceRingWindEval.go pts rg query (rg.count - 0) 0 wBv.toInt with
                  | none => none | some wEnd => _) = _
                rw [Nat.sub_zero]
                have hSh := vkce_ringWind_go_add pts rg query rg.count 0 wBv.toInt 0
                rw [Int.add_zero] at hSh
                rw [hSh]; dsimp only [vkceRingWindEval] at hFoldEq
                cases hEv : vkceRingWindEval.go pts rg query rg.count 0 0 with
                | none => rw [hEv] at hFoldEq; exact hFoldEq
                | some dw => rw [hEv] at hFoldEq; exact hFoldEq
              · rintro _Jkw ⟨wkBv, kBv, ⟨⟩⟩ m ⟨rfl, hkLe2, hwkLo, hwkHi, hMatchEq⟩ _ihkw
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rw [Nat.mod_eq_of_lt hcnt64] at hc
                      have hkLt : kBv.toNat < rg.count := hc
                      have hGoStep := vkce_ringWind_go_step
                        pts rg query kBv.toNat hkLt wkBv.toInt
                      rw [hGoStep] at hMatchEq
                      have hk1 : (kBv + (1 : BitVec 64)).toNat = kBv.toNat + 1 :=
                        vkce_bv64_add1_toNat (x := kBv) (by omega)
                      let nxtN : Nat :=
                        if kBv.toNat + 1 = rg.count then 0 else kBv.toNat + 1
                      apply wp_join_group (ts := [i64])
                        (P := fun (nxtBv, ()) mln => mln = m ∧ nxtBv = BitVec.ofNat 64 nxtN)
                      · rintro _Jn ⟨nxtBv, ⟨⟩⟩ mln ⟨rfl, rfl⟩
                        have hIdxA : rg.start + kBv.toNat < pts.length := by
                          have := hRgV.2.1; omega
                        have hIdxB : rg.start + nxtN < pts.length := by
                          have := hRgV.2.1; dsimp only [nxtN]; split <;> omega
                        have hSumA : rg.start + kBv.toNat < 2 ^ 64 := by
                          have := hRgV.2.2.1; omega
                        have hSumB : rg.start + nxtN < 2 ^ 64 := by
                          have := hRgV.2.2.1; dsimp only [nxtN]; split <;> omega
                        have hNxt64 : nxtN < 2 ^ 64 := by omega
                        have hAddA : BitVec.ofNat 64 rg.start + kBv =
                            BitVec.ofNat 64 (rg.start + kBv.toNat) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_add, vkce_bv64_ofNat_toNat hst64,
                            vkce_bv64_ofNat_toNat hSumA, Nat.mod_eq_of_lt hSumA]
                        have hAddB : BitVec.ofNat 64 rg.start + BitVec.ofNat 64 nxtN =
                            BitVec.ofNat 64 (rg.start + nxtN) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_add, vkce_bv64_ofNat_toNat hst64,
                            vkce_bv64_ofNat_toNat hNxt64,
                            vkce_bv64_ofNat_toNat hSumB, Nat.mod_eq_of_lt hSumB]
                        have hOffA' : pPts + (BitVec.ofNat 64 rg.start + kBv) * 16#64 =
                            pPts + BitVec.ofNat 64 (16 * (rg.start + kBv.toNat)) := by
                          rw [vkce_bv64_mul_off, hAddA, vkce_bv64_ofNat_toNat hSumA]
                        have hOffB' : pPts + (BitVec.ofNat 64 rg.start +
                          BitVec.ofNat 64 nxtN) * 16#64 =
                            pPts + BitVec.ofNat 64 (16 * (rg.start + nxtN)) := by
                          rw [vkce_bv64_mul_off, hAddB, vkce_bv64_ofNat_toNat hSumB]
                        have hPtA := hPtsRoM (rg.start + kBv.toNat) hIdxA
                        have hPtB := hPtsRoM (rg.start + nxtN) hIdxB
                        rw [← hOffA'] at hPtA; rw [← hOffB'] at hPtB
                        rcases hPtA with ⟨hauR, havR, lau, lav⟩
                        rcases hPtB with ⟨hbuR, hbvR, lbu, lbv⟩
                        have hGetA : pts.getD (rg.start + kBv.toNat) default =
                            pts[rg.start + kBv.toNat]'hIdxA := by simp [List.getD, hIdxA]
                        have hGetB : pts.getD (rg.start + nxtN) default =
                            pts[rg.start + nxtN]'hIdxB := by simp [List.getD, hIdxB]
                        have hAB := hRgV.2.2.2 kBv.toNat hkLt
                        have hBB := hRgV.2.2.2 nxtN (by dsimp only [nxtN]; split <;> omega)
                        rw [hGetA] at hAB; rw [hGetB] at hBB
                        let pa := pts[rg.start + kBv.toNat]'hIdxA
                        let pb := pts[rg.start + nxtN]'hIdxB
                        have hd1 := vkce_uv_diff_i64 hBB.1 hAB.1
                        have hd2 := vkce_uv_diff_i64 hqvB hAB.2
                        have hd3 := vkce_uv_diff_i64 hBB.2 hAB.2
                        have hd4 := vkce_uv_diff_i64 hquB hAB.1
                        sym =>
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lau
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lav
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lbu
                          fsteps_nogrp; ftactic => apply vkce_wp_load64 lbv
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hCmp
                            dsimp only [vals, Arg.val, vkceCmpMul128Spec]
                            simp only [vkce_bv64_ofInt_sub,
                              vkce_bv64_ofInt_toInt hd1, vkce_bv64_ofInt_toInt hd2,
                              vkce_bv64_ofInt_toInt hd3, vkce_bv64_ofInt_toInt hd4]
                            let oInt := vkceCmpMul128 (pb.u - pa.u) (query.v - pa.v)
                              (pb.v - pa.v) (query.u - pa.u)
                            have hoIn : vkceInI64 oInt := by
                              rcases vkce_cmpMul_cases (pb.u - pa.u) (query.v - pa.v)
                                (pb.v - pa.v) (query.u - pa.u) with h | h | h <;>
                                rw [show oInt = _ from h] <;> decide
                            have hMatch' : (match
                                (if vkcePtOnClosedSegB pa.u pa.v pb.u pb.v query.u query.v then none
                                 else vkceRingWindEval.go pts rg query (rg.count - (kBv.toNat +
                                   1)) (kBv.toNat + 1)
                                   (wkBv.toInt +
                                     vkceEdgeWindDelta pa.u pa.v pb.u pb.v query.u query.v)) with
                              | none => none
                              | some wEnd => (rings.drop (rBv.toNat + 1)).foldlM (fun a r2 =>
                                  match vkceRingWindEval pts r2 query with
                                  | none => none | some dw => some (a + dw)) wEnd) =
                              vkceMultiRingWindEval pts rings query := by
                              dsimp only [nxtN] at hGetB
                              simpa only [hGetA, hGetB] using hMatchEq
                            refine vkce_uv_wind_edge_body_wp hauR havR hbuR hbvR hquR hqvR hoIn rfl
                              hCellOut ?_ ?_
                            · intro hOn m' hm'
                              have hRes : vkceMultiRingWindEval pts rings query = none := by
                                rw [← hMatch', ite_eq_left hOn]
                              have hC := hOkCont.val hValid
                              unfold vkceUvPointWindingRes at hC; rw [hRes] at hC
                              exact hC m' hm'
                            · intro hOff
                              have hDelta :=
                                vkce_edgeWindDelta_bound pa.u pa.v pb.u pb.v query.u query.v
                              have hRLt256 : rBv.toNat ≤ 256 := by omega
                              have hKLt4096 : kBv.toNat ≤ 4096 := by have := hRgV.2.2.1; omega
                              have hWkB1 : -(4096 * 256 + 4096 : Int) ≤ wkBv.toInt := by
                                have h1 : (rBv.toNat : Int) ≤ 256 := Int.ofNat_le.mpr hRLt256
                                have h2 : (kBv.toNat : Int) ≤ 4096 := Int.ofNat_le.mpr hKLt4096
                                change -(4096 * (rBv.toNat : Int) + (kBv.toNat : Int)) ≤ _ at hwkLo
                                omega
                              have hWkB2 : wkBv.toInt ≤ (4096 * 256 + 4096 : Int) := by
                                have h1 : (rBv.toNat : Int) ≤ 256 := Int.ofNat_le.mpr hRLt256
                                have h2 : (kBv.toNat : Int) ≤ 4096 := Int.ofNat_le.mpr hKLt4096
                                change _ ≤ 4096 * (rBv.toNat : Int) + (kBv.toNat : Int) at hwkHi
                                omega
                              have hwNIn : vkceInI64 (wkBv.toInt +
                                  vkceEdgeWindDelta pa.u pa.v pb.u pb.v query.u query.v) := by
                                constructor <;> omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ⟨⟨rfl, by omega, ?_, ?_, ?_⟩, by omega⟩
                                  · rw [vkce_bv64_ofInt_toInt hwNIn, hk1]
                                    exact Int.le_trans
                                      (show -(4096 * (rBv.toNat : Int) +
                                          ((kBv.toNat + 1 : Nat) : Int)) ≤
                                        -(4096 * (rBv.toNat : Int) + (kBv.toNat : Int)) + -1 by
                                        rw [Int.natCast_add]; omega)
                                      (Int.add_le_add hwkLo hDelta.1)
                                  · rw [vkce_bv64_ofInt_toInt hwNIn, hk1]
                                    exact Int.le_trans (Int.add_le_add hwkHi hDelta.2)
                                      (show 4096 * (rBv.toNat : Int) + (kBv.toNat : Int) + 1 ≤
                                        4096 * (rBv.toNat : Int) +
                                          ((kBv.toNat + 1 : Nat) : Int) by
                                        rw [Int.natCast_add]; omega)
                                  · rw [hk1, vkce_bv64_ofInt_toInt hwNIn]
                                    rw [ite_eq_right (by rw [hOff]; decide)] at hMatch'
                                    exact hMatch'
                      · intro _Jn _hJn
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hEq : kBv.toNat + 1 = rg.count := by
                                have := congrArg BitVec.toNat hc
                                rw [hk1, vkce_bv64_ofNat_toNat hcnt64] at this; exact this
                              exact ⟨rfl, by dsimp [nxtN]; rw [ite_eq_left hEq]⟩
                          · ftactic =>
                              have hNe : kBv.toNat + 1 ≠ rg.count := fun hEq =>
                                hc (BitVec.eq_of_toNat_eq (by rw [hk1, vkce_bv64_ofNat_toNat hcnt64,
                                  hEq]))
                              exact ⟨rfl, by
                                dsimp [nxtN]; rw [ite_eq_right hNe]
                                apply BitVec.eq_of_toNat_eq
                                change (kBv + (1 : BitVec 64)).toNat = _
                                rw [hk1, vkce_bv64_ofNat_toNat (by omega)]⟩
                  · ftactic =>
                      rw [Nat.mod_eq_of_lt hcnt64] at hc
                      have hkEq : kBv.toNat = rg.count := by dsimp only [rg] at hkLe2 ⊢; omega
                      rw [hkEq, Nat.sub_self] at hMatchEq
                      dsimp only [vkceRingWindEval.go] at hMatchEq
                      have hr1 : (rBv + (1 : BitVec 64)).toNat = rBv.toNat + 1 :=
                        vkce_bv64_add1_toNat (x := rBv) (by omega)
                      have hCntLe : rg.count ≤ 4096 := by have := hRgV.2.2.1; omega
                      refine ⟨⟨rfl, by omega, ?_, ?_, ?_⟩, by omega⟩
                      · rw [hr1]
                        have hKLe : kBv.toNat ≤ 4096 := by omega
                        have hCk : (kBv.toNat : Int) ≤ 4096 := Int.ofNat_le.mpr hKLe
                        exact Int.le_trans
                          (show -(4096 * ((rBv.toNat + 1 : Nat) : Int)) ≤
                            -(4096 * (rBv.toNat : Int) + (kBv.toNat : Int)) by
                            rw [Int.natCast_add]; omega)
                          hwkLo
                      · rw [hr1]
                        have hKLe : kBv.toNat ≤ 4096 := by omega
                        have hCk : (kBv.toNat : Int) ≤ 4096 := Int.ofNat_le.mpr hKLe
                        exact Int.le_trans hwkHi
                          (show 4096 * (rBv.toNat : Int) + (kBv.toNat : Int) ≤
                            4096 * ((rBv.toNat + 1 : Nat) : Int) by
                            rw [Int.natCast_add]; omega)
                      · rw [hr1]; exact hMatchEq
      · ftactic =>
          rename_i m' hm'
          have hrEq : rBv.toNat = rings.length := by omega
          rw [hrEq, List.drop_length] at hFoldEq
          simp only [List.foldlM_nil] at hFoldEq
          have hRes : vkceMultiRingWindEval pts rings query = some wBv.toInt := hFoldEq.symm
          have hC := hOkCont.val hValid
          unfold vkceUvPointWindingRes at hC; rw [hRes] at hC; dsimp only at hC
          have hwBvEq : BitVec.ofInt 64 wBv.toInt = wBv := BitVec.ofInt_toInt
          rw [hwBvEq] at hC
          have hNe : wBv.toInt ≠ 0 := fun h0 => hc (by rw [← hwBvEq, h0]; rfl)
          rw [ite_eq_left hNe] at hC
          exact hC m' hm'
      · ftactic =>
          rename_i m' hm'
          have hrEq : rBv.toNat = rings.length := by omega
          rw [hrEq, List.drop_length] at hFoldEq
          simp only [List.foldlM_nil] at hFoldEq
          have hRes : vkceMultiRingWindEval pts rings query = some wBv.toInt := hFoldEq.symm
          have hC := hOkCont.val hValid
          unfold vkceUvPointWindingRes at hC; rw [hRes] at hC; dsimp only at hC
          have hwBvEq : BitVec.ofInt 64 wBv.toInt = wBv := BitVec.ofInt_toInt
          rw [hwBvEq] at hC
          have hEq0 : wBv.toInt = 0 := by rw [hc]; rfl
          rw [ite_eq_right (by omega : ¬ wBv.toInt ≠ 0)] at hC
          exact hC m' hm'

/-- 12. `brep_vkce_uv_point_winding`: exact 128-bit multi-ring winding & strict-boundary WP. -/
public theorem vkce_uv_point_winding_wp (Γ : Env)
    (hCmp : Γ.Has "brep_vkce_cmp_mul128" vkceCmpMul128Spec) :
    ∀ xs m Q X, vkceUvPointWindingSpec xs m Q X →
      Func.wp Γ brep_vkce_uv_point_winding.body xs m Q X := by
  dsimp [brep_vkce_uv_point_winding, vkceUvPointWindingSpec]
  rintro ⟨pPts, pRings, nRings, pQuery, pOutW, ⟨⟩⟩ m Q X hPre
  by_cases hNull : pPts = 0#64 ∨ pRings = 0#64 ∨ pQuery = 0#64 ∨ pOutW = 0#64
  · simp only [hNull, ↓reduceIte] at hPre
    unfold Func.wp brep_vkce_uv_point_winding_body
    rcases hNull with rfl | rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  · simp only [hNull, ↓reduceIte] at hPre
    have hPtsNe : pPts ≠ 0#64 := fun h => hNull (Or.inl h)
    have hRingsNe : pRings ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hQueryNe : pQuery ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hOutNe : pOutW ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr h)))
    by_cases hBadN : nRings.toNat = 0 ∨ vkceMaxRings < nRings.toNat
    · simp only [hBadN, ↓reduceIte] at hPre
      have hN : nRings = 0#64 ∨ 256 < nRings.toNat := by
        rcases hBadN with h0 | hGt
        · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using h0))
        · exact Or.inr hGt
      unfold Func.wp brep_vkce_uv_point_winding_body
      rcases hN with rfl | hGt <;> (sym => fsteps_nogrp)
    · simp only [hBadN, ↓reduceIte] at hPre
      have hNNe : nRings ≠ 0#64 := fun h => hBadN (Or.inl (by rw [h]; rfl))
      obtain ⟨pts, rings, query, w0, R, mR, hRmR, hRLen, hQRo, hRingsRo, hPtsLen, hPtsRo,
        hCellOut, hPost⟩ := hPre
      have hN1 : 1 ≤ nRings.toNat := by omega
      have hNLe : nRings.toNat ≤ 256 := by unfold vkceMaxRings at hBadN; omega
      have hHold : VkceHold (
          (VkceUvWindInputValid pts rings query ∧
            let (rc, w) := vkceUvPointWindingRes pts rings query
            ∀ m', (cell64 pOutW (BitVec.ofInt 64 w) ⋆ R) m' →
              Q (BitVec.ofNat 64 rc, ()) m') ∨
          (¬ VkceUvWindInputValid pts rings query ∧ Q (3#64, ()) m)) := ⟨hPost⟩
      clear hPost
      have hErr3 : VkceHold (¬ VkceUvWindInputValid pts rings query → Q (3#64, ()) m) :=
        ⟨fun hBad => by
          rcases hHold.val with ⟨hOk, _⟩ | ⟨_, hQ3⟩
          · exact absurd hOk hBad
          · exact hQ3⟩
      have hOkCont : VkceHold (VkceUvWindInputValid pts rings query →
          let (rc, w) := vkceUvPointWindingRes pts rings query
          ∀ m', (cell64 pOutW (BitVec.ofInt 64 w) ⋆ Eq mR) m' →
            Q (BitVec.ofNat 64 rc, ()) m') :=
        ⟨fun hOk => by
          rcases hHold.val with ⟨_, hQOk⟩ | ⟨hBad, _⟩
          · intro m' hm'; apply hQOk
            obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm'
            exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hRmR⟩
          · exact absurd hOk hBad⟩
      have hEqMR : (Eq mR ⋆ cell64 pOutW w0) m := by fperm hCellOut
      have hQRoM : VkceUvPtRoAt pQuery query m :=
        ⟨hQRo.1, hQRo.2.1, loadVal_frame hEqMR hQRo.2.2.1, loadVal_frame hEqMR hQRo.2.2.2⟩
      have hRingsRoM : VkceUvRingSpanRoArrayAt pRings rings m := fun k hk =>
        let r := hRingsRo k hk
        ⟨r.1, r.2.1, loadVal_frame hEqMR r.2.2.1, loadVal_frame hEqMR r.2.2.2⟩
      have hPtsRoM : VkceUvPtRoArrayAt pPts pts m := fun k hk =>
        let p := hPtsRo k hk
        ⟨p.1, p.2.1, loadVal_frame hEqMR p.2.2.1, loadVal_frame hEqMR p.2.2.2⟩
      rcases hQRoM with ⟨hquR, hqvR, lqu, lqv⟩
      unfold Func.wp brep_vkce_uv_point_winding_body
      sym =>
        fsteps_nogrp
        ftactic =>
          sym =>
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lqu
            fsteps_nogrp; ftactic => apply vkce_wp_load64 lqv
            fsteps_nogrp
            · ftactic => exact hErr3.val fun h =>
                vkce_bv64_shift_fail hquR (B := 268435456) (by decide) hc h.2.2.1
            · ftactic => exact hErr3.val fun h =>
                vkce_bv64_shift_fail hqvR (B := 268435456) (by decide) hc h.2.2.2.1
            · ftactic =>
                rename_i hquO
                have hquB : vkceInUv query.u :=
                  vkce_bv64_shift_ok hquR (B := 268435456) (by decide) hquO
                have hqvB : vkceInUv query.v :=
                  vkce_bv64_shift_ok hqvR (B := 268435456) (by decide) hc
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply vkce_wp_while_nat (ts := [i64])
                      (I := fun (rBv, ()) ml => ml = m ∧ rBv.toNat ≤ rings.length ∧
                        ∀ ri, (hri : ri < rBv.toNat) → (hriL : ri < rings.length) →
                          let rg := rings[ri]'hriL
                          3 ≤ rg.count ∧ rg.start + rg.count ≤ pts.length ∧
                          rg.start + rg.count ≤ vkceMaxPolyPts ∧
                          ∀ k < rg.count,
                            let p := pts.getD (rg.start + k) default
                            vkceInUv p.u ∧ vkceInUv p.v)
                      (V := fun (rBv, ()) _ => rings.length - rBv.toNat)
                    · exact ⟨rfl, by simp [Arg.val], fun _ h _ => by simp [Arg.val] at h⟩
                    · rintro _Jrv ⟨rBv, ⟨⟩⟩ m ⟨rfl, hrLe, hPreR⟩ _ihrv
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hrLt : rBv.toNat < rings.length := by omega
                            have hAddrR := vkce_bv64_mul_off pRings rBv 16
                            have hRgRo := hRingsRoM rBv.toNat hrLt
                            rw [← hAddrR] at hRgRo
                            rcases hRgRo with ⟨hst64, hcnt64, lst, lcnt⟩
                            let rg := rings[rBv.toNat]'hrLt
                            have hFailR : VkceHold (¬ (3 ≤ rg.count ∧
                              rg.start + rg.count ≤ pts.length ∧
                                rg.start + rg.count ≤ vkceMaxPolyPts ∧
                                ∀ k < rg.count,
                                  let p := pts.getD (rg.start + k) default
                                  vkceInUv p.u ∧ vkceInUv p.v) → Q (3#64, ()) m) :=
                              ⟨fun hB => hErr3.val fun hV =>
                                hB (hV.2.2.2.2 rg (List.getElem_mem hrLt))⟩
                            sym =>
                              fsteps_nogrp; ftactic => apply vkce_wp_load64 lst
                              fsteps_nogrp; ftactic => apply vkce_wp_load64 lcnt
                              fsteps_nogrp
                              · ftactic =>
                                  have h3 : (3 : BitVec 64).toNat = 3 := rfl
                                  rw [h3, Nat.mod_eq_of_lt hcnt64] at hc
                                  exact hFailR.val fun h => by dsimp only [rg] at h; omega
                              · ftactic =>
                                  have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
                                  rw [h4k, Nat.mod_eq_of_lt hcnt64] at hc
                                  exact hFailR.val fun h => by dsimp only [rg] at h; omega
                              · ftactic =>
                                  have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
                                  rw [h4k, Nat.mod_eq_of_lt hst64] at hc
                                  exact hFailR.val fun h => by dsimp only [rg] at h; omega
                              · ftactic =>
                                  rename_i h3Ok hcntOk hstOk
                                  have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
                                  rw [h4k, Nat.mod_eq_of_lt hcnt64] at hcntOk
                                  rw [h4k, Nat.mod_eq_of_lt hst64] at hstOk
                                  rw [h4k, Nat.mod_eq_of_lt (by omega :
                                    rings[rBv.toNat].start + rings[rBv.toNat].count < 2 ^ 64)] at hc
                                  exact hFailR.val fun h => by dsimp only [rg] at h; omega
                              · ftactic =>
                                  rename_i h3Ok hcntOk hstOk
                                  have h3 : (3 : BitVec 64).toNat = 3 := rfl
                                  have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
                                  rw [h3, Nat.mod_eq_of_lt hcnt64] at h3Ok
                                  rw [h4k, Nat.mod_eq_of_lt hcnt64] at hcntOk
                                  rw [h4k, Nat.mod_eq_of_lt hst64] at hstOk
                                  rw [h4k, Nat.mod_eq_of_lt (by omega :
                                    rings[rBv.toNat].start + rings[rBv.toNat].count < 2 ^ 64)] at hc
                                  have hSumLe : rg.start + rg.count ≤ 4096 := by
                                    dsimp only [rg]; omega
                                  have hCnt3 : 3 ≤ rg.count := by dsimp only [rg]; omega
                                  have hInPts : rg.start + rg.count ≤ pts.length :=
                                    hPtsLen rg (List.getElem_mem hrLt) ⟨hCnt3, hSumLe⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply vkce_wp_while_nat (ts := [i64])
                                        (I := fun (kBv, ()) mlk => mlk = m ∧
                                          kBv.toNat ≤ rg.count ∧
                                          ∀ ki < kBv.toNat,
                                            let p := pts.getD (rg.start + ki) default
                                            vkceInUv p.u ∧ vkceInUv p.v)
                                        (V := fun (kBv, ()) _ => rg.count - kBv.toNat)
                                      · exact ⟨rfl, by simp [Arg.val], fun _ h =>
                                          by simp [Arg.val] at h⟩
                                      · rintro _Jkv ⟨kBv, ⟨⟩⟩ mlk ⟨rfl, hkLe, hPreK⟩ _ihkv
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              rw [Nat.mod_eq_of_lt hcnt64] at hc
                                              have hkLt : kBv.toNat < rg.count := hc
                                              have hIdxLt : rg.start + kBv.toNat < pts.length := by
                                                omega
                                              have hAddBv : BitVec.ofNat 64 rg.start + kBv =
                                                  BitVec.ofNat 64 (rg.start + kBv.toNat) := by
                                                apply BitVec.eq_of_toNat_eq
                                                rw [BitVec.toNat_add, vkce_bv64_ofNat_toNat hst64,
                                                  vkce_bv64_ofNat_toNat (by omega),
                                                  Nat.mod_eq_of_lt (by omega)]
                                              have hOffP : pPts + (BitVec.ofNat 64 rg.start +
                                                kBv) * 16#64 =
                                                  pPts + BitVec.ofNat 64 (16 * (rg.start +
                                                    kBv.toNat)) := by
                                                rw [vkce_bv64_mul_off, hAddBv,
                                                  vkce_bv64_ofNat_toNat (by omega)]
                                              have hPtK := hPtsRoM (rg.start + kBv.toNat) hIdxLt
                                              rw [← hOffP] at hPtK
                                              rcases hPtK with ⟨hpuR, hpvR, lpu, lpv⟩
                                              have hGetEq : pts.getD (rg.start +
                                                kBv.toNat) default =
                                                  pts[rg.start + kBv.toNat]'hIdxLt := by
                                                simp [List.getD, hIdxLt]
                                              sym =>
                                                fsteps_nogrp; ftactic => apply vkce_wp_load64 lpu
                                                fsteps_nogrp; ftactic => apply vkce_wp_load64 lpv
                                                fsteps_nogrp
                                                · ftactic =>
                                                    exact hFailR.val fun h => by
                                                      have hK := (h.2.2.2 kBv.toNat hkLt).1
                                                      rw [hGetEq] at hK
                                                      exact vkce_bv64_shift_fail hpuR
                                                        (B := 268435456) (by decide) hc hK
                                                · ftactic =>
                                                    exact hFailR.val fun h => by
                                                      have hK := (h.2.2.2 kBv.toNat hkLt).2
                                                      rw [hGetEq] at hK
                                                      exact vkce_bv64_shift_fail hpvR
                                                        (B := 268435456) (by decide) hc hK
                                                · ftactic =>
                                                    rename_i hpuO
                                                    have hpuB : vkceInUv (pts[rg.start +
                                                      kBv.toNat]'hIdxLt).u :=
                                                      vkce_bv64_shift_ok hpuR (B :=
                                                        268435456) (by decide) hpuO
                                                    have hpvB : vkceInUv (pts[rg.start +
                                                      kBv.toNat]'hIdxLt).v :=
                                                      vkce_bv64_shift_ok hpvR (B :=
                                                        268435456) (by decide) hc
                                                    have hk1 := vkce_bv64_add1_toNat (x :=
                                                      kBv) (by omega)
                                                    refine ⟨⟨rfl, by omega, fun ki hki => ?_⟩,
                                                      by omega⟩
                                                    by_cases heq : ki = kBv.toNat
                                                    · subst heq; rw [hGetEq]; exact ⟨hpuB, hpvB⟩
                                                    · exact hPreK ki (by omega)
                                          · ftactic =>
                                              rw [Nat.mod_eq_of_lt hcnt64] at hc
                                              have hkEq : kBv.toNat = rg.count := by
                                                dsimp only [rg] at hkLe ⊢; omega
                                              have hr1 := vkce_bv64_add1_toNat (x := rBv) (by omega)
                                              refine ⟨⟨rfl, by omega, fun ri hri hriL => ?_⟩,
                                                by omega⟩
                                              by_cases heq : ri = rBv.toNat
                                              · subst heq
                                                exact ⟨hCnt3, hInPts, hSumLe, fun k hk =>
                                                  hPreK k (by omega)⟩
                                              · exact hPreR ri (by omega) hriL
                        · ftactic =>
                            have hrEq : rBv.toNat = rings.length := by omega
                            have hValid : VkceUvWindInputValid pts rings query := by
                              refine ⟨by omega, by unfold vkceMaxRings; omega, hquB, hqvB, ?_⟩
                              intro rg hrg
                              obtain ⟨ri, hri, rfl⟩ := List.getElem_of_mem hrg
                              exact hPreR ri (by omega) hri
                            exact vkce_uv_wind_eval_loop_wp hCmp hRLen hNLe hquR hqvR hquB hqvB
                              hRingsRoM hPtsRoM hCellOut hValid hOkCont

#assert_std3 vkce_ringWind_go_step
#assert_std3 vkce_ringWind_go_add
#assert_std3 vkce_multiRingWind_drop_step
#assert_std3 vkce_edgeWindDelta_bound
#assert_std3 vkce_uv_point_winding_wp

end LeanQbe.T.Examples.BRep.Proofs
