/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWfWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyFrameKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Exact Polyhedral BSP Builder & Verification WP Proofs (`31`, `33`, `34`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
* `31`: `brep_vk_bsp_build_nonconvex_wp`
* `33`: `brep_vk_bsp_verify_faces_wp`
* `34`: `brep_vk_shell_to_bsp_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Direct Pure-GPR Stepping, Array, & BSP Decoding Helpers -/

private theorem bb_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem bb_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem bb_sub_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem bb_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem bb_mul_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem bb_and_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a &&& b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.and i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem bb_sext32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : BitVec.signExtend 64 0#32 = 0#64 := by decide
  rw [heq]; exact h

private theorem bb_jnz_e {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs}
    (he : c = false → wp Γ Q X e m) (ht : c = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.jnz (Arg.var c) t e) m := ⟨ht, he⟩

private theorem bb_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem bb_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem bb_sub_neg {v : Int} (h1 : -(2 ^ 56 : Int) ≤ v) (h2 : v ≤ 2 ^ 56) :
    ((0 : BitVec 64) - BitVec.ofInt 64 v).toInt = -v := by
  rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl,
    vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem bb_getD_set_eq {ws : List (BitVec 64)} {i : Nat} {v : BitVec 64}
    (hi : i < ws.length) : (ws.set i v).getD i 0#64 = v :=
  vkPoly_getD_set_self ws hi v

private theorem bb_getD_set_ne {ws : List (BitVec 64)} {i j : Nat} {v : BitVec 64}
    (hne : j ≠ i) : (ws.set i v).getD j 0#64 = ws.getD j 0#64 :=
  vkPoly_getD_set_ne ws (Ne.symm hne) v

private theorem bb_load_arr {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (idx : Nat) (hi : idx < ws.length) (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some (ws.getD idx 0#64) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact vkPoly_load_arr_idx idx hi hm

private theorem bb_load_arr_eq {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} {v : BitVec 64} (idx : Nat) (heq : ws[idx]? = some v)
    (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some v := by
  have hi : idx < ws.length := by
    cases Nat.lt_or_ge idx ws.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at heq; cases heq
  have h0 := vkPoly_load_arr_idx idx hi hm
  rw [List.getElem?_eq_getElem hi] at heq; injection heq with hEq; rwa [hEq] at h0

private theorem bb_surf_plane_bdd {sh : VkPolyShellModel} (hPwf : VkPolyPlanarGridShellWf sh)
    {f : Nat} (hf : f < sh.faces.length) :
    let sid := (sh.faces[f]'hf).surfId
    ∃ hsid : sid < sh.surfs.length,
      let sf := sh.surfs[sid]'hsid
      Plane3D.Bounded sf.toPlane3D ∧
      (sf.orient < 0 → Plane3D.Bounded ⟨-sf.p0, -sf.p1, -sf.p2, -sf.p3⟩) ∧
      (0 ≤ sf.orient → Plane3D.Bounded ⟨sf.p0, sf.p1, sf.p2, sf.p3⟩) := by
  have hShWf := hPwf.1; have hnsLen := hShWf.2.1
  have hFaceWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSidLt : (sh.faces[f]'hf).surfId < sh.surfs.length := by
    have := (hFaceWf f hf).1; omega
  refine ⟨hSidLt, ?_⟩
  have hKind : (sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).kind = vkPolySurfPlane := by
    have := hPwf.2.2.2 f hf; rwa [vkPoly_getD_eq sh.surfs hSidLt] at this
  have hS := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hSidLt
  rcases hS with ⟨_, _, _, _, _, hPl⟩
  rcases hPl hKind with ⟨p0a, p0b, p1a, p1b, p2a, p2b, hNz, p3a, p3b⟩
  unfold vkPolyCoordBound at p0a p0b p1a p1b p2a p2b
  unfold vkPolyPlaneDBound at p3a p3b
  have hPos : Plane3D.Bounded ⟨(sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).p0,
      (sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).p1,
      (sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).p2,
      (sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).p3⟩ := by
    unfold Plane3D.Bounded bsp3dCoordBound bsp3dPlaneDBound; dsimp only
    exact ⟨p0a, p0b, p1a, p1b, p2a, p2b, p3a, p3b, hNz⟩
  have hNeg : Plane3D.Bounded ⟨-(sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).p0,
      -(sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).p1,
      -(sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).p2,
      -(sh.surfs[(sh.faces[f]'hf).surfId]'hSidLt).p3⟩ := by
    unfold Plane3D.Bounded bsp3dCoordBound bsp3dPlaneDBound Plane3D.NonZero; dsimp only
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rcases hNz with h | h | h <;> omega
  refine ⟨?_, fun _ => hNeg, fun _ => hPos⟩
  unfold VkPolySurfModel.toPlane3D; split; exact hNeg; exact hPos

private theorem bb_decBspNode_set8 (ws : List (BitVec 64)) (idx : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) (hLen : 8 * idx + 7 < ws.length) :
    let ws' := (((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set (8 * idx + 2) v2).set
      (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5).set (8 * idx + 6) v6).set
      (8 * idx + 7) v7
    vkPolyDecBspNode ws' idx =
      ⟨v0.toInt, v1.toInt, v2.toInt, v3.toInt, v4.toNat, v5.toNat, v6.toNat, v7.toNat⟩ ∧
    ∀ k, k ≠ idx → vkPolyDecBspNode ws' k = vkPolyDecBspNode ws k := by
  dsimp only; unfold vkPolyDecBspNode
  constructor
  · rw [bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_ne (by omega),
      bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_ne (by omega),
      bb_getD_set_ne (by omega), bb_getD_set_eq (by omega),
      bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_ne (by omega),
      bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_ne (by omega),
      bb_getD_set_eq (by simp; omega),
      bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_ne (by omega),
      bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_eq (by simp; omega),
      bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_ne (by omega),
      bb_getD_set_ne (by omega), bb_getD_set_eq (by simp; omega),
      bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_ne (by omega),
      bb_getD_set_eq (by simp; omega),
      bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_eq (by simp; omega),
      bb_getD_set_ne (by omega), bb_getD_set_eq (by simp; omega),
      bb_getD_set_eq (by simp; omega)]
  · intro k hne
    have hAt : ∀ a, a < 8 → ((((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set
        (8 * idx + 2) v2).set (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5).set
        (8 * idx + 6) v6).set (8 * idx + 7) v7).getD (8 * k + a) 0#64 = ws.getD (8 * k + a) 0#64 :=
      fun a ha => by
        rw [bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 7 by omega),
          bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 6 by omega),
          bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 5 by omega),
          bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 4 by omega),
          bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 3 by omega),
          bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 2 by omega),
          bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 1 by omega),
          bb_getD_set_ne (show 8 * k + a ≠ 8 * idx by omega)]
    have h0 := hAt 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hAt 1 (by omega), hAt 2 (by omega), hAt 3 (by omega),
      hAt 4 (by omega), hAt 5 (by omega), hAt 6 (by omega), hAt 7 (by omega)]

private theorem bb_decBspNode_set6 (ws : List (BitVec 64)) (idx : Nat)
    (v0 v1 v2 v3 v4 v5 : BitVec 64) (hLen : 8 * idx + 5 < ws.length) :
    let ws' := (((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set (8 * idx + 2) v2).set
      (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5
    (vkPolyDecBspNode ws' idx).isLeaf = v4.toNat ∧
    (vkPolyDecBspNode ws' idx).plane = ⟨v0.toInt, v1.toInt, v2.toInt, v3.toInt⟩ ∧
    ∀ k, k ≠ idx →
      (vkPolyDecBspNode ws' k).isLeaf = (vkPolyDecBspNode ws k).isLeaf ∧
      (vkPolyDecBspNode ws' k).plane = (vkPolyDecBspNode ws k).plane := by
  dsimp only; unfold vkPolyDecBspNode Bsp3DNodeModel.plane
  refine ⟨?_, ?_, fun k hne => ?_⟩
  · rw [bb_getD_set_ne (show 8 * idx + 4 ≠ 8 * idx + 5 by omega), bb_getD_set_eq (by simp; omega)]
  · have h0 : ((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set (8 * idx + 2) v2).set
        (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5).getD (8 * idx) 0#64 = v0 := by
      rw [bb_getD_set_ne (show 8 * idx ≠ 8 * idx + 5 by omega),
        bb_getD_set_ne (show 8 * idx ≠ 8 * idx + 4 by omega),
        bb_getD_set_ne (show 8 * idx ≠ 8 * idx + 3 by omega),
        bb_getD_set_ne (show 8 * idx ≠ 8 * idx + 2 by omega),
        bb_getD_set_ne (show 8 * idx ≠ 8 * idx + 1 by omega), bb_getD_set_eq (by omega)]
    have h1 : ((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set (8 * idx + 2) v2).set
        (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5).getD
        (8 * idx + 1) 0#64 = v1 := by
      rw [bb_getD_set_ne (show 8 * idx + 1 ≠ 8 * idx + 5 by omega),
        bb_getD_set_ne (show 8 * idx + 1 ≠ 8 * idx + 4 by omega),
        bb_getD_set_ne (show 8 * idx + 1 ≠ 8 * idx + 3 by omega),
        bb_getD_set_ne (show 8 * idx + 1 ≠ 8 * idx + 2 by omega), bb_getD_set_eq (by simp; omega)]
    have h2 : ((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set (8 * idx + 2) v2).set
        (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5).getD
        (8 * idx + 2) 0#64 = v2 := by
      rw [bb_getD_set_ne (show 8 * idx + 2 ≠ 8 * idx + 5 by omega),
        bb_getD_set_ne (show 8 * idx + 2 ≠ 8 * idx + 4 by omega),
        bb_getD_set_ne (show 8 * idx + 2 ≠ 8 * idx + 3 by omega), bb_getD_set_eq (by simp; omega)]
    have h3 : ((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set (8 * idx + 2) v2).set
        (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5).getD
        (8 * idx + 3) 0#64 = v3 := by
      rw [bb_getD_set_ne (show 8 * idx + 3 ≠ 8 * idx + 5 by omega),
        bb_getD_set_ne (show 8 * idx + 3 ≠ 8 * idx + 4 by omega), bb_getD_set_eq (by simp; omega)]
    dsimp only; rw [h0, h1, h2, h3]
  · have hAt : ∀ a, a < 6 → ((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set
        (8 * idx + 2) v2).set (8 * idx + 3) v3).set (8 * idx + 4) v4).set
        (8 * idx + 5) v5).getD (8 * k + a) 0#64 = ws.getD (8 * k + a) 0#64 := fun a ha => by
      rw [bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 5 by omega),
        bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 4 by omega),
        bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 3 by omega),
        bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 2 by omega),
        bb_getD_set_ne (show 8 * k + a ≠ 8 * idx + 1 by omega),
        bb_getD_set_ne (show 8 * k + a ≠ 8 * idx by omega)]
    have h0 := hAt 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hAt 1 (by omega), hAt 2 (by omega), hAt 3 (by omega), hAt 4 (by omega)]
    exact ⟨rfl, rfl⟩

private theorem bb_decBspNode_setChild (ws : List (BitVec 64)) (idx off : Nat) (v : BitVec 64)
    (hoff : off = 6 ∨ off = 7) (k : Nat) :
    (vkPolyDecBspNode (ws.set (8 * idx + off) v) k).isLeaf = (vkPolyDecBspNode ws k).isLeaf ∧
    (vkPolyDecBspNode (ws.set (8 * idx + off) v) k).plane = (vkPolyDecBspNode ws k).plane := by
  unfold vkPolyDecBspNode Bsp3DNodeModel.plane
  rw [bb_getD_set_ne (show 8 * k ≠ 8 * idx + off by omega),
    bb_getD_set_ne (show 8 * k + 1 ≠ 8 * idx + off by omega),
    bb_getD_set_ne (show 8 * k + 2 ≠ 8 * idx + off by omega),
    bb_getD_set_ne (show 8 * k + 3 ≠ 8 * idx + off by omega),
    bb_getD_set_ne (show 8 * k + 4 ≠ 8 * idx + off by omega)]
  exact ⟨rfl, rfl⟩

private theorem bb_u64Ro_of_array64 {p : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hLen : ws.length = n) (hN58 : n < 2 ^ 58)
    (hm : (array64 p ws ⋆ R) m) :
    VkPolyU64RoArrayAt p (ws.map BitVec.toNat) m := by
  refine ⟨by rw [List.length_map, hLen]; exact hN58, fun i hi => ?_⟩
  have hiW : i < ws.length := by rw [List.length_map] at hi; exact hi
  rw [List.getElem_map]
  refine ⟨(ws[i]'hiW).isLt, ?_⟩
  have hLd := vkPoly_load_arr_idx i hiW hm
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hLd

private theorem bb_pt2Ro_of_array64 {p : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hLen : 2 * n ≤ ws.length) (hN58 : n < 2 ^ 58)
    (hm : (array64 p ws ⋆ R) m) :
    let pts := (List.range n).map (fun i =>
      (⟨(ws.getD (2 * i) 0#64).toInt, (ws.getD (2 * i + 1) 0#64).toInt⟩ : VkPolyPt2Model))
    VkPolyPt2RoArrayAt p pts m := by
  dsimp only; refine ⟨by simp [hN58], fun i hi => ?_⟩
  have hiN : i < n := by simp at hi; exact hi
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _, ?_, ?_⟩
  · rw [BitVec.ofInt_toInt, show (16 * i : Nat) = 8 * (2 * i) by omega]
    exact bb_load_arr (2 * i) (by omega) hm
  · rw [BitVec.ofInt_toInt]
    have h1 := bb_load_arr (2 * i + 1) (by omega) hm
    have hOff : p + BitVec.ofNat 64 (8 * (2 * i + 1)) = p + BitVec.ofNat 64 (16 * i) + 8#64 := by
      rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rwa [hOff] at h1

private theorem bb_loop2Ro_of_array64 {p : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hLen : 2 * n ≤ ws.length) (hN58 : n < 2 ^ 58)
    (hm : (array64 p ws ⋆ R) m) :
    let lps := (List.range n).map (fun i =>
      (⟨(ws.getD (2 * i) 0#64).toNat, (ws.getD (2 * i + 1) 0#64).toNat⟩ : VkPolyLoop2Model))
    VkPolyLoop2RoArrayAt p lps m := by
  dsimp only; refine ⟨by simp [hN58], fun i hi => ?_⟩
  have hiN : i < n := by simp at hi; exact hi
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨(ws.getD (2 * i) 0#64).isLt, (ws.getD (2 * i + 1) 0#64).isLt, ?_, ?_⟩
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, show (16 * i : Nat) = 8 * (2 * i) by omega]
    exact bb_load_arr (2 * i) (by omega) hm
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h1 := bb_load_arr (2 * i + 1) (by omega) hm
    have hOff : p + BitVec.ofNat 64 (8 * (2 * i + 1)) = p + BitVec.ofNat 64 (16 * i) + 8#64 := by
      rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rwa [hOff] at h1

private theorem bb_bspBuf_ro {bspPtr : BitVec 64} {bCap : Nat} {nodes : List Bsp3DNodeModel}
    {A R : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m) :
    ∃ nPtr : BitVec 64,
      loadVal m i64 bspPtr = some nPtr ∧
      loadVal m i64 (bspPtr + 16#64) = some (BitVec.ofNat 64 nodes.length) ∧
      VkPolyBspNodeRoArrayAt nPtr nodes m := by
  have h1 : (VkPolyBspBufAt bspPtr bCap nodes ⋆ (A ⋆ R)) m := by fperm hm
  obtain ⟨mB, mRest, hu, hdj,
    ⟨nPtr, nWs, pad, hCap56, hLenLe, _, hWsL, hNodesEq, hmB⟩, _⟩ := sep_iff.mp h1
  have hmAll0 : ((array64 bspPtr
      [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 nodes.length, BitVec.ofNat 64 pad] ⋆
      array64 nPtr nWs) ⋆ Eq mRest) m := sep_iff.mpr ⟨mB, mRest, hu, hdj, hmB, rfl⟩
  have hmAll : (array64 bspPtr
      [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 nodes.length, BitVec.ofNat 64 pad] ⋆
      (array64 nPtr nWs ⋆ Eq mRest)) m := by fperm hmAll0
  have hmN : (array64 nPtr nWs ⋆ (array64 bspPtr
      [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 nodes.length, BitVec.ofNat 64 pad] ⋆
      Eq mRest)) m := by fperm hmAll0
  refine ⟨nPtr, vkPoly_load_arr_base (by simp) hmAll,
    bb_load_arr_eq 2 (by simp) hmAll, by omega, fun i hi => ?_⟩
  have hDec : nodes[i]'hi = vkPolyDecBspNode nWs i := by
    have h0 : nodes[i]'hi = ((List.range nodes.length).map (vkPolyDecBspNode nWs))[i]'(by
      simp; exact hi) := by simp [← hNodesEq]
    simpa [List.getElem_map, List.getElem_range] using h0
  rw [hDec]; unfold vkPolyDecBspNode; dsimp only
  have hOff : ∀ r, r < 8 → nPtr + BitVec.ofNat 64 (8 * (8 * i + r)) =
      nPtr + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (8 * r) := fun r _ => by
    rw [show 8 * (8 * i + r) = 64 * i + 8 * r by omega, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
    vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
    (nWs.getD (8 * i + 4) 0#64).isLt, (nWs.getD (8 * i + 5) 0#64).isLt,
    (nWs.getD (8 * i + 6) 0#64).isLt, (nWs.getD (8 * i + 7) 0#64).isLt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.ofInt_toInt, show (64 * i : Nat) = 8 * (8 * i) by omega]
    exact bb_load_arr (8 * i) (by omega) hmN
  · rw [BitVec.ofInt_toInt, ← hOff 1 (by omega)]; exact bb_load_arr (8 * i + 1) (by omega) hmN
  · rw [BitVec.ofInt_toInt, ← hOff 2 (by omega)]; exact bb_load_arr (8 * i + 2) (by omega) hmN
  · rw [BitVec.ofInt_toInt, ← hOff 3 (by omega)]; exact bb_load_arr (8 * i + 3) (by omega) hmN
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hOff 4 (by omega)]
    exact bb_load_arr (8 * i + 4) (by omega) hmN
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hOff 5 (by omega)]
    exact bb_load_arr (8 * i + 5) (by omega) hmN
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hOff 6 (by omega)]
    exact bb_load_arr (8 * i + 6) (by omega) hmN
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hOff 7 (by omega)]
    exact bb_load_arr (8 * i + 7) (by omega) hmN

private theorem bb_earOut_to_slots {p : BitVec 64} {rCap hCap tCap : Nat}
    {tris : List VkPolyTri2Model} {a2 : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyEarOutAt p rCap hCap tCap tris a2 ⋆ R) m) :
    (VkPolyEarOutSlots p rCap hCap tCap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨tris, a2, h1⟩, h2⟩

private theorem bb_evalPlane3_bv64 {v0 v1 v2 : VkPolyVertModel} {pa pb pc pd : BitVec 64}
    (h0 : v0.IsIntGrid) (h1 : v1.IsIntGrid) (h2 : v2.IsIntGrid)
    (hPl : Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩) :
    let pxBv := BitVec.ofInt 64 v0.x + BitVec.ofInt 64 v1.x + BitVec.ofInt 64 v2.x
    let pyBv := BitVec.ofInt 64 v0.y + BitVec.ofInt 64 v1.y + BitVec.ofInt 64 v2.y
    let pzBv := BitVec.ofInt 64 v0.z + BitVec.ofInt 64 v1.z + BitVec.ofInt 64 v2.z
    pxBv.toInt = v0.x + v1.x + v2.x ∧ pyBv.toInt = v0.y + v1.y + v2.y ∧
    pzBv.toInt = v0.z + v1.z + v2.z ∧
    (-(3 * 262144 : Int) ≤ pxBv.toInt ∧ pxBv.toInt ≤ 3 * 262144) ∧
    (-(3 * 262144 : Int) ≤ pyBv.toInt ∧ pyBv.toInt ≤ 3 * 262144) ∧
    (-(3 * 262144 : Int) ≤ pzBv.toInt ∧ pzBv.toInt ≤ 3 * 262144) ∧
    (pa * pxBv + pb * pyBv + pc * pzBv + pd * 3#64).toInt =
      pa.toInt * pxBv.toInt + pb.toInt * pyBv.toInt + pc.toInt * pzBv.toInt + pd.toInt * 3 := by
  rcases h0 with ⟨_, x0a, x0b, y0a, y0b, z0a, z0b⟩
  rcases h1 with ⟨_, x1a, x1b, y1a, y1b, z1a, z1b⟩
  rcases h2 with ⟨_, x2a, x2b, y2a, y2b, z2a, z2b⟩
  rcases hPl with ⟨a1, a2, b1, b2, c1, c2, d1, d2, _⟩
  unfold vkPolyCoordBound at x0a x0b y0a y0b z0a z0b x1a x1b y1a y1b z1a z1b x2a x2b y2a y2b z2a z2b
  unfold bsp3dCoordBound at a1 a2 b1 b2 c1 c2; unfold bsp3dPlaneDBound at d1 d2
  dsimp only at a1 a2 b1 b2 c1 c2 d1 d2 ⊢
  have hS3 : ∀ p q r : Int, -(262144 : Int) ≤ p → p ≤ 262144 → -(262144 : Int) ≤ q → q ≤ 262144 →
      -(262144 : Int) ≤ r → r ≤ 262144 →
      (BitVec.ofInt 64 p + BitVec.ofInt 64 q + BitVec.ofInt 64 r).toInt = p + q + r := by
    intro p q r _ _ _ _ _ _
    have hA : BitVec.ofInt 64 p + BitVec.ofInt 64 q + BitVec.ofInt 64 r =
        BitVec.ofInt 64 (p + q + r) := by simp only [← BitVec.ofInt_add]
    rw [hA, vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩]
  have hx := hS3 _ _ _ x0a x0b x1a x1b x2a x2b
  have hy := hS3 _ _ _ y0a y0b y1a y1b y2a y2b
  have hz := hS3 _ _ _ z0a z0b z1a z1b z2a z2b
  have hMul : ∀ p q : Int, -(262144 : Int) ≤ p → p ≤ 262144 →
      -(3 * 262144 : Int) ≤ q → q ≤ 3 * 262144 →
      -(3 * 2 ^ 36 : Int) ≤ p * q ∧ p * q ≤ 3 * 2 ^ 36 := fun p q _ _ _ _ => by
    have : p.natAbs * q.natAbs ≤ 262144 * (3 * 262144) := Nat.mul_le_mul (by omega) (by omega)
    have hEq := Int.natAbs_mul p q; omega
  have hm1 := hMul pa.toInt
    (BitVec.ofInt 64 v0.x + BitVec.ofInt 64 v1.x + BitVec.ofInt 64 v2.x).toInt
    a1 a2 (by rw [hx]; omega) (by rw [hx]; omega)
  have hm2 := hMul pb.toInt
    (BitVec.ofInt 64 v0.y + BitVec.ofInt 64 v1.y + BitVec.ofInt 64 v2.y).toInt
    b1 b2 (by rw [hy]; omega) (by rw [hy]; omega)
  have hm3 := hMul pc.toInt
    (BitVec.ofInt 64 v0.z + BitVec.ofInt 64 v1.z + BitVec.ofInt 64 v2.z).toInt
    c1 c2 (by rw [hz]; omega) (by rw [hz]; omega)
  refine ⟨hx, hy, hz, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  have hEq : pa * (BitVec.ofInt 64 v0.x + BitVec.ofInt 64 v1.x + BitVec.ofInt 64 v2.x) +
      pb * (BitVec.ofInt 64 v0.y + BitVec.ofInt 64 v1.y + BitVec.ofInt 64 v2.y) +
      pc * (BitVec.ofInt 64 v0.z + BitVec.ofInt 64 v1.z + BitVec.ofInt 64 v2.z) + pd * 3#64 =
      BitVec.ofInt 64 (pa.toInt * (BitVec.ofInt 64 v0.x + BitVec.ofInt 64 v1.x +
          BitVec.ofInt 64 v2.x).toInt +
        pb.toInt * (BitVec.ofInt 64 v0.y + BitVec.ofInt 64 v1.y +
          BitVec.ofInt 64 v2.y).toInt +
        pc.toInt * (BitVec.ofInt 64 v0.z + BitVec.ofInt 64 v1.z +
          BitVec.ofInt 64 v2.z).toInt + pd.toInt * 3) := by
    calc _ = BitVec.ofInt 64 pa.toInt * BitVec.ofInt 64 (BitVec.ofInt 64 v0.x +
            BitVec.ofInt 64 v1.x + BitVec.ofInt 64 v2.x).toInt +
          BitVec.ofInt 64 pb.toInt * BitVec.ofInt 64 (BitVec.ofInt 64 v0.y +
            BitVec.ofInt 64 v1.y + BitVec.ofInt 64 v2.y).toInt +
          BitVec.ofInt 64 pc.toInt * BitVec.ofInt 64 (BitVec.ofInt 64 v0.z +
            BitVec.ofInt 64 v1.z + BitVec.ofInt 64 v2.z).toInt +
          BitVec.ofInt 64 pd.toInt * BitVec.ofInt 64 3 := by
          simp only [BitVec.ofInt_toInt]; rfl
      _ = _ := by simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  rw [hEq, vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩]

private theorem bb_faceSide_inI64 {nd : Bsp3DNodeModel} {pl : Plane3D} {px py pz ds : Int}
    (hNd : nd.plane.Bounded) (hPl : pl.Bounded)
    (hx : -(3 * 262144 : Int) ≤ px ∧ px ≤ 3 * 262144)
    (hy : -(3 * 262144 : Int) ≤ py ∧ py ≤ 3 * 262144)
    (hz : -(3 * 262144 : Int) ≤ pz ∧ pz ≤ 3 * 262144)
    (hds : ds = -1 ∨ ds = 1) :
    vkPolyInI64 (nd.a * px + nd.b * py + nd.c * pz + nd.d * 3) ∧
    vkPolyInI64 (ds * (nd.a * pl.a + nd.b * pl.b + nd.c * pl.c)) := by
  rcases hNd with ⟨a1, a2, b1, b2, c1, c2, d1, d2, _⟩
  rcases hPl with ⟨pa1, pa2, pb1, pb2, pc1, pc2, _, _, _⟩
  unfold bsp3dCoordBound at a1 a2 b1 b2 c1 c2 pa1 pa2 pb1 pb2 pc1 pc2
  unfold bsp3dPlaneDBound at d1 d2
  unfold Bsp3DNodeModel.plane at a1 a2 b1 b2 c1 c2 d1 d2; dsimp only at a1 a2 b1 b2 c1 c2 d1 d2
  have hM : ∀ p q : Int, -(262144 : Int) ≤ p → p ≤ 262144 →
      -(3 * 262144 : Int) ≤ q → q ≤ 3 * 262144 →
      -(3 * 2 ^ 36 : Int) ≤ p * q ∧ p * q ≤ 3 * 2 ^ 36 := fun p q _ _ _ _ => by
    have : p.natAbs * q.natAbs ≤ 262144 * (3 * 262144) := Nat.mul_le_mul (by omega) (by omega)
    have hEq := Int.natAbs_mul p q; omega
  have h1 := hM nd.a px a1 a2 hx.1 hx.2; have h2 := hM nd.b py b1 b2 hy.1 hy.2
  have h3 := hM nd.c pz c1 c2 hz.1 hz.2
  have h4 := hM nd.a pl.a a1 a2 (by omega) (by omega)
  have h5 := hM nd.b pl.b b1 b2 (by omega) (by omega)
  have h6 := hM nd.c pl.c c1 c2 (by omega) (by omega)
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases hds with rfl | rfl <;> exact ⟨by omega, by omega⟩

/-! ## 2. Zero-`fperm` State & Combinators for `31`: `brep_vk_bsp_build_nonconvex_wp` -/

private def bbNcMem (workPtr bspPtr fp sn ss sl nPtr : BitVec 64)
    (wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64))
    (restW R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 workPtr wHdr ⋆ array64 fp fpWs ⋆ array64 sn snWs ⋆ array64 ss ssWs ⋆
  array64 sl slWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R

private theorem bb_nc_lwh {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 64} (idx : Nat) (heq : wHdr[idx]? = some v)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m) :
    loadVal m i64 (workPtr + BitVec.ofNat 64 (8 * idx)) = some v := by
  unfold bbNcMem at hm
  exact bb_load_arr_eq idx heq
    (show (array64 workPtr wHdr ⋆ (array64 fp fpWs ⋆ array64 sn snWs ⋆ array64 ss ssWs ⋆
      array64 sl slWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m by fperm hm)

private theorem bb_nc_lbh {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 64} (idx : Nat) (heq : bHdr[idx]? = some v)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m) :
    loadVal m i64 (bspPtr + BitVec.ofNat 64 (8 * idx)) = some v := by
  unfold bbNcMem at hm
  exact bb_load_arr_eq idx heq
    (show (array64 bspPtr bHdr ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆ array64 sn snWs ⋆
      array64 ss ssWs ⋆ array64 sl slWs ⋆ restW ⋆ array64 nPtr nWs ⋆ R)) m by fperm hm)

private theorem bb_nc_to_fp {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m) :
    (array64 fp fpWs ⋆ (array64 workPtr wHdr ⋆ array64 sn snWs ⋆ array64 ss ssWs ⋆
      array64 sl slWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m := by
  unfold bbNcMem at hm; fperm hm

private theorem bb_nc_of_fp {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 fp fpWs ⋆ (array64 workPtr wHdr ⋆ array64 sn snWs ⋆ array64 ss ssWs ⋆
      array64 sl slWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m) :
    bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m := by
  unfold bbNcMem; fperm hm

private theorem bb_nc_to_sn {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m) :
    (array64 sn snWs ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆ array64 ss ssWs ⋆
      array64 sl slWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m := by
  unfold bbNcMem at hm; fperm hm

private theorem bb_nc_of_sn {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 sn snWs ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆ array64 ss ssWs ⋆
      array64 sl slWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m) :
    bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m := by
  unfold bbNcMem; fperm hm

private theorem bb_nc_to_ss {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m) :
    (array64 ss ssWs ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆ array64 sn snWs ⋆
      array64 sl slWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m := by
  unfold bbNcMem at hm; fperm hm

private theorem bb_nc_of_ss {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 ss ssWs ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆ array64 sn snWs ⋆
      array64 sl slWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m) :
    bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m := by
  unfold bbNcMem; fperm hm

private theorem bb_nc_to_sl {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m) :
    (array64 sl slWs ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆ array64 sn snWs ⋆
      array64 ss ssWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m := by
  unfold bbNcMem at hm; fperm hm

private theorem bb_nc_of_sl {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 sl slWs ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆ array64 sn snWs ⋆
      array64 ss ssWs ⋆ restW ⋆ array64 bspPtr bHdr ⋆ array64 nPtr nWs ⋆ R)) m) :
    bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m := by
  unfold bbNcMem; fperm hm

private theorem bb_nc_to_bn {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m) :
    (array64 bspPtr bHdr ⋆ (array64 nPtr nWs ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆
      array64 sn snWs ⋆ array64 ss ssWs ⋆ array64 sl slWs ⋆ restW ⋆ R))) m := by
  unfold bbNcMem at hm; fperm hm

private theorem bb_nc_of_bn {workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 bspPtr bHdr ⋆ (array64 nPtr nWs ⋆ (array64 workPtr wHdr ⋆ array64 fp fpWs ⋆
      array64 sn snWs ⋆ array64 ss ssWs ⋆ array64 sl slWs ⋆ restW ⋆ R))) m) :
    bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m := by
  unfold bbNcMem; fperm hm

private theorem bb_nc_shellRo {hdrPtr bufsPtr workPtr bspPtr fp sn ss sl nPtr : BitVec 64}
    {sh : VkPolyShellModel} {caps : VkPolyCaps}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop} {m : Mem 64}
    (hRoR : ∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m) :
    VkPolyShellRoAt hdrPtr bufsPtr sh caps m := by
  unfold bbNcMem at hm
  obtain ⟨m1, mR, hu, hdj, _, hRm⟩ := sep_iff.mp hm
  exact vkPoly_shellRo_frame (A := Eq m1) (sep_iff.mpr ⟨m1, mR, hu, hdj, rfl, rfl⟩) (hRoR mR hRm)

private theorem bb_nc_pack {workPtr bspPtr fp sn ss sl ep el ev eo nPtr : BitVec 64}
    {pCap sCap epCap elCap rCap hCap tCap bCap cnt pad : Nat}
    {tmpWs fpWs snWs ssWs slWs nWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : pCap < 2 ^ 56) (h2 : sCap < 2 ^ 56) (h3 : epCap < 2 ^ 56) (h4 : elCap < 2 ^ 56)
    (hTmpL : tmpWs.length = 10) (hFpL : fpWs.length = pCap) (hSnL : snWs.length = sCap)
    (hSsL : ssWs.length = sCap) (hSlL : slWs.length = sCap)
    (hb56 : bCap < 2 ^ 56) (hCntLe : cnt ≤ bCap) (hPad64 : pad < 2 ^ 64)
    (hNWsL : nWs.length = 8 * bCap)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr
      ([fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
        ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap] ++ tmpWs)
      fpWs snWs ssWs slWs
      [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 cnt, BitVec.ofNat 64 pad] nWs
      (VkPolyWordsBuf ep (2 * epCap) ⋆ VkPolyWordsBuf el (2 * elCap) ⋆
       VkPolyWordsBuf ev epCap ⋆ VkPolyEarOutSlots eo rCap hCap tCap) R m) :
    (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
     VkPolyBspBufAt bspPtr bCap ((List.range cnt).map (vkPolyDecBspNode nWs)) ⋆ R) m := by
  let wH := [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
    ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap] ++ tmpWs
  let rW := VkPolyWordsBuf ep (2 * epCap) ⋆ VkPolyWordsBuf el (2 * elCap) ⋆
    VkPolyWordsBuf ev epCap ⋆ VkPolyEarOutSlots eo rCap hCap tCap
  unfold bbNcMem at hm
  have hm1 : ((array64 workPtr wH ⋆ (array64 fp fpWs ⋆ (array64 sn snWs ⋆
      (array64 ss ssWs ⋆ (array64 sl slWs ⋆ rW))))) ⋆
      ((array64 bspPtr [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 cnt, BitVec.ofNat 64 pad] ⋆
       array64 nPtr nWs) ⋆ R)) m := by fperm hm
  obtain ⟨mW, mBR, huW, hdjW, hmW, hmBR⟩ := sep_iff.mp hm1
  obtain ⟨mB, mR, huB, hdjB, hmB, hmR⟩ := sep_iff.mp hmBR
  obtain ⟨m1, m2, hu1, hdj1, hW1, hm2⟩ := sep_iff.mp hmW
  obtain ⟨m3, m4, hu2, hdj2, hFp, hm4⟩ := sep_iff.mp hm2
  obtain ⟨m5, m6, hu3, hdj3, hSn, hm6⟩ := sep_iff.mp hm4
  obtain ⟨m7, m8, hu4, hdj4, hSs, hm8⟩ := sep_iff.mp hm6
  obtain ⟨m9, m10, hu5, hdj5, hSl, hmRest⟩ := sep_iff.mp hm8
  have hWk : VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap mW := by
    refine ⟨fp, sn, ss, sl, ep, el, ev, eo, tmpWs, h1, h2, h3, h4, hTmpL, ?_⟩
    have hP : (array64 workPtr wH ⋆ (VkPolyWordsBuf fp pCap ⋆ (VkPolyWordsBuf sn sCap ⋆
        (VkPolyWordsBuf ss sCap ⋆ (VkPolyWordsBuf sl sCap ⋆ rW))))) mW :=
      sep_iff.mpr ⟨m1, m2, hu1, hdj1, hW1,
        sep_iff.mpr ⟨m3, m4, hu2, hdj2, ⟨fpWs, hFpL, hFp⟩,
          sep_iff.mpr ⟨m5, m6, hu3, hdj3, ⟨snWs, hSnL, hSn⟩,
            sep_iff.mpr ⟨m7, m8, hu4, hdj4, ⟨ssWs, hSsL, hSs⟩,
              sep_iff.mpr ⟨m9, m10, hu5, hdj5, ⟨slWs, hSlL, hSl⟩, hmRest⟩⟩⟩⟩⟩
    fperm hP
  have hOut : (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
      (VkPolyBspBufAt bspPtr bCap ((List.range cnt).map (vkPolyDecBspNode nWs)) ⋆ R)) m :=
    sep_iff.mpr ⟨mW, mBR, huW, hdjW, hWk,
      sep_iff.mpr ⟨mB, mR, huB, hdjB, ⟨nPtr, nWs, pad, hb56, by simp [hCntLe], hPad64, hNWsL,
        by simp, by simpa using hmB⟩, hmR⟩⟩
  fperm hOut

private theorem bb_wp_stNode6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {workPtr bspPtr fp sn ss sl nPtr u pa pb pc pd isLeaf solid : BitVec 64} {bCap : Nat}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hL : nWs.length = 8 * bCap) (hu : u.toNat < bCap) (hBsp : bHdr[0]? = some nPtr)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m)
    (hk : ∀ m',
      bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr
        ((((((nWs.set (8 * u.toNat) pa).set (8 * u.toNat + 1) pb).set
          (8 * u.toNat + 2) pc).set (8 * u.toNat + 3) pd).set
          (8 * u.toNat + 4) isLeaf).set (8 * u.toNat + 5) solid) restW R m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var bspPtr) fun p0 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p0, Arg.var p1.fst, ())) fun p2 =>
            Expr.store (t := i64) (Arg.var pa) (Arg.var p2.fst)
              (Expr.load i64 (Arg.var bspPtr) fun p3 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ())) fun p4 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p3, Arg.var p4.fst, ())) fun p5 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p5.fst, Arg.imm 8#64, ()))
                      fun p6 =>
                      Expr.store (t := i64) (Arg.var pb) (Arg.var p6.fst)
                        (Expr.load i64 (Arg.var bspPtr) fun p7 =>
                          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ()))
                            fun p8 =>
                            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p7, Arg.var p8.fst, ()))
                              fun p9 =>
                              Expr.let_ (Op.mk (OpCode.add i64)
                                (Arg.var p9.fst, Arg.imm 16#64, ())) fun p10 =>
                                Expr.store (t := i64) (Arg.var pc) (Arg.var p10.fst)
                                  (Expr.load i64 (Arg.var bspPtr) fun p11 =>
                                    Expr.let_ (Op.mk (OpCode.mul i64)
                                      (Arg.var u, Arg.imm 64#64, ())) fun p12 =>
                                      Expr.let_ (Op.mk (OpCode.add i64)
                                        (Arg.var p11, Arg.var p12.fst, ())) fun p13 =>
                                        Expr.let_ (Op.mk (OpCode.add i64)
                                          (Arg.var p13.fst, Arg.imm 24#64, ())) fun p14 =>
                                          Expr.store (t := i64) (Arg.var pd) (Arg.var p14.fst)
                                            (Expr.load i64 (Arg.var bspPtr) fun p15 =>
                                              Expr.let_ (Op.mk (OpCode.mul i64)
                                                (Arg.var u, Arg.imm 64#64, ())) fun p16 =>
                                                Expr.let_ (Op.mk (OpCode.add i64)
                                                  (Arg.var p15, Arg.var p16.fst, ())) fun p17 =>
                                                  Expr.let_ (Op.mk (OpCode.add i64)
                                                    (Arg.var p17.fst, Arg.imm 32#64, ())) fun p18 =>
                                                    Expr.store (t := i64) (Arg.imm isLeaf)
                                                      (Arg.var p18.fst)
                                                      (Expr.load i64 (Arg.var bspPtr) fun p19 =>
                                                        Expr.let_ (Op.mk (OpCode.mul i64)
                                                          (Arg.var u, Arg.imm 64#64, ())) fun p20 =>
                                                          Expr.let_ (Op.mk (OpCode.add i64)
                                                            (Arg.var p19, Arg.var p20.fst, ()))
                                                            fun p21 =>
                                                            Expr.let_ (Op.mk (OpCode.add i64)
                                                              (Arg.var p21.fst, Arg.imm 40#64, ()))
                                                              fun p22 =>
                                                              Expr.store (t := i64)
                                                                (Arg.imm solid)
                                                                (Arg.var p22.fst) k)))))) m := by
  have hm0 := bb_nc_to_bn hm
  have ⟨h1, hm1⟩ := vkPoly_st0 u 8 pa (by decide) (by omega) (vkPoly_sep_swap hm0)
  have ⟨h2, hm2⟩ := vkPoly_stOff u 8 1 pb (by decide) (by simp [hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff u 8 2 pc (by decide) (by simp [hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff u 8 3 pd (by decide) (by simp [hL]; omega) hm3
  have ⟨h5, hm5⟩ := vkPoly_stOff u 8 4 isLeaf (by decide) (by simp [hL]; omega) hm4
  have ⟨h6, hm6⟩ := vkPoly_stOff u 8 5 solid (by decide) (by simp [hL]; omega) hm5
  have hB0 : ∀ {A : Mem 64 → Prop} {m0 : Mem 64}, (array64 bspPtr bHdr ⋆ A) m0 →
      loadVal m0 i64 bspPtr = some nPtr := fun hm' => by
    have h := bb_load_arr_eq 0 hBsp hm'; simpa using h
  exact ⟨_, hB0 hm0, h1, _, hB0 (vkPoly_sep_swap hm1), h2,
    _, hB0 (vkPoly_sep_swap hm2), h3, _, hB0 (vkPoly_sep_swap hm3), h4,
    _, hB0 (vkPoly_sep_swap hm4), h5, _, hB0 (vkPoly_sep_swap hm5), h6,
    hk _ (bb_nc_of_bn (vkPoly_sep_swap hm6))⟩

private theorem bb_wp_stNode8_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {bspPtr nPtr u v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64} {bCap : Nat}
    {bHdr nWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : nWs.length = 8 * bCap) (hu : u.toNat < bCap) (hBsp : bHdr[0]? = some nPtr)
    (hm : (array64 bspPtr bHdr ⋆ (array64 nPtr nWs ⋆ R)) m)
    (hk : ∀ m',
      (array64 bspPtr bHdr ⋆
        (array64 nPtr ((((((((nWs.set (8 * u.toNat) v0).set (8 * u.toNat + 1) v1).set
          (8 * u.toNat + 2) v2).set (8 * u.toNat + 3) v3).set
          (8 * u.toNat + 4) v4).set (8 * u.toNat + 5) v5).set
          (8 * u.toNat + 6) v6).set (8 * u.toNat + 7) v7) ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var bspPtr) fun p0 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p0, Arg.var p1.fst, ())) fun p2 =>
            Expr.store (t := i64) (Arg.imm v0) (Arg.var p2.fst)
              (Expr.load i64 (Arg.var bspPtr) fun p3 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ())) fun p4 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p3, Arg.var p4.fst, ())) fun p5 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p5.fst, Arg.imm 8#64, ()))
                      fun p6 =>
                      Expr.store (t := i64) (Arg.imm v1) (Arg.var p6.fst)
                        (Expr.load i64 (Arg.var bspPtr) fun p7 =>
                          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ()))
                            fun p8 =>
                            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p7, Arg.var p8.fst, ()))
                              fun p9 =>
                              Expr.let_ (Op.mk (OpCode.add i64)
                                (Arg.var p9.fst, Arg.imm 16#64, ())) fun p10 =>
                                Expr.store (t := i64) (Arg.imm v2) (Arg.var p10.fst)
                                  (Expr.load i64 (Arg.var bspPtr) fun p11 =>
                                    Expr.let_ (Op.mk (OpCode.mul i64)
                                      (Arg.var u, Arg.imm 64#64, ())) fun p12 =>
                                      Expr.let_ (Op.mk (OpCode.add i64)
                                        (Arg.var p11, Arg.var p12.fst, ())) fun p13 =>
                                        Expr.let_ (Op.mk (OpCode.add i64)
                                          (Arg.var p13.fst, Arg.imm 24#64, ())) fun p14 =>
                                          Expr.store (t := i64) (Arg.imm v3) (Arg.var p14.fst)
                                            (Expr.load i64 (Arg.var bspPtr) fun p15 =>
                                              Expr.let_ (Op.mk (OpCode.mul i64)
                                                (Arg.var u, Arg.imm 64#64, ())) fun p16 =>
                                                Expr.let_ (Op.mk (OpCode.add i64)
                                                  (Arg.var p15, Arg.var p16.fst, ())) fun p17 =>
                                                  Expr.let_ (Op.mk (OpCode.add i64)
                                                    (Arg.var p17.fst, Arg.imm 32#64, ())) fun p18 =>
                                                    Expr.store (t := i64) (Arg.imm v4)
                                                      (Arg.var p18.fst)
                                                      (Expr.load i64 (Arg.var bspPtr) fun p19 =>
                                                        Expr.let_ (Op.mk (OpCode.mul i64)
                                                          (Arg.var u, Arg.imm 64#64, ())) fun p20 =>
                                                          Expr.let_ (Op.mk (OpCode.add i64)
                                                            (Arg.var p19, Arg.var p20.fst, ()))
                                                            fun p21 =>
                                                            Expr.let_ (Op.mk (OpCode.add i64)
                                                              (Arg.var p21.fst, Arg.imm 40#64, ()))
                                                              fun p22 =>
                                                              Expr.store (t := i64) (Arg.imm v5)
                                                                (Arg.var p22.fst)
                                                                (Expr.load i64 (Arg.var bspPtr)
                                                                  fun p23 =>
                                                                  Expr.let_ (Op.mk (OpCode.mul i64)
                                                                    (Arg.var u, Arg.imm 64#64, ()))
                                                                    fun p24 =>
                                                                    Expr.let_ (Op.mk
                                                                      (OpCode.add i64)
                                                                      (Arg.var p23, Arg.var p24.fst,
                                                                        ())) fun p25 =>
                                                                      Expr.let_ (Op.mk
                                                                        (OpCode.add i64)
                                                                        (Arg.var p25.fst,
                                                                          Arg.imm 48#64, ()))
                                                                        fun p26 =>
                                                                        Expr.store (t := i64)
                                                                          (Arg.imm v6)
                                                                          (Arg.var p26.fst)
                                                                          (Expr.load i64
                                                                            (Arg.var bspPtr)
                                                                            fun p27 =>
                                                                            Expr.let_ (Op.mk
                                                                              (OpCode.mul i64)
                                                                              (Arg.var u,
                                                                                Arg.imm 64#64, ()))
                                                                              fun p28 =>
                                                                              Expr.let_ (Op.mk
                                                                                (OpCode.add i64)
                                                                                (Arg.var p27,
                                                                                  Arg.var p28.fst,
                                                                                  ())) fun p29 =>
                                                                                Expr.let_ (Op.mk
                                                                                  (OpCode.add i64)
                                                                                  (Arg.var p29.fst,
                                                                                    Arg.imm 56#64,
                                                                                    ())) fun p30 =>
                                                                                  Expr.store
                                                                                    (t := i64)
                                                                                    (Arg.imm v7)
                                                                                    (Arg.var
                                                                                      p30.fst)
                                                                                    k))))))))
      m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 u 8 v0 (by decide) (by omega) (vkPoly_sep_swap hm)
  have ⟨h2, hm2⟩ := vkPoly_stOff u 8 1 v1 (by decide) (by simp [hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff u 8 2 v2 (by decide) (by simp [hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff u 8 3 v3 (by decide) (by simp [hL]; omega) hm3
  have ⟨h5, hm5⟩ := vkPoly_stOff u 8 4 v4 (by decide) (by simp [hL]; omega) hm4
  have ⟨h6, hm6⟩ := vkPoly_stOff u 8 5 v5 (by decide) (by simp [hL]; omega) hm5
  have ⟨h7, hm7⟩ := vkPoly_stOff u 8 6 v6 (by decide) (by simp [hL]; omega) hm6
  have ⟨h8, hm8⟩ := vkPoly_stOff u 8 7 v7 (by decide) (by simp [hL]; omega) hm7
  have hB0 : ∀ {A : Mem 64 → Prop} {m0 : Mem 64}, (array64 bspPtr bHdr ⋆ A) m0 →
      loadVal m0 i64 bspPtr = some nPtr := fun hm0 => by
    have h := bb_load_arr_eq 0 hBsp hm0; simpa using h
  exact ⟨_, hB0 hm, h1, _, hB0 (vkPoly_sep_swap hm1), h2,
    _, hB0 (vkPoly_sep_swap hm2), h3, _, hB0 (vkPoly_sep_swap hm3), h4,
    _, hB0 (vkPoly_sep_swap hm4), h5, _, hB0 (vkPoly_sep_swap hm5), h6,
    _, hB0 (vkPoly_sep_swap hm6), h7, _, hB0 (vkPoly_sep_swap hm7), h8, hk _ (vkPoly_sep_swap hm8)⟩

private theorem bb_wp_stChild {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {workPtr bspPtr fp sn ss sl nPtr u val : BitVec 64} {bCap off : Nat}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hoff : off < 8) (hL : nWs.length = 8 * bCap) (hu : u.toNat < bCap)
    (hBsp : bHdr[0]? = some nPtr)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m)
    (hk : ∀ m',
      bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr
        (nWs.set (8 * u.toNat + off) val) restW R m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var bspPtr) fun p0 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p0, Arg.var p1.fst, ())) fun p2 =>
            Expr.let_ (Op.mk (OpCode.add i64)
              (Arg.var p2.fst, Arg.imm (BitVec.ofNat 64 (8 * off)), ())) fun p3 =>
              Expr.store (t := i64) (Arg.var val) (Arg.var p3.fst) k) m := by
  have hm0 := bb_nc_to_bn hm
  have ⟨h1, hm1⟩ := vkPoly_stOff u 8 off val (by decide) (by omega) (vkPoly_sep_swap hm0)
  have hB0 : loadVal m i64 bspPtr = some nPtr := by
    have h := bb_load_arr_eq 0 hBsp hm0; simpa using h
  exact ⟨_, hB0, h1, hk _ (bb_nc_of_bn (vkPoly_sep_swap hm1))⟩

private theorem bb_wp_stChild_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {workPtr bspPtr fp sn ss sl nPtr u val : BitVec 64} {bCap off : Nat}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hoff : off < 8) (hL : nWs.length = 8 * bCap) (hu : u.toNat < bCap)
    (hBsp : bHdr[0]? = some nPtr)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m)
    (hk : ∀ m',
      bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr
        (nWs.set (8 * u.toNat + off) val) restW R m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var bspPtr) fun p0 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p0, Arg.var p1.fst, ())) fun p2 =>
            Expr.let_ (Op.mk (OpCode.add i64)
              (Arg.var p2.fst, Arg.imm (BitVec.ofNat 64 (8 * off)), ())) fun p3 =>
              Expr.store (t := i64) (Arg.imm val) (Arg.var p3.fst) k) m := by
  have hm0 := bb_nc_to_bn hm
  have ⟨h1, hm1⟩ := vkPoly_stOff u 8 off val (by decide) (by omega) (vkPoly_sep_swap hm0)
  have hB0 : loadVal m i64 bspPtr = some nPtr := by
    have h := bb_load_arr_eq 0 hBsp hm0; simpa using h
  exact ⟨_, hB0, h1, hk _ (bb_nc_of_bn (vkPoly_sep_swap hm1))⟩

private theorem bb_wp_push_stk {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {workPtr bspPtr fp sn ss sl nPtr sp vSn vSs vSl : BitVec 64}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hSn : wHdr[2]? = some sn) (hSs : wHdr[3]? = some ss) (hSl : wHdr[4]? = some sl)
    (hSnL : sp.toNat < snWs.length) (hSsL : sp.toNat < ssWs.length) (hSlL : sp.toNat < slWs.length)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m)
    (hk : ∀ m',
      bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs
        (snWs.set sp.toNat vSn) (ssWs.set sp.toNat vSs) (slWs.set sp.toNat vSl)
        bHdr nWs restW R m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 16#64, ())) fun p0 =>
        Expr.load i64 (Arg.var p0.fst) fun l0 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var sp, Arg.imm 8#64, ())) fun p1 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var l0, Arg.var p1.fst, ())) fun p2 =>
              Expr.store (t := i64) (Arg.var vSn) (Arg.var p2.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 24#64, ())) fun p3 =>
                  Expr.load i64 (Arg.var p3.fst) fun l1 =>
                    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var sp, Arg.imm 8#64, ())) fun p4 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var l1, Arg.var p4.fst, ())) fun p5 =>
                        Expr.store (t := i64) (Arg.var vSs) (Arg.var p5.fst)
                          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 32#64, ()))
                            fun p6 =>
                            Expr.load i64 (Arg.var p6.fst) fun l2 =>
                              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var sp, Arg.imm 8#64, ()))
                                fun p7 =>
                                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var l2, Arg.var p7.fst, ()))
                                  fun p8 =>
                                  Expr.store (t := i64) (Arg.var vSl) (Arg.var p8.fst) k))) m := by
  have ⟨h1, hm1⟩ := vkPoly_stFlat sp vSn hSnL (bb_nc_to_sn hm)
  have hm1' := bb_nc_of_sn hm1
  have ⟨h2, hm2⟩ := vkPoly_stFlat sp vSs hSsL (bb_nc_to_ss hm1')
  have hm2' := bb_nc_of_ss hm2
  have ⟨h3, hm3⟩ := vkPoly_stFlat sp vSl hSlL (bb_nc_to_sl hm2')
  exact ⟨_, bb_nc_lwh 2 hSn hm, h1, _, bb_nc_lwh 3 hSs hm1', h2,
    _, bb_nc_lwh 4 hSl hm2', h3, hk _ (bb_nc_of_sl hm3)⟩

private theorem bb_wp_stFlat_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i v : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i.toNat < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set i.toNat v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.imm v) (Arg.var (base + i * 8#64)) k) m := by
  have ⟨h1, h2⟩ := vkPoly_stFlat i v hi hm
  exact ⟨h1, hk _ h2⟩

private theorem bb_wp_stFlat {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i v : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i.toNat < ws.length) (hm : (array64 base ws ⋆ R) m)
    (hk : ∀ m', (array64 base (ws.set i.toNat v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var (base + i * 8#64)) k) m := by
  have ⟨h1, h2⟩ := vkPoly_stFlat i v hi hm
  exact ⟨h1, hk _ h2⟩

private theorem bb_wp_patch_child {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {workPtr bspPtr fp sn ss sl nPtr i inLf outLf : BitVec 64} {bCap off nAlloc : Nat}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop}
    {J : Cont []}
    (hoff : off = 6 ∨ off = 7) (hL : nWs.length = 8 * bCap) (hi : i.toNat < bCap)
    (hBsp : bHdr[0]? = some nPtr)
    (hNd : ∀ nd, nd < nAlloc →
      (vkPolyDecBspNode nWs nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs nd).plane.Bounded)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m)
    (hJ : ∀ nWs' m', nWs'.length = 8 * bCap →
      (∀ nd, nd < nAlloc →
        (vkPolyDecBspNode nWs' nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs' nd).plane.Bounded) →
      bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs' restW R m' →
      J () m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var bspPtr) fun p0 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.imm 64#64, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p0, Arg.var p1.fst, ())) fun p2 =>
            Expr.let_ (Op.mk (OpCode.add i64)
              (Arg.var p2.fst, Arg.imm (BitVec.ofNat 64 (8 * off)), ())) fun p3 =>
              Expr.load i64 (Arg.var p3.fst) fun c0 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by simp))
                  (Arg.var c0, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun b0 =>
                  Expr.jnz (Arg.var b0.fst)
                    (Expr.load i64 (Arg.var bspPtr) fun p4 =>
                      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.imm 64#64, ())) fun p5 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p4, Arg.var p5.fst, ()))
                          fun p6 =>
                          Expr.let_ (Op.mk (OpCode.add i64)
                            (Arg.var p6.fst, Arg.imm (BitVec.ofNat 64 (8 * off)), ())) fun p7 =>
                            Expr.store (t := i64) (Arg.var inLf) (Arg.var p7.fst)
                              (Expr.jump J ()))
                    (Expr.group (fun _Js : Tup Cont [[]] =>
                      Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
                      fun Js =>
                      Expr.load i64 (Arg.var bspPtr) fun p8 =>
                        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.imm 64#64, ())) fun p9 =>
                          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p8, Arg.var p9.fst, ()))
                            fun p10 =>
                            Expr.let_ (Op.mk (OpCode.add i64)
                              (Arg.var p10.fst, Arg.imm (BitVec.ofNat 64 (8 * off)), ())) fun p11 =>
                              Expr.load i64 (Arg.var p11.fst) fun c1 =>
                                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by simp))
                                  (Arg.var c1, Arg.imm 0xFFFFFFFFFFFFFFFE#64, ())) fun b1 =>
                                  Expr.jnz (Arg.var b1.fst)
                                    (Expr.load i64 (Arg.var bspPtr) fun p12 =>
                                      Expr.let_ (Op.mk (OpCode.mul i64)
                                        (Arg.var i, Arg.imm 64#64, ())) fun p13 =>
                                        Expr.let_ (Op.mk (OpCode.add i64)
                                          (Arg.var p12, Arg.var p13.fst, ())) fun p14 =>
                                          Expr.let_ (Op.mk (OpCode.add i64)
                                            (Arg.var p14.fst, Arg.imm (BitVec.ofNat 64 (8 * off)),
                                              ())) fun p15 =>
                                            Expr.store (t := i64) (Arg.var outLf) (Arg.var p15.fst)
                                              (Expr.jump Js.fst ()))
                                    (Expr.jump Js.fst ()))) m := by
  have hLb : loadVal m i64 bspPtr = some nPtr := by simpa using bb_nc_lbh 0 hBsp hm
  have hLc : loadVal m i64 (nPtr + i * 64#64 + BitVec.ofNat 64 (8 * off)) =
      some (nWs.getD (8 * i.toNat + off) 0#64) := by
    have h0 := bb_load_arr (8 * i.toNat + off) (by omega) (vkPoly_sep_swap (bb_nc_to_bn hm))
    have hAddr : nPtr + BitVec.ofNat 64 (8 * (8 * i.toNat + off)) =
        nPtr + i * 64#64 + BitVec.ofNat 64 (8 * off) := by
      rw [show 8 * (8 * i.toNat + off) = 64 * i.toNat + 8 * off by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc, ← vkPoly_bv64_mul_stride nPtr i 64 (by decide)]
    rwa [hAddr] at h0
  apply vkPoly_wp_load64 hLb; apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
  apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 hLc
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro _
    apply bb_wp_stChild (by omega) hL hi hBsp hm
    intro m' hm'
    exact hJ _ m' (by simp [hL]) (fun nd hnd => by
      have ⟨h1, h2⟩ := bb_decBspNode_setChild nWs i.toNat off inLf hoff nd
      rw [h1, h2]; exact hNd nd hnd) hm'
  intro _; intro Js ⟨hJs, _⟩
  apply vkPoly_wp_load64 hLb; apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
  apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 hLc
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply bb_jnz_e (fun _ => by dsimp only [wp]; exact hJs () m (hJ nWs m hL hNd hm))
  intro _
  apply bb_wp_stChild (by omega) hL hi hBsp hm
  intro m' hm'
  exact hJs () m' (hJ _ m' (by simp [hL]) (fun nd hnd => by
    have ⟨h1, h2⟩ := bb_decBspNode_setChild nWs i.toNat off outLf hoff nd
    rw [h1, h2]; exact hNd nd hnd) hm')

private theorem bb_nc_unpack {workPtr bspPtr : BitVec 64}
    {pCap sCap epCap elCap rCap hCap tCap bCap : Nat} {initNodes : List Bsp3DNodeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
      VkPolyBspBufAt bspPtr bCap initNodes ⋆ R) m) :
    ∃ (fp sn ss sl ep el ev eo nPtr : BitVec 64)
      (tmpWs fpWs0 snWs0 ssWs0 slWs0 nWs0 : List (BitVec 64)) (pad0 : Nat),
      pCap < 2 ^ 56 ∧ sCap < 2 ^ 56 ∧ epCap < 2 ^ 56 ∧ elCap < 2 ^ 56 ∧ bCap < 2 ^ 56 ∧
      initNodes.length ≤ bCap ∧ pad0 < 2 ^ 64 ∧ tmpWs.length = 10 ∧
      fpWs0.length = pCap ∧ snWs0.length = sCap ∧ ssWs0.length = sCap ∧ slWs0.length = sCap ∧
      nWs0.length = 8 * bCap ∧
      bbNcMem workPtr bspPtr fp sn ss sl nPtr
        ([fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
          ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap] ++ tmpWs)
        fpWs0 snWs0 ssWs0 slWs0
        [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 initNodes.length, BitVec.ofNat 64 pad0]
        nWs0 (VkPolyWordsBuf ep (2 * epCap) ⋆ VkPolyWordsBuf el (2 * elCap) ⋆
          VkPolyWordsBuf ev epCap ⋆ VkPolyEarOutSlots eo rCap hCap tCap) R m := by
  obtain ⟨mWB0, mR0, huWB0, hdjWB0, hmWB0, hmR0⟩ := sep_iff.mp hm0
  obtain ⟨mW0, mB0, huW0, hdjW0,
    ⟨fp, sn, ss, sl, ep, el, ev, eo, tmpWs, hp56, hs56, hep56, hel56, hTmpL, hmW0⟩,
    ⟨nPtr, nWs0, pad0, hb56, hInitLe, hPad64, hNWsL0, _, hmB0⟩⟩ := sep_iff.mp hmWB0
  let wH := [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
    ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap] ++ tmpWs
  let rW := VkPolyWordsBuf ep (2 * epCap) ⋆ VkPolyWordsBuf el (2 * elCap) ⋆
    VkPolyWordsBuf ev epCap ⋆ VkPolyEarOutSlots eo rCap hCap tCap
  let bH := [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 initNodes.length, BitVec.ofNat 64 pad0]
  have hmW1 : (array64 workPtr wH ⋆ (VkPolyWordsBuf fp pCap ⋆ (VkPolyWordsBuf sn sCap ⋆
      (VkPolyWordsBuf ss sCap ⋆ (VkPolyWordsBuf sl sCap ⋆ rW))))) mW0 := by fperm hmW0
  obtain ⟨mWh, mW2, huWh, hdjWh, hWh, hmW2⟩ := sep_iff.mp hmW1
  obtain ⟨mFp, mW3, huFp, hdjFp, ⟨fpWs0, hFpL0, hFpA0⟩, hmW3⟩ := sep_iff.mp hmW2
  obtain ⟨mSn, mW4, huSn, hdjSn, ⟨snWs0, hSnL0, hSnA0⟩, hmW4⟩ := sep_iff.mp hmW3
  obtain ⟨mSs, mW5, huSs, hdjSs, ⟨ssWs0, hSsL0, hSsA0⟩, hmW5⟩ := sep_iff.mp hmW4
  obtain ⟨mSl, mWr, huSl, hdjSl, ⟨slWs0, hSlL0, hSlA0⟩, hmWr⟩ := sep_iff.mp hmW5
  refine ⟨fp, sn, ss, sl, ep, el, ev, eo, nPtr, tmpWs, fpWs0, snWs0, ssWs0, slWs0, nWs0, pad0,
    hp56, hs56, hep56, hel56, hb56, hInitLe, hPad64, hTmpL, hFpL0, hSnL0, hSsL0, hSlL0, hNWsL0, ?_⟩
  have hmU : ((array64 workPtr wH ⋆ (array64 fp fpWs0 ⋆ (array64 sn snWs0 ⋆
      (array64 ss ssWs0 ⋆ (array64 sl slWs0 ⋆ rW))))) ⋆
      (array64 bspPtr bH ⋆ array64 nPtr nWs0) ⋆ R) m :=
    sep_iff.mpr ⟨mWB0, mR0, huWB0, hdjWB0,
      sep_iff.mpr ⟨mW0, mB0, huW0, hdjW0,
        sep_iff.mpr ⟨mWh, mW2, huWh, hdjWh, hWh,
          sep_iff.mpr ⟨mFp, mW3, huFp, hdjFp, hFpA0,
            sep_iff.mpr ⟨mSn, mW4, huSn, hdjSn, hSnA0,
              sep_iff.mpr ⟨mSs, mW5, huSs, hdjSs, hSsA0,
                sep_iff.mpr ⟨mSl, mWr, huSl, hdjSl, hSlA0, hmWr⟩⟩⟩⟩⟩, hmB0⟩, hmR0⟩
  unfold bbNcMem; fperm hmU

private theorem bb_nc_stk_push_ok {sh : VkPolyShellModel}
    {fpWs snWs ssWs slWs nWs : List (BitVec 64)} {sCap bCap newPu uIdx off : Nat}
    {na sp cSt cLen : BitVec 64}
    (hoff : off = 6 ∨ off = 7)
    (hSnL : snWs.length = sCap) (hSsL : ssWs.length = sCap) (hSlL : slWs.length = sCap)
    (hNaFit : na.toNat + 2 < bCap) (hb56 : bCap < 2 ^ 56) (hSpFit : sp.toNat < sCap)
    (hs56 : sCap < 2 ^ 56)
    (hCLenPos : 1 ≤ cLen.toNat) (hCLenLe : cLen.toNat ≤ sh.hdr.nFaces)
    (hCStLe : cSt.toNat + cLen.toNat ≤ newPu)
    (hCOk : ∀ j, j < cLen.toNat → (fpWs.getD (cSt.toNat + j) 0#64).toNat < sh.faces.length)
    (hStk : ∀ k, k < sp.toNat →
      (snWs.getD k 0#64).toNat < na.toNat ∧
      1 ≤ (slWs.getD k 0#64).toNat ∧ (slWs.getD k 0#64).toNat ≤ sh.hdr.nFaces ∧
      (ssWs.getD k 0#64).toNat + (slWs.getD k 0#64).toNat ≤ newPu ∧
      ∀ j, j < (slWs.getD k 0#64).toNat →
        (fpWs.getD ((ssWs.getD k 0#64).toNat + j) 0#64).toNat < sh.faces.length)
    (hDist : ∀ k1 k2, k1 < k2 → k2 < sp.toNat →
      (snWs.getD k1 0#64).toNat ≠ (snWs.getD k2 0#64).toNat)
    (hNd : ∀ nd, nd < na.toNat → (∀ k, k < sp.toNat → (snWs.getD k 0#64).toNat ≠ nd) →
      (vkPolyDecBspNode nWs nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs nd).plane.Bounded) :
    let snWs' := snWs.set sp.toNat na
    let ssWs' := ssWs.set sp.toNat cSt
    let slWs' := slWs.set sp.toNat cLen
    let nWs' := nWs.set (8 * uIdx + off) na
    (∀ k, k < (sp + 1).toNat →
      (snWs'.getD k 0#64).toNat < (na + 1).toNat ∧
      1 ≤ (slWs'.getD k 0#64).toNat ∧ (slWs'.getD k 0#64).toNat ≤ sh.hdr.nFaces ∧
      (ssWs'.getD k 0#64).toNat + (slWs'.getD k 0#64).toNat ≤ newPu ∧
      ∀ j, j < (slWs'.getD k 0#64).toNat →
        (fpWs.getD ((ssWs'.getD k 0#64).toNat + j) 0#64).toNat < sh.faces.length) ∧
    (∀ k1 k2, k1 < k2 → k2 < (sp + 1).toNat →
      (snWs'.getD k1 0#64).toNat ≠ (snWs'.getD k2 0#64).toNat) ∧
    (∀ nd, nd < (na + 1).toNat →
      (∀ k, k < (sp + 1).toNat → (snWs'.getD k 0#64).toNat ≠ nd) →
      (vkPolyDecBspNode nWs' nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs' nd).plane.Bounded) := by
  have hIncNa := vkPoly_bv64_add1_toNat (x := na) (by omega)
  have hIncSp := vkPoly_bv64_add1_toNat (x := sp) (by omega)
  dsimp only
  refine ⟨fun k hk => ?_, fun k1 k2 h1 h2 => ?_, fun nd hnd hAll => ?_⟩
  · by_cases hlt : k < sp.toNat
    · rw [bb_getD_set_ne (by omega), bb_getD_set_ne (by omega), bb_getD_set_ne (by omega)]
      have ⟨a, b, c, d, e⟩ := hStk k hlt; exact ⟨by omega, b, c, d, e⟩
    · have hke : k = sp.toNat := by omega
      subst hke
      rw [bb_getD_set_eq (by omega), bb_getD_set_eq (by omega), bb_getD_set_eq (by omega)]
      exact ⟨by omega, hCLenPos, hCLenLe, hCStLe, hCOk⟩
  · by_cases hlt2 : k2 < sp.toNat
    · rw [bb_getD_set_ne (by omega), bb_getD_set_ne (by omega)]; exact hDist k1 k2 h1 hlt2
    · have hk2 : k2 = sp.toNat := by omega
      subst hk2
      rw [bb_getD_set_ne (by omega), bb_getD_set_eq (by omega)]
      have := (hStk k1 (by omega)).1; omega
  · have hltNa : nd < na.toNat := by
      cases Nat.lt_or_ge nd na.toNat with
      | inl h => exact h
      | inr hge =>
        have h0 := hAll sp.toNat (by omega)
        rw [bb_getD_set_eq (by omega)] at h0; omega
    have ⟨h1, h2⟩ := bb_decBspNode_setChild nWs uIdx off na hoff nd
    rw [h1, h2]
    exact hNd nd hltNa fun k hk => by
      have := hAll k (by omega); rwa [bb_getD_set_ne (by omega)] at this

private theorem bb_nc_finish_ok {nWs3 : List (BitVec 64)} {nAlloc : BitVec 64} {bCap : Nat}
    (hN3L : nWs3.length = 8 * bCap) (hTotFit : nAlloc.toNat + 2 ≤ bCap) (hb56 : bCap < 2 ^ 56)
    (hNd3 : ∀ nd, nd < nAlloc.toNat →
      (vkPolyDecBspNode nWs3 nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs3 nd).plane.Bounded) :
    let nWs4 := (((((((nWs3.set (8 * nAlloc.toNat) 0#64).set (8 * nAlloc.toNat + 1) 0#64).set
      (8 * nAlloc.toNat + 2) 0#64).set (8 * nAlloc.toNat + 3) 0#64).set
      (8 * nAlloc.toNat + 4) 1#64).set (8 * nAlloc.toNat + 5) 1#64).set
      (8 * nAlloc.toNat + 6) 0#64).set (8 * nAlloc.toNat + 7) 0#64
    let nWs5 := (((((((nWs4.set (8 * (nAlloc + 1).toNat) 0#64).set
      (8 * (nAlloc + 1).toNat + 1) 0#64).set (8 * (nAlloc + 1).toNat + 2) 0#64).set
      (8 * (nAlloc + 1).toNat + 3) 0#64).set (8 * (nAlloc + 1).toNat + 4) 1#64).set
      (8 * (nAlloc + 1).toNat + 5) 0#64).set (8 * (nAlloc + 1).toNat + 6) 0#64).set
      (8 * (nAlloc + 1).toNat + 7) 0#64
    ∀ (idx : Nat) (hi : idx < ((List.range (nAlloc.toNat + 2)).map (vkPolyDecBspNode nWs5)).length),
      (((List.range (nAlloc.toNat + 2)).map (vkPolyDecBspNode nWs5))[idx]'hi).isLeaf = 0 →
      (((List.range (nAlloc.toNat + 2)).map (vkPolyDecBspNode nWs5))[idx]'hi).plane.Bounded := by
  have hOutLfN : (nAlloc + (1 : BitVec 64)).toNat = nAlloc.toNat + 1 :=
    vkPoly_bv64_add1_toNat (x := nAlloc) (by omega)
  dsimp only
  let nWs4 := (((((((nWs3.set (8 * nAlloc.toNat) 0#64).set (8 * nAlloc.toNat + 1) 0#64).set
    (8 * nAlloc.toNat + 2) 0#64).set (8 * nAlloc.toNat + 3) 0#64).set
    (8 * nAlloc.toNat + 4) 1#64).set (8 * nAlloc.toNat + 5) 1#64).set
    (8 * nAlloc.toNat + 6) 0#64).set (8 * nAlloc.toNat + 7) 0#64
  have hN4L : nWs4.length = 8 * bCap := by simp [nWs4, hN3L]
  have ⟨hDec4In, hDec4Oth⟩ := bb_decBspNode_set8 nWs3 nAlloc.toNat
    0#64 0#64 0#64 0#64 1#64 1#64 0#64 0#64 (by omega)
  have ⟨hDec5Out, hDec5Oth⟩ := bb_decBspNode_set8 nWs4 (nAlloc + 1).toNat
    0#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64 (by omega)
  intro idx hi hIl0
  have hiLt : idx < nAlloc.toNat + 2 := by simp at hi; exact hi
  simp only [List.getElem_map, List.getElem_range] at hIl0 ⊢
  by_cases h1 : idx < nAlloc.toNat
  · rw [hDec5Oth idx (by omega), hDec4Oth idx (by omega)]; exact (hNd3 idx h1).2
  · by_cases h2 : idx = nAlloc.toNat
    · subst h2; rw [hDec5Oth nAlloc.toNat (by omega), hDec4In] at hIl0; simp at hIl0
    · have h3 : idx = (nAlloc + 1).toNat := by omega
      subst h3; rw [hDec5Out] at hIl0; simp at hIl0

private theorem bb_wp_push_child {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {workPtr bspPtr fp sn ss sl nPtr u na sp cSt cLen sentinel : BitVec 64}
    {pCap sCap bCap newPu off : Nat} {sh : VkPolyShellModel}
    {wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64)} {restW R : Mem 64 → Prop}
    {J : Cont [i64, i64]}
    (hoff : off = 6 ∨ off = 7) (hb56 : bCap < 2 ^ 56) (hs56 : sCap < 2 ^ 56)
    (hSn : wHdr[2]? = some sn) (hSs : wHdr[3]? = some ss) (hSl : wHdr[4]? = some sl)
    (hSc : wHdr[5]? = some (BitVec.ofNat 64 sCap))
    (hB0 : bHdr[0]? = some nPtr) (hB1 : bHdr[1]? = some (BitVec.ofNat 64 bCap))
    (hFpL : fpWs.length = pCap) (hSnL : snWs.length = sCap)
    (hSsL : ssWs.length = sCap) (hSlL : slWs.length = sCap) (hNL : nWs.length = 8 * bCap)
    (hu : u.toNat < bCap) (hnaLe : na.toNat ≤ bCap) (hspLe : sp.toNat ≤ sCap)
    (hCLenLe : cLen.toNat ≤ sh.hdr.nFaces) (hCStLe : cSt.toNat + cLen.toNat ≤ newPu)
    (hCOk : ∀ j, j < cLen.toNat → (fpWs.getD (cSt.toNat + j) 0#64).toNat < sh.faces.length)
    (hStk : ∀ k, k < sp.toNat →
      (snWs.getD k 0#64).toNat < na.toNat ∧
      1 ≤ (slWs.getD k 0#64).toNat ∧ (slWs.getD k 0#64).toNat ≤ sh.hdr.nFaces ∧
      (ssWs.getD k 0#64).toNat + (slWs.getD k 0#64).toNat ≤ newPu ∧
      ∀ j, j < (slWs.getD k 0#64).toNat →
        (fpWs.getD ((ssWs.getD k 0#64).toNat + j) 0#64).toNat < sh.faces.length)
    (hDist : ∀ k1 k2, k1 < k2 → k2 < sp.toNat →
      (snWs.getD k1 0#64).toNat ≠ (snWs.getD k2 0#64).toNat)
    (hNd : ∀ nd, nd < na.toNat → (∀ k, k < sp.toNat → (snWs.getD k 0#64).toNat ≠ nd) →
      (vkPolyDecBspNode nWs nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs nd).plane.Bounded)
    (hm : bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R m)
    (hFail5 : wp Γ Q X (Expr.ret (Arg.imm 5#64, ())) m)
    (hJ : ∀ (na' sp' : BitVec 64) (snWs' ssWs' slWs' nWs' : List (BitVec 64)) (m' : Mem 64),
      na.toNat ≤ na'.toNat → na'.toNat ≤ bCap → sp'.toNat ≤ sCap →
      2 * (bCap - na'.toNat) + sp'.toNat ≤ 2 * (bCap - na.toNat) + sp.toNat →
      snWs'.length = sCap → ssWs'.length = sCap → slWs'.length = sCap → nWs'.length = 8 * bCap →
      (∀ k, k < sp'.toNat →
        (snWs'.getD k 0#64).toNat < na'.toNat ∧
        1 ≤ (slWs'.getD k 0#64).toNat ∧ (slWs'.getD k 0#64).toNat ≤ sh.hdr.nFaces ∧
        (ssWs'.getD k 0#64).toNat + (slWs'.getD k 0#64).toNat ≤ newPu ∧
        ∀ j, j < (slWs'.getD k 0#64).toNat →
          (fpWs.getD ((ssWs'.getD k 0#64).toNat + j) 0#64).toNat < sh.faces.length) →
      (∀ k1 k2, k1 < k2 → k2 < sp'.toNat →
        (snWs'.getD k1 0#64).toNat ≠ (snWs'.getD k2 0#64).toNat) →
      (∀ nd, nd < na'.toNat → (∀ k, k < sp'.toNat → (snWs'.getD k 0#64).toNat ≠ nd) →
        (vkPolyDecBspNode nWs' nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs' nd).plane.Bounded) →
      bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs' ssWs' slWs' bHdr nWs' restW R m' →
      J (na', sp', ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by simp))
        (Arg.var cLen, Arg.imm 0#64, ())) fun b0 =>
        Expr.jnz (Arg.var b0.fst)
          (Expr.load i64 (Arg.var bspPtr) fun p0 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ())) fun p1 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p0, Arg.var p1.fst, ())) fun p2 =>
                Expr.let_ (Op.mk (OpCode.add i64)
                  (Arg.var p2.fst, Arg.imm (BitVec.ofNat 64 (8 * off)), ())) fun p3 =>
                  Expr.store (t := i64) (Arg.imm sentinel) (Arg.var p3.fst)
                    (Expr.jump J (Arg.var na, Arg.var sp, ())))
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var na, Arg.imm 2#64, ())) fun p4 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bspPtr, Arg.imm 8#64, ())) fun p5 =>
              Expr.load i64 (Arg.var p5.fst) fun bc =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool (by simp))
                  (Arg.var p4.fst, Arg.var bc, ())) fun b1 =>
                  Expr.jnz (Arg.var b1.fst) (Expr.ret (Arg.imm 5#64, ()))
                    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 40#64, ()))
                      fun p6 =>
                      Expr.load i64 (Arg.var p6.fst) fun sc =>
                        Expr.let_ (Op.mk (OpCode.cmp CmpOp.uge i64 Ty.bool (by simp))
                          (Arg.var sp, Arg.var sc, ())) fun b2 =>
                          Expr.jnz (Arg.var b2.fst) (Expr.ret (Arg.imm 5#64, ()))
                            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var na, Arg.imm 1#64, ()))
                              fun na1 =>
                              Expr.load i64 (Arg.var bspPtr) fun p7 =>
                                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var u, Arg.imm 64#64, ()))
                                  fun p8 =>
                                  Expr.let_ (Op.mk (OpCode.add i64)
                                    (Arg.var p7, Arg.var p8.fst, ())) fun p9 =>
                                    Expr.let_ (Op.mk (OpCode.add i64)
                                      (Arg.var p9.fst, Arg.imm (BitVec.ofNat 64 (8 * off)), ()))
                                      fun p10 =>
                                      Expr.store (t := i64) (Arg.var na) (Arg.var p10.fst)
                                        (Expr.let_ (Op.mk (OpCode.add i64)
                                          (Arg.var workPtr, Arg.imm 16#64, ())) fun p11 =>
                                          Expr.load i64 (Arg.var p11.fst) fun l0 =>
                                            Expr.let_ (Op.mk (OpCode.mul i64)
                                              (Arg.var sp, Arg.imm 8#64, ())) fun p12 =>
                                              Expr.let_ (Op.mk (OpCode.add i64)
                                                (Arg.var l0, Arg.var p12.fst, ())) fun p13 =>
                                                Expr.store (t := i64) (Arg.var na) (Arg.var p13.fst)
                                                  (Expr.let_ (Op.mk (OpCode.add i64)
                                                    (Arg.var workPtr, Arg.imm 24#64, ())) fun p14 =>
                                                    Expr.load i64 (Arg.var p14.fst) fun l1 =>
                                                      Expr.let_ (Op.mk (OpCode.mul i64)
                                                        (Arg.var sp, Arg.imm 8#64, ())) fun p15 =>
                                                        Expr.let_ (Op.mk (OpCode.add i64)
                                                          (Arg.var l1, Arg.var p15.fst, ()))
                                                          fun p16 =>
                                                          Expr.store (t := i64) (Arg.var cSt)
                                                            (Arg.var p16.fst)
                                                            (Expr.let_ (Op.mk (OpCode.add i64)
                                                              (Arg.var workPtr, Arg.imm 32#64, ()))
                                                              fun p17 =>
                                                              Expr.load i64 (Arg.var p17.fst)
                                                                fun l2 =>
                                                                Expr.let_ (Op.mk (OpCode.mul i64)
                                                                  (Arg.var sp, Arg.imm 8#64, ()))
                                                                  fun p18 =>
                                                                  Expr.let_ (Op.mk (OpCode.add i64)
                                                                    (Arg.var l2, Arg.var p18.fst,
                                                                      ())) fun p19 =>
                                                                    Expr.store (t := i64)
                                                                      (Arg.var cLen)
                                                                      (Arg.var p19.fst)
                                                                      (Expr.let_ (Op.mk
                                                                        (OpCode.add i64)
                                                                        (Arg.var sp, Arg.imm 1#64,
                                                                          ())) fun sp1 =>
                                                                        Expr.jump J
                                                                          (Arg.var na1.fst,
                                                                            Arg.var sp1.fst,
                                                                            ()))))))))) m := by
  have _ := hFpL
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro _
    apply bb_wp_stChild_imm (off := off) (val := sentinel) (by omega) hNL hu hB0 hm
    intro m' hm'
    exact hJ na sp snWs ssWs slWs (nWs.set (8 * u.toNat + off) sentinel) m'
      (Nat.le_refl _) hnaLe hspLe (Nat.le_refl _) hSnL hSsL hSlL (by simp [hNL])
      hStk hDist (fun nd hnd hAll => by
        have ⟨h1, h2⟩ := bb_decBspNode_setChild nWs u.toNat off sentinel hoff nd
        rw [h1, h2]; exact hNd nd hnd hAll) hm'
  intro hcNe0
  have hCLenPos : 1 ≤ cLen.toNat := by
    cases Nat.eq_zero_or_pos cLen.toNat with
    | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) (vkPoly_eq_false hcNe0)
    | inr hp => exact hp
  apply bb_add_vi; dsimp only; apply bb_add_vi; dsimp only
  apply vkPoly_wp_load64 (bb_nc_lbh 1 hB1 hm)
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcNaFit
  apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 5 hSc hm)
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5)
  intro hcSpFit
  have hNa2N : (na + 2#64).toNat = na.toNat + 2 := by
    rw [vkPoly_bv64_add_toNat (by rw [show (2#64 : BitVec 64).toNat = 2 from rfl]; omega),
      show (2#64 : BitVec 64).toNat = 2 from rfl]
  have hNaFit : na.toNat + 2 < bCap := by
    have := vkPoly_uge_false hcNaFit; rw [hNa2N, vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hSpFit : sp.toNat < sCap := by
    have := vkPoly_uge_false hcSpFit; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hIncNa := vkPoly_bv64_add1_toNat (x := na) (by omega)
  have hIncSp := vkPoly_bv64_add1_toNat (x := sp) (by omega)
  apply bb_add_vi; dsimp only
  apply bb_wp_stChild (off := off) (val := na) (by omega) hNL hu hB0 hm
  intro ma hma
  apply bb_wp_push_stk (sp := sp) (vSn := na) (vSs := cSt) (vSl := cLen)
    hSn hSs hSl (by omega) (by omega) (by omega) hma
  intro mg hmg; apply bb_add_vi; dsimp only
  have ⟨hStk', hDist', hNd'⟩ := bb_nc_stk_push_ok (uIdx := u.toNat) (off := off)
    (cSt := cSt) (newPu := newPu) hoff hSnL hSsL hSlL hNaFit hb56 hSpFit hs56
    hCLenPos hCLenLe hCStLe hCOk hStk hDist hNd
  exact hJ (na + 1) (sp + 1) (snWs.set sp.toNat na) (ssWs.set sp.toNat cSt)
    (slWs.set sp.toNat cLen) (nWs.set (8 * u.toNat + off) na) mg
    (by omega) (by omega) (by omega) (by omega)
    (by simp [hSnL]) (by simp [hSsL]) (by simp [hSlL]) (by simp [hNL])
    hStk' hDist' hNd' hmg

private def bbNcStkInv (sh : VkPolyShellModel) (workPtr bspPtr fp sn ss sl nPtr : BitVec 64)
    (sCap bCap pu na sp : Nat) (wHdr fpWs bHdr : List (BitVec 64))
    (restW R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ snWs ssWs slWs nWs,
    snWs.length = sCap ∧ ssWs.length = sCap ∧ slWs.length = sCap ∧ nWs.length = 8 * bCap ∧
    (∀ k, k < sp →
      (snWs.getD k 0#64).toNat < na ∧
      1 ≤ (slWs.getD k 0#64).toNat ∧ (slWs.getD k 0#64).toNat ≤ sh.hdr.nFaces ∧
      (ssWs.getD k 0#64).toNat + (slWs.getD k 0#64).toNat ≤ pu ∧
      ∀ j, j < (slWs.getD k 0#64).toNat →
        (fpWs.getD ((ssWs.getD k 0#64).toNat + j) 0#64).toNat < sh.faces.length) ∧
    (∀ k1 k2, k1 < k2 → k2 < sp → (snWs.getD k1 0#64).toNat ≠ (snWs.getD k2 0#64).toNat) ∧
    (∀ nd, nd < na → (∀ k, k < sp → (snWs.getD k 0#64).toNat ≠ nd) →
      (vkPolyDecBspNode nWs nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs nd).plane.Bounded) ∧
    bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs restW R ml

private def bbNcPartInv (sh : VkPolyShellModel) (workPtr bspPtr fp sn ss sl nPtr : BitVec 64)
    (pCap pu len nl pl : Nat) (wHdr fpWs snWs ssWs slWs bHdr nWs : List (BitVec 64))
    (restW R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ fpWsP, fpWsP.length = pCap ∧
    (∀ idx, idx < pu → fpWsP.getD idx 0#64 = fpWs.getD idx 0#64) ∧
    (∀ idx, idx < nl → (fpWsP.getD (pu + idx) 0#64).toNat < sh.faces.length) ∧
    (∀ idx, idx < pl → (fpWsP.getD (pu + len + idx) 0#64).toNat < sh.faces.length) ∧
    bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWsP snWs ssWs slWs bHdr nWs restW R ml

private theorem bb_nc_orient_neg {p0 p1 p2 p3 : Int}
    (hB : Plane3D.Bounded ⟨-p0, -p1, -p2, -p3⟩) :
    Plane3D.Bounded ⟨((0 : BitVec 64) - BitVec.ofInt 64 p0).toInt,
      ((0 : BitVec 64) - BitVec.ofInt 64 p1).toInt,
      ((0 : BitVec 64) - BitVec.ofInt 64 p2).toInt,
      ((0 : BitVec 64) - BitVec.ofInt 64 p3).toInt⟩ := by
  rcases hB with ⟨a1, a2, b1, b2, c1, c2, d1, d2, hNz⟩
  unfold bsp3dCoordBound at a1 a2 b1 b2 c1 c2; unfold bsp3dPlaneDBound at d1 d2
  dsimp only at a1 a2 b1 b2 c1 c2 d1 d2
  rw [bb_sub_neg (by omega) (by omega), bb_sub_neg (by omega) (by omega),
    bb_sub_neg (by omega) (by omega), bb_sub_neg (by omega) (by omega)]
  exact ⟨a1, a2, b1, b2, c1, c2, d1, d2, hNz⟩

private theorem bb_nc_ndOk_u {snWs nWs : List (BitVec 64)}
    {bCap : Nat} {uBv pa pb pc pd nAlloc sp : BitVec 64}
    (hNWsL : nWs.length = 8 * bCap) (huLt : uBv.toNat < nAlloc.toNat) (hNaLe : nAlloc.toNat ≤ bCap)
    (hSpPos : 0 < sp.toNat) (hSp1N : (sp - (1 : BitVec 64)).toNat = sp.toNat - 1)
    (huEq : snWs.getD (sp.toNat - 1) 0#64 = uBv)
    (hPlB : Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩)
    (hNdOk : ∀ nd, nd < nAlloc.toNat → (∀ k, k < sp.toNat → (snWs.getD k 0#64).toNat ≠ nd) →
      (vkPolyDecBspNode nWs nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs nd).plane.Bounded) :
    let nWsU := (((((nWs.set (8 * uBv.toNat) pa).set (8 * uBv.toNat + 1) pb).set
      (8 * uBv.toNat + 2) pc).set (8 * uBv.toNat + 3) pd).set
      (8 * uBv.toNat + 4) 0#64).set (8 * uBv.toNat + 5) 0#64
    ∀ nd, nd < nAlloc.toNat →
      (∀ k, k < (sp - (1 : BitVec 64)).toNat → (snWs.getD k 0#64).toNat ≠ nd) →
      (vkPolyDecBspNode nWsU nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWsU nd).plane.Bounded := by
  dsimp only
  have ⟨hDecU0, hDecUPl, hDecUOth⟩ := bb_decBspNode_set6 nWs uBv.toNat pa pb pc pd 0#64 0#64
    (by omega)
  intro nd hnd hAll
  by_cases heq : nd = uBv.toNat
  · subst heq; exact ⟨hDecU0, by rw [hDecUPl]; exact hPlB⟩
  · have ⟨h1, h2⟩ := hDecUOth nd heq; rw [h1, h2]
    exact hNdOk nd hnd fun k hk => by
      by_cases hk1 : k < sp.toNat - 1
      · exact hAll k (by omega)
      · have hke : k = sp.toNat - 1 := by omega
        subst hke; rw [huEq]; exact fun h => heq h.symm

private theorem bb_nc_part_set_pos {sh : VkPolyShellModel} {fpWs fpWsN : List (BitVec 64)}
    {pCap nl : Nat} {poolUsed lenBv posLen ofBv : BitVec 64}
    (hFpNL : fpWsN.length = pCap)
    (hPosStN : (poolUsed + lenBv).toNat = poolUsed.toNat + lenBv.toNat)
    (hPoolFit : poolUsed.toNat + 2 * lenBv.toNat ≤ pCap) (hp56 : pCap < 2 ^ 56)
    (hPlLt : posLen.toNat < lenBv.toNat) (hOfLt : ofBv.toNat < sh.faces.length)
    (hPref : ∀ idx, idx < poolUsed.toNat → fpWsN.getD idx 0#64 = fpWs.getD idx 0#64)
    (hNeg : ∀ idx, idx < nl → (fpWsN.getD (poolUsed.toNat + idx) 0#64).toNat < sh.faces.length)
    (hNlLe : nl ≤ lenBv.toNat)
    (hPos : ∀ idx, idx < posLen.toNat →
      (fpWsN.getD (poolUsed.toNat + lenBv.toNat + idx) 0#64).toNat < sh.faces.length) :
    let fpWs' := fpWsN.set (poolUsed + lenBv + posLen).toNat ofBv
    fpWs'.length = pCap ∧
    (∀ idx, idx < poolUsed.toNat → fpWs'.getD idx 0#64 = fpWs.getD idx 0#64) ∧
    (∀ idx, idx < nl → (fpWs'.getD (poolUsed.toNat + idx) 0#64).toNat < sh.faces.length) ∧
    (∀ idx, idx < (posLen + 1).toNat →
      (fpWs'.getD (poolUsed.toNat + lenBv.toNat + idx) 0#64).toNat < sh.faces.length) := by
  have hDstN : (poolUsed + lenBv + posLen).toNat =
      poolUsed.toNat + lenBv.toNat + posLen.toNat := by
    rw [vkPoly_bv64_add_toNat (by rw [hPosStN]; omega), hPosStN]
  have hIncP := vkPoly_bv64_add1_toNat (x := posLen) (by omega)
  refine ⟨by simp [hFpNL],
    fun idx hidx => by rw [bb_getD_set_ne (by omega)]; exact hPref idx hidx,
    fun idx hidx => by rw [bb_getD_set_ne (by omega)]; exact hNeg idx hidx, fun idx hidx => ?_⟩
  rw [hIncP] at hidx; by_cases heq : idx = posLen.toNat
  · subst heq; rw [hDstN, bb_getD_set_eq (by omega)]; exact hOfLt
  · rw [bb_getD_set_ne (by omega)]; exact hPos idx (by omega)

private theorem bb_nc_part_set_neg {sh : VkPolyShellModel} {fpWs fpWsP : List (BitVec 64)}
    {pCap pl : Nat} {poolUsed lenBv negLen ofBv : BitVec 64}
    (hFpPL : fpWsP.length = pCap)
    (hPoolFit : poolUsed.toNat + 2 * lenBv.toNat ≤ pCap) (hp56 : pCap < 2 ^ 56)
    (hNlLt : negLen.toNat < lenBv.toNat) (hOfLt : ofBv.toNat < sh.faces.length)
    (hPref : ∀ idx, idx < poolUsed.toNat → fpWsP.getD idx 0#64 = fpWs.getD idx 0#64)
    (hNeg : ∀ idx, idx < negLen.toNat →
      (fpWsP.getD (poolUsed.toNat + idx) 0#64).toNat < sh.faces.length)
    (hPos : ∀ idx, idx < pl →
      (fpWsP.getD (poolUsed.toNat + lenBv.toNat + idx) 0#64).toNat < sh.faces.length) :
    let fpWs' := fpWsP.set (poolUsed + negLen).toNat ofBv
    fpWs'.length = pCap ∧
    (∀ idx, idx < poolUsed.toNat → fpWs'.getD idx 0#64 = fpWs.getD idx 0#64) ∧
    (∀ idx, idx < (negLen + 1).toNat →
      (fpWs'.getD (poolUsed.toNat + idx) 0#64).toNat < sh.faces.length) ∧
    (∀ idx, idx < pl →
      (fpWs'.getD (poolUsed.toNat + lenBv.toNat + idx) 0#64).toNat < sh.faces.length) := by
  have hDstN : (poolUsed + negLen).toNat = poolUsed.toNat + negLen.toNat :=
    vkPoly_bv64_add_toNat (by omega)
  have hIncN := vkPoly_bv64_add1_toNat (x := negLen) (by omega)
  refine ⟨by simp [hFpPL],
    fun idx hidx => by rw [bb_getD_set_ne (by omega)]; exact hPref idx hidx, fun idx hidx => ?_,
    fun idx hidx => by rw [bb_getD_set_ne (by omega)]; exact hPos idx hidx⟩
  rw [hIncN] at hidx; by_cases heq : idx = negLen.toNat
  · subst heq; rw [hDstN, bb_getD_set_eq (by omega)]; exact hOfLt
  · rw [bb_getD_set_ne (by omega)]; exact hNeg idx (by omega)

private def bbNcPatchInv (workPtr bspPtr fp sn ss sl nPtr : BitVec 64)
    (bCap nAlloc : Nat) (wHdr fpWs snWs ssWs slWs bHdr : List (BitVec 64))
    (restW R : Mem 64 → Prop) (ml : Mem 64) : Prop :=
  ∃ nWs3, nWs3.length = 8 * bCap ∧
    (∀ nd, nd < nAlloc →
      (vkPolyDecBspNode nWs3 nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs3 nd).plane.Bounded) ∧
    bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr nWs3 restW R ml

public theorem brep_vk_bsp_build_nonconvex_wp (Γ : Env)
    (hPick : Γ.Has "brep_vk_bsp_pick_split" brepVkBspPickSplitSpec)
    (hMask : Γ.Has "brep_vk_face_side_mask" brepVkFaceSideMaskSpec) :
    ∀ xs m Q X, brepVkBspBuildNonconvexSpec xs m Q X →
      Func.wp Γ brep_vk_bsp_build_nonconvex.body xs m Q X := by
  dsimp only [brep_vk_bsp_build_nonconvex]
  rintro ⟨hdrPtr, bufsPtr, workPtr, bspPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, pCap, sCap, epCap, elCap, rCap, hCap, tCap, bCap, initNodes, R,
      hPwf, hm0, hRoR, hQ⟩
  have hShWf := hPwf.1; have hnfLen := hShWf.2.2.1; have hnsLen := hShWf.2.1
  have hnfGe1 : 1 ≤ sh.hdr.nFaces := hShWf.2.2.2.2.2.2.2.2.2.1
  have hnfMax : sh.hdr.nFaces ≤ 65536 := hShWf.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨fp, sn, ss, sl, ep, el, ev, eo, nPtr, tmpWs, fpWs0, snWs0, ssWs0, slWs0, nWs0, pad0,
    hp56, hs56, hep56, hel56, hb56, hInitLe, hPad64, hTmpL, hFpL0, hSnL0, hSsL0, hSlL0, hNWsL0,
    hmFlat0⟩ := bb_nc_unpack hm0
  let wHdr := [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
    ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap] ++ tmpWs
  let restW := VkPolyWordsBuf ep (2 * epCap) ⋆ VkPolyWordsBuf el (2 * elCap) ⋆
    VkPolyWordsBuf ev epCap ⋆ VkPolyEarOutSlots eo rCap hCap tCap
  let bHdr0 := [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 initNodes.length, BitVec.ofNat 64 pad0]
  have hRoM0 := bb_nc_shellRo hRoR hmFlat0
  rcases hRoM0 with ⟨_, _, _, _, _, hHdrRo0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  rcases hHdrRo0 with ⟨_, _, _, _, _, _, _, _, _, _, lnf0, _, _, _, _, _⟩
  have hFail5 : ∀ fpWs snWs ssWs slWs nWs ml,
      fpWs.length = pCap → snWs.length = sCap → ssWs.length = sCap → slWs.length = sCap →
      nWs.length = 8 * bCap →
      bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs ssWs slWs bHdr0 nWs restW R ml →
      Q (5#64, ()) ml := fun fpWs snWs ssWs slWs nWs ml h1 h2 h3 h4 h5 hm =>
    hQ 5#64 ((List.range initNodes.length).map (vkPolyDecBspNode nWs)) ml (Or.inr rfl)
      (bb_nc_pack hp56 hs56 hep56 hel56 hTmpL h1 h2 h3 h4 hb56 hInitLe hPad64 h5 hm)
      (fun h => by cases h)
  -- Entry capacity checks
  dsimp only [Func.wp, brep_vk_bsp_build_nonconvex_body]
  apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 lnf0
  apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 1 rfl hmFlat0); apply vkPoly_wp_let
  dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5 _ _ _ _ _ _ hFpL0 hSnL0 hSsL0 hSlL0 hNWsL0 hmFlat0)
  intro hcPCap; apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 5 rfl hmFlat0)
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5 _ _ _ _ _ _ hFpL0 hSnL0 hSsL0 hSlL0 hNWsL0 hmFlat0)
  intro hcSCap; apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lbh 1 rfl hmFlat0)
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5 _ _ _ _ _ _ hFpL0 hSnL0 hSsL0 hSlL0 hNWsL0 hmFlat0)
  intro hcBCap
  have hPCapGe : sh.hdr.nFaces ≤ pCap := by
    have := vkPoly_ult_false hcPCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hSCapGe1 : 1 ≤ sCap := by
    cases Nat.eq_zero_or_pos sCap with
    | inl hz => exact absurd (by rw [hz]; rfl) (vkPoly_eq_false hcSCap) | inr hp => omega
  have hBCapGe3 : 3 ≤ bCap := by
    have := vkPoly_ult_false hcBCap
    rw [vkPoly_bv64_ofNat_toNat (by omega), show (3 : BitVec 64).toNat = 3 from rfl] at this; omega
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.hdr.nFaces ∧ ∃ fpWs, fpWs.length = pCap ∧
      (∀ k, k < i.toNat → (fpWs.getD k 0#64).toNat < sh.faces.length) ∧
      bbNcMem workPtr bspPtr fp sn ss sl nPtr wHdr fpWs snWs0 ssWs0 slWs0 bHdr0 nWs0 restW R ml)
    (μ := fun (i, ()) => sh.hdr.nFaces - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, fpWs0, hFpL0, fun _ h => False.elim (Nat.not_lt_zero _ h), hmFlat0⟩
  rename_i ml ih1 hiLe1 fpWs1 hFpL1 hFpB1 hm1
  constructor
  · intro hcILt; dsimp only [Arg.val] at hcILt
    have hiLt : i.toNat < sh.hdr.nFaces := by
      have := vkPoly_ult_true hcILt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have ⟨hSt, hmSt⟩ := vkPoly_stFlat i i (by omega) (bb_nc_to_fp hm1)
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    refine ⟨_, by simpa using bb_nc_lwh 0 rfl hm1, hSt, ?_⟩
    apply ih1 (i + 1, ()) _ (bb_inc_dec hiLt (by omega)); dsimp only
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ⟨bb_inc_le hiLt (by omega), fpWs1.set i.toNat i, by simp [hFpL1], fun k hk => ?_,
      bb_nc_of_fp hmSt⟩
    rw [hInc] at hk; by_cases heq : k = i.toNat
    · subst heq; rw [bb_getD_set_eq (by omega)]; omega
    · rw [bb_getD_set_ne heq]; exact hFpB1 k (by omega)
  intro hcIGe; dsimp only [Arg.val] at hcIGe
  have hiEq1 : i.toNat = sh.hdr.nFaces := by
    have := vkPoly_ult_false hcIGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 2 rfl hm1); apply bb_sext32_0
  dsimp only; apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
  apply bb_wp_stFlat_imm (i := 0#64) (v := 0#64) (by simp [hSnL0]; omega) (bb_nc_to_sn hm1)
  intro _ hmSn1; have hm1a := bb_nc_of_sn hmSn1
  apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 3 rfl hm1a); apply bb_sext32_0
  dsimp only; apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
  apply bb_wp_stFlat_imm (i := 0#64) (v := 0#64) (by simp [hSsL0]; omega) (bb_nc_to_ss hm1a)
  intro _ hmSs1; have hm1b := bb_nc_of_ss hmSs1
  apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 4 rfl hm1b); apply bb_sext32_0
  dsimp only; apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
  apply bb_wp_stFlat (i := 0#64) (v := BitVec.ofNat 64 sh.hdr.nFaces) (by simp [hSlL0]; omega)
    (bb_nc_to_sl hm1b)
  intro _ hmSl1; have hm1c := bb_nc_of_sl hmSl1
  floop_inv
    (inv := fun (poolUsed, nAlloc, sp, ()) ml2 =>
      poolUsed.toNat ≤ pCap ∧ 1 ≤ nAlloc.toNat ∧ nAlloc.toNat ≤ bCap ∧ sp.toNat ≤ sCap ∧
      ∃ fpWs, fpWs.length = pCap ∧
        bbNcStkInv sh workPtr bspPtr fp sn ss sl nPtr sCap bCap poolUsed.toNat nAlloc.toNat
          sp.toNat wHdr fpWs bHdr0 restW R ml2)
    (μ := fun (_, nAlloc, sp, ()) => 2 * (bCap - nAlloc.toNat) + sp.toNat)
  · fjump
    refine ⟨by rw [vkPoly_bv64_ofNat_toNat (by omega)]; exact hPCapGe,
      by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
      by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
      by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
      fpWs1, hFpL1, snWs0.set 0 0#64, ssWs0.set 0 0#64,
      slWs0.set 0 (BitVec.ofNat 64 sh.hdr.nFaces), nWs0,
      by simp [hSnL0], by simp [hSsL0], by simp [hSlL0], hNWsL0,
      fun k hk => ?_, fun _ _ _ h2 => by rw [show (1 : BitVec 64).toNat = 1 from rfl] at h2; omega,
      fun nd hnd hAll => ?_, hm1c⟩
    · rw [show (1 : BitVec 64).toNat = 1 from rfl] at hk; have hk0 : k = 0 := by omega
      subst hk0
      rw [bb_getD_set_eq (by omega), bb_getD_set_eq (by omega), bb_getD_set_eq (by omega),
        show (0#64 : BitVec 64).toNat = 0 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
        vkPoly_bv64_ofNat_toNat (by omega)]
      exact ⟨by omega, by omega, by omega, by omega, fun j hj => by simpa using hFpB1 j (by omega)⟩
    · rw [show (1 : BitVec 64).toNat = 1 from rfl] at hnd; have h0 : nd = 0 := by omega
      subst h0
      have hA := hAll 0 (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)
      rw [bb_getD_set_eq (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at hA
      exact absurd rfl hA
  rename_i ml2 ihMain hPuLe hNaGe1 hNaLe hSpLe fpWs hFpL hStkInv2
  rcases hStkInv2 with ⟨snWs, ssWs, slWs, nWs, hSnL, hSsL, hSlL, hNWsL,
    hStkOk, hStkDist, hNdOk, hm2⟩
  constructor
  · intro hcSpPos
    dsimp only [Arg.val] at hcSpPos
    have hSpPos : 0 < sp.toNat := by
      have := vkPoly_ugt_true hcSpPos; rw [show (0 : BitVec 64).toNat = 0 from rfl] at this
      exact this
    have hSp1N : (sp - (1 : BitVec 64)).toNat = sp.toNat - 1 := by
      rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega),
        show (1 : BitVec 64).toNat = 1 from rfl]
    have hStkTop := hStkOk (sp.toNat - 1) (by omega)
    generalize huEq : snWs.getD (sp.toNat - 1) 0#64 = uBv at hStkTop
    generalize hstEq : ssWs.getD (sp.toNat - 1) 0#64 = stBv at hStkTop
    generalize hlenEq : slWs.getD (sp.toNat - 1) 0#64 = lenBv at hStkTop
    rcases hStkTop with ⟨huLt, hLenGe1, hLenLeNf, hStLenLePu, hSliceOk⟩
    have hLsn : loadVal ml2 i64 (sn + (sp - 1) * 8#64) = some uBv := by
      rw [vkPoly_bv64_mul_stride sn (sp - 1) 8 (by decide), hSp1N, ← huEq]
      exact bb_load_arr (sp.toNat - 1) (by omega) (bb_nc_to_sn hm2)
    have hLss : loadVal ml2 i64 (ss + (sp - 1) * 8#64) = some stBv := by
      rw [vkPoly_bv64_mul_stride ss (sp - 1) 8 (by decide), hSp1N, ← hstEq]
      exact bb_load_arr (sp.toNat - 1) (by omega) (bb_nc_to_ss hm2)
    have hLsl : loadVal ml2 i64 (sl + (sp - 1) * 8#64) = some lenBv := by
      rw [vkPoly_bv64_mul_stride sl (sp - 1) 8 (by decide), hSp1N, ← hlenEq]
      exact bb_load_arr (sp.toNat - 1) (by omega) (bb_nc_to_sl hm2)
    have hRoM2 := bb_nc_shellRo hRoR hm2
    have hPoolRo : VkPolyU64RoArrayAt fp (fpWs.map BitVec.toNat) ml2 :=
      bb_u64Ro_of_array64 hFpL (by omega) (bb_nc_to_fp hm2)
    apply bb_sub_vi; dsimp only
    apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 2 rfl hm2)
    apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only; apply vkPoly_wp_load64 hLsn
    apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 3 rfl hm2)
    apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only; apply vkPoly_wp_load64 hLss
    apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 4 rfl hm2)
    apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only; apply vkPoly_wp_load64 hLsl
    apply vkPoly_wp_load64 (by simpa using bb_nc_lwh 0 rfl hm2)
    apply wp_call_of_spec; apply hPick; dsimp only [vals, Arg.val]
    refine ⟨hdrPtr, sh, caps, fpWs.map BitVec.toNat, hRoM2, hPwf, hPoolRo, hLenGe1,
      by rw [List.length_map, hFpL]; omega, fun k hk => ?_, fun bestIdx hBestLt => ?_⟩
    · have hiL : stBv.toNat + k < fpWs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hiL),
        Option.getD_some, List.getElem_map]
      have h0 := hSliceOk k hk
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some] at h0
    have hPfIdxN : (stBv + bestIdx).toNat = stBv.toNat + bestIdx.toNat :=
      vkPoly_bv64_add_toNat (by omega)
    let pfBv := fpWs.getD (stBv.toNat + bestIdx.toNat) 0#64
    have hPfLt : pfBv.toNat < sh.faces.length := hSliceOk bestIdx.toNat hBestLt
    have hLpf : loadVal ml2 i64 (fp + (stBv + bestIdx) * 8#64) = some pfBv := by
      rw [vkPoly_bv64_mul_stride fp (stBv + bestIdx) 8 (by decide), hPfIdxN]
      exact bb_load_arr (stBv.toNat + bestIdx.toNat) (by omega) (bb_nc_to_fp hm2)
    have ⟨hSidLt, _, hBddNeg, hBddPos⟩ := bb_surf_plane_bdd hPwf hPfLt
    rcases hRoM2 with ⟨_, sPtr2, fPtr2, _, _, _, _, _, _, _, _,
      _, _, lsP2, _, lfP2, _, _, _, _, _, _, _, _, _, _, _, hSRo2, hFRo2, _, _⟩
    have ⟨sid64, _, _, _, lsid, _, _, _⟩ := hFRo2 pfBv.toNat hPfLt
    have ⟨_, p0I, p1I, p2I, p3I, oriI, _, _, _, lp0, lp1, lp2, lp3, lori, _, _⟩ :=
      hSRo2 (sh.faces[pfBv.toNat]'hPfLt).surfId hSidLt
    have hSBase : sPtr2 + BitVec.ofNat 64 (sh.faces[pfBv.toNat]'hPfLt).surfId * 64#64 =
        sPtr2 + BitVec.ofNat 64 (64 * (sh.faces[pfBv.toNat]'hPfLt).surfId) := by
      rw [vkPoly_bv64_mul_stride sPtr2 _ 64 (by decide), vkPoly_bv64_ofNat_toNat sid64]
    apply vkPoly_wp_load64 (by simpa using bb_nc_lwh 0 rfl hm2)
    apply bb_add_vv; dsimp only; apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
    apply vkPoly_wp_load64 hLpf
    rw [← hSBase] at lp0 lp1 lp2 lp3 lori
    apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 lsP2; apply bb_add_vi; dsimp only
    apply vkPoly_wp_load64 lfP2; apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal ml2 i64 (fPtr2 + pfBv * 32#64) = _
      rw [vkPoly_bv64_mul_stride fPtr2 pfBv 32 (by decide)]; exact lsid)
    apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
    apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 lp0
    apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 lp1
    apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 lp2
    apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 lp3
    apply wp_join_group (ts := [i64, i64, i64, i64])
      (P := fun (pa, pb, pc, pd, ()) ml' => ml2 = ml' ∧
        Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩)
    · rintro _Jpl ⟨pa, pb, pc, pd, ⟨⟩⟩ ml' ⟨rfl, hPlB⟩
      simp only [Blocks.get]
      apply bb_mul_iv; dsimp only; apply bb_add_vv; dsimp only
      apply bb_add_vi; dsimp only; apply vkPoly_wp_load64 (bb_nc_lwh 1 rfl hm2)
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz; · (intro _; exact hFail5 _ _ _ _ _ _ hFpL hSnL hSsL hSlL hNWsL hm2)
      intro hcPoolFit
      have h2LenN : ((2 : BitVec 64) * lenBv).toNat = 2 * lenBv.toNat := by
        rw [vkPoly_bv64_mul_toNat (by rw [show (2 : BitVec 64).toNat = 2 from rfl]; omega)]; rfl
      have hPu2LenN : (poolUsed + (2 : BitVec 64) * lenBv).toNat =
          poolUsed.toNat + 2 * lenBv.toNat := by
        rw [vkPoly_bv64_add_toNat (by rw [h2LenN]; omega), h2LenN]
      have hPoolFit : poolUsed.toNat + 2 * lenBv.toNat ≤ pCap := by
        have := vkPoly_ugt_false hcPoolFit
        rw [hPu2LenN, vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
      have hPosStN : (poolUsed + lenBv).toNat = poolUsed.toNat + lenBv.toNat :=
        vkPoly_bv64_add_toNat (by omega)
      apply bb_add_vv; dsimp only
      -- Partition loop `while (oi < len)`
      floop_inv
        (inv := fun (negLen, posLen, oi, ()) mlP =>
          oi.toNat ≤ lenBv.toNat ∧ negLen.toNat ≤ oi.toNat ∧ posLen.toNat ≤ oi.toNat ∧
          bbNcPartInv sh workPtr bspPtr fp sn ss sl nPtr pCap poolUsed.toNat lenBv.toNat
            negLen.toNat posLen.toNat wHdr fpWs snWs ssWs slWs bHdr0 nWs restW R mlP)
        (μ := fun (_, _, oi, ()) => lenBv.toNat - oi.toNat)
      · fjump
        exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fpWs, hFpL,
          fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h),
          fun _ h => False.elim (Nat.not_lt_zero _ h), hm2⟩
      rename_i mlP ihO hoiLe hNlLe hPlLe hPartP
      rcases hPartP with ⟨fpWsP, hFpPL, hFpPref, hNegOk, hPosOk, hmP⟩
      constructor
      · intro hcOiLt
        dsimp only [Arg.val] at hcOiLt
        have hoiLt : oi.toNat < lenBv.toNat := vkPoly_ult_true hcOiLt
        apply wp_join_group (ts := [i64, i64])
          (P := fun (nl', pl', ()) mlP' =>
            nl'.toNat ≤ oi.toNat + 1 ∧ pl'.toNat ≤ oi.toNat + 1 ∧
            bbNcPartInv sh workPtr bspPtr fp sn ss sl nPtr pCap poolUsed.toNat lenBv.toNat
              nl'.toNat pl'.toNat wHdr fpWs snWs ssWs slWs bHdr0 nWs restW R mlP')
        · rintro _Jo ⟨nl', pl', ⟨⟩⟩ mlP' ⟨hnl', hpl', hPartQ⟩
          simp only [Blocks.get]; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          apply ihO (nl', pl', oi + 1, ()) mlP' (bb_inc_dec hoiLt (by omega)); dsimp only
          have hInc := vkPoly_bv64_add1_toNat (x := oi) (by omega)
          exact ⟨bb_inc_le hoiLt (by omega), by omega, by omega, hPartQ⟩
        · intro Jo hJo
          apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          apply bb_jnz_e (fun _ => by
            dsimp only [wp]
            exact hJo (negLen, posLen, ()) mlP
              ⟨by omega, by omega, fpWsP, hFpPL, hFpPref, hNegOk, hPosOk, hmP⟩)
          intro _
          have hOfIdxN : (stBv + oi).toNat = stBv.toNat + oi.toNat :=
            vkPoly_bv64_add_toNat (by omega)
          let ofBv := fpWsP.getD (stBv.toNat + oi.toNat) 0#64
          have hOfLt : ofBv.toNat < sh.faces.length := by
            dsimp only [ofBv]; rw [hFpPref (stBv.toNat + oi.toNat) (by omega)]
            exact hSliceOk oi.toNat hoiLt
          have hLof : loadVal mlP i64 (fp + (stBv + oi) * 8#64) = some ofBv := by
            rw [vkPoly_bv64_mul_stride fp (stBv + oi) 8 (by decide), hOfIdxN]
            exact bb_load_arr (stBv.toNat + oi.toNat) (by omega) (bb_nc_to_fp hmP)
          apply vkPoly_wp_load64 (by simpa using bb_nc_lwh 0 rfl hmP)
          apply bb_add_vv; dsimp only; apply bb_mul_vi; dsimp only; apply bb_add_vv; dsimp only
          apply vkPoly_wp_load64 hLof
          apply wp_call_of_spec; apply hMask; dsimp only [vals, Arg.val]
          refine ⟨hdrPtr, sh, caps, bb_nc_shellRo hRoR hmP, hShWf, hPwf.2.2.1, hOfLt, hPlB,
            fun msk _ _ => ?_⟩
          apply wp_join_group (ts := [i64])
            (P := fun (nl1, ()) mlN =>
              nl1.toNat ≤ oi.toNat + 1 ∧
              bbNcPartInv sh workPtr bspPtr fp sn ss sl nPtr pCap poolUsed.toNat lenBv.toNat
                nl1.toNat posLen.toNat wHdr fpWs snWs ssWs slWs bHdr0 nWs restW R mlN)
          · rintro _Jn ⟨nl1, ⟨⟩⟩ mlN ⟨hnl1, fpWsN, hFpNL, hPrefN, hNegN, hPosN, hmN⟩
            simp only [Blocks.get]; intro Jp ⟨hJp, _⟩
            apply bb_and_vi; dsimp only; apply vkPoly_wp_let
            dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            refine ⟨fun _ => ?_, fun _ => hJp _ mlN (hJo (nl1, posLen, ()) mlN
              ⟨hnl1, by omega, fpWsN, hFpNL, hPrefN, hNegN, hPosN, hmN⟩)⟩
            have hDstN : (poolUsed + lenBv + posLen).toNat =
                poolUsed.toNat + lenBv.toNat + posLen.toNat := by
              rw [vkPoly_bv64_add_toNat (by rw [hPosStN]; omega), hPosStN]
            have ⟨hStP, hmP2⟩ := vkPoly_stFlat (poolUsed + lenBv + posLen) ofBv
              (by omega) (bb_nc_to_fp hmN)
            have ⟨hPL', hPref', hNeg', hPos'⟩ := bb_nc_part_set_pos hFpNL hPosStN hPoolFit hp56
              (by omega) hOfLt hPrefN hNegN (by omega) hPosN
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            exact ⟨_, by simpa using bb_nc_lwh 0 rfl hmN, hStP,
              hJp _ _ (hJo (nl1, posLen + 1, ()) _ ⟨hnl1, bb_inc_le (by omega) (by omega),
                _, hPL', hPref', hNeg', hPos', bb_nc_of_fp hmP2⟩)⟩
          · intro Jn hJn
            apply bb_and_vi; dsimp only; apply vkPoly_wp_let
            dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            apply bb_jnz_e (fun _ => by
              dsimp only [wp]
              exact hJn (negLen, ()) mlP ⟨by omega, fpWsP, hFpPL, hFpPref, hNegOk, hPosOk, hmP⟩)
            intro _
            have hDstN : (poolUsed + negLen).toNat = poolUsed.toNat + negLen.toNat :=
              vkPoly_bv64_add_toNat (by omega)
            have ⟨hStN, hmN1⟩ := vkPoly_stFlat (poolUsed + negLen) ofBv
              (by omega) (bb_nc_to_fp hmP)
            have ⟨hPL', hPref', hNeg', hPos'⟩ := bb_nc_part_set_neg hFpPL hPoolFit hp56
              (by omega) hOfLt hFpPref hNegOk hPosOk
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            exact ⟨_, by simpa using bb_nc_lwh 0 rfl hmP, hStN,
              hJn _ _ ⟨bb_inc_le (by omega) (by omega),
                _, hPL', hPref', hNeg', hPos', bb_nc_of_fp hmN1⟩⟩
      intro hcOiGe; dsimp only [Arg.val] at hcOiGe
      have hoiEq : oi.toNat = lenBv.toNat := by have := vkPoly_ult_false hcOiGe; omega
      have hNewPuN : (poolUsed + lenBv + posLen).toNat =
          poolUsed.toNat + lenBv.toNat + posLen.toNat := by
        rw [vkPoly_bv64_add_toNat (by rw [hPosStN]; omega), hPosStN]
      apply bb_add_vv; dsimp only
      apply bb_wp_stNode6 (u := uBv) (pa := pa) (pb := pb) (pc := pc) (pd := pd)
        (isLeaf := 0#64) (solid := 0#64) hNWsL (by omega) rfl hmP
      intro mlU hmU
      let nWsU := (((((nWs.set (8 * uBv.toNat) pa).set (8 * uBv.toNat + 1) pb).set
        (8 * uBv.toNat + 2) pc).set (8 * uBv.toNat + 3) pd).set
        (8 * uBv.toNat + 4) 0#64).set (8 * uBv.toNat + 5) 0#64
      have hNWsUL : nWsU.length = 8 * bCap := by simp [nWsU, hNWsL]
      have hNdOkU := bb_nc_ndOk_u hNWsL huLt hNaLe hSpPos hSp1N huEq hPlB hNdOk
      -- Join 1 (neg child) & Join 2 (pos child)
      apply wp_join_group (ts := [i64, i64])
        (P := fun (na1, sp2, ()) ml1 =>
          nAlloc.toNat ≤ na1.toNat ∧ na1.toNat ≤ bCap ∧ sp2.toNat ≤ sCap ∧
          2 * (bCap - na1.toNat) + sp2.toNat < 2 * (bCap - nAlloc.toNat) + sp.toNat ∧
          bbNcStkInv sh workPtr bspPtr fp sn ss sl nPtr sCap bCap
            (poolUsed + lenBv + posLen).toNat na1.toNat sp2.toNat wHdr fpWsP bHdr0 restW R ml1)
      · rintro _J1 ⟨na1, sp2, ⟨⟩⟩ ml1
          ⟨hnaGe, hna1Le, hsp2Le, hMeas1, snWs1, ssWs1, slWs1, nWs1, hSn1L, hSs1L, hSl1L, hN1L,
            hStk1, hDist1, hNd1, hm1'⟩
        simp only [Blocks.get]
        apply wp_join_group (ts := [i64, i64])
          (P := fun (na2, sp3, ()) ml2' =>
            na2.toNat ≤ bCap ∧ sp3.toNat ≤ sCap ∧ 1 ≤ na2.toNat ∧
            2 * (bCap - na2.toNat) + sp3.toNat < 2 * (bCap - nAlloc.toNat) + sp.toNat ∧
            bbNcStkInv sh workPtr bspPtr fp sn ss sl nPtr sCap bCap
              (poolUsed + lenBv + posLen).toNat na2.toNat sp3.toNat wHdr fpWsP bHdr0 restW R ml2')
        · rintro _J2 ⟨na2, sp3, ⟨⟩⟩ ml2' ⟨hna2Le, hsp3Le, hna2Ge1, hMeas2, hStkInv2'⟩
          simp only [Blocks.get]
          exact ihMain (poolUsed + lenBv + posLen, na2, sp3, ()) ml2' hMeas2
            ⟨by rw [hNewPuN]; omega, hna2Ge1, hna2Le, hsp3Le, fpWsP, hFpPL, hStkInv2'⟩
        · intro J2 hJ2
          exact bb_wp_push_child (off := 7) (sentinel := 0xFFFFFFFFFFFFFFFE#64)
            (cSt := poolUsed + lenBv) (cLen := posLen) (newPu := (poolUsed + lenBv + posLen).toNat)
            (Or.inr rfl) hb56 hs56 rfl rfl rfl rfl rfl rfl hFpPL hSn1L hSs1L hSl1L hN1L
            (by omega) hna1Le hsp2Le (by omega) (by rw [hPosStN, hNewPuN]; omega)
            (fun j hj => by rw [hPosStN]; exact hPosOk j hj) hStk1 hDist1 hNd1 hm1'
            (hFail5 _ _ _ _ _ _ hFpPL hSn1L hSs1L hSl1L hN1L hm1')
            (fun na2 sp3 sn2 ss2 sl2 n2 m2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
              hJ2 (na2, sp3, ()) m2 ⟨h2, h3, by omega, by omega,
                sn2, ss2, sl2, n2, h5, h6, h7, h8, h9, h10, h11, h12⟩)
      · intro J1 hJ1
        exact bb_wp_push_child (off := 6) (sentinel := 0xFFFFFFFFFFFFFFFF#64)
          (cSt := poolUsed) (cLen := negLen) (newPu := (poolUsed + lenBv + posLen).toNat)
          (Or.inl rfl) hb56 hs56 rfl rfl rfl rfl rfl rfl hFpPL hSnL hSsL hSlL hNWsUL
          (by omega) hNaLe (by omega) (by omega) (by rw [hNewPuN]; omega) hNegOk
          (fun k hk => by
            have ⟨a, b, c, d, e⟩ := hStkOk k (by omega)
            exact ⟨a, b, c, by rw [hNewPuN]; omega, fun j hj => by
              rw [hFpPref _ (by omega)]; exact e j hj⟩)
          (fun k1 k2 h1 h2 => hStkDist k1 k2 h1 (by omega)) hNdOkU hmU
          (hFail5 _ _ _ _ _ _ hFpPL hSnL hSsL hSlL hNWsUL hmU)
          (fun na1 sp2 sn1 ss1 sl1 n1 m1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
            hJ1 (na1, sp2, ()) m1 ⟨h1, h2, h3, by omega,
              sn1, ss1, sl1, n1, h5, h6, h7, h8, h9, h10, h11, h12⟩)
    · intro Jpl hJpl
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      refine ⟨_, lori, ⟨fun hcNeg => ?_, fun hcPos => ?_⟩⟩
      · have hNeg : (sh.surfs[(sh.faces[pfBv.toNat]'hPfLt).surfId]'hSidLt).orient < 0 := by
          simpa [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] using
            vkPoly_slt_true hcNeg
        exact hJpl _ ml2 ⟨rfl, bb_nc_orient_neg (hBddNeg hNeg)⟩
      · have hPos : 0 ≤ (sh.surfs[(sh.faces[pfBv.toNat]'hPfLt).surfId]'hSidLt).orient := by
          have h := vkPoly_slt_false hcPos
          rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at h
          exact h
        apply hJpl _ ml2 ⟨rfl, ?_⟩; dsimp only [Arg.val]
        rw [vkPoly_bv64_ofInt_toInt p0I, vkPoly_bv64_ofInt_toInt p1I,
          vkPoly_bv64_ofInt_toInt p2I, vkPoly_bv64_ofInt_toInt p3I]
        exact hBddPos hPos
  intro hcSpZ; dsimp only [Arg.val] at hcSpZ
  have hSpZ : sp.toNat = 0 := by
    have := vkPoly_ugt_false hcSpZ; rw [show (0 : BitVec 64).toNat = 0 from rfl] at this; omega
  have hAllNd : ∀ nd, nd < nAlloc.toNat →
      (vkPolyDecBspNode nWs nd).isLeaf = 0 ∧ (vkPolyDecBspNode nWs nd).plane.Bounded :=
    fun nd hnd => hNdOk nd hnd (fun _ hk => by omega)
  have hOutLfN : (nAlloc + (1 : BitVec 64)).toNat = nAlloc.toNat + 1 :=
    vkPoly_bv64_add1_toNat (x := nAlloc) (by omega)
  have hTotN : (nAlloc + (2 : BitVec 64)).toNat = nAlloc.toNat + 2 := by
    rw [vkPoly_bv64_add_toNat (by rw [show (2 : BitVec 64).toNat = 2 from rfl]; omega),
      show (2 : BitVec 64).toNat = 2 from rfl]
  apply bb_add_vi; dsimp only; apply bb_add_vi; dsimp only; apply bb_add_vi; dsimp only
  apply vkPoly_wp_load64 (bb_nc_lbh 1 rfl hm2); apply vkPoly_wp_let
  dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz; · (intro _; exact hFail5 _ _ _ _ _ _ hFpL hSnL hSsL hSlL hNWsL hm2)
  intro hcTotFit
  have hTotFit : nAlloc.toNat + 2 ≤ bCap := by
    have := vkPoly_ugt_false hcTotFit; rw [hTotN, vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  -- Loop 3: patch sentinels (words 6 & 7 only)
  floop_inv
    (inv := fun (i, ()) ml3 =>
      i.toNat ≤ nAlloc.toNat ∧
      bbNcPatchInv workPtr bspPtr fp sn ss sl nPtr bCap nAlloc.toNat
        wHdr fpWs snWs ssWs slWs bHdr0 restW R ml3)
    (μ := fun (i, ()) => nAlloc.toNat - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, nWs, hNWsL, hAllNd, hm2⟩
  rename_i ml3 ihP hiPLe hPInv3
  rcases hPInv3 with ⟨nWs3, hN3L, hNd3, hm3⟩
  constructor
  · intro hcILt; dsimp only [Arg.val] at hcILt
    have hiLt : i.toNat < nAlloc.toNat := vkPoly_ult_true hcILt
    apply wp_join_group (ts := [])
      (P := fun _ ml3a => bbNcPatchInv workPtr bspPtr fp sn ss sl nPtr bCap nAlloc.toNat
        wHdr fpWs snWs ssWs slWs bHdr0 restW R ml3a)
    · rintro _Jcn ⟨⟩ ml3a ⟨nWs3a, hN3aL, hNd3a, hm3a⟩
      simp only [Blocks.get]
      apply wp_join_group (ts := [])
        (P := fun _ ml3b => bbNcPatchInv workPtr bspPtr fp sn ss sl nPtr bCap nAlloc.toNat
          wHdr fpWs snWs ssWs slWs bHdr0 restW R ml3b)
      · rintro _Jcp ⟨⟩ ml3b hP3b
        simp only [Blocks.get]; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ihP (i + 1, ()) ml3b (bb_inc_dec hiLt (by omega)) ⟨bb_inc_le hiLt (by omega), hP3b⟩
      · intro Jcp hJcp
        exact bb_wp_patch_child (i := i) (off := 7) (Or.inr rfl) hN3aL (by omega) rfl hNd3a hm3a
          (fun nWs' m' h1 h2 h3 => hJcp () m' ⟨nWs', h1, h2, h3⟩)
    · intro Jcn hJcn
      exact bb_wp_patch_child (i := i) (off := 6) (Or.inl rfl) hN3L (by omega) rfl hNd3 hm3
        (fun nWs' m' h1 h2 h3 => hJcn () m' ⟨nWs', h1, h2, h3⟩)
  intro _
  apply bb_wp_stNode8_imm (bCap := bCap) (u := nAlloc) (v0 := 0#64) (v1 := 0#64) (v2 := 0#64)
    (v3 := 0#64) (v4 := 1#64) (v5 := 1#64) (v6 := 0#64) (v7 := 0#64)
    hN3L (by omega) rfl (bb_nc_to_bn hm3)
  intro _ hm4
  apply bb_wp_stNode8_imm (bCap := bCap) (u := nAlloc + 1) (v0 := 0#64) (v1 := 0#64) (v2 := 0#64)
    (v3 := 0#64) (v4 := 1#64) (v5 := 0#64) (v6 := 0#64) (v7 := 0#64)
    (by simp [hN3L]) (by rw [hOutLfN]; omega) rfl hm4
  intro _ hm5
  have ⟨hStCnt, hm6⟩ := vkPoly_stIdx 2 (nAlloc + 2) (by simp [bHdr0]) hm5
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  refine ⟨hStCnt, hQ 1#64 _ _ (Or.inl rfl) ?_ (fun _ => bb_nc_finish_ok hN3L hTotFit hb56 hNd3)⟩
  have hEqTot : nAlloc + 2 = BitVec.ofNat 64 (nAlloc.toNat + 2) := by
    apply BitVec.eq_of_toNat_eq; rw [hTotN, vkPoly_bv64_ofNat_toNat (by omega)]
  have hEqH : bHdr0.set 2 (nAlloc + 2) =
      [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 (nAlloc.toNat + 2), BitVec.ofNat 64 pad0] := by
    simp only [bHdr0, List.set, hEqTot]
  rw [hEqH] at hm6
  exact bb_nc_pack hp56 hs56 hep56 hel56 hTmpL hFpL hSnL hSsL hSlL hb56 hTotFit hPad64
    (by simp [hN3L]) (bb_nc_of_bn hm6)

#assert_std3 brep_vk_bsp_build_nonconvex_wp

end LeanQbe.T.Examples.BRep.Proofs
