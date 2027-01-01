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
# FrameCalc V2.10 Convex Half-Space Materializer Shell WP Proofs (`38`–`40`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
* `38`: `brep_vk_mat_collect_verts_wp`
* `39`: `brep_vk_mat_sort_face_wp`
* `40`: `brep_vk_materialize_hspaces_wp`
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

/-! ## 1. Stepping, Framing, & Cramer Feasibility Witness Helpers -/

private theorem ms_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ms_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem ms_sub_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ms_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem ms_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem ms_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ms_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem ms_sext32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : BitVec.signExtend 64 0#32 = 0#64 := by decide
  rw [heq]; exact h

private theorem ms_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem ms_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem ms_mul_stride (base idx stride : BitVec 64) :
    base + idx * stride = base + BitVec.ofNat 64 (stride.toNat * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem ms_array64_append (base : BitVec 64) (xs ys : List (BitVec 64)) :
    array64 base (xs ++ ys) =
      (array64 base xs ⋆ array64 (base + BitVec.ofNat 64 (8 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil => simp [array64, emp_sep]
  | cons x xs ih =>
    simp only [List.cons_append, array64, List.length_cons, ih]
    have hOff : base + 8 + BitVec.ofNat 64 (8 * xs.length) =
        base + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
      rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        show 8 * (xs.length + 1) = 8 + 8 * xs.length by omega,
        BitVec.ofNat_add, BitVec.add_assoc]
    rw [hOff, sep_assoc]

private theorem ms_wp_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont rs}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool (by simp))
      (Arg.var a, Arg.imm b, ())) fun c => Expr.jnz (Arg.var c.fst) eT eF) m :=
  ⟨hT, hF⟩

private theorem ms_wp_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont rs}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool (by simp))
      (Arg.var a, Arg.var b, ())) fun c => Expr.jnz (Arg.var c.fst) eT eF) m :=
  ⟨hT, hF⟩

private theorem ms_load_arr {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (idx : Nat) (hi : idx < ws.length) (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some (ws.getD idx 0#64) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact vkPoly_load_arr_idx idx hi hm

private theorem ms_cramer_homPt_bounds {p1 p2 p3 : Plane3D}
    (h1 : VkPolyHspaceBounded p1) (h2 : VkPolyHspaceBounded p2) (h3 : VkPolyHspaceBounded p3) :
    let hp := vkPolyCramerHomPt p1 p2 p3;
    -(2 ^ 68 : Int) ≤ hp.x ∧ hp.x ≤ 2 ^ 68 ∧
    -(2 ^ 68 : Int) ≤ hp.y ∧ hp.y ≤ 2 ^ 68 ∧
    -(2 ^ 68 : Int) ≤ hp.z ∧ hp.z ≤ 2 ^ 68 ∧
    hp.w ≤ 2 ^ 52 := by
  rcases h1 with ⟨a1a, a1b, b1a, b1b, c1a, c1b, _, d1a, d1b⟩
  rcases h2 with ⟨a2a, a2b, b2a, b2b, c2a, c2b, _, d2a, d2b⟩
  rcases h3 with ⟨a3a, a3b, b3a, b3b, c3a, c3b, _, d3a, d3b⟩
  unfold vkPolyHspaceNBound at a1a a1b b1a b1b c1a c1b a2a a2b b2a b2b c2a c2b
  unfold vkPolyHspaceNBound at a3a a3b b3a b3b c3a c3b
  unfold vkPolyHspaceDBound at d1a d1b d2a d2b d3a d3b
  have hM2 : ∀ p q : Int, -(65536 : Int) ≤ p → p ≤ 65536 → -(65536 : Int) ≤ q → q ≤ 65536 →
      -(2 ^ 32 : Int) ≤ p * q ∧ p * q ≤ 2 ^ 32 := fun p q _ _ _ _ => by
    have : p.natAbs * q.natAbs ≤ 65536 * 65536 := Nat.mul_le_mul (by omega) (by omega)
    have he := Int.natAbs_mul p q; omega
  have hMd : ∀ d p : Int, -(4294967296 : Int) ≤ d → d ≤ 4294967296 →
      -(65536 : Int) ≤ p → p ≤ 65536 → -(2 ^ 48 : Int) ≤ d * p ∧ d * p ≤ 2 ^ 48 :=
    fun d p _ _ _ _ => by
      have : d.natAbs * p.natAbs ≤ 4294967296 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      have he := Int.natAbs_mul d p; omega
  have hM3 : ∀ p m : Int, -(65536 : Int) ≤ p → p ≤ 65536 → -(2 ^ 49 : Int) ≤ m → m ≤ 2 ^ 49 →
      -(2 ^ 65 : Int) ≤ p * m ∧ p * m ≤ 2 ^ 65 := fun p m _ _ _ _ => by
    have : p.natAbs * m.natAbs ≤ 65536 * 2 ^ 49 := Nat.mul_le_mul (by omega) (by omega)
    have he := Int.natAbs_mul p m; omega
  have hM3d : ∀ d m : Int, -(4294967296 : Int) ≤ d → d ≤ 4294967296 →
      -(2 ^ 33 : Int) ≤ m → m ≤ 2 ^ 33 → -(2 ^ 65 : Int) ≤ d * m ∧ d * m ≤ 2 ^ 65 :=
    fun d m _ _ _ _ => by
      have : d.natAbs * m.natAbs ≤ 4294967296 * 2 ^ 33 := Nat.mul_le_mul (by omega) (by omega)
      have he := Int.natAbs_mul d m; omega
  have hM3n : ∀ p m : Int, -(65536 : Int) ≤ p → p ≤ 65536 → -(2 ^ 33 : Int) ≤ m → m ≤ 2 ^ 33 →
      -(2 ^ 49 : Int) ≤ p * m ∧ p * m ≤ 2 ^ 49 := fun p m _ _ _ _ => by
    have : p.natAbs * m.natAbs ≤ 65536 * 2 ^ 33 := Nat.mul_le_mul (by omega) (by omega)
    have he := Int.natAbs_mul p m; omega
  have hb2c3 := hM2 p2.b p3.c b2a b2b c3a c3b; have hb3c2 := hM2 p3.b p2.c b3a b3b c2a c2b
  have ha2c3 := hM2 p2.a p3.c a2a a2b c3a c3b; have ha3c2 := hM2 p3.a p2.c a3a a3b c2a c2b
  have ha2b3 := hM2 p2.a p3.b a2a a2b b3a b3b; have ha3b2 := hM2 p3.a p2.b a3a a3b b2a b2b
  have hd2c3 := hMd (-p2.d) p3.c (by omega) (by omega) c3a c3b
  have hd3c2 := hMd (-p3.d) p2.c (by omega) (by omega) c2a c2b
  have hd2b3 := hMd (-p2.d) p3.b (by omega) (by omega) b3a b3b
  have hd3b2 := hMd (-p3.d) p2.b (by omega) (by omega) b2a b2b
  have ha2d3 := hMd (-p3.d) p2.a (by omega) (by omega) a2a a2b
  have ha3d2 := hMd (-p2.d) p3.a (by omega) (by omega) a3a a3b
  have hDet1 := hM3n p1.a (p2.b * p3.c - p3.b * p2.c) a1a a1b (by omega) (by omega)
  have hDet2 := hM3n p1.b (p2.a * p3.c - p3.a * p2.c) b1a b1b (by omega) (by omega)
  have hDet3 := hM3n p1.c (p2.a * p3.b - p3.a * p2.b) c1a c1b (by omega) (by omega)
  have hNx1 := hM3d (-p1.d) (p2.b * p3.c - p3.b * p2.c) (by omega) (by omega) (by omega) (by omega)
  have hNx2 := hM3 p1.b ((-p2.d) * p3.c - (-p3.d) * p2.c) b1a b1b (by omega) (by omega)
  have hNx3 := hM3 p1.c ((-p2.d) * p3.b - (-p3.d) * p2.b) c1a c1b (by omega) (by omega)
  have hNy1 := hM3 p1.a ((-p2.d) * p3.c - (-p3.d) * p2.c) a1a a1b (by omega) (by omega)
  have hNy2 := hM3d (-p1.d) (p2.a * p3.c - p3.a * p2.c) (by omega) (by omega) (by omega) (by omega)
  have hNy3 := hM3 p1.c (p2.a * (-p3.d) - p3.a * (-p2.d)) c1a c1b
    (by rw [Int.mul_comm p2.a, Int.mul_comm p3.a]; omega)
    (by rw [Int.mul_comm p2.a, Int.mul_comm p3.a]; omega)
  have hNz1 := hM3 p1.a (p2.b * (-p3.d) - p3.b * (-p2.d)) a1a a1b
    (by rw [Int.mul_comm p2.b, Int.mul_comm p3.b]; omega)
    (by rw [Int.mul_comm p2.b, Int.mul_comm p3.b]; omega)
  have hNz2 := hM3 p1.b (p2.a * (-p3.d) - p3.a * (-p2.d)) b1a b1b
    (by rw [Int.mul_comm p2.a, Int.mul_comm p3.a]; omega)
    (by rw [Int.mul_comm p2.a, Int.mul_comm p3.a]; omega)
  have hNz3 := hM3d (-p1.d) (p2.a * p3.b - p3.a * p2.b) (by omega) (by omega) (by omega) (by omega)
  dsimp only; unfold vkPolyCramerHomPt vkPolyCramerDet vkPolyCramerNumX vkPolyCramerNumY
    vkPolyCramerNumZ; dsimp only
  split <;> dsimp only <;>
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem ms_cramer_wit_of_homEq {planes : List Plane3D} {v : VkPolyVertModel}
    {i j l : Nat} (hij : i < j) (hjl : j < l) (hl : l < planes.length)
    (hvWf : v.Wf)
    (hDet : vkPolyCramerDet (planes.getD i default) (planes.getD j default)
      (planes.getD l default) ≠ 0)
    (hEq : homPtEq v.toHomPt3
      (vkPolyCramerHomPt (planes.getD i default) (planes.getD j default)
        (planes.getD l default)) = true)
    (hWPos : 0 < (vkPolyCramerHomPt (planes.getD i default) (planes.getD j default)
      (planes.getD l default)).w)
    (hFeas : ∀ m, m < planes.length →
      evalHomPlaneInt (vkPolyCramerHomPt (planes.getD i default) (planes.getD j default)
        (planes.getD l default)) (vkPolyPlaneToHom (planes.getD m default)) ≤ 0) :
    VkPolyCramerVertWit planes v := by
  have hvwPos : 0 < v.w := by have := hvWf.2.2.2.2.2.2.1; omega
  refine ⟨hvwPos, ⟨i, j, l, hij, hjl, hl, hDet, hEq⟩, fun m hm => ?_⟩
  let pt := vkPolyCramerHomPt (planes.getD i default) (planes.getD j default)
    (planes.getD l default)
  have hFe := hFeas m hm
  unfold homPtEq VkPolyVertModel.toHomPt3 at hEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hEq
  rcases hEq with ⟨⟨hEx, hEy⟩, hEz⟩
  have hScale : evalHomPlaneInt v.toHomPt3 (vkPolyPlaneToHom (planes.getD m default)) * pt.w =
      evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD m default)) * v.w := by
    unfold evalHomPlaneInt VkPolyVertModel.toHomPt3 vkPolyPlaneToHom; dsimp only [pt]
    calc _ = (planes.getD m default).a * (v.x * pt.w) + (planes.getD m default).b * (v.y * pt.w) +
              (planes.getD m default).c * (v.z * pt.w) +
              (planes.getD m default).d * (v.w * pt.w) := by grind
      _ = (planes.getD m default).a * (pt.x * v.w) + (planes.getD m default).b * (pt.y * v.w) +
            (planes.getD m default).c * (pt.z * v.w) +
            (planes.getD m default).d * (pt.w * v.w) := by
            dsimp only [pt]; rw [hEx, hEy, hEz]; grind
      _ = _ := by grind
  have hLe0 : evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD m default)) * v.w ≤ 0 :=
    Int.mul_nonpos_of_nonpos_of_nonneg hFe (by omega)
  have hLe0' : evalHomPlaneInt v.toHomPt3 (vkPolyPlaneToHom (planes.getD m default)) * pt.w ≤ 0 :=
    by omega
  by_cases hPos : 0 < evalHomPlaneInt v.toHomPt3 (vkPolyPlaneToHom (planes.getD m default))
  · have hP : 0 < evalHomPlaneInt v.toHomPt3 (vkPolyPlaneToHom (planes.getD m default)) * pt.w :=
      Int.mul_pos hPos hWPos
    omega
  · omega

/-! ## 2. `39`: `brep_vk_mat_sort_face_wp` -/

private theorem ms_wp_carry_add {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {lo tl : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : ∀ c : BitVec 64, wp Γ Q X (k (c, ())) m) :
    wp Γ Q X (Expr.group (fun _J => Blocks.cons k Blocks.nil) fun J =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by simp))
        (Arg.var (lo + tl), Arg.var lo, ())) fun b =>
        Expr.jnz (Arg.var b.fst) (Expr.jump J.fst (Arg.imm 1#64, ()))
          (Expr.jump J.fst (Arg.imm 0#64, ()))) m := by
  intro J ⟨hJ, _⟩
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  exact ⟨fun _ => hJ _ m (h 1#64), fun _ => hJ _ m (h 0#64)⟩

public theorem brep_vk_mat_sort_face_wp (Γ : Env)
    (hProj : Γ.Has "brep_vk_proj_uv" brepVkProjUvSpec)
    (hMulHi : Γ.Has "brep_vk_mul128_hi" brepVkMul128HiSpec) :
    ∀ xs m Q X, brepVkMatSortFaceSpec xs m Q X →
      Func.wp Γ brep_vk_mat_sort_face.body xs m Q X := by
  dsimp only [brep_vk_mat_sort_face]
  rintro ⟨outBufsPtr, fvPtr, cBv, projBv, ⟨⟩⟩ m Q X
    ⟨vPtr, sPtr, fPtr, lPtr, hPtr, caps, nv, fvWs0, R,
      hcGe3, hcLe, hFvLen56, hNvLe, hVCap56, hFvOk0, hm0, hRoR, hQ⟩
  have hLvM : ∀ ws ml, (array64 fvPtr ws ⋆ R) ml →
      loadVal ml i64 outBufsPtr = some vPtr ∧
      ∀ i, i < nv → ∃ v : VkPolyVertModel,
        VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * i)) v ml := fun ws ml hm => by
    obtain ⟨m1, mR, hu, hdj, _, hRm⟩ := sep_iff.mp hm
    have hF : (Eq m1 ⋆ Eq mR) ml := sep_iff.mpr ⟨m1, mR, hu, hdj, rfl, rfl⟩
    have ⟨lvP, _, _, _, _, _, hV⟩ := hRoR mR hRm
    exact ⟨vkPoly_load_eq hF lvP, fun i hi => by
      obtain ⟨v, hv⟩ := hV i hi; exact ⟨v, vkPoly_vertRo_frame hF hv⟩⟩
  have ⟨lvP0, hV0⟩ := hLvM fvWs0 m hm0
  dsimp only [Func.wp, brep_vk_mat_sort_face_body]
  -- Loop 1: pivot search `si = 1 .. c - 1`
  floop_inv
    (inv := fun (piv, si, ()) ml =>
      m = ml ∧ piv.toNat < cBv.toNat ∧ si.toNat ≤ cBv.toNat)
    (μ := fun (_, si, ()) => cBv.toNat - si.toNat)
  · fjump
    exact ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega,
      by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega⟩
  rename_i ihPiv hPivLt hSiLe
  constructor
  · intro hcSiLt; dsimp only [Arg.val] at hcSiLt
    have hSiLt : si.toNat < cBv.toNat := vkPoly_ult_true hcSiLt
    let va := fvWs0.getD si.toNat 0#64; let vb := fvWs0.getD piv.toNat 0#64
    have hvaLt : va.toNat < nv := hFvOk0 si.toNat hSiLt
    have hvbLt : vb.toNat < nv := hFvOk0 piv.toNat hPivLt
    obtain ⟨vA, hVA⟩ := hV0 va.toNat hvaLt; obtain ⟨vB, hVB⟩ := hV0 vb.toNat hvbLt
    have hLva : loadVal m i64 (fvPtr + si * 8#64) = some va := by
      rw [vkPoly_bv64_mul_stride fvPtr si 8 (by decide)]; exact ms_load_arr si.toNat (by omega) hm0
    have hLvb : loadVal m i64 (fvPtr + piv * 8#64) = some vb := by
      rw [vkPoly_bv64_mul_stride fvPtr piv 8 (by decide)]
      exact ms_load_arr piv.toNat (by omega) hm0
    have hBa : vPtr + va * 32 = vPtr + BitVec.ofNat 64 (32 * va.toNat) :=
      ms_mul_stride vPtr va 32
    have hBb : vPtr + vb * 32 = vPtr + BitVec.ofNat 64 (32 * vb.toNat) :=
      ms_mul_stride vPtr vb 32
    apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply vkPoly_wp_load64 hLva
    apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply vkPoly_wp_load64 hLvb
    apply vkPoly_wp_load64 lvP0; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply ms_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (vPtr + va * 32 + 24#64) = _; rw [hBa]; exact hVA.2.2.2.2.2.2.2)
    apply vkPoly_wp_load64 lvP0; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply ms_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (vPtr + vb * 32 + 24#64) = _; rw [hBb]; exact hVB.2.2.2.2.2.2.2)
    apply vkPoly_wp_load64 lvP0; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
    refine ⟨vA, by rw [hBa]; exact hVA, ?_⟩
    apply ms_mul_vv; dsimp only
    apply vkPoly_wp_load64 lvP0; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
    refine ⟨vB, by rw [hBb]; exact hVB, ?_⟩
    apply ms_mul_vv; dsimp only; apply ms_sub_vv; dsimp only
    apply vkPoly_wp_load64 lvP0; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
    refine ⟨vA, by rw [hBa]; exact hVA, ?_⟩
    apply ms_mul_vv; dsimp only
    apply vkPoly_wp_load64 lvP0; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
    refine ⟨vB, by rw [hBb]; exact hVB, ?_⟩
    apply ms_mul_vv; dsimp only; apply ms_sub_vv; dsimp only
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    intro Jp ⟨hJp, _⟩
    have hGo : ∀ p : BitVec 64, p.toNat < cBv.toNat → Jp.1 (p, ()) m := fun p hp =>
      hJp _ m (by
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ihPiv (p, si + 1, ()) m (ms_inc_dec hSiLt (by omega))
          ⟨rfl, hp, ms_inc_le hSiLt (by omega)⟩)
    exact ⟨fun _ => hGo si hSiLt,
      fun _ => ⟨fun _ => ⟨fun _ => hGo si hSiLt, fun _ => hGo piv hPivLt⟩,
        fun _ => hGo piv hPivLt⟩⟩
  -- Swap `face_verts[0]` and `face_verts[piv]`
  intro _
  let v00 := fvWs0.getD 0 0#64; let vp0 := fvWs0.getD piv.toNat 0#64
  have hv00Lt : v00.toNat < nv := hFvOk0 0 (by omega)
  have hvp0Lt : vp0.toNat < nv := hFvOk0 piv.toNat hPivLt
  have hL0 : loadVal m i64 (fvPtr + 0#64 * 8#64) = some v00 := by
    have h := ms_load_arr 0 (by omega) hm0; simpa [v00] using h
  have hLp : loadVal m i64 (fvPtr + piv * 8#64) = some vp0 := by
    rw [vkPoly_bv64_mul_stride fvPtr piv 8 (by decide)]
    exact ms_load_arr piv.toNat (by omega) hm0
  have ⟨hSt0, hmS1⟩ := vkPoly_stFlat 0#64 vp0 (by simp; omega) hm0
  have ⟨hStP, hmS2⟩ := vkPoly_stFlat piv v00 (by simp; omega) hmS1
  let fvWs1 := (fvWs0.set 0 vp0).set piv.toNat v00
  have hFv1L : fvWs1.length = fvWs0.length := by simp [fvWs1]
  have hFv1Ok : ∀ i, i < cBv.toNat → (fvWs1.getD i 0#64).toNat < nv := fun i hi => by
    dsimp only [fvWs1]
    by_cases h1 : i = piv.toNat
    · subst h1; rw [vkPoly_getD_set_self _ (by simp; omega)]; exact hv00Lt
    · rw [vkPoly_getD_set_ne _ (Ne.symm h1)]
      by_cases h0 : i = 0
      · subst h0; rw [vkPoly_getD_set_self _ (by omega)]; exact hvp0Lt
      · rw [vkPoly_getD_set_ne _ (Ne.symm h0)]; exact hFvOk0 i hi
  have ⟨lvP1, hV1⟩ := hLvM fvWs1 _ hmS2
  let v0id := fvWs1.getD 0 0#64
  have hv0idLt : v0id.toNat < nv := hFv1Ok 0 (by omega)
  obtain ⟨v0M, hV0M⟩ := hV1 v0id.toNat hv0idLt
  have hLv0id : loadVal (storeMem (storeMem m i64 (fvPtr + 0#64 * 8#64) vp0) i64
      (fvPtr + piv * 8#64) v00) i64 (fvPtr + 0#64 * 8#64) = some v0id := by
    have h := ms_load_arr 0 (by simp; omega) hmS2; simpa [v0id] using h
  have hBv0 : vPtr + v0id * 32 = vPtr + BitVec.ofNat 64 (32 * v0id.toNat) :=
    ms_mul_stride vPtr v0id 32
  apply ms_sext32_0; dsimp only; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
  apply vkPoly_wp_load64 (by simpa using hL0)
  apply ms_sext32_0; dsimp only; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
  apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply vkPoly_wp_load64 hLp
  apply vkPoly_wp_store64 (by simpa using hSt0)
  apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply vkPoly_wp_store64 hStP
  apply ms_sext32_0; dsimp only; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
  apply vkPoly_wp_load64 (by simpa using hLv0id)
  apply vkPoly_wp_load64 lvP1; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
  apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
  refine ⟨v0M, by rw [hBv0]; exact hV0M, ?_⟩
  apply vkPoly_wp_load64 lvP1; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
  apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
  refine ⟨v0M, by rw [hBv0]; exact hV0M, ?_⟩
  apply vkPoly_wp_load64 lvP1; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
  apply ms_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal _ i64 (vPtr + v0id * 32 + 24#64) = _; rw [hBv0]; exact hV0M.2.2.2.2.2.2.2)
  -- Insertion sort loop `si = 2 .. c - 1`
  floop_inv
    (inv := fun (si2, ()) ml =>
      si2.toNat ≤ cBv.toNat ∧ ∃ fvWs, fvWs.length = fvWs0.length ∧ (array64 fvPtr fvWs ⋆ R) ml ∧
      ∀ i, i < cBv.toNat → (fvWs.getD i 0#64).toNat < nv)
    (μ := fun (si2, ()) => cBv.toNat - si2.toNat)
  · fjump
    exact ⟨by rw [show (2 : BitVec 64).toNat = 2 from rfl]; omega, fvWs1, hFv1L, hmS2, hFv1Ok⟩
  rename_i ml ihS hSi2Le fvWs hFvL hmS hFvOk
  constructor
  · intro hcSi2Lt; dsimp only [Arg.val] at hcSi2Lt
    have hSi2Lt : si2.toNat < cBv.toNat := vkPoly_ult_true hcSi2Lt
    have ⟨lvPS, hVS⟩ := hLvM fvWs ml hmS
    let key := fvWs.getD si2.toNat 0#64
    have hKeyLt : key.toNat < nv := hFvOk si2.toNat hSi2Lt
    obtain ⟨vK, hVK⟩ := hVS key.toNat hKeyLt
    have hLkey : loadVal ml i64 (fvPtr + si2 * 8#64) = some key := by
      rw [vkPoly_bv64_mul_stride fvPtr si2 8 (by decide)]
      exact ms_load_arr si2.toNat (by omega) hmS
    have hBk : vPtr + key * 32 = vPtr + BitVec.ofNat 64 (32 * key.toNat) :=
      ms_mul_stride vPtr key 32
    apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply vkPoly_wp_load64 hLkey
    apply vkPoly_wp_load64 lvPS; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply ms_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal ml i64 (vPtr + key * 32 + 24#64) = _; rw [hBk]; exact hVK.2.2.2.2.2.2.2)
    apply vkPoly_wp_load64 lvPS; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
    refine ⟨vK, by rw [hBk]; exact hVK, ?_⟩
    apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only; apply ms_sub_vv; dsimp only
    apply vkPoly_wp_load64 lvPS; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
    refine ⟨vK, by rw [hBk]; exact hVK, ?_⟩
    apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only; apply ms_sub_vv; dsimp only
    -- Inner shift loop `while (pos > 1 && mv != 0)`
    floop_inv
      (inv := fun (pos, mv, ()) mlI =>
        pos.toNat ≤ si2.toNat ∧ ∃ fvWsI, fvWsI.length = fvWs0.length ∧
        (array64 fvPtr fvWsI ⋆ R) mlI ∧ ∀ i, i < cBv.toNat → (fvWsI.getD i 0#64).toNat < nv)
      (μ := fun (pos, mv, ()) => pos.toNat + if mv = 0#64 then 0 else 1)
    · fjump; exact ⟨Nat.le_refl _, fvWs, hFvL, hmS, hFvOk⟩
    rename_i mlI ihI hPosLe fvWsI hFvIL hmI hFvIOk
    intro Jend ⟨hJend, _⟩
    have hEnd : Jend.1 () mlI := hJend () mlI (by
      have ⟨hStK, hmK⟩ := vkPoly_stFlat pos key (by omega) hmI
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      refine ⟨hStK, ihS (si2 + 1, ()) _ (ms_inc_dec hSi2Lt (by omega))
        ⟨ms_inc_le hSi2Lt (by omega), fvWsI.set pos.toNat key,
          by simp [hFvIL], hmK, fun i hi => ?_⟩⟩
      by_cases heq : i = pos.toNat
      · subst heq; rw [vkPoly_getD_set_self _ (by omega)]; exact hKeyLt
      · rw [vkPoly_getD_set_ne _ (Ne.symm heq)]; exact hFvIOk i hi)
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro hcPosGt1
      have hPosGt1 : 1 < pos.toNat := by
        have := vkPoly_ugt_true hcPosGt1; rw [show (1 : BitVec 64).toNat = 1 from rfl] at this
        exact this
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcMvNe0
        have hMvNe0 : mv ≠ 0#64 := vkPoly_ne_true hcMvNe0
        have hPos1N : (pos - (1 : BitVec 64)).toNat = pos.toNat - 1 := by
          rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega),
            show (1 : BitVec 64).toNat = 1 from rfl]
        have ⟨lvPI, hVI⟩ := hLvM fvWsI mlI hmI
        let pvId := fvWsI.getD (pos.toNat - 1) 0#64
        have hPvLt : pvId.toNat < nv := hFvIOk (pos.toNat - 1) (by omega)
        obtain ⟨vP, hVP⟩ := hVI pvId.toNat hPvLt
        have hLpv : loadVal mlI i64 (fvPtr + (pos - 1) * 8#64) = some pvId := by
          rw [vkPoly_bv64_mul_stride fvPtr (pos - 1) 8 (by decide), hPos1N]
          exact ms_load_arr (pos.toNat - 1) (by omega) hmI
        have hBp : vPtr + pvId * 32 = vPtr + BitVec.ofNat 64 (32 * pvId.toNat) :=
          ms_mul_stride vPtr pvId 32
        apply ms_sub_vi; dsimp only; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
        apply vkPoly_wp_load64 hLpv
        apply vkPoly_wp_load64 lvPI; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
        apply ms_add_vi; dsimp only
        apply vkPoly_wp_load64 (by
          change loadVal mlI i64 (vPtr + pvId * 32 + 24#64) = _
          rw [hBp]; exact hVP.2.2.2.2.2.2.2)
        apply vkPoly_wp_load64 lvPI; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
        apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
        refine ⟨vP, by rw [hBp]; exact hVP, ?_⟩
        apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only; apply ms_sub_vv; dsimp only
        apply vkPoly_wp_load64 lvPI; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
        apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
        refine ⟨vP, by rw [hBp]; exact hVP, ?_⟩
        apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only; apply ms_sub_vv; dsimp only
        apply ms_mul_vv; dsimp only
        apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
        apply ms_sub_iv; dsimp only; apply ms_mul_vv; dsimp only; apply ms_add_vv; dsimp only
        apply ms_wp_carry_add; intro cy
        apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
        apply ms_add_vv; dsimp only; apply ms_add_vv; dsimp only
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        intro Jm ⟨hJm, _⟩
        have hShift : wp Γ Q X
            (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pos, Arg.imm 8#64, ())) fun p0 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fvPtr, Arg.var p0.fst, ())) fun p1 =>
                Expr.store (t := i64) (Arg.var pvId) (Arg.var p1.fst)
                  (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var pos, Arg.imm 1#64, ())) fun p2 =>
                    Expr.jump Jm.1 (Arg.var p2.fst, Arg.var mv, ()))) mlI := by
          have ⟨hStPv, hmPv⟩ := vkPoly_stFlat pos pvId (by omega) hmI
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          refine ⟨hStPv, hJm _ _ (ihI (pos - 1, mv, ()) _ (by dsimp only; rw [hPos1N]; omega)
            ⟨by rw [hPos1N]; omega, fvWsI.set pos.toNat pvId,
              by simp [hFvIL], hmPv, fun i hi => ?_⟩)⟩
          by_cases heq : i = pos.toNat
          · subst heq; rw [vkPoly_getD_set_self _ (by omega)]; exact hPvLt
          · rw [vkPoly_getD_set_ne _ (Ne.symm heq)]; exact hFvIOk i hi
        have hStop : Jm.1 (pos, 0#64, ()) mlI :=
          hJm _ mlI (ihI (pos, 0#64, ()) mlI (by dsimp only; simp [hMvNe0])
            ⟨hPosLe, fvWsI, hFvIL, hmI, hFvIOk⟩)
        intro Jth ⟨hJth, _⟩
        exact ⟨fun _ => hJth () mlI hShift,
          fun _ => ⟨fun _ => ⟨fun _ => hJth () mlI hShift, fun _ => hStop⟩, fun _ => hStop⟩⟩
      intro _; exact hEnd
    intro _; exact hEnd
  intro _
  exact hQ fvWs ml hFvL hmS hFvOk

#assert_std3 brep_vk_mat_sort_face_wp

/-! ## 3. Shared Work-Arena, Plane-Ro, & Shell-Store Helpers for `38` & `40` -/

private theorem ms_planeRo_frame {A : Mem 64 → Prop} {mR m : Mem 64}
    {plPtr : BitVec 64} {planes : List Plane3D}
    (hm : (A ⋆ Eq mR) m) (h : VkPolyPlaneRoArrayAt plPtr planes mR) :
    VkPolyPlaneRoArrayAt plPtr planes m := by
  refine ⟨h.1, fun i hi => ?_⟩
  rcases h.2 i hi with ⟨a1, a2, a3, a4, l1, l2, l3, l4⟩
  exact ⟨a1, a2, a3, a4, vkPoly_load_eq hm l1, vkPoly_load_eq hm l2,
    vkPoly_load_eq hm l3, vkPoly_load_eq hm l4⟩

private theorem ms_cramerPt_to_ro {p : BitVec 64} {pt : HomPt3} {A : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyCramerPtAt p pt ⋆ A) m) : VkPolyCramerPtRoAt p pt m := by
  obtain ⟨m1, m2, hu, hdj, ⟨nx, ny, nz, pad, h1, h2, h3, h4, h5, h6, h7, h8, hArr⟩, _⟩ :=
    sep_iff.mp hm
  have hm0 : (array64 p [BitVec.ofNat 64 nx.lo, BitVec.ofInt 64 nx.hi, BitVec.ofNat 64 ny.lo,
      BitVec.ofInt 64 ny.hi, BitVec.ofNat 64 nz.lo, BitVec.ofInt 64 nz.hi,
      BitVec.ofInt 64 pt.w, BitVec.ofNat 64 pad] ⋆ Eq m2) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, rfl⟩
  refine ⟨nx, ny, nz, pad, h1, h2, h3, h4, h5, h6, h7, h8,
    vkPoly_load_arr_base (by simp) hm0, vkPoly_load_arr_idx 1 (by simp) hm0,
    vkPoly_load_arr_idx 2 (by simp) hm0, vkPoly_load_arr_idx 3 (by simp) hm0,
    vkPoly_load_arr_idx 4 (by simp) hm0, vkPoly_load_arr_idx 5 (by simp) hm0,
    vkPoly_load_arr_idx 6 (by simp) hm0, vkPoly_load_arr_idx 7 (by simp) hm0⟩

private theorem ms_cramerPt_weaken {p : BitVec 64} {pt : HomPt3} {A : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyCramerPtAt p pt ⋆ A) m) : (VkPolyWordsBuf p 8 ⋆ A) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hArr⟩, hA⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨_, rfl, hArr⟩, hA⟩

private theorem ms_vertAt_to_ro {p : BitVec 64} {v : VkPolyVertModel} {A : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkPolyVertAt p v ⋆ A) m) : VkPolyVertRoAt p v m := by
  obtain ⟨m1, m2, hu, hdj, ⟨h1, h2, h3, h4, hArr⟩, _⟩ := sep_iff.mp hm
  have hm0 : (array64 p [BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y, BitVec.ofInt 64 v.z,
      BitVec.ofInt 64 v.w] ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, rfl⟩
  exact ⟨h1, h2, h3, h4, vkPoly_load_arr_base (by simp) hm0,
    vkPoly_load_arr_idx 1 (by simp) hm0, vkPoly_load_arr_idx 2 (by simp) hm0,
    vkPoly_load_arr_idx 3 (by simp) hm0⟩

private theorem ms_vertAt_weaken {p : BitVec 64} {v : VkPolyVertModel} {A : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkPolyVertAt p v ⋆ A) m) : (VkPolyWordsBuf p 4 ⋆ A) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, _, _, hArr⟩, hA⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨_, rfl, hArr⟩, hA⟩

private theorem ms_vertRo_of_array64 {vPtr : BitVec 64} {vWs : List (BitVec 64)} {i : Nat}
    {A : Mem 64 → Prop} {m : Mem 64} (hi : 4 * i + 3 < vWs.length) (hm : (array64 vPtr vWs ⋆ A) m) :
    VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * i)) (vkPolyDecVert vWs i) m := by
  unfold vkPolyDecVert
  have hOff : ∀ r, r < 4 → vPtr + BitVec.ofNat 64 (8 * (4 * i + r)) =
      vPtr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * r) := fun r _ => by
    rw [show 8 * (4 * i + r) = 32 * i + 8 * r by omega, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
    vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.ofInt_toInt, show (32 * i : Nat) = 8 * (4 * i) by omega]
    exact ms_load_arr (4 * i) (by omega) hm
  · rw [BitVec.ofInt_toInt, ← hOff 1 (by omega)]; exact ms_load_arr (4 * i + 1) (by omega) hm
  · rw [BitVec.ofInt_toInt, ← hOff 2 (by omega)]; exact ms_load_arr (4 * i + 2) (by omega) hm
  · rw [BitVec.ofInt_toInt, ← hOff 3 (by omega)]; exact ms_load_arr (4 * i + 3) (by omega) hm

private theorem ms_work_split {workPtr : BitVec 64} {fvCap auxCap : Nat}
    {A : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ A) m) :
    ∃ (fvPtr auxPtr : BitVec 64),
      fvCap < 2 ^ 56 ∧ auxCap < 2 ^ 56 ∧
      (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ A) m := by
  obtain ⟨mW, mA, hu, hdj, ⟨fvPtr, auxPtr, tmpWs, h1, h2, hTL, hmW⟩, hAm⟩ := sep_iff.mp hm
  let hdr4 := [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap]
  have hTakeL : (tmpWs.take 8).length = 8 := by simp [hTL]
  have hDropL : (tmpWs.drop 8).length = 4 := by simp [hTL]
  have hEqT : tmpWs = tmpWs.take 8 ++ tmpWs.drop 8 := (List.take_append_drop 8 tmpWs).symm
  have hS1 : array64 workPtr (hdr4 ++ tmpWs) =
      (array64 workPtr hdr4 ⋆ array64 (workPtr + 32#64) (tmpWs.take 8) ⋆
       array64 (workPtr + 96#64) (tmpWs.drop 8)) := by
    have h1 : BitVec.ofNat 64 (8 * hdr4.length) = 32#64 := rfl
    have h2 : workPtr + 32#64 + BitVec.ofNat 64 (8 * (tmpWs.take 8).length) =
        workPtr + 96#64 := by rw [hTakeL, BitVec.add_assoc]; congr 1
    calc array64 workPtr (hdr4 ++ tmpWs)
        = array64 workPtr (hdr4 ++ (tmpWs.take 8 ++ tmpWs.drop 8)) := by rw [← hEqT]
      _ = _ := by rw [ms_array64_append, h1, ms_array64_append, h2, ← sep_assoc]
  rw [hS1] at hmW
  have hm0 : ((array64 (workPtr + 32#64) (tmpWs.take 8) ⋆
      (array64 (workPtr + 96#64) (tmpWs.drop 8) ⋆
       (array64 workPtr hdr4 ⋆ VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
        A))) ) m := by
    have h := sep_iff.mpr ⟨mW, mA, hu, hdj, hmW, hAm⟩; fperm h
  obtain ⟨m1, m23, hu1, hdj1, hCpt, h23⟩ := sep_iff.mp hm0
  obtain ⟨m2, m3, hu2, hdj2, hCand, h3⟩ := sep_iff.mp h23
  have hm1 : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      (array64 workPtr hdr4 ⋆ VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ A))) m :=
    sep_iff.mpr ⟨m1, m23, hu1, hdj1, ⟨tmpWs.take 8, hTakeL, hCpt⟩,
      sep_iff.mpr ⟨m2, m3, hu2, hdj2, ⟨tmpWs.drop 8, hDropL, hCand⟩, h3⟩⟩
  exact ⟨fvPtr, auxPtr, h1, h2, by fperm hm1⟩

private theorem ms_work_pack {workPtr fvPtr auxPtr : BitVec 64} {fvCap auxCap : Nat}
    {A : Mem 64 → Prop} {m : Mem 64} (h1 : fvCap < 2 ^ 56) (h2 : auxCap < 2 ^ 56)
    (hm : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
      VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ A) m) :
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ A) m := by
  have hm0 : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ A))) m := by fperm hm
  obtain ⟨m1, m23, hu1, hdj1, ⟨w8, h8, hA8⟩, h23⟩ := sep_iff.mp hm0
  obtain ⟨m2, m3, hu2, hdj2, ⟨w4, h4, hA4⟩, h3⟩ := sep_iff.mp h23
  let hdr4 := [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap]
  have hm1 : (((array64 workPtr hdr4 ⋆ array64 (workPtr + 32#64) w8 ⋆
      array64 (workPtr + 96#64) w4) ⋆ VkPolyWordsBuf fvPtr fvCap ⋆
      VkPolyWordsBuf auxPtr auxCap) ⋆ A) m := by
    have h := sep_iff.mpr ⟨m1, m23, hu1, hdj1, hA8, sep_iff.mpr ⟨m2, m3, hu2, hdj2, hA4, h3⟩⟩
    fperm h
  have hM : (array64 workPtr hdr4 ⋆ array64 (workPtr + 32#64) w8 ⋆
      array64 (workPtr + 96#64) w4) = array64 workPtr (hdr4 ++ (w8 ++ w4)) := by
    have h1 : BitVec.ofNat 64 (8 * hdr4.length) = 32#64 := rfl
    have h2 : workPtr + 32#64 + BitVec.ofNat 64 (8 * w8.length) = workPtr + 96#64 := by
      rw [h8, BitVec.add_assoc]; congr 1
    rw [ms_array64_append, h1, ms_array64_append, h2, ← sep_assoc]
  rw [hM] at hm1
  obtain ⟨mW, mA, huW, hdjW, hmW, hAm⟩ := sep_iff.mp hm1
  exact sep_iff.mpr ⟨mW, mA, huW, hdjW, ⟨fvPtr, auxPtr, w8 ++ w4, h1, h2, by simp [h8, h4], hmW⟩,
    hAm⟩

private theorem ms_u64_range_le {x : BitVec 64} {B : Nat} (hB : B ≤ 2 ^ 50)
    (h : (x + BitVec.ofNat 64 B).toNat ≤ 2 * B) : -(B : Int) ≤ x.toInt ∧ x.toInt ≤ B := by
  have hAdd := BitVec.toNat_add x (BitVec.ofNat 64 B)
  have hBN : (BitVec.ofNat 64 B).toNat = B := vkPoly_bv64_ofNat_toNat (by omega)
  rw [hBN] at hAdd; have hxLt := x.isLt
  have hToInt := BitVec.toInt_eq_toNat_cond (x := x)
  by_cases hc : x.toNat + B < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hc] at hAdd
    have hLt : 2 * x.toNat < 2 ^ 64 := by omega
    simp only [hLt, ↓reduceIte] at hToInt; omega
  · have hMod : (x.toNat + B) % 2 ^ 64 = x.toNat + B - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hMod] at hAdd
    have hGe : ¬ 2 * x.toNat < 2 ^ 64 := by omega
    simp only [hGe, ↓reduceIte] at hToInt; omega

private theorem ms_or3_ne0 {a b c : BitVec 64} (h : ((a ||| b) ||| c) ≠ 0#64) :
    a.toInt ≠ 0 ∨ b.toInt ≠ 0 ∨ c.toInt ≠ 0 := by
  by_cases ha : a.toInt = 0
  · by_cases hb : b.toInt = 0
    · by_cases hc : c.toInt = 0
      · exfalso
        have ea : a = 0#64 := BitVec.eq_of_toInt_eq ha
        have eb : b = 0#64 := BitVec.eq_of_toInt_eq hb
        have ec : c = 0#64 := BitVec.eq_of_toInt_eq hc
        subst ea; subst eb; subst ec; exact h rfl
      · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inl hb)
  · exact Or.inl ha

private theorem ms_wp_stSurf8 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {outBufsPtr sPtr nf pa pb pc pd mBv : BitVec 64} {sCap : Nat}
    {sWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : sWs.length = 8 * sCap) (hNf : nf.toNat < sCap)
    (hLs : ∀ ws m0, (array64 sPtr ws ⋆ R) m0 → loadVal m0 i64 (outBufsPtr + 16#64) = some sPtr)
    (hm : (array64 sPtr sWs ⋆ R) m)
    (hk : ∀ m',
      (array64 sPtr ((((((((sWs.set (8 * nf.toNat) 0#64).set (8 * nf.toNat + 1) pa).set
        (8 * nf.toNat + 2) pb).set (8 * nf.toNat + 3) pc).set (8 * nf.toNat + 4) pd).set
        (8 * nf.toNat + 5) 1#64).set (8 * nf.toNat + 6) 0#64).set (8 * nf.toNat + 7) mBv) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun sp0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 64#64, ())) fun q0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp0, Arg.var q0.fst, ())) fun a0 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var a0.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun sp1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 64#64, ())) fun q1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp1, Arg.var q1.fst, ())) fun a1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a1.fst, Arg.imm 8#64, ())) fun b1 =>
      Expr.store (t := i64) (Arg.var pa) (Arg.var b1.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun sp2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 64#64, ())) fun q2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp2, Arg.var q2.fst, ())) fun a2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a2.fst, Arg.imm 16#64, ())) fun b2 =>
      Expr.store (t := i64) (Arg.var pb) (Arg.var b2.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun sp3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 64#64, ())) fun q3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp3, Arg.var q3.fst, ())) fun a3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a3.fst, Arg.imm 24#64, ())) fun b3 =>
      Expr.store (t := i64) (Arg.var pc) (Arg.var b3.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun sp4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 64#64, ())) fun q4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp4, Arg.var q4.fst, ())) fun a4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a4.fst, Arg.imm 32#64, ())) fun b4 =>
      Expr.store (t := i64) (Arg.var pd) (Arg.var b4.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p5 =>
      Expr.load i64 (Arg.var p5.fst) fun sp5 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 64#64, ())) fun q5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp5, Arg.var q5.fst, ())) fun a5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a5.fst, Arg.imm 40#64, ())) fun b5 =>
      Expr.store (t := i64) (Arg.imm 1#64) (Arg.var b5.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p6 =>
      Expr.load i64 (Arg.var p6.fst) fun sp6 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 64#64, ())) fun q6 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp6, Arg.var q6.fst, ())) fun a6 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a6.fst, Arg.imm 48#64, ())) fun b6 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var b6.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 16#64, ())) fun p7 =>
      Expr.load i64 (Arg.var p7.fst) fun sp7 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 64#64, ())) fun q7 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sp7, Arg.var q7.fst, ())) fun a7 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a7.fst, Arg.imm 56#64, ())) fun b7 =>
      Expr.store (t := i64) (Arg.var mBv) (Arg.var b7.fst) k)))))))) m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 nf 8 0#64 (by decide) (by omega) hm
  have ⟨h2, hm2⟩ := vkPoly_stOff nf 8 1 pa (by decide) (by simp [hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff nf 8 2 pb (by decide) (by simp [hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff nf 8 3 pc (by decide) (by simp [hL]; omega) hm3
  have ⟨h5, hm5⟩ := vkPoly_stOff nf 8 4 pd (by decide) (by simp [hL]; omega) hm4
  have ⟨h6, hm6⟩ := vkPoly_stOff nf 8 5 1#64 (by decide) (by simp [hL]; omega) hm5
  have ⟨h7, hm7⟩ := vkPoly_stOff nf 8 6 0#64 (by decide) (by simp [hL]; omega) hm6
  have ⟨h8, hm8⟩ := vkPoly_stOff nf 8 7 mBv (by decide) (by simp [hL]; omega) hm7
  exact ⟨_, hLs _ _ hm, h1, _, hLs _ _ hm1, h2, _, hLs _ _ hm2, h3, _, hLs _ _ hm3, h4,
    _, hLs _ _ hm4, h5, _, hLs _ _ hm5, h6, _, hLs _ _ hm6, h7, _, hLs _ _ hm7, h8, hk _ hm8⟩

/-! ## 4. `38`: `brep_vk_mat_collect_verts_wp` -/

public theorem brep_vk_mat_collect_verts_wp (Γ : Env)
    (hCram : Γ.Has "brep_vk_cramer_triple" brepVkCramerTripleSpec)
    (hChk : Γ.Has "brep_vk_check_pt_in_hspaces" brepVkCheckPtInHspacesSpec)
    (hRed : Γ.Has "brep_vk_reduce_cramer_vert" brepVkReduceCramerVertSpec)
    (hEq : Γ.Has "brep_vk_hom_pt_eq" brepVkHomPtEqSpec) :
    ∀ xs m Q X, brepVkMatCollectVertsSpec xs m Q X →
      Func.wp Γ brep_vk_mat_collect_verts.body xs m Q X := by
  dsimp only [brep_vk_mat_collect_verts]
  rintro ⟨plPtr, kBv, workPtr, outBufsPtr, outHdrPtr, ⟨⟩⟩ m Q X
    ⟨planes, fvCap, auxCap, caps, R, hLen, hGe4, hLeMax, hPlBnd, hm0, hRoR, hQ⟩
  unfold vkPolyMaxHspaces at hLeMax
  have ⟨fvPtr, auxPtr, hFv56, hAux56, hmW⟩ := ms_work_split (by fperm hm0 :
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
     (VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R)) m)
  have hmW' : (VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆
      (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ R)) m := by fperm hmW
  obtain ⟨mO, mWR, huO, hdjO, ⟨sh0, vPtr, sPtr, fPtr, lPtr, hPtr, hWs0, vWs0, sWs0, fWs0,
    lWs0, heWs0, hVC, hSC, hFC, hLC, hHC, hhL0, hvL0, hsL0, hfL0, hlL0, hheL0, _, hmO⟩, hWR⟩ :=
    sep_iff.mp hmW'
  let ob := array64 outBufsPtr
    [vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap,
     fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap,
     hPtr, BitVec.ofNat 64 caps.heCap]
  let rStat := array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
    VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆ array64 outHdrPtr hWs0 ⋆
    array64 sPtr sWs0 ⋆ array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R
  have hmFlat : ((VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      array64 vPtr vWs0) ⋆ rStat) m := by
    have h := sep_iff.mpr ⟨mO, mWR, huO, hdjO, hmO, hWR⟩; fperm h
  obtain ⟨mDyn, mStat, huS, hdjS, hmDyn, hStat⟩ := sep_iff.mp hmFlat
  have hmSt0 : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
      array64 vPtr vWs0 ⋆ Eq mStat) m := by
    have h := sep_iff.mpr ⟨mDyn, mStat, huS, hdjS, hmDyn, rfl⟩; fperm h
  -- Extract read-only facts from `mStat` once
  have hStatOb : (ob ⋆ (array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr,
      BitVec.ofNat 64 auxCap] ⋆ VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
      array64 outHdrPtr hWs0 ⋆ array64 sPtr sWs0 ⋆ array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆
      array64 hPtr heWs0 ⋆ R)) mStat := by fperm hStat
  have lvP : loadVal mStat i64 outBufsPtr = some vPtr := vkPoly_load_arr_base (by simp) hStatOb
  have lvC : loadVal mStat i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) :=
    vkPoly_load_arr_idx 1 (by simp) hStatOb
  have hPlStat : VkPolyPlaneRoArrayAt plPtr planes mStat := by
    have hR : ((array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
        VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆ array64 outHdrPtr hWs0 ⋆
        array64 sPtr sWs0 ⋆ array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0) ⋆ R)
        mStat := by fperm hStat
    obtain ⟨m1, mR, hu1, hdj1, _, hRm⟩ := sep_iff.mp hR
    exact ms_planeRo_frame (sep_iff.mpr ⟨m1, mR, hu1, hdj1, rfl, rfl⟩) (hRoR mR hRm)
  -- Helper: pack `(cpt ⋆ cand ⋆ vWs ⋆ Eq mStat)` into `VkPolyMatWorkSlots ⋆ VkPolyShellOutAt ⋆ R`
  have hPack : ∀ vWs ml, vWs.length = 4 * caps.vCap →
      (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       array64 vPtr vWs ⋆ Eq mStat) ml →
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
       VkPolyShellOutAt outBufsPtr outHdrPtr caps
         (vkPolyDecShell hWs0 vWs sWs0 fWs0 lWs0 heWs0) ⋆ R) ml := fun vWs ml hvL hml => by
    have h1 := vkPoly_sep_eq_weaken hStat (by fperm hml :
      ((VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
        array64 vPtr vWs) ⋆ Eq mStat) ml)
    have h2 : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
        array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
        VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
        ((ob ⋆ array64 outHdrPtr hWs0 ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs0 ⋆
          array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0) ⋆ R)) ml := by fperm h1
    have h3 := ms_work_pack hFv56 hAux56 h2
    obtain ⟨mW', mOR, hu', hdj', hW', hOR⟩ := sep_iff.mp h3
    obtain ⟨mO', mR', hu2, hdj2, hO', hR'⟩ := sep_iff.mp hOR
    have hOut : VkPolyShellOutAt outBufsPtr outHdrPtr caps
        (vkPolyDecShell hWs0 vWs sWs0 fWs0 lWs0 heWs0) mO' :=
      ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs0, vWs, sWs0, fWs0, lWs0, heWs0,
        hVC, hSC, hFC, hLC, hHC, hhL0, hvL, hsL0, hfL0, hlL0, hheL0, rfl, hO'⟩
    have hFin : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
        (VkPolyShellOutAt outBufsPtr outHdrPtr caps
          (vkPolyDecShell hWs0 vWs sWs0 fWs0 lWs0 heWs0) ⋆ R)) ml :=
      sep_iff.mpr ⟨mW', mOR, hu', hdj', hW', sep_iff.mpr ⟨mO', mR', hu2, hdj2, hOut, hR'⟩⟩
    fperm hFin
  let vInv := fun (nv : BitVec 64) (ml : Mem 64) =>
    nv.toNat ≤ caps.vCap ∧
    ∃ vWs : List (BitVec 64), vWs.length = 4 * caps.vCap ∧
      (∀ idx, idx < nv.toNat → (vkPolyDecVert vWs idx).Wf ∧
        VkPolyCramerVertWit planes (vkPolyDecVert vWs idx)) ∧
      (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       array64 vPtr vWs ⋆ Eq mStat) ml
  dsimp only [Func.wp, brep_vk_mat_collect_verts_body]
  -- Outer loop `i < k`
  floop_inv (inv := fun (nvI, i, ()) mlI => i.toNat ≤ planes.length ∧ vInv nvI mlI)
    (μ := fun (_, i, ()) => planes.length - i.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, vWs0, hvL0,
      fun _ h => False.elim (Nat.not_lt_zero _ h), hmSt0⟩
  rename_i mlI ihI hiLe hNvILe vWsI hvLI hWitI hmI
  constructor
  · intro hcILt; dsimp only [Arg.val] at hcILt
    have hiLt : i.toNat < planes.length := by have := vkPoly_ult_true hcILt; omega
    have hi1N : (i + 1).toNat = i.toNat + 1 := vkPoly_bv64_add1_toNat (by omega)
    apply ms_add_vi; dsimp only
    -- Middle loop `j < k`
    floop_inv (inv := fun (nvJ, j, ()) mlJ =>
        i.toNat < j.toNat ∧ j.toNat ≤ planes.length ∧ vInv nvJ mlJ)
      (μ := fun (_, j, ()) => planes.length - j.toNat)
    · fjump; exact ⟨by omega, by omega, hNvILe, vWsI, hvLI, hWitI, hmI⟩
    rename_i mlJ ihJ hijLt hjLe hNvJLe vWsJ hvLJ hWitJ hmJ
    constructor
    · intro hcJLt; dsimp only [Arg.val] at hcJLt
      have hjLt : j.toNat < planes.length := by have := vkPoly_ult_true hcJLt; omega
      have hj1N : (j + 1).toNat = j.toNat + 1 := vkPoly_bv64_add1_toNat (by omega)
      apply ms_add_vi; dsimp only
      -- Inner loop `l < k`
      floop_inv (inv := fun (nvL, l, ()) mlL =>
          j.toNat < l.toNat ∧ l.toNat ≤ planes.length ∧ vInv nvL mlL)
        (μ := fun (_, l, ()) => planes.length - l.toNat)
      · fjump; exact ⟨by omega, by omega, hNvJLe, vWsJ, hvLJ, hWitJ, hmJ⟩
      rename_i mlL ihL hjlLt hlLe hNvLLe vWsL hvLL hWitL hmL
      constructor
      · intro hcLLt; dsimp only [Arg.val] at hcLLt
        have hlLt : l.toNat < planes.length := by have := vkPoly_ult_true hcLLt; omega
        have hl1N : (l + 1).toNat = l.toNat + 1 := vkPoly_bv64_add1_toNat (by omega)
        -- Join group for `if (cramer == 1) { ... }`
        intro Jc ⟨hJc, _⟩
        suffices hStepL : ∀ nv' ml', vInv nv' ml' → Jc.1 (nv', ()) ml' by
          apply ms_add_vi; dsimp only
          apply wp_call_of_spec; apply hCram; dsimp only [vals, Arg.val]
          have hmC0 : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆
              (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsL ⋆ Eq mStat)) mlL := by
            fperm hmL
          refine ⟨planes, VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsL ⋆ Eq mStat,
            by omega, by omega, hlLt,
            by rw [vkPoly_getD_eq planes (by omega)]; exact hPlBnd i.toNat (by omega),
            by rw [vkPoly_getD_eq planes (by omega)]; exact hPlBnd j.toNat (by omega),
            by rw [vkPoly_getD_eq planes hlLt]; exact hPlBnd l.toNat hlLt,
            hmC0, fun mR hRm => ms_planeRo_frame (by fperm hRm :
              ((VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsL) ⋆ Eq mStat) mR) hPlStat,
            fun rcC mC hRcC hDetIff hC1 hC3 => ?_⟩
          apply ms_wp_cmp_jnz
          · intro hcC1
            let ptC := vkPolyCramerHomPt (planes.getD i.toNat default)
              (planes.getD j.toNat default) (planes.getD l.toNat default)
            have hC1Eq : rcC = 1#64 := vkPoly_eq_true hcC1
            have hDetNe0 := hDetIff.mp hC1Eq
            have hmC1 := hC1 hC1Eq
            have hCptRo := ms_cramerPt_to_ro hmC1
            have hPlC : VkPolyPlaneRoArrayAt plPtr planes mC := ms_planeRo_frame
              (by fperm hmC1 : ((VkPolyCramerPtAt (workPtr + 32#64) ptC ⋆
                VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsL) ⋆ Eq mStat) mC) hPlStat
            have hBnd := ms_cramer_homPt_bounds
              (p1 := planes.getD i.toNat default) (p2 := planes.getD j.toNat default)
              (p3 := planes.getD l.toNat default)
              (by rw [vkPoly_getD_eq planes (by omega)]; exact hPlBnd i.toNat (by omega))
              (by rw [vkPoly_getD_eq planes (by omega)]; exact hPlBnd j.toNat (by omega))
              (by rw [vkPoly_getD_eq planes hlLt]; exact hPlBnd l.toNat hlLt)
            dsimp only at hBnd
            intro Jh ⟨hJh, _⟩
            have hStepH : ∀ nv' ml', vInv nv' ml' → Jh.1 (nv', ()) ml' :=
              fun nv' ml' h => hJh _ ml' (hStepL nv' ml' h)
            apply ms_add_vi; dsimp only
            apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val]
            refine ⟨planes, ptC, hPlC, hCptRo, hLen, hPlBnd,
              hBnd.1, hBnd.2.1, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2.1, hBnd.2.2.2.2.2.1,
              hBnd.2.2.2.2.2.2, fun rcH hRcH hFeasIff => ?_⟩
            apply ms_wp_cmp_jnz
            · intro hcH1
              have ⟨hwPos, hFeas⟩ := hFeasIff.mp (vkPoly_eq_true hcH1)
              apply ms_add_vi; dsimp only; apply ms_add_vi; dsimp only
              apply wp_call_of_spec; apply hRed; dsimp only [vals, Arg.val]
              have hmR0 : (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
                  (VkPolyCramerPtAt (workPtr + 32#64) ptC ⋆ array64 vPtr vWsL ⋆ Eq mStat)) mC := by
                fperm hmC1
              refine ⟨ptC, VkPolyCramerPtAt (workPtr + 32#64) ptC ⋆ array64 vPtr vWsL ⋆ Eq mStat,
                hBnd.1, hBnd.2.1, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2.1, hBnd.2.2.2.2.2.1,
                hBnd.2.2.2.2.2.2, hmR0,
                fun mR hRm => ms_cramerPt_to_ro (by fperm hRm :
                  (VkPolyCramerPtAt (workPtr + 32#64) ptC ⋆ (array64 vPtr vWsL ⋆ Eq mStat)) mR),
                fun rcR mR hRcR hR1 hRne1 => ?_⟩
              apply ms_wp_cmp_jnz
              · intro hcRne1
                have hNe1 : rcR ≠ 1#64 := vkPoly_ne_true hcRne1
                have hmRErr : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆
                    VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsL ⋆ Eq mStat) mR := by
                  have h := hRne1 hNe1
                  have h1 : (VkPolyCramerPtAt (workPtr + 32#64) ptC ⋆
                      (VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsL ⋆ Eq mStat)) mR := by
                    fperm h
                  have h2 := ms_cramerPt_weaken h1; fperm h2
                have hRcOr : rcR = 1#64 ∨ rcR = 3#64 ∨ rcR = 5#64 ∨ rcR = 6#64 := by
                  rcases hRcR with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr rfl))
                exact hQ rcR _ mR hRcOr (hPack vWsL mR hvLL hmRErr) (fun h => absurd h hNe1)
              intro hcR1
              obtain ⟨v, hvWf, _, hvHomEq, hmV⟩ := hR1 (vkPoly_ne_false hcR1)
              have hvWit := ms_cramer_wit_of_homEq (by omega) (by omega) hlLt hvWf hDetNe0
                hvHomEq hwPos hFeas
              have hmV' : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyVertAt (workPtr + 96#64) v ⋆
                  array64 vPtr vWsL ⋆ Eq mStat) mR := by
                have h1 : (VkPolyCramerPtAt (workPtr + 32#64) ptC ⋆
                    (VkPolyVertAt (workPtr + 96#64) v ⋆ array64 vPtr vWsL ⋆ Eq mStat)) mR := by
                  fperm hmV
                have h2 := ms_cramerPt_weaken h1; fperm h2
              have hCandRo := ms_vertAt_to_ro (by fperm hmV' :
                (VkPolyVertAt (workPtr + 96#64) v ⋆ (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆
                  array64 vPtr vWsL ⋆ Eq mStat)) mR)
              have hLvPR : loadVal mR i64 outBufsPtr = some vPtr := vkPoly_load_eq hmV' lvP
              have hLvCR : loadVal mR i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) :=
                vkPoly_load_eq hmV' lvC
              -- Dedup loop `while (vi < nvL && dup == 0)`
              floop_inv (inv := fun (dup, vi, ()) mlD => mR = mlD ∧ vi.toNat ≤ nvL.toNat)
                (μ := fun (_, vi, ()) => nvL.toNat - vi.toNat)
              · fjump; exact ⟨rfl, Nat.zero_le _⟩
              rename_i ihD hviLe
              intro Jex ⟨hJex, _⟩
              suffices hExit : Jex.1 () mR by
                apply ms_wp_cmp_vv_jnz
                · intro hcViLt
                  have hviLt : vi.toNat < nvL.toNat := vkPoly_ult_true hcViLt
                  apply ms_wp_cmp_jnz
                  · intro _
                    intro Jd ⟨hJd, _⟩
                    apply vkPoly_wp_load64 hLvPR; apply ms_mul_vi; dsimp only; apply ms_add_vv
                    dsimp only; apply ms_add_vi; dsimp only
                    apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val]
                    refine ⟨vkPolyDecVert vWsL vi.toNat, v, ?_, hCandRo, ?_⟩
                    · rw [ms_mul_stride]
                      exact ms_vertRo_of_array64 (by omega) (by fperm hmV' :
                        (array64 vPtr vWsL ⋆ (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆
                          VkPolyVertAt (workPtr + 96#64) v ⋆ Eq mStat)) mR)
                    have hGo : ∀ d' : BitVec 64, Jd.1 (d', ()) mR := fun d' =>
                      hJd _ mR (by
                        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                        exact ihD (d', vi + 1, ()) mR (ms_inc_dec hviLt (by omega))
                          ⟨rfl, ms_inc_le hviLt (by omega)⟩)
                    exact ⟨fun _ => hGo 1#64, fun _ => hGo dup⟩
                  · intro _; exact hExit
                · intro _; exact hExit
              apply hJex; dsimp only
              intro Jd0 ⟨hJd0, _⟩
              have hStepD : ∀ nv' ml', vInv nv' ml' → Jd0.1 (nv', ()) ml' :=
                fun nv' ml' h => hJd0 _ ml' (hStepH nv' ml' h)
              have hmW0 : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆
                  VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsL ⋆ Eq mStat) mR := by
                have h1 : (VkPolyVertAt (workPtr + 96#64) v ⋆
                    (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ array64 vPtr vWsL ⋆ Eq mStat)) mR := by
                  fperm hmV'
                have h2 := ms_vertAt_weaken h1; fperm h2
              apply ms_wp_cmp_jnz
              · intro _
                apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 hLvCR
                apply ms_wp_cmp_vv_jnz
                · intro _
                  exact hQ 5#64 _ mR (Or.inr (Or.inr (Or.inl rfl))) (hPack vWsL mR hvLL hmW0)
                    (fun h => by cases h)
                intro hcCapOk
                have hNvLtCap : nvL.toNat < caps.vCap := by
                  have := vkPoly_uge_false hcCapOk
                  rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
                rcases hCandRo with ⟨vxI, vyI, vzI, vwI, lcx, lcy, lcz, lcw⟩
                have hOf1 : workPtr + 96#64 + 8#64 = workPtr + 104#64 := by
                  rw [BitVec.add_assoc]; rfl
                have hOf2 : workPtr + 96#64 + 16#64 = workPtr + 112#64 := by
                  rw [BitVec.add_assoc]; rfl
                have hOf3 : workPtr + 96#64 + 24#64 = workPtr + 120#64 := by
                  rw [BitVec.add_assoc]; rfl
                rw [hOf1] at lcy; rw [hOf2] at lcz; rw [hOf3] at lcw
                have hmVArr : (array64 vPtr vWsL ⋆
                    (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyVertAt (workPtr + 96#64) v ⋆
                     Eq mStat)) mR := by fperm hmV'
                have ⟨hS0, hm1⟩ := vkPoly_st0 nvL 4 (BitVec.ofInt 64 v.x) (by decide)
                  (by omega) hmVArr
                have ⟨hS1, hm2⟩ := vkPoly_stOff nvL 4 1 (BitVec.ofInt 64 v.y) (by decide)
                  (by simp [hvLL]; omega) hm1
                have ⟨hS2, hm3⟩ := vkPoly_stOff nvL 4 2 (BitVec.ofInt 64 v.z) (by decide)
                  (by simp [hvLL]; omega) hm2
                have ⟨hS3, hm4⟩ := vkPoly_stOff nvL 4 3 (BitVec.ofInt 64 v.w) (by decide)
                  (by simp [hvLL]; omega) hm3
                have hLdS : ∀ {ws : List (BitVec 64)} {m0 : Mem 64},
                    (array64 vPtr ws ⋆ (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆
                      VkPolyVertAt (workPtr + 96#64) v ⋆ Eq mStat)) m0 →
                    loadVal m0 i64 outBufsPtr = some vPtr ∧
                    loadVal m0 i64 (workPtr + 104#64) = some (BitVec.ofInt 64 v.y) ∧
                    loadVal m0 i64 (workPtr + 112#64) = some (BitVec.ofInt 64 v.z) ∧
                    loadVal m0 i64 (workPtr + 120#64) = some (BitVec.ofInt 64 v.w) := by
                  intro ws m0 h0
                  have ⟨_, _, _, _, _, r1, r2, r3⟩ := ms_vertAt_to_ro (by fperm h0 :
                    (VkPolyVertAt (workPtr + 96#64) v ⋆
                      (array64 vPtr ws ⋆ VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ Eq mStat)) m0)
                  exact ⟨vkPoly_load_eq (by fperm h0 : ((array64 vPtr ws ⋆
                      VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyVertAt (workPtr + 96#64) v) ⋆
                      Eq mStat) m0) lvP,
                    by rwa [hOf1] at r1, by rwa [hOf2] at r2, by rwa [hOf3] at r3⟩
                dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
                refine ⟨_, hLvPR, _, lcx, hS0,
                  _, (hLdS hm1).1, _, (hLdS hm1).2.1, hS1,
                  _, (hLdS hm2).1, _, (hLdS hm2).2.2.1, hS2,
                  _, (hLdS hm3).1, _, (hLdS hm3).2.2.2, hS3, hStepD (nvL + 1) _ ?_⟩
                have hIncN := vkPoly_bv64_add1_toNat (x := nvL) (by omega)
                let vWsNew := (((vWsL.set (4 * nvL.toNat) (BitVec.ofInt 64 v.x)).set
                  (4 * nvL.toNat + 1) (BitVec.ofInt 64 v.y)).set
                  (4 * nvL.toNat + 2) (BitVec.ofInt 64 v.z)).set
                  (4 * nvL.toNat + 3) (BitVec.ofInt 64 v.w)
                refine ⟨by omega, vWsNew, by simp [vWsNew, hvLL], fun idx hidx => ?_, ?_⟩
                · have ⟨hCur, hOth⟩ := vkPoly_decVert_set4 vWsL (i := nvL.toNat) (by omega)
                    (BitVec.ofInt 64 v.x) (BitVec.ofInt 64 v.y)
                    (BitVec.ofInt 64 v.z) (BitVec.ofInt 64 v.w)
                  rw [hIncN] at hidx; by_cases heq : idx = nvL.toNat
                  · subst heq; dsimp only [vWsNew]
                    rw [hCur, vkPoly_bv64_ofInt_toInt vxI, vkPoly_bv64_ofInt_toInt vyI,
                      vkPoly_bv64_ofInt_toInt vzI, vkPoly_bv64_ofInt_toInt vwI]
                    exact ⟨hvWf, hvWit⟩
                  · dsimp only [vWsNew]; rw [hOth idx heq]; exact hWitL idx (by omega)
                · have h1 := ms_vertAt_weaken (by fperm hm4 :
                    (VkPolyVertAt (workPtr + 96#64) v ⋆
                      (array64 vPtr vWsNew ⋆ VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ Eq mStat)) _)
                  fperm h1
              · intro _; exact hStepD nvL mR ⟨hNvLLe, vWsL, hvLL, hWitL, hmW0⟩
            · intro hcHne1
              have hmW' : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆
                  VkPolyWordsBuf (workPtr + 96#64) 4 ⋆ array64 vPtr vWsL ⋆ Eq mStat) mC := by
                have h := ms_cramerPt_weaken hmC1; fperm h
              exact hStepH nvL mC ⟨hNvLLe, vWsL, hvLL, hWitL, hmW'⟩
          · intro hcCne1
            have hC3Eq : rcC = 3#64 := by
              rcases hRcC with rfl | rfl
              · exact absurd rfl (vkPoly_eq_false hcCne1)
              · rfl
            exact hStepL nvL mC ⟨hNvLLe, vWsL, hvLL, hWitL, by have := hC3 hC3Eq; fperm this⟩
        intro nv' ml' hInv'
        exact hJc _ ml' (by
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ihL (nv', l + 1, ()) ml' (ms_inc_dec hlLt (by omega))
            ⟨by rw [hl1N]; omega, ms_inc_le hlLt (by omega), hInv'⟩)
      intro _
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ihJ (nvL, j + 1, ()) mlL (ms_inc_dec hjLt (by omega))
        ⟨by rw [hj1N]; omega, ms_inc_le hjLt (by omega), hNvLLe, vWsL, hvLL, hWitL, hmL⟩
    intro _
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    exact ihI (nvJ, i + 1, ()) mlJ (ms_inc_dec hiLt (by omega))
      ⟨ms_inc_le hiLt (by omega), hNvJLe, vWsJ, hvLJ, hWitJ, hmJ⟩
  -- Triple loop finished: check `n_verts < 4`, write `out_hdr->n_verts = n_verts`, return `1#64`
  intro _
  apply ms_wp_cmp_jnz
  · intro _
    exact hQ 3#64 _ mlI (Or.inr (Or.inl rfl)) (hPack vWsI mlI hvLI hmI) (fun h => by cases h)
  intro hcGe4
  have hNvGe4 : 4 ≤ nvI.toNat := by
    have := vkPoly_ult_false hcGe4; dsimp only at this
    rw [show (4 : BitVec 64).toNat = 4 from rfl] at this; omega
  have hmUnp : (array64 outHdrPtr hWs0 ⋆
      (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
       array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
       VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆ array64 vPtr vWsI ⋆
       array64 sPtr sWs0 ⋆ array64 fPtr fWs0 ⋆
       array64 lPtr lWs0 ⋆ array64 hPtr heWs0 ⋆ R)) mlI := by
    have h := vkPoly_sep_eq_weaken hStat (by fperm hmI :
      ((VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
        array64 vPtr vWsI) ⋆ Eq mStat) mlI)
    fperm h
  have ⟨hStNv, hmFin⟩ := vkPoly_stBase nvI (by omega) hmUnp
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  refine ⟨hStNv, hQ 1#64 (vkPolyDecShell (hWs0.set 0 nvI) vWsI sWs0 fWs0 lWs0 heWs0) _
    (Or.inl rfl) ?_ (fun _ => ?_)⟩
  · let mFin := storeMem mlI i64 outHdrPtr nvI
    have h2 : (VkPolyWordsBuf (workPtr + 32#64) 8 ⋆ VkPolyWordsBuf (workPtr + 96#64) 4 ⋆
        array64 workPtr [fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ⋆
        VkPolyWordsBuf fvPtr fvCap ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
        ((ob ⋆ array64 outHdrPtr (hWs0.set 0 nvI) ⋆ array64 vPtr vWsI ⋆ array64 sPtr sWs0 ⋆
          array64 fPtr fWs0 ⋆ array64 lPtr lWs0 ⋆ array64 hPtr heWs0) ⋆ R)) mFin := by fperm hmFin
    have h3 := ms_work_pack hFv56 hAux56 h2
    obtain ⟨mW', mOR, hu', hdj', hW', hOR⟩ := sep_iff.mp h3
    obtain ⟨mO', mR', hu2, hdj2, hO', hR'⟩ := sep_iff.mp hOR
    have hOut : VkPolyShellOutAt outBufsPtr outHdrPtr caps
        (vkPolyDecShell (hWs0.set 0 nvI) vWsI sWs0 fWs0 lWs0 heWs0) mO' :=
      ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs0.set 0 nvI, vWsI, sWs0, fWs0, lWs0, heWs0,
        hVC, hSC, hFC, hLC, hHC, by simp [hhL0], hvLI, hsL0, hfL0, hlL0, hheL0, rfl, hO'⟩
    have hFin : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
        (VkPolyShellOutAt outBufsPtr outHdrPtr caps
          (vkPolyDecShell (hWs0.set 0 nvI) vWsI sWs0 fWs0 lWs0 heWs0) ⋆ R)) mFin :=
      sep_iff.mpr ⟨mW', mOR, hu', hdj', hW', sep_iff.mpr ⟨mO', mR', hu2, hdj2, hOut, hR'⟩⟩
    fperm hFin
  · have hHdrNv : (vkPolyDecHdr (hWs0.set 0 nvI)).nVerts = nvI.toNat := by
      unfold vkPolyDecHdr; dsimp only; rw [vkPoly_getD_set_self hWs0 (by omega)]
    unfold vkPolyDecShell; dsimp only; rw [hHdrNv]
    refine ⟨hNvGe4, hNvILe, fun v hv => ?_⟩
    simp only [List.length_map, List.length_range] at hv
    simp only [List.getElem_map, List.getElem_range]
    exact hWitI v hv

#assert_std3 brep_vk_mat_collect_verts_wp

/-! ## 5. `40`: `brep_vk_materialize_hspaces_wp` -/

private theorem ms_load_arr_fv {A B C D E : Mem 64 → Prop} {p : BitVec 64}
    {ws : List (BitVec 64)} {m : Mem 64} (i : Nat) (hi : i < ws.length)
    (h : (A ⋆ ((array64 p ws ⋆ B ⋆ C ⋆ D) ⋆ E)) m) :
    loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws.getD i 0#64) :=
  ms_load_arr i hi (by fperm h : (array64 p ws ⋆ (A ⋆ B ⋆ C ⋆ D ⋆ E)) m)

private theorem ms_wp_stFace4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {outBufsPtr fPtr nf mBv : BitVec 64} {fCap : Nat}
    {fWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : fWs.length = 4 * fCap) (hNf : nf.toNat < fCap)
    (hLf : ∀ ws m0, (array64 fPtr ws ⋆ R) m0 → loadVal m0 i64 (outBufsPtr + 32#64) = some fPtr)
    (hm : (array64 fPtr fWs ⋆ R) m)
    (hk : ∀ m',
      (array64 fPtr ((((fWs.set (4 * nf.toNat) nf).set (4 * nf.toNat + 1) nf).set
        (4 * nf.toNat + 2) 1#64).set (4 * nf.toNat + 3) mBv) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 32#64, ())) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun fp0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 32#64, ())) fun q0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp0, Arg.var q0.fst, ())) fun a0 =>
      Expr.store (t := i64) (Arg.var nf) (Arg.var a0.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 32#64, ())) fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun fp1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 32#64, ())) fun q1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp1, Arg.var q1.fst, ())) fun a1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a1.fst, Arg.imm 8#64, ())) fun b1 =>
      Expr.store (t := i64) (Arg.var nf) (Arg.var b1.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 32#64, ())) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun fp2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 32#64, ())) fun q2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp2, Arg.var q2.fst, ())) fun a2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a2.fst, Arg.imm 16#64, ())) fun b2 =>
      Expr.store (t := i64) (Arg.imm 1#64) (Arg.var b2.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 32#64, ())) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun fp3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 32#64, ())) fun q3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp3, Arg.var q3.fst, ())) fun a3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a3.fst, Arg.imm 24#64, ())) fun b3 =>
      Expr.store (t := i64) (Arg.var mBv) (Arg.var b3.fst) k)))) m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 nf 4 nf (by decide) (by omega) hm
  have ⟨h2, hm2⟩ := vkPoly_stOff nf 4 1 nf (by decide) (by simp [hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff nf 4 2 1#64 (by decide) (by simp [hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff nf 4 3 mBv (by decide) (by simp [hL]; omega) hm3
  exact ⟨_, hLf _ _ hm, h1, _, hLf _ _ hm1, h2, _, hLf _ _ hm2, h3, _, hLf _ _ hm3, h4, hk _ hm4⟩

private theorem ms_wp_stLoop4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {outBufsPtr lPtr nf nh c : BitVec 64} {lCap : Nat}
    {lWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : lWs.length = 4 * lCap) (hNf : nf.toNat < lCap)
    (hLl : ∀ ws m0, (array64 lPtr ws ⋆ R) m0 → loadVal m0 i64 (outBufsPtr + 48#64) = some lPtr)
    (hm : (array64 lPtr lWs ⋆ R) m)
    (hk : ∀ m',
      (array64 lPtr ((((lWs.set (4 * nf.toNat) nf).set (4 * nf.toNat + 1) nh).set
        (4 * nf.toNat + 2) c).set (4 * nf.toNat + 3) 0#64) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 48#64, ())) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun lp0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 32#64, ())) fun q0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lp0, Arg.var q0.fst, ())) fun a0 =>
      Expr.store (t := i64) (Arg.var nf) (Arg.var a0.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 48#64, ())) fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun lp1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 32#64, ())) fun q1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lp1, Arg.var q1.fst, ())) fun a1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a1.fst, Arg.imm 8#64, ())) fun b1 =>
      Expr.store (t := i64) (Arg.var nh) (Arg.var b1.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 48#64, ())) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun lp2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 32#64, ())) fun q2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lp2, Arg.var q2.fst, ())) fun a2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a2.fst, Arg.imm 16#64, ())) fun b2 =>
      Expr.store (t := i64) (Arg.var c) (Arg.var b2.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 48#64, ())) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun lp3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var nf, Arg.imm 32#64, ())) fun q3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var lp3, Arg.var q3.fst, ())) fun a3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a3.fst, Arg.imm 24#64, ())) fun b3 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var b3.fst) k)))) m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 nf 4 nf (by decide) (by omega) hm
  have ⟨h2, hm2⟩ := vkPoly_stOff nf 4 1 nh (by decide) (by simp [hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff nf 4 2 c (by decide) (by simp [hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff nf 4 3 0#64 (by decide) (by simp [hL]; omega) hm3
  exact ⟨_, hLl _ _ hm, h1, _, hLl _ _ hm1, h2, _, hLl _ _ hm2, h3, _, hLl _ _ hm3, h4, hk _ hm4⟩

private theorem ms_wp_stHe6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {outBufsPtr workPtr hPtr fvPtr nh ei en ep nf v0 v1 : BitVec 64} {heCap : Nat}
    {heWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : heWs.length = 6 * heCap) (hIdx : (nh + ei).toNat < heCap)
    (hLh : ∀ ws m0, (array64 hPtr ws ⋆ R) m0 → loadVal m0 i64 (outBufsPtr + 64#64) = some hPtr)
    (hLw : ∀ ws m0, (array64 hPtr ws ⋆ R) m0 → loadVal m0 i64 workPtr = some fvPtr)
    (hLv0 : loadVal m i64 (fvPtr + ei * 8#64) = some v0)
    (hLv1 : ∀ ws m0, (array64 hPtr ws ⋆ R) m0 → loadVal m0 i64 (fvPtr + en * 8#64) = some v1)
    (hm : (array64 hPtr heWs ⋆ R) m)
    (hk : ∀ m',
      (array64 hPtr ((((((heWs.set (6 * (nh + ei).toNat) v0).set (6 * (nh + ei).toNat + 1) v1).set
        (6 * (nh + ei).toNat + 2) 0#64).set (6 * (nh + ei).toNat + 3) (nh + en)).set
        (6 * (nh + ei).toNat + 4) (nh + ep)).set (6 * (nh + ei).toNat + 5) nf) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun hp0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx0.fst, Arg.imm 48#64, ())) fun q0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp0, Arg.var q0.fst, ())) fun a0 =>
      Expr.load i64 (Arg.var workPtr) fun fvp0 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ei, Arg.imm 8#64, ())) fun o0 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fvp0, Arg.var o0.fst, ())) fun r0 =>
      Expr.load i64 (Arg.var r0.fst) fun vv0 =>
      Expr.store (t := i64) (Arg.var vv0) (Arg.var a0.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun hp1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx1.fst, Arg.imm 48#64, ())) fun q1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp1, Arg.var q1.fst, ())) fun a1 =>
      Expr.load i64 (Arg.var workPtr) fun fvp1 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var en, Arg.imm 8#64, ())) fun o1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fvp1, Arg.var o1.fst, ())) fun r1 =>
      Expr.load i64 (Arg.var r1.fst) fun vv1 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a1.fst, Arg.imm 8#64, ())) fun b1 =>
      Expr.store (t := i64) (Arg.var vv1) (Arg.var b1.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun hp2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx2 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx2.fst, Arg.imm 48#64, ())) fun q2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp2, Arg.var q2.fst, ())) fun a2 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a2.fst, Arg.imm 16#64, ())) fun b2 =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var b2.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun hp3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx3 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx3.fst, Arg.imm 48#64, ())) fun q3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp3, Arg.var q3.fst, ())) fun a3 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var en, ())) fun nx =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a3.fst, Arg.imm 24#64, ())) fun b3 =>
      Expr.store (t := i64) (Arg.var nx.fst) (Arg.var b3.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun hp4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx4 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx4.fst, Arg.imm 48#64, ())) fun q4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp4, Arg.var q4.fst, ())) fun a4 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ep, ())) fun pv =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a4.fst, Arg.imm 32#64, ())) fun b4 =>
      Expr.store (t := i64) (Arg.var pv.fst) (Arg.var b4.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outBufsPtr, Arg.imm 64#64, ())) fun p5 =>
      Expr.load i64 (Arg.var p5.fst) fun hp5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var nh, Arg.var ei, ())) fun idx5 =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx5.fst, Arg.imm 48#64, ())) fun q5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hp5, Arg.var q5.fst, ())) fun a5 =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a5.fst, Arg.imm 40#64, ())) fun b5 =>
      Expr.store (t := i64) (Arg.var nf) (Arg.var b5.fst) k)))))) m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 (nh + ei) 6 v0 (by decide) (by omega) hm
  have ⟨h2, hm2⟩ := vkPoly_stOff (nh + ei) 6 1 v1 (by decide)
    (by rw [List.length_set, hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff (nh + ei) 6 2 0#64 (by decide)
    (by rw [List.length_set, List.length_set, hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff (nh + ei) 6 3 (nh + en) (by decide)
    (by rw [List.length_set, List.length_set, List.length_set, hL]; omega) hm3
  have ⟨h5, hm5⟩ := vkPoly_stOff (nh + ei) 6 4 (nh + ep) (by decide)
    (by rw [List.length_set, List.length_set, List.length_set, List.length_set, hL]; omega) hm4
  have ⟨h6, hm6⟩ := vkPoly_stOff (nh + ei) 6 5 nf (by decide)
    (by rw [List.length_set, List.length_set, List.length_set, List.length_set,
      List.length_set, hL]; omega) hm5
  exact ⟨_, hLh _ _ hm, _, hLw _ _ hm, _, hLv0, h1,
    _, hLh _ _ hm1, _, hLw _ _ hm1, _, hLv1 _ _ hm1, h2,
    _, hLh _ _ hm2, h3, _, hLh _ _ hm3, h4, _, hLh _ _ hm4, h5, _, hLh _ _ hm5, h6, hk _ hm6⟩

private theorem ms_mat_plane_bnd {p : Plane3D}
    (paI : -(2 ^ 63 : Int) ≤ p.a ∧ p.a < 2 ^ 63) (pbI : -(2 ^ 63 : Int) ≤ p.b ∧ p.b < 2 ^ 63)
    (pcI : -(2 ^ 63 : Int) ≤ p.c ∧ p.c < 2 ^ 63) (pdI : -(2 ^ 63 : Int) ≤ p.d ∧ p.d < 2 ^ 63)
    (hcA : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofInt 64 p.a + 65536#64) 131072#64 = false)
    (hcB : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofInt 64 p.b + 65536#64) 131072#64 = false)
    (hcC : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofInt 64 p.c + 65536#64) 131072#64 = false)
    (hcNz : liftCmp (fun {_n} => CmpOp.eq.evalBits) CmpOp.eq.evalBool i64
      ((BitVec.ofInt 64 p.a ||| BitVec.ofInt 64 p.b) ||| BitVec.ofInt 64 p.c) 0#64 = false)
    (hcD : liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64
      (BitVec.ofInt 64 p.d + 4294967296#64) 8589934592#64 = false) :
    VkPolyHspaceBounded p := by
  have hRng : ∀ (x : BitVec 64) (B : Nat) (bBv sBv : BitVec 64), B ≤ 2 ^ 50 →
      bBv = BitVec.ofNat 64 B → sBv.toNat = 2 * B →
      liftCmp (fun {_n} => CmpOp.ugt.evalBits) CmpOp.ugt.evalBool i64 (x + bBv) sBv = false →
      -(B : Int) ≤ x.toInt ∧ x.toInt ≤ B := by
    intro x B bBv sBv hB hb hs hF
    have h1 := vkPoly_ugt_false hF; subst hb; exact ms_u64_range_le hB (by omega)
  have ha := hRng _ 65536 65536 131072 (by decide) rfl rfl hcA
  have hb := hRng _ 65536 65536 131072 (by decide) rfl rfl hcB
  have hc := hRng _ 65536 65536 131072 (by decide) rfl rfl hcC
  have hd := hRng _ 4294967296 4294967296 8589934592 (by decide) rfl rfl hcD
  have hnz := ms_or3_ne0 (vkPoly_eq_false hcNz)
  rw [vkPoly_bv64_ofInt_toInt paI] at ha hnz; rw [vkPoly_bv64_ofInt_toInt pbI] at hb hnz
  rw [vkPoly_bv64_ofInt_toInt pcI] at hc hnz; rw [vkPoly_bv64_ofInt_toInt pdI] at hd
  exact ⟨ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hnz, hd.1, hd.2⟩

private theorem ms_mat_pack {workPtr outBufsPtr outHdrPtr fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr :
      BitVec 64}
    {fvCap auxCap : Nat} {caps : VkPolyCaps} {R : Mem 64 → Prop}
    {tmpWs fvWs hWs vWs sWs fWs lWs heWs : List (BitVec 64)} {ml : Mem 64}
    (hFv56 : fvCap < 2 ^ 56) (hAux56 : auxCap < 2 ^ 56) (hTL : tmpWs.length = 12)
    (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56) (hFC : caps.fCap < 2 ^ 56)
    (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hhL : hWs.length = 8) (hvL : vWs.length = 4 * caps.vCap) (hsL : sWs.length = 8 * caps.sCap)
    (hfL : fWs.length = 4 * caps.fCap) (hlL : lWs.length = 4 * caps.lCap)
    (hheL : heWs.length = 6 * caps.heCap) (hfvL : fvWs.length = fvCap)
    (hA : ((array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr,
              BitVec.ofNat 64 auxCap] ++ tmpWs) ⋆
            array64 fvPtr fvWs ⋆ VkPolyWordsBuf auxPtr auxCap) ⋆
           ((array64 outBufsPtr
               [vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap,
                fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap,
                hPtr, BitVec.ofNat 64 caps.heCap] ⋆
             array64 outHdrPtr hWs ⋆ array64 vPtr vWs ⋆ array64 sPtr sWs ⋆
             array64 fPtr fWs ⋆ array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ R)) ml) :
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps
        (vkPolyDecShell hWs vWs sWs fWs lWs heWs) ⋆ R) ml := by
  obtain ⟨mW', mOR', hu', hdj', hW', hOR'⟩ := sep_iff.mp hA
  obtain ⟨mO', mR', hu2', hdj2', hO', hR'⟩ := sep_iff.mp hOR'
  have hWSl : VkPolyMatWorkSlots workPtr fvCap auxCap mW' := by
    have hW1 : (array64 fvPtr fvWs ⋆ (array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr,
        BitVec.ofNat 64 auxCap] ++ tmpWs) ⋆ VkPolyWordsBuf auxPtr auxCap)) mW' := by fperm hW'
    obtain ⟨ma, mb, hua, hdja, ha, hb⟩ := sep_iff.mp hW1
    have hW2' : (VkPolyWordsBuf fvPtr fvCap ⋆ (array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap,
        auxPtr, BitVec.ofNat 64 auxCap] ++ tmpWs) ⋆ VkPolyWordsBuf auxPtr auxCap)) mW' :=
      sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨fvWs, hfvL, ha⟩, hb⟩
    exact ⟨fvPtr, auxPtr, tmpWs, hFv56, hAux56, hTL, by fperm hW2'⟩
  have hOut : VkPolyShellOutAt outBufsPtr outHdrPtr caps
      (vkPolyDecShell hWs vWs sWs fWs lWs heWs) mO' :=
    ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs, vWs, sWs, fWs, lWs, heWs,
      hVC, hSC, hFC, hLC, hHC, hhL, hvL, hsL, hfL, hlL, hheL, rfl, hO'⟩
  have hFin : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      (VkPolyShellOutAt outBufsPtr outHdrPtr caps
        (vkPolyDecShell hWs vWs sWs fWs lWs heWs) ⋆ R)) ml :=
    sep_iff.mpr ⟨mW', mOR', hu', hdj', hWSl, sep_iff.mpr ⟨mO', mR', hu2', hdj2', hOut, hR'⟩⟩
  fperm hFin

private theorem ms_mat_pair_split {hPtr : BitVec 64} {heWs : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 hPtr heWs ⋆ R) m) :
    (array64 hPtr (heWs.take n) ⋆
      (array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n) ⋆ R)) m := by
  have hSp : array64 hPtr heWs =
      (array64 hPtr (heWs.take n) ⋆
       array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n)) := by
    calc array64 hPtr heWs = array64 hPtr (heWs.take n ++ heWs.drop n) := by
          rw [List.take_append_drop]
      _ = _ := ms_array64_append hPtr _ _
  rw [hSp] at hm; fperm hm

private theorem ms_mat_pair_merge {hPtr : BitVec 64} {heWs wsP : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hL : n ≤ heWs.length) (hPL : wsP.length = n)
    (hm : (array64 hPtr wsP ⋆
      (array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n) ⋆ R)) m) :
    (array64 hPtr (wsP ++ heWs.drop n) ⋆ R) m := by
  have hM : (array64 hPtr wsP ⋆
      array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n)) =
      array64 hPtr (wsP ++ heWs.drop n) := by
    rw [List.length_take_of_le hL, ← hPL]; exact (ms_array64_append hPtr wsP _).symm
  have h : ((array64 hPtr wsP ⋆
      array64 (hPtr + BitVec.ofNat 64 (8 * (heWs.take n).length)) (heWs.drop n)) ⋆ R) m := by
    fperm hm
  rwa [hM] at h

private theorem ms_mat_fail_init {workPtr outBufsPtr outHdrPtr : BitVec 64}
    {fvCap auxCap : Nat} {caps : VkPolyCaps} {P : VkPolyShellModel → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Cont [i64]}
    (hm0 : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆ R) m)
    (hQ : ∀ rc sh' m',
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
        VkPolyShellOutAt outBufsPtr outHdrPtr caps sh' ⋆ R) m' →
      (rc = 1#64 → P sh') → Q (rc, ()) m') :
    Q (6#64, ()) m := by
  have h0 : (VkPolyShellOutSlots outBufsPtr outHdrPtr caps ⋆
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ R)) m := by fperm hm0
  obtain ⟨mO, mWR, hu, hdj, ⟨sh0, hO⟩, hWR⟩ := sep_iff.mp h0
  have hPack0 : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps sh0 ⋆ R) m := by
    have := sep_iff.mpr ⟨mO, mWR, hu, hdj, hO, hWR⟩; fperm this
  exact hQ 6#64 sh0 m (Or.inr (Or.inr (Or.inr rfl))) hPack0 (fun h => by cases h)

private theorem ms_mat_hdr_write {workPtr outBufsPtr outHdrPtr fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr
      nf nh : BitVec 64} {fvCap auxCap : Nat} {caps : VkPolyCaps} {R : Mem 64 → Prop}
    {shV : VkPolyShellModel}
    {tmpWs1 hWs1 vWs1 sWs1 fWs1 lWs1 heWs1 fvWsM sWsM fWsM lWsM heWsM wsP : List (BitVec 64)}
    {mP : Mem 64}
    (hFv56 : fvCap < 2 ^ 56) (hAux56 : auxCap < 2 ^ 56) (hTL1 : tmpWs1.length = 12)
    (hVC : caps.vCap < 2 ^ 56) (hSC : caps.sCap < 2 ^ 56) (hFC : caps.fCap < 2 ^ 56)
    (hLC : caps.lCap < 2 ^ 56) (hHC : caps.heCap < 2 ^ 56)
    (hhL1 : hWs1.length = 8) (hvL1 : vWs1.length = 4 * caps.vCap) (hFvLM : fvWsM.length = fvCap)
    (hSLM : sWsM.length = 8 * caps.sCap) (hFLM : fWsM.length = 4 * caps.fCap)
    (hLLM : lWsM.length = 4 * caps.lCap)
    (hHeLP : (wsP ++ heWsM.drop (6 * nh.toNat)).length = 6 * caps.heCap)
    (hNvLeCap : shV.hdr.nVerts ≤ caps.vCap) (hNfS : nf.toNat ≤ caps.sCap)
    (hNfF : nf.toNat ≤ caps.fCap) (hNfL : nf.toNat ≤ caps.lCap) (hNhH : nh.toNat ≤ caps.heCap)
    (hShVEq : shV = vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1)
    (hmHdr0 : (array64 outHdrPtr hWs1 ⋆
      (array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ++ tmpWs1) ⋆
       array64 fvPtr fvWsM ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
       array64 outBufsPtr
         [vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap,
          fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap,
          hPtr, BitVec.ofNat 64 caps.heCap] ⋆
       array64 vPtr vWs1 ⋆ array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆ array64 lPtr lWsM ⋆
       array64 hPtr (wsP ++ heWsM.drop (6 * nh.toNat)) ⋆ R)) mP) :
    let hWsFin := ((((((((hWs1.set 0 (BitVec.ofNat 64 shV.hdr.nVerts)).set 1 nf).set 2 nf).set
      3 nf).set 4 nh).set 5 1#64).set 6 1#64).set 7 0#64)
    let shFin := vkPolyDecShell hWsFin vWs1 sWsM fWsM lWsM (wsP ++ heWsM.drop (6 * nh.toNat))
    let m1 := storeMem mP i64 outHdrPtr (BitVec.ofNat 64 shV.hdr.nVerts)
    let m2 := storeMem m1 i64 (outHdrPtr + 8#64) nf
    let m3 := storeMem m2 i64 (outHdrPtr + 16#64) nf
    let m4 := storeMem m3 i64 (outHdrPtr + 24#64) nf
    let m5 := storeMem m4 i64 (outHdrPtr + 32#64) nh
    let m6 := storeMem m5 i64 (outHdrPtr + 40#64) 1#64
    let m7 := storeMem m6 i64 (outHdrPtr + 48#64) 1#64
    let m8 := storeMem m7 i64 (outHdrPtr + 56#64) 0#64
    storeOk mP i64 outHdrPtr ∧ storeOk m1 i64 (outHdrPtr + 8#64) ∧
    storeOk m2 i64 (outHdrPtr + 16#64) ∧ storeOk m3 i64 (outHdrPtr + 24#64) ∧
    storeOk m4 i64 (outHdrPtr + 32#64) ∧ storeOk m5 i64 (outHdrPtr + 40#64) ∧
    storeOk m6 i64 (outHdrPtr + 48#64) ∧ storeOk m7 i64 (outHdrPtr + 56#64) ∧
    (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps shFin ⋆ R) m8 ∧
    VkPolyShellRoAt outHdrPtr outBufsPtr shFin caps m8 ∧
    vkPolyDecHdr hWsFin = ⟨shV.hdr.nVerts, nf.toNat, nf.toNat, nf.toNat, nh.toNat, 1, 1, 0⟩ ∧
    shFin.verts = shV.verts := by
  have ⟨hH0, hmH1⟩ := vkPoly_stBase (BitVec.ofNat 64 shV.hdr.nVerts) (by omega) hmHdr0
  have ⟨hH1, hmH2⟩ := vkPoly_stIdx 1 nf (by simp [hhL1]) hmH1
  have ⟨hH2, hmH3⟩ := vkPoly_stIdx 2 nf (by simp [hhL1]) hmH2
  have ⟨hH3, hmH4⟩ := vkPoly_stIdx 3 nf (by simp [hhL1]) hmH3
  have ⟨hH4, hmH5⟩ := vkPoly_stIdx 4 nh (by simp [hhL1]) hmH4
  have ⟨hH5, hmH6⟩ := vkPoly_stIdx 5 1#64 (by simp [hhL1]) hmH5
  have ⟨hH6, hmH7⟩ := vkPoly_stIdx 6 1#64 (by simp [hhL1]) hmH6
  have ⟨hH7, hmH8⟩ := vkPoly_stIdx 7 0#64 (by simp [hhL1]) hmH7
  let hWsFin := ((((((((hWs1.set 0 (BitVec.ofNat 64 shV.hdr.nVerts)).set 1 nf).set 2 nf).set
    3 nf).set 4 nh).set 5 1#64).set 6 1#64).set 7 0#64)
  let shFin := vkPolyDecShell hWsFin vWs1 sWsM fWsM lWsM (wsP ++ heWsM.drop (6 * nh.toNat))
  let m8 := storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
    (storeMem mP i64 outHdrPtr (BitVec.ofNat 64 shV.hdr.nVerts))
    i64 (outHdrPtr + 8#64) nf) i64 (outHdrPtr + 16#64) nf) i64 (outHdrPtr + 24#64) nf)
    i64 (outHdrPtr + 32#64) nh) i64 (outHdrPtr + 40#64) 1#64)
    i64 (outHdrPtr + 48#64) 1#64) i64 (outHdrPtr + 56#64) 0#64
  have hDecFin : vkPolyDecHdr hWsFin =
      ⟨shV.hdr.nVerts, nf.toNat, nf.toNat, nf.toNat, nh.toNat, 1, 1, 0⟩ := by
    dsimp only [hWsFin]; rw [vkPoly_decHdr_set8 hWs1 hhL1, vkPoly_bv64_ofNat_toNat (by omega)]; rfl
  have hLenFin : hWsFin.length = 8 := by simp only [hWsFin, List.length_set, hhL1]
  have hmFinPack : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps shFin ⋆ R) m8 :=
    ms_mat_pack hFv56 hAux56 hTL1 hVC hSC hFC hLC hHC hLenFin hvL1
      hSLM hFLM hLLM hHeLP hFvLM (by fperm hmH8)
  have hOutAtR : (VkPolyShellOutAt outBufsPtr outHdrPtr caps shFin ⋆
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆ R)) m8 := by fperm hmFinPack
  have hShRoFin := vkPoly_shellOutAt_to_ro hOutAtR
      (by dsimp only [shFin, vkPolyDecShell]; rw [hDecFin]; exact hNvLeCap)
      (by dsimp only [shFin, vkPolyDecShell]; rw [hDecFin]; exact hNfS)
      (by dsimp only [shFin, vkPolyDecShell]; rw [hDecFin]; exact hNfF)
      (by dsimp only [shFin, vkPolyDecShell]; rw [hDecFin]; exact hNfL)
      (by dsimp only [shFin, vkPolyDecShell]; rw [hDecFin]; exact hNhH)
  exact ⟨hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7, hmFinPack, hShRoFin, hDecFin,
    by dsimp only [shFin, vkPolyDecShell]; rw [hDecFin, hShVEq]; rfl⟩

private theorem ms_mat_unpack_stat {plPtr workPtr outBufsPtr outHdrPtr : BitVec 64}
    {fvCap auxCap : Nat} {caps : VkPolyCaps} {planes : List Plane3D}
    {shV : VkPolyShellModel} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hNvLeCap : shV.hdr.nVerts ≤ caps.vCap)
    (hRoR : ∀ mR, R mR → VkPolyPlaneRoArrayAt plPtr planes mR)
    (hm1 : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      VkPolyShellOutAt outBufsPtr outHdrPtr caps shV ⋆ R) m1) :
    ∃ (fvPtr auxPtr vPtr sPtr fPtr lPtr hPtr : BitVec 64)
      (tmpWs1 hWs1 vWs1 sWs1 fWs1 lWs1 heWs1 fvWs1 : List (BitVec 64)) (mStat : Mem 64),
      fvCap < 2 ^ 56 ∧ auxCap < 2 ^ 56 ∧ tmpWs1.length = 12 ∧
      caps.vCap < 2 ^ 56 ∧ caps.sCap < 2 ^ 56 ∧ caps.fCap < 2 ^ 56 ∧
      caps.lCap < 2 ^ 56 ∧ caps.heCap < 2 ^ 56 ∧
      hWs1.length = 8 ∧ vWs1.length = 4 * caps.vCap ∧ sWs1.length = 8 * caps.sCap ∧
      fWs1.length = 4 * caps.fCap ∧ lWs1.length = 4 * caps.lCap ∧
      heWs1.length = 6 * caps.heCap ∧ fvWs1.length = fvCap ∧
      shV = vkPolyDecShell hWs1 vWs1 sWs1 fWs1 lWs1 heWs1 ∧
      (array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ++ tmpWs1) ⋆
       VkPolyWordsBuf auxPtr auxCap ⋆
       array64 outBufsPtr
         [vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap,
          fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap,
          hPtr, BitVec.ofNat 64 caps.heCap] ⋆
       array64 outHdrPtr hWs1 ⋆ array64 vPtr vWs1 ⋆ R) mStat ∧
      (array64 fvPtr fvWs1 ⋆ array64 sPtr sWs1 ⋆ array64 fPtr fWs1 ⋆
       array64 lPtr lWs1 ⋆ array64 hPtr heWs1 ⋆ Eq mStat) m1 ∧
      loadVal mStat i64 outBufsPtr = some vPtr ∧
      loadVal mStat i64 (outBufsPtr + 8#64) = some (BitVec.ofNat 64 caps.vCap) ∧
      loadVal mStat i64 (outBufsPtr + 16#64) = some sPtr ∧
      loadVal mStat i64 (outBufsPtr + 24#64) = some (BitVec.ofNat 64 caps.sCap) ∧
      loadVal mStat i64 (outBufsPtr + 32#64) = some fPtr ∧
      loadVal mStat i64 (outBufsPtr + 40#64) = some (BitVec.ofNat 64 caps.fCap) ∧
      loadVal mStat i64 (outBufsPtr + 48#64) = some lPtr ∧
      loadVal mStat i64 (outBufsPtr + 56#64) = some (BitVec.ofNat 64 caps.lCap) ∧
      loadVal mStat i64 (outBufsPtr + 64#64) = some hPtr ∧
      loadVal mStat i64 (outBufsPtr + 72#64) = some (BitVec.ofNat 64 caps.heCap) ∧
      loadVal mStat i64 workPtr = some fvPtr ∧
      loadVal mStat i64 (workPtr + 8#64) = some (BitVec.ofNat 64 fvCap) ∧
      loadVal mStat i64 outHdrPtr = some (BitVec.ofNat 64 shV.hdr.nVerts) ∧
      VkPolyPlaneRoArrayAt plPtr planes mStat ∧
      (∀ vi, vi < shV.hdr.nVerts →
        VkPolyVertRoAt (vPtr + BitVec.ofNat 64 (32 * vi)) (vkPolyDecVert vWs1 vi) mStat) := by
  have hm1S : (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
      (VkPolyShellOutAt outBufsPtr outHdrPtr caps shV ⋆ R)) m1 := by fperm hm1
  obtain ⟨mW1, mOR1, hu1, hdj1, ⟨fvPtr, auxPtr, tmpWs1, hFv56, hAux56, hTL1, hmW1⟩, hOR1⟩ :=
    sep_iff.mp hm1S
  obtain ⟨mO1, mR1, hu2, hdj2, ⟨vPtr, sPtr, fPtr, lPtr, hPtr, hWs1, vWs1, sWs1, fWs1, lWs1, heWs1,
    hVC, hSC, hFC, hLC, hHC, hhL1, hvL1, hsL1, hfL1, hlL1, hheL1, hShVEq, hmO1⟩, hR1⟩ :=
    sep_iff.mp hOR1
  obtain ⟨mFv1, mWRest, huFv, hdjFv, ⟨fvWs1, hFvL1, hFvA1⟩, hWRest⟩ := sep_iff.mp (by fperm hmW1 :
    (VkPolyWordsBuf fvPtr fvCap ⋆ (array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr,
      BitVec.ofNat 64 auxCap] ++ tmpWs1) ⋆ VkPolyWordsBuf auxPtr auxCap)) mW1)
  let ob := array64 outBufsPtr
    [vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap,
     fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap,
     hPtr, BitVec.ofNat 64 caps.heCap]
  let wHdr := array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr,
    BitVec.ofNat 64 auxCap] ++ tmpWs1)
  let rStat := wHdr ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆ array64 outHdrPtr hWs1 ⋆
    array64 vPtr vWs1 ⋆ R
  obtain ⟨mDyn1, mStat, huSt, hdjSt, hmDyn1, hStat⟩ := sep_iff.mp (by
    have h0 := sep_iff.mpr ⟨mW1, mOR1, hu1, hdj1,
      sep_iff.mpr ⟨mFv1, mWRest, huFv, hdjFv, hFvA1, hWRest⟩,
      sep_iff.mpr ⟨mO1, mR1, hu2, hdj2, hmO1, hR1⟩⟩
    fperm h0 : ((array64 fvPtr fvWs1 ⋆ array64 sPtr sWs1 ⋆ array64 fPtr fWs1 ⋆
      array64 lPtr lWs1 ⋆ array64 hPtr heWs1) ⋆ rStat) m1)
  have hmSt1 : (array64 fvPtr fvWs1 ⋆ array64 sPtr sWs1 ⋆ array64 fPtr fWs1 ⋆
      array64 lPtr lWs1 ⋆ array64 hPtr heWs1 ⋆ Eq mStat) m1 := by
    have h := sep_iff.mpr ⟨mDyn1, mStat, huSt, hdjSt, hmDyn1, rfl⟩; fperm h
  have hStatOb : (ob ⋆ (wHdr ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ array64 outHdrPtr hWs1 ⋆
      array64 vPtr vWs1 ⋆ R)) mStat := by fperm hStat
  have hStatW : (wHdr ⋆ (VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆ array64 outHdrPtr hWs1 ⋆
      array64 vPtr vWs1 ⋆ R)) mStat := by fperm hStat
  have hStatH : (array64 outHdrPtr hWs1 ⋆ (wHdr ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆
      array64 vPtr vWs1 ⋆ R)) mStat := by fperm hStat
  have hStatV : (array64 vPtr vWs1 ⋆ (wHdr ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆
      array64 outHdrPtr hWs1 ⋆ R)) mStat := by fperm hStat
  have lnvH : loadVal mStat i64 outHdrPtr = some (BitVec.ofNat 64 shV.hdr.nVerts) := by
    have h0 : hWs1[0]'(by omega) = BitVec.ofNat 64 shV.hdr.nVerts := by
      have : shV.hdr.nVerts = (hWs1.getD 0 0#64).toNat := by rw [hShVEq]; rfl
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← h0]; exact vkPoly_load_arr_base (by omega) hStatH
  have hPlStat : VkPolyPlaneRoArrayAt plPtr planes mStat := by
    have hR : ((wHdr ⋆ VkPolyWordsBuf auxPtr auxCap ⋆ ob ⋆ array64 outHdrPtr hWs1 ⋆
        array64 vPtr vWs1) ⋆ R) mStat := by fperm hStat
    obtain ⟨ma, mb, hua, hdja, _, hmb⟩ := sep_iff.mp hR
    exact ms_planeRo_frame (sep_iff.mpr ⟨ma, mb, hua, hdja, rfl, rfl⟩) (hRoR mb hmb)
  exact ⟨fvPtr, auxPtr, vPtr, sPtr, fPtr, lPtr, hPtr, tmpWs1, hWs1, vWs1, sWs1, fWs1, lWs1,
    heWs1, fvWs1, mStat, hFv56, hAux56, hTL1, hVC, hSC, hFC, hLC, hHC, hhL1, hvL1, hsL1, hfL1,
    hlL1, hheL1, hFvL1, hShVEq, hStat, hmSt1,
    vkPoly_load_arr_base (by simp) hStatOb, vkPoly_load_arr_idx 1 (by simp) hStatOb,
    vkPoly_load_arr_idx 2 (by simp) hStatOb, vkPoly_load_arr_idx 3 (by simp) hStatOb,
    vkPoly_load_arr_idx 4 (by simp) hStatOb, vkPoly_load_arr_idx 5 (by simp) hStatOb,
    vkPoly_load_arr_idx 6 (by simp) hStatOb, vkPoly_load_arr_idx 7 (by simp) hStatOb,
    vkPoly_load_arr_idx 8 (by simp) hStatOb, vkPoly_load_arr_idx 9 (by simp) hStatOb,
    vkPoly_load_arr_base (by simp [hTL1]) hStatW, vkPoly_load_arr_idx 1 (by simp [hTL1]) hStatW,
    lnvH, hPlStat, fun vi hvi => ms_vertRo_of_array64 (by omega) hStatV⟩

private theorem ms_wp_cmp_vv_jnz_e {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m)
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem ms_wp_cmp_jnz_e {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m)
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

public theorem brep_vk_materialize_hspaces_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vk_mul128_hi" brepVkMul128HiSpec)
    (hPair : Γ.Has "brep_vk_pair_twins" brepVkPairTwinsSpec)
    (hWf : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec)
    (hColl : Γ.Has "brep_vk_mat_collect_verts" brepVkMatCollectVertsSpec)
    (hSort : Γ.Has "brep_vk_mat_sort_face" brepVkMatSortFaceSpec) :
    ∀ xs m Q X, brepVkMaterializeHspacesSpec xs m Q X →
      Func.wp Γ brep_vk_materialize_hspaces.body xs m Q X := by
  dsimp only [brep_vk_materialize_hspaces]
  rintro ⟨plPtr, kBv, workPtr, outBufsPtr, outHdrPtr, ⟨⟩⟩ m Q X
    ⟨planes, fvCap, auxCap, caps, R, hLen, hm0, hRoR, hQ⟩
  have hFailInit : Q (6#64, ()) m := ms_mat_fail_init hm0 hQ
  have hPlRo0 : VkPolyPlaneRoArrayAt plPtr planes m := by
    obtain ⟨m1, mR, hu, hdj, _, hRm⟩ := sep_iff.mp hm0
    exact ms_planeRo_frame (sep_iff.mpr ⟨m1, mR, hu, hdj, rfl, rfl⟩) (hRoR mR hRm)
  dsimp only [Func.wp, brep_vk_materialize_hspaces_body]
  apply ms_wp_cmp_jnz; · (intro _; exact hFailInit)
  intro hcGe4; apply ms_wp_cmp_jnz; · (intro _; exact hFailInit)
  intro hcLe64
  have hkGe4 : 4 ≤ planes.length := by
    have := vkPoly_ult_false hcGe4; rw [show (4 : BitVec 64).toNat = 4 from rfl] at this; omega
  have hkLe64 : planes.length ≤ vkPolyMaxHspaces := by
    have := vkPoly_ugt_false hcLe64; rw [show (64 : BitVec 64).toNat = 64 from rfl] at this
    unfold vkPolyMaxHspaces; omega
  -- Validation loop `m < k`
  floop_inv (inv := fun (mi, ()) ml => m = ml ∧ mi.toNat ≤ planes.length ∧
      ∀ (idx : Nat) (hi : idx < planes.length), idx < mi.toNat →
        VkPolyHspaceBounded (planes[idx]'hi))
    (μ := fun (mi, ()) => planes.length - mi.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ihV hmiLe hBndPrev
  constructor
  · intro hcLt; dsimp only [Arg.val] at hcLt
    have hmiLt : mi.toNat < planes.length := by have := vkPoly_ult_true hcLt; omega
    have ⟨paI, pbI, pcI, pdI, lpa, lpb, lpc, lpd⟩ := hPlRo0.2 mi.toNat hmiLt
    have hPB := ms_mul_stride plPtr mi 32
    apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply vkPoly_wp_load64 (by rw [hPB]; exact lpa); apply ms_mul_vi; dsimp only; apply ms_add_vv
    dsimp only; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hPB]; exact lpb)
    apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply ms_add_vi; dsimp only
    apply vkPoly_wp_load64 (by rw [hPB]; exact lpc); apply ms_mul_vi; dsimp only; apply ms_add_vv
    dsimp only; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hPB]; exact lpd)
    apply ms_add_vi; dsimp only; apply ms_wp_cmp_jnz; · (intro _; exact hFailInit)
    intro hcA; apply ms_add_vi; dsimp only; apply ms_wp_cmp_jnz; · (intro _; exact hFailInit)
    intro hcB; apply ms_add_vi; dsimp only; apply ms_wp_cmp_jnz; · (intro _; exact hFailInit)
    intro hcC; apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply ms_wp_cmp_jnz; · (intro _; exact hFailInit)
    intro hcNz; apply ms_add_vi; dsimp only; apply ms_wp_cmp_jnz; · (intro _; exact hFailInit)
    intro hcD
    have hBndCur := ms_mat_plane_bnd paI pbI pcI pdI hcA hcB hcC hcNz hcD
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply ihV (mi + 1, ()) m (ms_inc_dec hmiLt (by have := hPlRo0.1; omega)); dsimp only
    have hInc := vkPoly_bv64_add1_toNat (x := mi) (by have := hPlRo0.1; omega)
    refine ⟨rfl, ms_inc_le hmiLt (by have := hPlRo0.1; omega), fun idx hi hlt1 => ?_⟩
    rw [hInc] at hlt1; by_cases hlt : idx < mi.toNat
    · exact hBndPrev idx hi hlt
    · have heq : idx = mi.toNat := by omega
      subst heq; exact hBndCur
  intro hcGeV; dsimp only [Arg.val] at hcGeV
  have hmiEq : mi.toNat = planes.length := by have := vkPoly_ult_false hcGeV; omega
  have hAllBnd : ∀ (i : Nat) (hi : i < planes.length), VkPolyHspaceBounded (planes[i]'hi) :=
    fun i hi => hBndPrev i hi (by omega)
  -- Call `brep_vk_mat_collect_verts`
  apply wp_call_of_spec; apply hColl; dsimp only [vals, Arg.val]
  refine ⟨planes, fvCap, auxCap, caps, R, hLen, hkGe4, hkLe64, hAllBnd, hm0, hRoR,
    fun rcV shV m1 hRcV hm1 hVOk => ?_⟩
  apply ms_wp_cmp_jnz
  · intro hcNe1; exact hQ rcV shV m1 hRcV hm1 (fun h1 => absurd h1 (vkPoly_ne_true hcNe1))
  intro hcEq1
  have ⟨hNvGe4, hNvLeCap, hVertsOk⟩ := hVOk (vkPoly_ne_false hcEq1)
  have ⟨fvPtr, auxPtr, vPtr, sPtr, fPtr, lPtr, hPtr, tmpWs1, hWs1, vWs1, sWs1, fWs1, lWs1,
    heWs1, fvWs1, mStat, hFv56, hAux56, hTL1, hVC, hSC, hFC, hLC, hHC, hhL1, hvL1, hsL1, hfL1,
    hlL1, hheL1, hFvL1, hShVEq, hStat, hmSt1, lvP, lvC, lsP, lsC, lfP, lfC, llP, llC, lhP, lhC,
    lfvP, lfvC, lnvH, hPlStat, hVRoStat⟩ := ms_mat_unpack_stat hNvLeCap hRoR hm1
  have hPackErr : ∀ fvWs sWs fWs lWs heWs ml,
      fvWs.length = fvCap → sWs.length = 8 * caps.sCap → fWs.length = 4 * caps.fCap →
      lWs.length = 4 * caps.lCap → heWs.length = 6 * caps.heCap →
      (array64 fvPtr fvWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
       array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ Eq mStat) ml →
      (VkPolyMatWorkSlots workPtr fvCap auxCap ⋆
       VkPolyShellOutAt outBufsPtr outHdrPtr caps
         (vkPolyDecShell hWs1 vWs1 sWs fWs lWs heWs) ⋆ R) ml := fun fvWs sWs fWs lWs heWs ml
      h1 h2 h3 h4 h5 hml => ms_mat_pack hFv56 hAux56 hTL1 hVC hSC hFC hLC hHC hhL1 hvL1 h2 h3 h4
        h5 h1 (by have hA := vkPoly_sep_eq_weaken hStat (by fperm hml :
          ((array64 fvPtr fvWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
            array64 lPtr lWs ⋆ array64 hPtr heWs) ⋆ Eq mStat) ml); fperm hA)
  -- Load `n_verts = out_hdr->n_verts` and enter main plane loop `m < k`
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt1 lnvH)
  let mInv := fun (nf nh : BitVec 64) (ml : Mem 64) =>
    nf.toNat ≤ caps.sCap ∧ nf.toNat ≤ caps.fCap ∧ nf.toNat ≤ caps.lCap ∧ nh.toNat ≤ caps.heCap ∧
    ∃ fvWs sWs fWs lWs heWs : List (BitVec 64),
      fvWs.length = fvCap ∧ sWs.length = 8 * caps.sCap ∧ fWs.length = 4 * caps.fCap ∧
      lWs.length = 4 * caps.lCap ∧ heWs.length = 6 * caps.heCap ∧
      (array64 fvPtr fvWs ⋆ array64 sPtr sWs ⋆ array64 fPtr fWs ⋆
       array64 lPtr lWs ⋆ array64 hPtr heWs ⋆ Eq mStat) ml
  floop_inv (inv := fun (mi, nf, nh, ()) ml => mi.toNat ≤ planes.length ∧ mInv nf nh ml)
    (μ := fun (mi, _, _, ()) => planes.length - mi.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      fvWs1, sWs1, fWs1, lWs1, heWs1, hFvL1, hsL1, hfL1, hlL1, hheL1, hmSt1⟩
  rename_i mlM ihM hmiLe hNfS hNfF hNfL hNhH fvWsM sWsM fWsM lWsM heWsM
    hFvLM hSLM hFLM hLLM hHeLM hmM
  constructor
  · intro hcMLt; dsimp only [Arg.val] at hcMLt
    have hmiLt : mi.toNat < planes.length := by have := vkPoly_ult_true hcMLt; omega
    have hPlM := ms_planeRo_frame hmM hPlStat
    have ⟨_, _, _, _, lpa, lpb, lpc, lpd⟩ := hPlM.2 mi.toNat hmiLt
    have hPB := ms_mul_stride plPtr mi 32
    apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
    apply vkPoly_wp_load64 (by rw [hPB]; exact lpa); apply ms_mul_vi; dsimp only; apply ms_add_vv
    dsimp only; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hPB]; exact lpb)
    apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply ms_add_vi; dsimp only
    apply vkPoly_wp_load64 (by rw [hPB]; exact lpc); apply ms_mul_vi; dsimp only; apply ms_add_vv
    dsimp only; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hPB]; exact lpd)
    -- Duplicate-plane loop `while (mp < mi && is_dup_pl == 0)`
    floop_inv (inv := fun (isDup, mp, ()) mlP => mlM = mlP ∧ mp.toNat ≤ mi.toNat)
      (μ := fun (_, mp, ()) => mi.toNat - mp.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _⟩
    rename_i ihMp hmpLe
    intro JexP ⟨hJexP, _⟩
    suffices hExitP : JexP.1 () mlM by
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hExitP }
      intro hcMpLt; have hmpLt : mp.toNat < mi.toNat := vkPoly_ult_true hcMpLt
      apply ms_wp_cmp_jnz_e; · { intro _; exact hExitP }
      intro _; have ⟨_, _, _, _, lqa, lqb, lqc, lqd⟩ := hPlM.2 mp.toNat (by omega)
      have hQB := ms_mul_stride plPtr mp 32
      apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
      apply vkPoly_wp_load64 (by rw [hQB]; exact lqa); apply ms_mul_vi; dsimp only; apply ms_add_vv
      dsimp only; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hQB]; exact lqb)
      apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply ms_add_vi; dsimp only
      apply vkPoly_wp_load64 (by rw [hQB]; exact lqc); apply ms_mul_vi; dsimp only; apply ms_add_vv
      dsimp only; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hQB]; exact lqd)
      intro JdP ⟨hJdP, _⟩
      have hGoMp : ∀ d' : BitVec 64, JdP.1 (d', ()) mlM := fun d' => hJdP _ mlM (by
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ihMp (d', mp + 1, ()) mlM (ms_inc_dec hmpLt (by omega))
          ⟨rfl, ms_inc_le hmpLt (by omega)⟩)
      apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hGoMp isDup }
      intro _; apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hGoMp isDup }
      intro _; apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hGoMp isDup }
      intro _; apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only; apply ms_add_vv; dsimp only
      apply ms_mul_vv; dsimp only; apply ms_add_vv; dsimp only
      apply ms_wp_cmp_jnz_e; · { intro _; exact hGoMp isDup }
      intro _; intro JdP2 ⟨hJdP2, _⟩
      have hGoMp2 : ∀ d' : BitVec 64, JdP2.1 (d', ()) mlM := fun d' => hJdP2 _ mlM (hGoMp d')
      apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hGoMp2 isDup }
      intro _; apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hGoMp2 isDup }
      intro _; apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hGoMp2 isDup }
      intro _; apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hGoMp2 isDup }
      intro _; apply ms_mul_vv; dsimp only; apply ms_mul_vv; dsimp only
      apply ms_wp_cmp_vv_jnz_e; · { intro _; exact hGoMp2 isDup }
      intro _; apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
      apply ms_wp_cmp_vv_jnz; · { intro _; exact hGoMp2 1#64 }
      · intro _; exact hGoMp2 isDup
    apply hJexP; dsimp only
    -- Join group for `if (is_dup_pl == 0)`
    intro Jdp ⟨hJdp, _⟩
    suffices hStepM : ∀ nf' nh' ml', mInv nf' nh' ml' → Jdp.1 (nf', nh', ()) ml' by
      apply ms_wp_cmp_jnz; rotate_left
      · intro _; exact hStepM nf nh mlM ⟨hNfS, hNfF, hNfL, hNhH,
          fvWsM, sWsM, fWsM, lWsM, heWsM, hFvLM, hSLM, hFLM, hLLM, hHeLM, hmM⟩
      intro _
      -- Incidence loop `while (vi < n_verts)`
      floop_inv (inv := fun (c, vi, ()) mlV => vi.toNat ≤ shV.hdr.nVerts ∧ c.toNat ≤ fvCap ∧
          ∃ fvWsV, fvWsV.length = fvCap ∧
            (∀ t, t < c.toNat → (fvWsV.getD t 0#64).toNat < shV.hdr.nVerts) ∧
            (array64 fvPtr fvWsV ⋆ array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆
             array64 lPtr lWsM ⋆ array64 hPtr heWsM ⋆ Eq mStat) mlV)
        (μ := fun (_, vi, ()) => shV.hdr.nVerts - vi.toNat)
      · fjump; exact ⟨Nat.zero_le _, Nat.zero_le _, fvWsM, hFvLM,
          fun _ h => False.elim (Nat.not_lt_zero _ h), hmM⟩
      rename_i mlV ihVi hviLe hcLe fvWsV hFvLV hFvOkV hmV
      constructor
      · intro hcViLt; dsimp only [Arg.val] at hcViLt
        have hviLt : vi.toNat < shV.hdr.nVerts := by
          have := vkPoly_ult_true hcViLt
          rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
        have hLvPV := vkPoly_load_eq hmV lvP
        have ⟨_, _, _, _, lvx, lvy, lvz, lvw⟩ := vkPoly_vertRo_frame hmV (hVRoStat vi.toNat hviLt)
        have hVB := ms_mul_stride vPtr vi 32
        apply vkPoly_wp_load64 hLvPV; apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only
        apply vkPoly_wp_load64 (by rw [hVB]; exact lvx); apply vkPoly_wp_load64 hLvPV
        apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply ms_add_vi; dsimp only
        apply vkPoly_wp_load64 (by rw [hVB]; exact lvy); apply vkPoly_wp_load64 hLvPV
        apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply ms_add_vi; dsimp only
        apply vkPoly_wp_load64 (by rw [hVB]; exact lvz); apply vkPoly_wp_load64 hLvPV
        apply ms_mul_vi; dsimp only; apply ms_add_vv; dsimp only; apply ms_add_vi; dsimp only
        apply vkPoly_wp_load64 (by rw [hVB]; exact lvw); apply ms_mul_vv; dsimp only
        apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
        apply ms_mul_vv; dsimp only; apply ms_add_vv; dsimp only; apply ms_wp_carry_add; intro _
        apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
        apply ms_add_vv; dsimp only; apply ms_add_vv; dsimp only; apply ms_mul_vv; dsimp only
        apply ms_add_vv; dsimp only; apply ms_wp_carry_add; intro _
        apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
        apply ms_add_vv; dsimp only; apply ms_add_vv; dsimp only; apply ms_mul_vv; dsimp only
        apply ms_add_vv; dsimp only; apply ms_wp_carry_add; intro _
        apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
        apply ms_add_vv; dsimp only; apply ms_add_vv; dsimp only
        intro Jc ⟨hJc, _⟩
        have hGoVi : ∀ c' fvWs' ml', c'.toNat ≤ fvCap → fvWs'.length = fvCap →
            (∀ t, t < c'.toNat → (fvWs'.getD t 0#64).toNat < shV.hdr.nVerts) →
            (array64 fvPtr fvWs' ⋆ array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆
             array64 lPtr lWsM ⋆ array64 hPtr heWsM ⋆ Eq mStat) ml' →
            Jc.1 (c', ()) ml' := fun c' fvWs' ml' hc' hfL' hOk' hm' => hJc _ ml' (by
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ihVi (c', vi + 1, ()) ml' (ms_inc_dec hviLt (by omega))
            ⟨ms_inc_le hviLt (by omega), hc', fvWs', hfL', hOk', hm'⟩)
        apply ms_wp_cmp_jnz_e; · { intro _; exact hGoVi c fvWsV mlV hcLe hFvLV hFvOkV hmV }
        intro _; apply ms_wp_cmp_jnz_e; · { intro _; exact hGoVi c fvWsV mlV hcLe hFvLV hFvOkV hmV }
        intro _; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lfvC)
        apply ms_wp_cmp_vv_jnz
        · intro _; exact hQ 5#64 _ mlV (Or.inr (Or.inr (Or.inl rfl)))
            (hPackErr fvWsV sWsM fWsM lWsM heWsM mlV hFvLV hSLM hFLM hLLM hHeLM hmV)
            (fun h => by cases h)
        intro hcCFit
        have hcLtCap : c.toNat < fvCap := by
          have := vkPoly_uge_false hcCFit; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
        have ⟨hStFv, hmFv⟩ := vkPoly_stFlat c vi (by omega) (by fperm hmV :
          (array64 fvPtr fvWsV ⋆ (array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆
           array64 lPtr lWsM ⋆ array64 hPtr heWsM ⋆ Eq mStat)) mlV)
        apply vkPoly_wp_load64 (vkPoly_load_eq hmV lfvP); apply ms_mul_vi; dsimp only
        apply ms_add_vv; dsimp only; apply vkPoly_wp_store64 hStFv; apply ms_add_vi; dsimp only
        have hIncC := vkPoly_bv64_add1_toNat (x := c) (by omega)
        refine hGoVi (c + 1) (fvWsV.set c.toNat vi) _ (by omega) (by simp [hFvLV])
          (fun t ht => ?_) (by fperm hmFv)
        rw [hIncC] at ht; by_cases heq : t = c.toNat
        · subst heq; rw [vkPoly_getD_set_self _ (by omega)]; exact hviLt
        · rw [vkPoly_getD_set_ne _ (Ne.symm heq)]; exact hFvOkV t (by omega)
      -- Incidence loop finished: `if (c >= 3)`
      intro _; intro Jc3 ⟨hJc3, _⟩
      suffices hStepC3 : ∀ nf' nh' ml', mInv nf' nh' ml' → Jc3.1 (nf', nh', ()) ml' by
        apply ms_wp_cmp_jnz; rotate_left
        · intro _; exact hStepC3 nf nh mlV ⟨hNfS, hNfF, hNfL, hNhH,
            fvWsV, sWsM, fWsM, lWsM, heWsM, hFvLV, hSLM, hFLM, hLLM, hHeLM, hmV⟩
        intro hcGe3
        have hcGe3N : 3 ≤ c.toNat := by
          have := vkPoly_uge_true hcGe3; rw [show (3 : BitVec 64).toNat = 3 from rfl] at this
          exact this
        have hFail5V : Q (5#64, ()) mlV := hQ 5#64 _ mlV (Or.inr (Or.inr (Or.inl rfl)))
          (hPackErr fvWsV sWsM fWsM lWsM heWsM mlV hFvLV hSLM hFLM hLLM hHeLM hmV)
          (fun h => by cases h)
        apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lsC)
        apply ms_wp_cmp_vv_jnz; · (intro _; exact hFail5V)
        intro hcS; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lfC)
        apply ms_wp_cmp_vv_jnz; · (intro _; exact hFail5V)
        intro hcF; apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmV llC)
        apply ms_wp_cmp_vv_jnz; · (intro _; exact hFail5V)
        intro hcL; apply ms_add_vv; dsimp only; apply ms_add_vi; dsimp only
        apply vkPoly_wp_load64 (vkPoly_load_eq hmV lhC)
        apply ms_wp_cmp_vv_jnz; · (intro _; exact hFail5V)
        intro hcH
        have hNfLtS : nf.toNat < caps.sCap := by
          have := vkPoly_uge_false hcS; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
        have hNfLtF : nf.toNat < caps.fCap := by
          have := vkPoly_uge_false hcF; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
        have hNfLtL : nf.toNat < caps.lCap := by
          have := vkPoly_uge_false hcL; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
        have hNhAddN : (nh + c).toNat = nh.toNat + c.toNat := vkPoly_bv64_add_toNat (by omega)
        have hNhFit : nh.toNat + c.toNat ≤ caps.heCap := by
          have := vkPoly_ugt_false hcH; rw [hNhAddN, vkPoly_bv64_ofNat_toNat (by omega)] at this
          omega
        intro Jaa ⟨hJaa, _⟩; suffices h : ∀ a, Jaa.1 (a, ()) mlV from ⟨fun _ => h _, fun _ => h _⟩
        intro aa; apply hJaa; intro Jab ⟨hJab, _⟩
        suffices h : ∀ a, Jab.1 (a, ()) mlV from ⟨fun _ => h _, fun _ => h _⟩
        intro ab; apply hJab; intro Jac ⟨hJac, _⟩
        suffices h : ∀ a, Jac.1 (a, ()) mlV from ⟨fun _ => h _, fun _ => h _⟩
        intro ac; apply hJac; intro Jpr ⟨hJpr, _⟩
        suffices hKpr : ∀ proj, Jpr.1 (proj, ()) mlV by
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]; intro J1 ⟨hJ1, _⟩
          have hB : ∀ J : Cont [i64], (∀ x, J (x, ()) mlV) → ∀ Js : Tup Cont [[i64]],
              Closed Γ Q X (Blocks.cons (fun p : Tup Val [i64] =>
                Expr.jump J (Arg.var p.fst, ())) Blocks.nil) Js →
              ∀ x y, (x → Js.1 (y, ()) mlV) := fun _ hJ _ ⟨hJs, _⟩ _ _ _ => hJs _ mlV (hJ _)
          have hE : J1.1 () mlV := hJ1 () mlV (by
            intro Jp2 ⟨hJp2, _⟩; intro J2 ⟨hJ2, _⟩
            have hP2 : ∀ x, Jp2.1 (x, ()) mlV := fun x => hJp2 _ mlV (hKpr x)
            have hE2 : J2.1 () mlV := hJ2 () mlV fun Js hJs =>
              ⟨hB _ hP2 Js hJs _ _, hB _ hP2 Js hJs _ _⟩
            exact ⟨fun _ => ⟨fun _ Js hJs => ⟨hB _ hP2 Js hJs _ _, hB _ hP2 Js hJs _ _⟩,
              fun _ => hE2⟩, fun _ => hE2⟩)
          exact ⟨fun _ => ⟨fun _ Js hJs => ⟨hB _ hKpr Js hJs _ _, hB _ hKpr Js hJs _ _⟩,
            fun _ => hE⟩, fun _ => hE⟩
        intro proj; apply hJpr; apply vkPoly_wp_load64 (vkPoly_load_eq hmV lfvP)
        apply wp_call_of_spec; apply hSort; dsimp only [vals, Arg.val]
        refine ⟨vPtr, sPtr, fPtr, lPtr, hPtr, caps, shV.hdr.nVerts, fvWsV,
          array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆ array64 lPtr lWsM ⋆ array64 hPtr heWsM ⋆
            Eq mStat, hcGe3N, by omega, by omega, hNvLeCap, hVC, hFvOkV, by fperm hmV,
          fun mR hRm => ⟨vkPoly_load_eq hRm lvP, vkPoly_load_eq hRm lvC, vkPoly_load_eq hRm lsP,
            vkPoly_load_eq hRm lfP, vkPoly_load_eq hRm llP, vkPoly_load_eq hRm lhP,
            fun vi hvi => ⟨vkPolyDecVert vWs1 vi, vkPoly_vertRo_frame hRm (hVRoStat vi hvi)⟩⟩,
          fun fvWsS mS hFvLS hmS _ => ?_⟩
        let rS := (array64 fvPtr fvWsS ⋆ array64 fPtr fWsM ⋆ array64 lPtr lWsM ⋆
          array64 hPtr heWsM) ⋆ Eq mStat
        apply ms_wp_stSurf8 (R := rS) hSLM hNfLtS (fun _ _ h0 => vkPoly_load_eq2 h0 lsP)
          (by fperm hmS); intro mS1 hmS1
        let sWs1' := (((((((sWsM.set (8 * nf.toNat) 0#64).set
          (8 * nf.toNat + 1) (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a)).set
          (8 * nf.toNat + 2) (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b)).set
          (8 * nf.toNat + 3) (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c)).set
          (8 * nf.toNat + 4) (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).d)).set
          (8 * nf.toNat + 5) 1#64).set (8 * nf.toNat + 6) 0#64).set (8 * nf.toNat + 7) mi
        let rF := (array64 sPtr sWs1' ⋆ array64 fvPtr fvWsS ⋆ array64 lPtr lWsM ⋆
          array64 hPtr heWsM) ⋆ Eq mStat
        apply ms_wp_stFace4 (R := rF) hFLM hNfLtF (fun _ _ h0 => vkPoly_load_eq2 h0 lfP)
          (by fperm hmS1); intro mS2 hmS2
        let fWs1' := (((fWsM.set (4 * nf.toNat) nf).set (4 * nf.toNat + 1) nf).set
          (4 * nf.toNat + 2) 1#64).set (4 * nf.toNat + 3) mi
        let rL := (array64 fPtr fWs1' ⋆ array64 sPtr sWs1' ⋆ array64 fvPtr fvWsS ⋆
          array64 hPtr heWsM) ⋆ Eq mStat
        apply ms_wp_stLoop4 (R := rL) hLLM hNfLtL (fun _ _ h0 => vkPoly_load_eq2 h0 llP)
          (by fperm hmS2); intro mS3 hmS3
        let lWs1' := (((lWsM.set (4 * nf.toNat) nf).set (4 * nf.toNat + 1) nh).set
          (4 * nf.toNat + 2) c).set (4 * nf.toNat + 3) 0#64
        let rHe := (array64 fvPtr fvWsS ⋆ array64 sPtr sWs1' ⋆ array64 fPtr fWs1' ⋆
          array64 lPtr lWs1') ⋆ Eq mStat
        floop_inv (inv := fun (ei, ()) mlE => ei.toNat ≤ c.toNat ∧
            ∃ heWsE, heWsE.length = 6 * caps.heCap ∧ (array64 hPtr heWsE ⋆ rHe) mlE)
          (μ := fun (ei, ()) => c.toNat - ei.toNat)
        · fjump; exact ⟨Nat.zero_le _, heWsM, hHeLM, by fperm hmS3⟩
        rename_i mlE ihE heiLe heWsE hHeLE hmE
        constructor
        · intro hcEiLt; dsimp only [Arg.val] at hcEiLt
          have heiLt : ei.toNat < c.toNat := vkPoly_ult_true hcEiLt
          have hNhEiN : (nh + ei).toNat = nh.toNat + ei.toNat := vkPoly_bv64_add_toNat (by omega)
          apply ms_add_vi; dsimp only
          intro Jen ⟨hJen, _⟩
          suffices hKen : ∀ en, en.toNat < c.toNat → Jen.1 (en, ()) mlE by
            apply ms_wp_cmp_vv_jnz; · (intro _; exact hKen 0#64 (by show 0 < c.toNat; omega))
            intro hcNeC
            have hIncE := vkPoly_bv64_add1_toNat (x := ei) (by omega)
            have hNeC : (ei + 1).toNat ≠ c.toNat := fun h =>
              vkPoly_eq_false hcNeC (BitVec.eq_of_toNat_eq h)
            exact hKen (ei + 1) (by omega)
          intro en henLt; apply hJen; dsimp only
          apply ms_sub_vi; dsimp only
          intro Jep ⟨hJep, _⟩
          suffices hKep : ∀ ep, Jep.1 (ep, ()) mlE by
            apply ms_wp_cmp_jnz; · (intro _; apply ms_sub_vi; dsimp only; exact hKep _)
            intro _; exact hKep _
          intro ep; apply hJep; dsimp only
          have hLoadFv : ∀ (idx : BitVec 64) (ws : List (BitVec 64)) (m0 : Mem 64),
              idx.toNat < c.toNat → (array64 hPtr ws ⋆ rHe) m0 →
              loadVal m0 i64 (fvPtr + idx * 8#64) = some (fvWsS.getD idx.toNat 0#64) :=
            fun idx _ _ hIdx h0 => by
              rw [ms_mul_stride]; exact ms_load_arr_fv idx.toNat (by omega) h0
          apply ms_wp_stHe6 (R := rHe) hHeLE (by rw [hNhEiN]; omega)
            (fun _ _ h0 => vkPoly_load_eq2 h0 lhP) (fun _ _ h0 => vkPoly_load_eq2 h0 lfvP)
            (hLoadFv ei heWsE mlE heiLt hmE) (fun ws m0 h0 => hLoadFv en ws m0 henLt h0) hmE
          intro mlE1 hmE1
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ihE (ei + 1, ()) mlE1 (ms_inc_dec heiLt (by omega))
            ⟨ms_inc_le heiLt (by omega), _, by simp [hHeLE], hmE1⟩
        intro _
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        have hIncNf := vkPoly_bv64_add1_toNat (x := nf) (by omega)
        exact hStepC3 (nf + 1) (nh + c) mlE ⟨by omega, by omega, by omega, by rw [hNhAddN]; omega,
          fvWsS, sWs1', fWs1', lWs1', heWsE, hFvLS.trans hFvLV, by simp [sWs1', hSLM],
          by simp [fWs1', hFLM], by simp [lWs1', hLLM], hHeLE, by fperm hmE⟩
      intro nf' nh' ml' hInv'; exact hJc3 _ ml' (hStepM nf' nh' ml' hInv')
    intro nf' nh' ml' hInv'
    exact hJdp _ ml' (by
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ihM (mi + 1, nf', nh', ()) ml' (ms_inc_dec hmiLt (by have := hPlRo0.1; omega))
        ⟨ms_inc_le hmiLt (by have := hPlRo0.1; omega), hInv'⟩)
  -- Main plane loop done: check `nf ≥ 4 && nh ≥ 12`, pair twins, write `out_hdr`, check_shell_wf!
  intro _
  have hFail3M : Q (3#64, ()) mlM := hQ 3#64 _ mlM (Or.inr (Or.inl rfl))
    (hPackErr fvWsM sWsM fWsM lWsM heWsM mlM hFvLM hSLM hFLM hLLM hHeLM hmM) (fun h => by cases h)
  apply ms_wp_cmp_jnz; · (intro _; exact hFail3M)
  intro hcNfGe4; apply ms_wp_cmp_jnz; · (intro _; exact hFail3M)
  intro hcNhGe12
  have hNfGe4 : 4 ≤ nf.toNat := by
    have := vkPoly_ult_false hcNfGe4; dsimp only at this
    rw [show (4 : BitVec 64).toNat = 4 from rfl] at this; omega
  have hNhGe12 : 12 ≤ nh.toNat := by
    have := vkPoly_ult_false hcNhGe12; dsimp only at this
    rw [show (12 : BitVec 64).toNat = 12 from rfl] at this; omega
  let rPair := array64 fvPtr fvWsM ⋆ array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆
    array64 lPtr lWsM ⋆ Eq mStat
  have hmPair0 := ms_mat_pair_split (n := 6 * nh.toNat)
    (by fperm hmM : (array64 hPtr heWsM ⋆ rPair) mlM)
  apply ms_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmM lhP)
  apply wp_call_of_spec; apply hPair; dsimp only [vals, Arg.val]
  refine ⟨heWsM.take (6 * nh.toNat),
    array64 (hPtr + BitVec.ofNat 64 (8 * (heWsM.take (6 * nh.toNat)).length))
      (heWsM.drop (6 * nh.toNat)) ⋆ rPair,
    by simp [hHeLM]; omega, by omega, hmPair0, fun rcP wsP mP hRcP hWsPL hmP _ => ?_⟩
  have hmP' : (array64 fvPtr fvWsM ⋆ array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆ array64 lPtr lWsM ⋆
      array64 hPtr (wsP ++ heWsM.drop (6 * nh.toNat)) ⋆ Eq mStat) mP := by
    have := ms_mat_pair_merge (by omega) hWsPL hmP; fperm this
  have hHeLP : (wsP ++ heWsM.drop (6 * nh.toNat)).length = 6 * caps.heCap := by
    simp [hWsPL, hHeLM]; omega
  apply ms_wp_cmp_jnz
  · intro _; exact hQ 3#64 _ mP (Or.inr (Or.inl rfl))
      (hPackErr fvWsM sWsM fWsM lWsM _ mP hFvLM hSLM hFLM hLLM hHeLP hmP') (fun h => by cases h)
  intro _
  have hmHdr0 : (array64 outHdrPtr hWs1 ⋆
      (array64 workPtr ([fvPtr, BitVec.ofNat 64 fvCap, auxPtr, BitVec.ofNat 64 auxCap] ++ tmpWs1) ⋆
       array64 fvPtr fvWsM ⋆ VkPolyWordsBuf auxPtr auxCap ⋆
       array64 outBufsPtr
         [vPtr, BitVec.ofNat 64 caps.vCap, sPtr, BitVec.ofNat 64 caps.sCap,
          fPtr, BitVec.ofNat 64 caps.fCap, lPtr, BitVec.ofNat 64 caps.lCap,
          hPtr, BitVec.ofNat 64 caps.heCap] ⋆
       array64 vPtr vWs1 ⋆ array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆ array64 lPtr lWsM ⋆
       array64 hPtr (wsP ++ heWsM.drop (6 * nh.toNat)) ⋆ R)) mP := by
    have h := vkPoly_sep_eq_weaken hStat (by fperm hmP' :
      ((array64 fvPtr fvWsM ⋆ array64 sPtr sWsM ⋆ array64 fPtr fWsM ⋆ array64 lPtr lWsM ⋆
        array64 hPtr (wsP ++ heWsM.drop (6 * nh.toNat))) ⋆ Eq mStat) mP)
    fperm h
  have ⟨hH0, hH1, hH2, hH3, hH4, hH5, hH6, hH7, hmFinPack, hShRoFin, hDecFin, hVertsEq⟩ :=
    ms_mat_hdr_write hFv56 hAux56 hTL1 hVC hSC hFC hLC hHC hhL1 hvL1 hFvLM hSLM hFLM hLLM hHeLP
      hNvLeCap hNfS hNfF hNfL hNhH hShVEq hmHdr0
  apply vkPoly_wp_store64 hH0; apply ms_add_vi; dsimp only; apply vkPoly_wp_store64 hH1
  apply ms_add_vi; dsimp only; apply vkPoly_wp_store64 hH2; apply ms_add_vi; dsimp only
  apply vkPoly_wp_store64 hH3; apply ms_add_vi; dsimp only; apply vkPoly_wp_store64 hH4
  apply ms_add_vi; dsimp only; apply vkPoly_wp_store64 hH5; apply ms_add_vi; dsimp only
  apply vkPoly_wp_store64 hH6; apply ms_add_vi; dsimp only; apply vkPoly_wp_store64 hH7
  apply wp_call_of_spec; apply hWf; dsimp only [vals, Arg.val]
  refine ⟨_, caps, hShRoFin, fun rcW hRcW hWfIff => ?_⟩
  refine hQ rcW _ _ (by rcases hRcW with rfl | rfl; · exact Or.inl rfl
                        exact Or.inr (Or.inr (Or.inr rfl))) hmFinPack (fun h1 => ?_)
  exact ⟨hkGe4, hkLe64, hAllBnd, (hWfIff.mp h1).1,
    by dsimp only [vkPolyDecShell]; rw [hDecFin]; exact hNvGe4,
    by dsimp only [vkPolyDecShell]; rw [hDecFin]; exact hNfGe4,
    by dsimp only [vkPolyDecShell]; rw [hDecFin]; exact hNhGe12,
    fun v hv => by
      have hv' : v < shV.verts.length := hVertsEq ▸ hv
      have h2 := (hVertsOk v hv').2
      simpa [hVertsEq] using h2⟩

#assert_std3 brep_vk_materialize_hspaces_wp

end LeanQbe.T.Examples.BRep.Proofs
