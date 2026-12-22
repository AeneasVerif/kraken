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
# FrameCalc V2.10 Exact BSP Face-Verification & Shell-to-BSP WP Proofs (`33`, `34`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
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

/-! ## 1. Pure-GPR Stepping, Framing, & BSP Verification Helpers -/

private theorem bf_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem bf_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem bf_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem bf_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem bf_sext32_0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0#32, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift1, vals, Arg.val]
  have heq : BitVec.signExtend 64 0#32 = 0#64 := by decide
  rw [heq]; exact h

private theorem bf_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem bf_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem bf_sub_neg {v : Int} (h1 : -(2 ^ 56 : Int) ≤ v) (h2 : v ≤ 2 ^ 56) :
    ((0 : BitVec 64) - BitVec.ofInt 64 v).toInt = -v := by
  rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl,
    vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem bf_array64_append (base : BitVec 64) (xs ys : List (BitVec 64)) :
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

private theorem bf_mul_stride (base idx stride : BitVec 64) :
    base + idx * stride = base + BitVec.ofNat 64 (stride.toNat * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem bf_wp_group0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {P : Mem 64 → Prop} {k : Tup Val [] → Expr Val Cont rs}
    {body : Tup Cont [[]] → Expr Val Cont rs}
    (hk : ∀ m', P m' → wp Γ Q X (k ()) m')
    (hb : ∀ (J : Cont []), (∀ m', P m' → J () m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons k Blocks.nil) body) m := by
  intro J ⟨hJ, _⟩
  exact hb J.1 (fun m' hp => hJ () m' (hk m' hp))

private theorem bf_wp_group1 {Γ : Env} {rs : List Ty} {t : Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64}
    {k : Tup Val [t] → Expr Val Cont rs} {body : Tup Cont [[t]] → Expr Val Cont rs}
    (hk : ∀ x, wp Γ Q X (k (x, ())) m)
    (hb : ∀ (J : Cont [t]), (∀ x, J (x, ()) m) → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons k Blocks.nil) body) m := by
  intro J ⟨hJ, _⟩
  exact hb J.1 (fun x => hJ (x, ()) m (hk x))

private theorem bf_wp_group4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {k : Tup Val [i64, i64, i64, i64] → Expr Val Cont rs}
    {body : Tup Cont [[i64, i64, i64, i64]] → Expr Val Cont rs}
    (hk : ∀ a b c d m', P a b c d m' → wp Γ Q X (k (a, b, c, d, ())) m')
    (hb : ∀ (J : Cont [i64, i64, i64, i64]),
      (∀ a b c d m', P a b c d m' → J (a, b, c, d, ()) m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons k Blocks.nil) body) m := by
  intro J ⟨hJ, _⟩
  exact hb J.1 (fun a b c d m' hp => hJ (a, b, c, d, ()) m' (hk a b c d m' hp))

private theorem bf_wp_ldBaseF {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {ptr base idx stride off v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h1 : loadVal m i64 ptr = some base)
    (h2 : loadVal m i64 (base + BitVec.ofNat 64 (stride.toNat * idx.toNat) + off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var ptr) fun b =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm stride, ())) fun p0 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b, Arg.var p0.fst, ())) fun p1 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1.fst, Arg.imm off, ())) fun p2 =>
              Expr.load i64 (Arg.var p2.fst) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  exact ⟨base, h1, v, by rw [bf_mul_stride]; exact h2, hk⟩

private theorem bf_wp_ldBaseF0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {ptr base idx stride v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h1 : loadVal m i64 ptr = some base)
    (h2 : loadVal m i64 (base + BitVec.ofNat 64 (stride.toNat * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var ptr) fun b =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm stride, ())) fun p0 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b, Arg.var p0.fst, ())) fun p1 =>
            Expr.load i64 (Arg.var p1.fst) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  exact ⟨base, h1, v, by rw [bf_mul_stride]; exact h2, hk⟩

private theorem bf_wp_ldPtrF {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {ptr pOff base idx stride off v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h1 : loadVal m i64 (ptr + pOff) = some base)
    (h2 : loadVal m i64 (base + BitVec.ofNat 64 (stride.toNat * idx.toNat) + off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ptr, Arg.imm pOff, ())) fun bp =>
        Expr.load i64 (Arg.var bp.fst) fun b =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm stride, ())) fun p0 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b, Arg.var p0.fst, ())) fun p1 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1.fst, Arg.imm off, ())) fun p2 =>
                Expr.load i64 (Arg.var p2.fst) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  exact ⟨base, h1, v, by rw [bf_mul_stride]; exact h2, hk⟩

private theorem bf_wp_ldPtrF0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {ptr pOff base idx stride v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h1 : loadVal m i64 (ptr + pOff) = some base)
    (h2 : loadVal m i64 (base + BitVec.ofNat 64 (stride.toNat * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ptr, Arg.imm pOff, ())) fun bp =>
        Expr.load i64 (Arg.var bp.fst) fun b =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm stride, ())) fun p0 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b, Arg.var p0.fst, ())) fun p1 =>
              Expr.load i64 (Arg.var p1.fst) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  exact ⟨base, h1, v, by rw [bf_mul_stride]; exact h2, hk⟩

private theorem bf_wp_ldTriEv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {workPtr ev eo tPtr off ti v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hEv : loadVal m i64 (workPtr + 64#64) = some ev)
    (hEo : loadVal m i64 (workPtr + 72#64) = some eo)
    (hTp : loadVal m i64 (eo + 40#64) = some tPtr)
    (hTi : loadVal m i64 (tPtr + BitVec.signExtend 64 0#32 * 24#64 + off) = some ti)
    (hV : loadVal m i64 (ev + ti * 8#64) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 64#64, ())) fun p0 =>
        Expr.load i64 (Arg.var p0.fst) fun ev' =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 72#64, ())) fun p1 =>
            Expr.load i64 (Arg.var p1.fst) fun eo' =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var eo', Arg.imm 40#64, ())) fun p2 =>
                Expr.load i64 (Arg.var p2.fst) fun tp =>
                  Expr.let_ (Op.mk (OpCode.sext 32 64) (Arg.imm 0#32, ())) fun z =>
                    Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var z.fst, Arg.imm 24#64, ())) fun p3 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tp, Arg.var p3.fst, ())) fun p4 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p4.fst, Arg.imm off, ()))
                          fun p5 =>
                          Expr.load i64 (Arg.var p5.fst) fun ti' =>
                            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ti', Arg.imm 8#64, ()))
                              fun p6 =>
                              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ev', Arg.var p6.fst, ()))
                                fun p7 => Expr.load i64 (Arg.var p7.fst) k) m :=
  ⟨ev, hEv, eo, hEo, tPtr, hTp, ti, hTi, v, hV, hk⟩

private theorem bf_set_app_r {α : Type _} {xs ys : List α} {i : Nat} {v : α}
    (h : xs.length ≤ i) : (xs ++ ys).set i v = xs ++ ys.set (i - xs.length) v := by
  rw [List.set_append]; simp [Nat.not_lt.mpr h]

private theorem bf_blocks_get_here {rs ts : List Ty} {tss : List (List Ty)}
    (f : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs tss) (x : Tup Val ts) :
    (Blocks.cons f bs).get Member.here x = f x := rfl

private theorem bf_getD_set_eq {ws : List (BitVec 64)} {i : Nat} {v : BitVec 64}
    (hi : i < ws.length) : (ws.set i v).getD i 0#64 = v :=
  vkPoly_getD_set_self ws hi v

private theorem bf_getD_set_ne {ws : List (BitVec 64)} {i j : Nat} {v : BitVec 64}
    (hne : j ≠ i) : (ws.set i v).getD j 0#64 = ws.getD j 0#64 :=
  vkPoly_getD_set_ne ws (Ne.symm hne) v

private theorem bf_load_arr {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} (idx : Nat) (hi : idx < ws.length) (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some (ws.getD idx 0#64) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact vkPoly_load_arr_idx idx hi hm

private theorem bf_load_arr_eq {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 64)}
    {m : Mem 64} {v : BitVec 64} (idx : Nat) (heq : ws[idx]? = some v)
    (hm : (array64 base ws ⋆ R) m) :
    loadVal m i64 (base + BitVec.ofNat 64 (8 * idx)) = some v := by
  have hi : idx < ws.length := by
    cases Nat.lt_or_ge idx ws.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at heq; cases heq
  have h0 := vkPoly_load_arr_idx idx hi hm
  rw [List.getElem?_eq_getElem hi] at heq; injection heq with hEq; rwa [hEq] at h0

private theorem bf_surf_plane_bdd {sh : VkPolyShellModel} (hPwf : VkPolyPlanarGridShellWf sh)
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

private theorem bf_pt2Ro_of_array64 {p : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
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
    exact bf_load_arr (2 * i) (by omega) hm
  · rw [BitVec.ofInt_toInt]
    have h1 := bf_load_arr (2 * i + 1) (by omega) hm
    have hOff : p + BitVec.ofNat 64 (8 * (2 * i + 1)) = p + BitVec.ofNat 64 (16 * i) + 8#64 := by
      rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rwa [hOff] at h1

private theorem bf_loop2Ro_of_array64 {p : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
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
    exact bf_load_arr (2 * i) (by omega) hm
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h1 := bf_load_arr (2 * i + 1) (by omega) hm
    have hOff : p + BitVec.ofNat 64 (8 * (2 * i + 1)) = p + BitVec.ofNat 64 (16 * i) + 8#64 := by
      rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rwa [hOff] at h1

private theorem bf_bspBuf_ro {bspPtr : BitVec 64} {bCap : Nat} {nodes : List Bsp3DNodeModel}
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
    bf_load_arr_eq 2 (by simp) hmAll, by omega, fun i hi => ?_⟩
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
    exact bf_load_arr (8 * i) (by omega) hmN
  · rw [BitVec.ofInt_toInt, ← hOff 1 (by omega)]; exact bf_load_arr (8 * i + 1) (by omega) hmN
  · rw [BitVec.ofInt_toInt, ← hOff 2 (by omega)]; exact bf_load_arr (8 * i + 2) (by omega) hmN
  · rw [BitVec.ofInt_toInt, ← hOff 3 (by omega)]; exact bf_load_arr (8 * i + 3) (by omega) hmN
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hOff 4 (by omega)]
    exact bf_load_arr (8 * i + 4) (by omega) hmN
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hOff 5 (by omega)]
    exact bf_load_arr (8 * i + 5) (by omega) hmN
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hOff 6 (by omega)]
    exact bf_load_arr (8 * i + 6) (by omega) hmN
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hOff 7 (by omega)]
    exact bf_load_arr (8 * i + 7) (by omega) hmN

private theorem bf_evalPlane3_bv64 {v0 v1 v2 : VkPolyVertModel} {pa pb pc pd : BitVec 64}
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
    (pa * pxBv + pb * pyBv + pc * pzBv + pd * 3).toInt =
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
      pc * (BitVec.ofInt 64 v0.z + BitVec.ofInt 64 v1.z + BitVec.ofInt 64 v2.z) + pd * 3 =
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

private theorem bf_faceSide_inI64 {nd : Bsp3DNodeModel} {pl : Plane3D} {px py pz ds : Int}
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

/-! ## 2. Zero-`fperm` State & Combinators for `33`: `brep_vk_bsp_verify_faces_wp` -/

private def bfVfMem (workPtr ep el ev eo : BitVec 64) (rCap hCap tCap : Nat)
    (wHdr12 tmpWs epWs elWs evWs : List (BitVec 64))
    (restW0 bspR : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆ array64 el elWs ⋆
  array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR

private theorem bf_vf_lwh {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 64} (idx : Nat) (h12 : idx < 12) (hL12 : wHdr12.length = 12)
    (heq : wHdr12[idx]? = some v)
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m) :
    loadVal m i64 (workPtr + BitVec.ofNat 64 (8 * idx)) = some v := by
  unfold bfVfMem at hm
  have hApp : (wHdr12 ++ tmpWs)[idx]? = some v := by
    rw [List.getElem?_append_left (by omega)]; exact heq
  exact bf_load_arr_eq idx hApp
    (show (array64 workPtr (wHdr12 ++ tmpWs) ⋆ (array64 ep epWs ⋆ array64 el elWs ⋆
      array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m by fperm hm)

private theorem bf_vf_to_wh {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m) :
    (array64 workPtr (wHdr12 ++ tmpWs) ⋆ (array64 ep epWs ⋆ array64 el elWs ⋆
      array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m := by
  unfold bfVfMem at hm; fperm hm

private theorem bf_vf_of_wh {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 workPtr (wHdr12 ++ tmpWs) ⋆ (array64 ep epWs ⋆ array64 el elWs ⋆
      array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m) :
    bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m := by
  unfold bfVfMem; fperm hm

private theorem bf_vf_to_ep {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m) :
    (array64 ep epWs ⋆ (array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 el elWs ⋆
      array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m := by
  unfold bfVfMem at hm; fperm hm

private theorem bf_vf_of_ep {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 ep epWs ⋆ (array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 el elWs ⋆
      array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m) :
    bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m := by
  unfold bfVfMem; fperm hm

private theorem bf_vf_to_el {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m) :
    (array64 el elWs ⋆ (array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆
      array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m := by
  unfold bfVfMem at hm; fperm hm

private theorem bf_vf_of_el {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 el elWs ⋆ (array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆
      array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m) :
    bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m := by
  unfold bfVfMem; fperm hm

private theorem bf_vf_to_ev {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m) :
    (array64 ev evWs ⋆ (array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆
      array64 el elWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m := by
  unfold bfVfMem at hm; fperm hm

private theorem bf_vf_of_ev {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 ev evWs ⋆ (array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆
      array64 el elWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆ bspR)) m) :
    bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m := by
  unfold bfVfMem; fperm hm

private theorem bf_vf_to_eo {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m) :
    (VkPolyEarOutSlots eo rCap hCap tCap ⋆ (array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆
      array64 el elWs ⋆ array64 ev evWs ⋆ restW0 ⋆ bspR)) m := by
  unfold bfVfMem at hm; fperm hm

private theorem bf_vf_of_eo {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyEarOutSlots eo rCap hCap tCap ⋆
      (array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆
      array64 el elWs ⋆ array64 ev evWs ⋆ restW0 ⋆ bspR)) m) :
    bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m := by
  unfold bfVfMem; fperm hm

private theorem bf_vf_unpack {workPtr bspPtr : BitVec 64}
    {pCap sCap epCap elCap rCap hCap tCap bCap : Nat} {nodes : List Bsp3DNodeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
      VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m) :
    ∃ (fp sn ss sl ep el ev eo : BitVec 64) (tmpWs epWs elWs evWs : List (BitVec 64)),
      pCap < 2 ^ 56 ∧ sCap < 2 ^ 56 ∧ epCap < 2 ^ 56 ∧ elCap < 2 ^ 56 ∧
      tmpWs.length = 10 ∧ epWs.length = 2 * epCap ∧ elWs.length = 2 * elCap ∧
      evWs.length = epCap ∧
      bfVfMem workPtr ep el ev eo rCap hCap tCap
        [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
         ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap]
        tmpWs epWs elWs evWs
        (VkPolyWordsBuf fp pCap ⋆ VkPolyWordsBuf sn sCap ⋆
         VkPolyWordsBuf ss sCap ⋆ VkPolyWordsBuf sl sCap)
        (VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m := by
  have hmA : (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R)) m := by fperm hm0
  obtain ⟨mW, mBR, huW, hdjW,
    ⟨fp, sn, ss, sl, ep, el, ev, eo, tmpWs, hp56, hs56, hep56, hel56, hTmpL, hmW⟩,
    hmBR⟩ := sep_iff.mp hmA
  let w12 := [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
    ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap]
  let rW0 := VkPolyWordsBuf fp pCap ⋆ VkPolyWordsBuf sn sCap ⋆
    VkPolyWordsBuf ss sCap ⋆ VkPolyWordsBuf sl sCap
  have hmW1 : (array64 workPtr (w12 ++ tmpWs) ⋆ (VkPolyWordsBuf ep (2 * epCap) ⋆
      (VkPolyWordsBuf el (2 * elCap) ⋆ (VkPolyWordsBuf ev epCap ⋆
      (VkPolyEarOutSlots eo rCap hCap tCap ⋆ rW0))))) mW := by fperm hmW
  obtain ⟨mWh, m2, hu1, hdj1, hWh, hm2⟩ := sep_iff.mp hmW1
  obtain ⟨mEp, m3, hu2, hdj2, ⟨epWs, hEpL, hEpA⟩, hm3⟩ := sep_iff.mp hm2
  obtain ⟨mEl, m4, hu3, hdj3, ⟨elWs, hElL, hElA⟩, hm4⟩ := sep_iff.mp hm3
  obtain ⟨mEv, m5, hu4, hdj4, ⟨evWs, hEvL, hEvA⟩, hm5⟩ := sep_iff.mp hm4
  refine ⟨fp, sn, ss, sl, ep, el, ev, eo, tmpWs, epWs, elWs, evWs,
    hp56, hs56, hep56, hel56, hTmpL, hEpL, hElL, hEvL, ?_⟩
  have hmU : ((array64 workPtr (w12 ++ tmpWs) ⋆ (array64 ep epWs ⋆ (array64 el elWs ⋆
      (array64 ev evWs ⋆ (VkPolyEarOutSlots eo rCap hCap tCap ⋆ rW0))))) ⋆
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R)) m :=
    sep_iff.mpr ⟨mW, mBR, huW, hdjW,
      sep_iff.mpr ⟨mWh, m2, hu1, hdj1, hWh,
        sep_iff.mpr ⟨mEp, m3, hu2, hdj2, hEpA,
          sep_iff.mpr ⟨mEl, m4, hu3, hdj3, hElA,
            sep_iff.mpr ⟨mEv, m5, hu4, hdj4, hEvA, hm5⟩⟩⟩⟩, hmBR⟩
  unfold bfVfMem; fperm hmU

private theorem bf_vf_pack {workPtr bspPtr fp sn ss sl ep el ev eo : BitVec 64}
    {pCap sCap epCap elCap rCap hCap tCap bCap : Nat} {nodes : List Bsp3DNodeModel}
    {tmpWs epWs elWs evWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hp56 : pCap < 2 ^ 56) (hs56 : sCap < 2 ^ 56) (hep56 : epCap < 2 ^ 56) (hel56 : elCap < 2 ^ 56)
    (hTmpL : tmpWs.length = 10) (hEpL : epWs.length = 2 * epCap) (hElL : elWs.length = 2 * elCap)
    (hEvL : evWs.length = epCap)
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap
      [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
       ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap]
      tmpWs epWs elWs evWs
      (VkPolyWordsBuf fp pCap ⋆ VkPolyWordsBuf sn sCap ⋆
       VkPolyWordsBuf ss sCap ⋆ VkPolyWordsBuf sl sCap)
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m) :
    (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
     VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m := by
  let w12 := [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
    ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap]
  let rW0 := VkPolyWordsBuf fp pCap ⋆ VkPolyWordsBuf sn sCap ⋆
    VkPolyWordsBuf ss sCap ⋆ VkPolyWordsBuf sl sCap
  unfold bfVfMem at hm
  have hm1 : ((array64 workPtr (w12 ++ tmpWs) ⋆ (array64 ep epWs ⋆ (array64 el elWs ⋆
      (array64 ev evWs ⋆ (VkPolyEarOutSlots eo rCap hCap tCap ⋆ rW0))))) ⋆
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R)) m := by fperm hm
  obtain ⟨mW, mBR, huW, hdjW, hmW, hmBR⟩ := sep_iff.mp hm1
  obtain ⟨mWh, m2, hu1, hdj1, hWh, hm2⟩ := sep_iff.mp hmW
  obtain ⟨mEp, m3, hu2, hdj2, hEpA, hm3⟩ := sep_iff.mp hm2
  obtain ⟨mEl, m4, hu3, hdj3, hElA, hm4⟩ := sep_iff.mp hm3
  obtain ⟨mEv, m5, hu4, hdj4, hEvA, hm5⟩ := sep_iff.mp hm4
  have hWk : VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap mW := by
    refine ⟨fp, sn, ss, sl, ep, el, ev, eo, tmpWs, hp56, hs56, hep56, hel56, hTmpL, ?_⟩
    have hP : (array64 workPtr (w12 ++ tmpWs) ⋆ (VkPolyWordsBuf ep (2 * epCap) ⋆
        (VkPolyWordsBuf el (2 * elCap) ⋆ (VkPolyWordsBuf ev epCap ⋆
        (VkPolyEarOutSlots eo rCap hCap tCap ⋆ rW0))))) mW :=
      sep_iff.mpr ⟨mWh, m2, hu1, hdj1, hWh,
        sep_iff.mpr ⟨mEp, m3, hu2, hdj2, ⟨epWs, hEpL, hEpA⟩,
          sep_iff.mpr ⟨mEl, m4, hu3, hdj3, ⟨elWs, hElL, hElA⟩,
            sep_iff.mpr ⟨mEv, m5, hu4, hdj4, ⟨evWs, hEvL, hEvA⟩, hm5⟩⟩⟩⟩
    fperm hP
  have hOut : (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R)) m := sep_iff.mpr ⟨mW, mBR, huW, hdjW, hWk, hmBR⟩
  fperm hOut

private theorem bf_vf_shellRo {hdrPtr bufsPtr workPtr bspPtr ep el ev eo : BitVec 64}
    {rCap hCap tCap bCap : Nat} {sh : VkPolyShellModel} {caps : VkPolyCaps}
    {nodes : List Bsp3DNodeModel} {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)}
    {restW0 R : Mem 64 → Prop} {m : Mem 64}
    (hRoR : ∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR)
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m) :
    VkPolyShellRoAt hdrPtr bufsPtr sh caps m := by
  unfold bfVfMem at hm
  have hmR : ((array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆ array64 el elWs ⋆
      array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0 ⋆
      VkPolyBspBufAt bspPtr bCap nodes) ⋆ R) m := by fperm hm
  obtain ⟨m1, mR, hu, hdj, _, hRm⟩ := sep_iff.mp hmR
  exact vkPoly_shellRo_frame (A := Eq m1) (sep_iff.mpr ⟨m1, mR, hu, hdj, rfl, rfl⟩) (hRoR mR hRm)

private theorem bf_vf_bspRo {workPtr bspPtr ep el ev eo : BitVec 64}
    {rCap hCap tCap bCap : Nat} {nodes : List Bsp3DNodeModel}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 R : Mem 64 → Prop} {m : Mem 64}
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m) :
    ∃ nPtr : BitVec 64,
      loadVal m i64 bspPtr = some nPtr ∧
      loadVal m i64 (bspPtr + 16#64) = some (BitVec.ofNat 64 nodes.length) ∧
      VkPolyBspNodeRoArrayAt nPtr nodes m := by
  unfold bfVfMem at hm
  exact bf_bspBuf_ro (A := array64 workPtr (wHdr12 ++ tmpWs) ⋆ array64 ep epWs ⋆
    array64 el elWs ⋆ array64 ev evWs ⋆ VkPolyEarOutSlots eo rCap hCap tCap ⋆ restW0)
    (by fperm hm)

private theorem bf_vf_fqRo {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop} {m : Mem 64}
    (h12 : wHdr12.length = 12) (hT : tmpWs.length = 10)
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m) :
    VkPolyFaceSideQueryRoAt (workPtr + 112#64)
      ⟨(tmpWs.getD 2 0#64).toInt, (tmpWs.getD 3 0#64).toInt, (tmpWs.getD 4 0#64).toInt,
       (tmpWs.getD 5 0#64).toInt, (tmpWs.getD 6 0#64).toInt, (tmpWs.getD 7 0#64).toInt,
       (tmpWs.getD 8 0#64).toInt, (tmpWs.getD 9 0#64).toInt⟩ m := by
  have hmW := bf_vf_to_wh hm
  have hLd : ∀ j, j < 8 →
      loadVal m i64 (workPtr + 112#64 + BitVec.ofNat 64 (8 * j)) =
        some (tmpWs.getD (2 + j) 0#64) := fun j hj => by
    have h0 := bf_load_arr (14 + j) (by simp [h12, hT]; omega) hmW
    have hAddr : workPtr + BitVec.ofNat 64 (8 * (14 + j)) =
        workPtr + 112#64 + BitVec.ofNat 64 (8 * j) := by
      rw [show 8 * (14 + j) = 112 + 8 * j by omega, BitVec.ofNat_add, BitVec.add_assoc]
    have hGet : (wHdr12 ++ tmpWs).getD (14 + j) 0#64 = tmpWs.getD (2 + j) 0#64 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), show 14 + j - wHdr12.length = 2 + j by omega]
    rw [hAddr, hGet] at h0; exact h0
  refine ⟨vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
    vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
    vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
    vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BitVec.ofInt_toInt]; simpa using hLd 0 (by omega)
  · rw [BitVec.ofInt_toInt]; exact hLd 1 (by omega)
  · rw [BitVec.ofInt_toInt]; exact hLd 2 (by omega)
  · rw [BitVec.ofInt_toInt]; exact hLd 3 (by omega)
  · rw [BitVec.ofInt_toInt]; exact hLd 4 (by omega)
  · rw [BitVec.ofInt_toInt]; exact hLd 5 (by omega)
  · rw [BitVec.ofInt_toInt]; exact hLd 6 (by omega)
  · rw [BitVec.ofInt_toInt]; exact hLd 7 (by omega)

private theorem bf_wp_stFq8 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {workPtr ep el ev eo px py pz pa pb pc : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (h12 : wHdr12.length = 12) (hT : tmpWs.length = 10)
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m)
    (hk : ∀ tmpWs' m', tmpWs'.length = 10 →
      tmpWs'.getD 2 0#64 = px → tmpWs'.getD 3 0#64 = py → tmpWs'.getD 4 0#64 = pz →
      tmpWs'.getD 5 0#64 = 3#64 → tmpWs'.getD 6 0#64 = pa → tmpWs'.getD 7 0#64 = pb →
      tmpWs'.getD 8 0#64 = pc → tmpWs'.getD 9 0#64 = (0#64 - 1#64) →
      bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs' epWs elWs evWs restW0 bspR m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 112#64, ())) fun p0 =>
        Expr.store (t := i64) (Arg.var px) (Arg.var p0.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 120#64, ())) fun p1 =>
            Expr.store (t := i64) (Arg.var py) (Arg.var p1.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 128#64, ())) fun p2 =>
                Expr.store (t := i64) (Arg.var pz) (Arg.var p2.fst)
                  (Expr.let_ (Op.mk (OpCode.add i64)
                    (Arg.var workPtr, Arg.imm 136#64, ())) fun p3 =>
                    Expr.store (t := i64) (Arg.imm 3#64) (Arg.var p3.fst)
                      (Expr.let_ (Op.mk (OpCode.add i64)
                        (Arg.var workPtr, Arg.imm 144#64, ())) fun p4 =>
                        Expr.store (t := i64) (Arg.var pa) (Arg.var p4.fst)
                          (Expr.let_ (Op.mk (OpCode.add i64)
                            (Arg.var workPtr, Arg.imm 152#64, ())) fun p5 =>
                            Expr.store (t := i64) (Arg.var pb) (Arg.var p5.fst)
                              (Expr.let_ (Op.mk (OpCode.add i64)
                                (Arg.var workPtr, Arg.imm 160#64, ())) fun p6 =>
                                Expr.store (t := i64) (Arg.var pc) (Arg.var p6.fst)
                                  (Expr.let_ (Op.mk (OpCode.add i64)
                                    (Arg.var workPtr, Arg.imm 168#64, ())) fun p7 =>
                                    Expr.let_ (Op.mk (OpCode.sub i64)
                                      (Arg.imm 0#64, Arg.imm 1#64, ())) fun d0 =>
                                      Expr.store (t := i64) (Arg.var d0.fst)
                                        (Arg.var p7.fst) k)))))))) m := by
  have hmW := bf_vf_to_wh hm
  have ⟨h0, hm1⟩ := vkPoly_stIdx 14 px (by simp [h12, hT]) hmW
  have ⟨h1, hm2⟩ := vkPoly_stIdx 15 py (by simp [h12, hT]) hm1
  have ⟨h2, hm3⟩ := vkPoly_stIdx 16 pz (by simp [h12, hT]) hm2
  have ⟨h3, hm4⟩ := vkPoly_stIdx 17 3#64 (by simp [h12, hT]) hm3
  have ⟨h4, hm5⟩ := vkPoly_stIdx 18 pa (by simp [h12, hT]) hm4
  have ⟨h5, hm6⟩ := vkPoly_stIdx 19 pb (by simp [h12, hT]) hm5
  have ⟨h6, hm7⟩ := vkPoly_stIdx 20 pc (by simp [h12, hT]) hm6
  have ⟨h7, hm8⟩ := vkPoly_stIdx 21 (0#64 - 1#64) (by simp [h12, hT]) hm7
  let t' := (((((((tmpWs.set 2 px).set 3 py).set 4 pz).set 5 3#64).set 6 pa).set 7 pb).set
    8 pc).set 9 (0#64 - 1#64)
  have hApp : ((((((((wHdr12 ++ tmpWs).set 14 px).set 15 py).set 16 pz).set 17 3#64).set
      18 pa).set 19 pb).set 20 pc).set 21 (0#64 - 1#64) = wHdr12 ++ t' := by
    dsimp only [t']
    rw [bf_set_app_r (by omega), bf_set_app_r (by omega), bf_set_app_r (by omega),
      bf_set_app_r (by omega), bf_set_app_r (by omega), bf_set_app_r (by omega),
      bf_set_app_r (by omega), bf_set_app_r (by omega), h12]
  rw [hApp] at hm8
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    hk t' _ (by simp [t', hT]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (bf_vf_of_wh hm8)⟩
  · dsimp only [t']; rw [bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_eq (by omega)]
  · dsimp only [t']; rw [bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_eq (by simp [hT])]
  · dsimp only [t']; rw [bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_eq (by simp [hT])]
  · dsimp only [t']; rw [bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_eq (by simp [hT])]
  · dsimp only [t']; rw [bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_eq (by simp [hT])]
  · dsimp only [t']; rw [bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_eq (by simp [hT])]
  · dsimp only [t']; rw [bf_getD_set_ne (by omega), bf_getD_set_eq (by simp [hT])]
  · dsimp only [t']; rw [bf_getD_set_eq (by simp [hT])]

private theorem bf_wp_stFq_dir1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {workPtr ep el ev eo : BitVec 64} {rCap hCap tCap : Nat}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 bspR : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (h12 : wHdr12.length = 12) (hT : tmpWs.length = 10)
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0 bspR m)
    (hk : ∀ m',
      bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 (tmpWs.set 9 1#64) epWs elWs evWs
        restW0 bspR m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 168#64, ())) fun p0 =>
        Expr.store (t := i64) (Arg.imm 1#64) (Arg.var p0.fst) k) m := by
  have ⟨h1, hm1⟩ := vkPoly_stIdx 21 1#64 (by simp [h12, hT]) (bf_vf_to_wh hm)
  have hApp : (wHdr12 ++ tmpWs).set 21 1#64 = wHdr12 ++ tmpWs.set 9 1#64 := by
    rw [bf_set_app_r (by omega), h12]
  rw [hApp] at hm1
  exact ⟨h1, hk _ (bf_vf_of_wh hm1)⟩

private theorem bf_earOut_tri0 {eo : BitVec 64} {rCap hCap tCap : Nat}
    {tris : List VkPolyTri2Model} {a2 : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hPos : 0 < tris.length)
    (hm : (VkPolyEarOutAt eo rCap hCap tCap tris a2 ⋆ R) m) :
    ∃ tPtr : BitVec 64,
      loadVal m i64 (eo + 56#64) = some (BitVec.ofNat 64 tris.length) ∧
      loadVal m i64 (eo + 40#64) = some tPtr ∧
      loadVal m i64 tPtr = some (BitVec.ofNat 64 (tris[0]'hPos).i0) ∧
      loadVal m i64 (tPtr + 8#64) = some (BitVec.ofNat 64 (tris[0]'hPos).i1) ∧
      loadVal m i64 (tPtr + 16#64) = some (BitVec.ofNat 64 (tris[0]'hPos).i2) := by
  obtain ⟨mE, mR, hu, hdj,
    ⟨rPtr, hoPtr, hrPtr, tPtr, rWs, hoWs, hrWs, tWs, pad, _, _, _, hTL, _, _, _, _, _, hTWsL,
      hTrEq, hmE⟩, _⟩ := sep_iff.mp hm
  have hm0 : ((array64 eo [rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap,
      tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 tris.length, BitVec.ofInt 64 a2,
      BitVec.ofNat 64 pad] ⋆ array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆
      array64 hrPtr hrWs ⋆ array64 tPtr tWs) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mE, mR, hu, hdj, hmE, rfl⟩
  have hmEo : (array64 eo [rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap,
      tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 tris.length, BitVec.ofInt 64 a2,
      BitVec.ofNat 64 pad] ⋆ (array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆
      array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ Eq mR)) m := by fperm hm0
  have hmT : (array64 tPtr tWs ⋆ (array64 eo [rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr,
      BitVec.ofNat 64 hCap, tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 tris.length,
      BitVec.ofInt 64 a2, BitVec.ofNat 64 pad] ⋆ array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆
      array64 hrPtr hrWs ⋆ Eq mR)) m := by fperm hm0
  have hDec0 : tris[0]'hPos = vkPolyDecTri2 tWs 0 := by
    have h0 : tris[0]'hPos = ((List.range tris.length).map (vkPolyDecTri2 tWs))[0]'(by
      simp; exact hPos) := by simp [← hTrEq]
    simpa [List.getElem_map, List.getElem_range] using h0
  rw [hDec0]; unfold vkPolyDecTri2; dsimp only
  refine ⟨tPtr, bf_load_arr_eq 7 (by simp) hmEo, bf_load_arr_eq 5 (by simp) hmEo, ?_, ?_, ?_⟩
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simpa using bf_load_arr 0 (by omega) hmT
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact bf_load_arr 1 (by omega) hmT
  · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact bf_load_arr 2 (by omega) hmT

private theorem bf_earOut_ntris {eo : BitVec 64} {rCap hCap tCap : Nat}
    {tris : List VkPolyTri2Model} {a2 : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyEarOutAt eo rCap hCap tCap tris a2 ⋆ R) m) :
    loadVal m i64 (eo + 56#64) = some (BitVec.ofNat 64 tris.length) := by
  obtain ⟨mE, mR, hu, hdj,
    ⟨rPtr, hoPtr, hrPtr, tPtr, rWs, hoWs, hrWs, tWs, pad, _, _, _, _, _, _, _, _, _, _, _, hmE⟩,
    _⟩ := sep_iff.mp hm
  have hm0 : ((array64 eo [rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap,
      tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 tris.length, BitVec.ofInt 64 a2,
      BitVec.ofNat 64 pad] ⋆ array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆
      array64 hrPtr hrWs ⋆ array64 tPtr tWs) ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mE, mR, hu, hdj, hmE, rfl⟩
  have hmEo : (array64 eo [rPtr, BitVec.ofNat 64 rCap, hoPtr, hrPtr, BitVec.ofNat 64 hCap,
      tPtr, BitVec.ofNat 64 tCap, BitVec.ofNat 64 tris.length, BitVec.ofInt 64 a2,
      BitVec.ofNat 64 pad] ⋆ (array64 rPtr rWs ⋆ array64 hoPtr hoWs ⋆
      array64 hrPtr hrWs ⋆ array64 tPtr tWs ⋆ Eq mR)) m := by fperm hm0
  exact bf_load_arr_eq 7 (by simp) hmEo

private theorem bf_earOut_weaken {eo : BitVec 64} {rCap hCap tCap : Nat}
    {tris : List VkPolyTri2Model} {a2 : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyEarOutAt eo rCap hCap tCap tris a2 ⋆ R) m) :
    (VkPolyEarOutSlots eo rCap hCap tCap ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨tris, a2, h1⟩, h2⟩

private theorem bf_evalInfFuel_le2 (nodes : List Bsp3DNodeModel) (fuel idx : Nat) :
    vkPolyBspEvalInfFuel nodes fuel idx ≤ 2 := by
  induction fuel generalizing idx with
  | zero => exact Nat.le_refl 2
  | succ f ih =>
    unfold vkPolyBspEvalInfFuel
    split
    · dsimp only
      split
      · split <;> omega
      · split; exact ih _; split; exact ih _; omega
    · omega

private theorem bf_evalFaceSideFuel_le2 (nodes : List Bsp3DNodeModel)
    (q : VkPolyFaceSideQueryModel) (fuel idx : Nat) :
    vkPolyBspEvalFaceSideFuel nodes q fuel idx ≤ 2 := by
  induction fuel generalizing idx with
  | zero => exact Nat.le_refl 2
  | succ f ih =>
    unfold vkPolyBspEvalFaceSideFuel
    split
    · dsimp only
      split
      · split <;> omega
      · split; exact ih _; split; exact ih _
        split; exact ih _; split; exact ih _
        split; exact ih _; split; exact ih _; omega
    · omega

private theorem bf_wp_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont rs}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool (by simp))
      (Arg.var a, Arg.imm b, ())) fun c => Expr.jnz (Arg.var c.fst) eT eF) m :=
  ⟨hT, hF⟩

private theorem bf_wp_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont rs}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool (by simp))
      (Arg.var a, Arg.var b, ())) fun c => Expr.jnz (Arg.var c.fst) eT eF) m :=
  ⟨hT, hF⟩

private theorem bf_orient_plane_neg {sf : VkPolySurfModel}
    (hNeg : sf.orient < 0)
    (hBdd : Plane3D.Bounded ⟨-sf.p0, -sf.p1, -sf.p2, -sf.p3⟩) :
    (⟨((0 : BitVec 64) - BitVec.ofInt 64 sf.p0).toInt,
      ((0 : BitVec 64) - BitVec.ofInt 64 sf.p1).toInt,
      ((0 : BitVec 64) - BitVec.ofInt 64 sf.p2).toInt,
      ((0 : BitVec 64) - BitVec.ofInt 64 sf.p3).toInt⟩ : Plane3D) = sf.toPlane3D ∧
    Plane3D.Bounded
      ⟨((0 : BitVec 64) - BitVec.ofInt 64 sf.p0).toInt,
       ((0 : BitVec 64) - BitVec.ofInt 64 sf.p1).toInt,
       ((0 : BitVec 64) - BitVec.ofInt 64 sf.p2).toInt,
       ((0 : BitVec 64) - BitVec.ofInt 64 sf.p3).toInt⟩ := by
  rcases hBdd with ⟨a1, a2, b1, b2, c1, c2, d1, d2, hNz⟩
  unfold bsp3dCoordBound at a1 a2 b1 b2 c1 c2; unfold bsp3dPlaneDBound at d1 d2
  dsimp only at a1 a2 b1 b2 c1 c2 d1 d2
  rw [bf_sub_neg (by omega) (by omega), bf_sub_neg (by omega) (by omega),
    bf_sub_neg (by omega) (by omega), bf_sub_neg (by omega) (by omega)]
  exact ⟨by unfold VkPolySurfModel.toPlane3D; simp [hNeg], ⟨a1, a2, b1, b2, c1, c2, d1, d2, hNz⟩⟩

private theorem bf_orient_plane_pos {sf : VkPolySurfModel}
    (hPos : 0 ≤ sf.orient)
    (h0 : vkPolyInI64 sf.p0) (h1 : vkPolyInI64 sf.p1)
    (h2 : vkPolyInI64 sf.p2) (h3 : vkPolyInI64 sf.p3)
    (hBdd : Plane3D.Bounded ⟨sf.p0, sf.p1, sf.p2, sf.p3⟩) :
    (⟨(BitVec.ofInt 64 sf.p0).toInt, (BitVec.ofInt 64 sf.p1).toInt,
      (BitVec.ofInt 64 sf.p2).toInt, (BitVec.ofInt 64 sf.p3).toInt⟩ : Plane3D) = sf.toPlane3D ∧
    Plane3D.Bounded
      ⟨(BitVec.ofInt 64 sf.p0).toInt, (BitVec.ofInt 64 sf.p1).toInt,
       (BitVec.ofInt 64 sf.p2).toInt, (BitVec.ofInt 64 sf.p3).toInt⟩ := by
  rw [vkPoly_bv64_ofInt_toInt h0, vkPoly_bv64_ofInt_toInt h1,
    vkPoly_bv64_ofInt_toInt h2, vkPoly_bv64_ofInt_toInt h3]
  refine ⟨?_, hBdd⟩
  unfold VkPolySurfModel.toPlane3D; simp only [show ¬ sf.orient < 0 by omega, ↓reduceIte]

private theorem bf_wp_eval_one_side {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {workPtr bspPtr ep el ev eo px py pz pa pb pc dirBv : BitVec 64}
    {rCap hCap tCap bCap : Nat} {nodes : List Bsp3DNodeModel}
    {wHdr12 tmpWs epWs elWs evWs : List (BitVec 64)} {restW0 R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hFs : Γ.Has "brep_vk_bsp_eval_face_side" brepVkBspEvalFaceSideSpec)
    (h12 : wHdr12.length = 12) (hT : tmpWs.length = 10)
    (h2 : tmpWs.getD 2 0#64 = px) (h3 : tmpWs.getD 3 0#64 = py) (h4 : tmpWs.getD 4 0#64 = pz)
    (h5 : tmpWs.getD 5 0#64 = 3#64) (h6 : tmpWs.getD 6 0#64 = pa) (h7 : tmpWs.getD 7 0#64 = pb)
    (h8 : tmpWs.getD 8 0#64 = pc) (h9 : tmpWs.getD 9 0#64 = dirBv)
    (hDir : dirBv.toInt = -1 ∨ dirBv.toInt = 1)
    (hFlatWf : Bsp3DFlatWf nodes) (hNN56 : nodes.length < 2 ^ 56)
    (hNdPlBnd : ∀ (i : Nat) (hi : i < nodes.length),
      (nodes[i]'hi).isLeaf = 0 → (nodes[i]'hi).plane.Bounded)
    (hPlB : Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, 0⟩)
    (hPxB : -(3 * 262144 : Int) ≤ px.toInt ∧ px.toInt ≤ 3 * 262144)
    (hPyB : -(3 * 262144 : Int) ≤ py.toInt ∧ py.toInt ≤ 3 * 262144)
    (hPzB : -(3 * 262144 : Int) ≤ pz.toInt ∧ pz.toInt ≤ 3 * 262144)
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs epWs elWs evWs restW0
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (vkPolyBspEvalFaceSide nodes
      ⟨px.toInt, py.toInt, pz.toInt, 3, pa.toInt, pb.toInt, pc.toInt, dirBv.toInt⟩), ())) m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var bspPtr) fun np =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 112#64, ())) fun fq =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vk_bsp_eval_face_side"
            (Arg.var np, Arg.var (BitVec.ofNat 64 nodes.length), Arg.var fq.fst, ()) k) m := by
  have ⟨_, hLb, _, hNodesRo⟩ := bf_vf_bspRo hm
  have hFq := bf_vf_fqRo h12 hT hm
  rw [h2, h3, h4, h5, h6, h7, h8, h9, show (3#64 : BitVec 64).toInt = 3 from rfl] at hFq
  apply vkPoly_wp_load64 hLb; apply bf_add_vi; dsimp only
  apply wp_call_of_spec; apply hFs; dsimp only [vals, Arg.val]
  refine ⟨nodes, ⟨px.toInt, py.toInt, pz.toInt, 3, pa.toInt, pb.toInt, pc.toInt, dirBv.toInt⟩,
    hNodesRo, hFq, by rw [vkPoly_bv64_ofNat_toNat (by omega)], fun i hi hNe1 => ?_, hk⟩
  have hIl0 : (nodes[i]'hi).isLeaf = 0 := by
    rcases hFlatWf.2.2 i hi with ⟨h1, _⟩ | ⟨h0, _⟩
    · exact absurd h1 hNe1
    · exact h0
  dsimp only; exact bf_faceSide_inI64 (hNdPlBnd i hi hIl0) hPlB hPxB hPyB hPzB hDir

private theorem bf_wp_eval_sides_tail {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {workPtr bspPtr ep el ev eo px py pz pa pb pc : BitVec 64}
    {rCap hCap tCap bCap : Nat} {nodes : List Bsp3DNodeModel}
    {wHdr12 tmp1 epWs elWs evWs : List (BitVec 64)} {restW0 R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hFs : Γ.Has "brep_vk_bsp_eval_face_side" brepVkBspEvalFaceSideSpec)
    (h12 : wHdr12.length = 12) (hT : tmp1.length = 10)
    (h2 : tmp1.getD 2 0#64 = px) (h3 : tmp1.getD 3 0#64 = py) (h4 : tmp1.getD 4 0#64 = pz)
    (h5 : tmp1.getD 5 0#64 = 3#64) (h6 : tmp1.getD 6 0#64 = pa) (h7 : tmp1.getD 7 0#64 = pb)
    (h8 : tmp1.getD 8 0#64 = pc) (h9 : tmp1.getD 9 0#64 = 0#64 - 1#64)
    (hFlatWf : Bsp3DFlatWf nodes) (hNN56 : nodes.length < 2 ^ 56)
    (hNdPlBnd : ∀ (i : Nat) (hi : i < nodes.length),
      (nodes[i]'hi).isLeaf = 0 → (nodes[i]'hi).plane.Bounded)
    (hPlB : Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, 0⟩)
    (hPxB : -(3 * 262144 : Int) ≤ px.toInt ∧ px.toInt ≤ 3 * 262144)
    (hPyB : -(3 * 262144 : Int) ≤ py.toInt ∧ py.toInt ≤ 3 * 262144)
    (hPzB : -(3 * 262144 : Int) ≤ pz.toInt ∧ pz.toInt ≤ 3 * 262144)
    (hm : bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmp1 epWs elWs evWs restW0
      (VkPolyBspBufAt bspPtr bCap nodes ⋆ R) m)
    (hFail6 : ∀ tmpWs' ml', tmpWs'.length = 10 →
      bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs' epWs elWs evWs restW0
        (VkPolyBspBufAt bspPtr bCap nodes ⋆ R) ml' → Q (6#64, ()) ml')
    (hk : ∀ tmpWs' ml', tmpWs'.length = 10 →
      vkPolyBspEvalFaceSide nodes
        ⟨px.toInt, py.toInt, pz.toInt, 3, pa.toInt, pb.toInt, pc.toInt, -1⟩ = 1 →
      vkPolyBspEvalFaceSide nodes
        ⟨px.toInt, py.toInt, pz.toInt, 3, pa.toInt, pb.toInt, pc.toInt, 1⟩ = 0 →
      bfVfMem workPtr ep el ev eo rCap hCap tCap wHdr12 tmpWs' epWs elWs evWs restW0
        (VkPolyBspBufAt bspPtr bCap nodes ⋆ R) ml' →
      wp Γ Q X k ml') :
    wp Γ Q X
      (Expr.load i64 (Arg.var bspPtr) fun np1 =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 112#64, ())) fun fq1 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vk_bsp_eval_face_side"
            (Arg.var np1, Arg.var (BitVec.ofNat 64 nodes.length), Arg.var fq1.fst, ()) fun sn =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var workPtr, Arg.imm 168#64, ())) fun d1 =>
              Expr.store (t := i64) (Arg.imm 1#64) (Arg.var d1.fst)
                (Expr.load i64 (Arg.var bspPtr) fun np2 =>
                  Expr.let_ (Op.mk (OpCode.add i64)
                    (Arg.var workPtr, Arg.imm 112#64, ())) fun fq2 =>
                    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vk_bsp_eval_face_side"
                      (Arg.var np2, Arg.var (BitVec.ofNat 64 nodes.length),
                       Arg.var fq2.fst, ()) fun sp =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by simp))
                        (Arg.var sn.fst, Arg.imm 1#64, ())) fun c1 =>
                        Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 6#64, ()))
                          (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by simp))
                            (Arg.var sp.fst, Arg.imm 0#64, ())) fun c2 =>
                            Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 6#64, ())) k))) m := by
  apply bf_wp_eval_one_side hFs h12 hT h2 h3 h4 h5 h6 h7 h8 h9
    (Or.inl (show (0#64 - 1#64 : BitVec 64).toInt = -1 from rfl))
    hFlatWf hNN56 hNdPlBnd hPlB hPxB hPyB hPzB hm
  apply bf_wp_stFq_dir1 h12 hT hm
  intro mFq2 hmFq2
  apply bf_wp_eval_one_side hFs h12 (by rw [List.length_set, hT])
    (by rw [bf_getD_set_ne (by decide), h2]) (by rw [bf_getD_set_ne (by decide), h3])
    (by rw [bf_getD_set_ne (by decide), h4]) (by rw [bf_getD_set_ne (by decide), h5])
    (by rw [bf_getD_set_ne (by decide), h6]) (by rw [bf_getD_set_ne (by decide), h7])
    (by rw [bf_getD_set_ne (by decide), h8]) (bf_getD_set_eq (by rw [hT]; decide))
    (Or.inr (show (1#64 : BitVec 64).toInt = 1 from rfl))
    hFlatWf hNN56 hNdPlBnd hPlB hPxB hPyB hPzB hmFq2
  apply bf_wp_cmp_jnz; · (intro _; exact hFail6 _ _ (by rw [List.length_set, hT]) hmFq2)
  intro hcSn1
  apply bf_wp_cmp_jnz; · (intro _; exact hFail6 _ _ (by rw [List.length_set, hT]) hmFq2)
  intro hcSp0
  have hDm : (0#64 - 1#64 : BitVec 64).toInt = -1 := rfl
  have hDp : (1#64 : BitVec 64).toInt = 1 := rfl
  rw [hDm] at hcSn1; rw [hDp] at hcSp0
  have hSnEq1 : vkPolyBspEvalFaceSide nodes
      ⟨px.toInt, py.toInt, pz.toInt, 3, pa.toInt, pb.toInt, pc.toInt, -1⟩ = 1 := by
    have hLe := bf_evalFaceSideFuel_le2 nodes
      ⟨px.toInt, py.toInt, pz.toInt, 3, pa.toInt, pb.toInt, pc.toInt, -1⟩ (nodes.length + 1) 0
    exact (vkPoly_bv64_nat_eq_iff (by unfold vkPolyBspEvalFaceSide; omega) (by decide)).mp
      (vkPoly_ne_false hcSn1)
  have hSpEq0 : vkPolyBspEvalFaceSide nodes
      ⟨px.toInt, py.toInt, pz.toInt, 3, pa.toInt, pb.toInt, pc.toInt, 1⟩ = 0 := by
    have hLe := bf_evalFaceSideFuel_le2 nodes
      ⟨px.toInt, py.toInt, pz.toInt, 3, pa.toInt, pb.toInt, pc.toInt, 1⟩ (nodes.length + 1) 0
    exact (vkPoly_bv64_nat_eq_iff (by unfold vkPolyBspEvalFaceSide; omega) (by decide)).mp
      (vkPoly_ne_false hcSp0)
  exact hk _ mFq2 (by rw [List.length_set, hT]) hSnEq1 hSpEq0 hmFq2

private theorem bf_wp_ldBaseF_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {ptr base idx stride off v b : BitVec 64} {op : CmpOp} {eT eF : Expr Val Cont rs}
    (h1 : loadVal m i64 ptr = some base)
    (h2 : loadVal m i64 (base + BitVec.ofNat 64 (stride.toNat * idx.toNat) + off) = some v)
    (hT : op.evalBits v b = true → wp Γ Q X eT m)
    (hF : op.evalBits v b = false → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var ptr) fun bp =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm stride, ())) fun p0 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bp, Arg.var p0.fst, ())) fun p1 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1.fst, Arg.imm off, ())) fun p2 =>
              Expr.load i64 (Arg.var p2.fst) fun rv =>
                Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool (by simp))
                  (Arg.var rv, Arg.imm b, ())) fun c => Expr.jnz (Arg.var c.fst) eT eF) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  exact ⟨base, h1, v, by rw [bf_mul_stride]; exact h2, hT, hF⟩

private theorem bf_wp_ldBaseF_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {ptr base idx stride off v b : BitVec 64} {op : CmpOp} {eT eF : Expr Val Cont rs}
    (h1 : loadVal m i64 ptr = some base)
    (h2 : loadVal m i64 (base + BitVec.ofNat 64 (stride.toNat * idx.toNat) + off) = some v)
    (hT : op.evalBits v b = true → wp Γ Q X eT m)
    (hF : op.evalBits v b = false → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var ptr) fun bp =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idx, Arg.imm stride, ())) fun p0 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bp, Arg.var p0.fst, ())) fun p1 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1.fst, Arg.imm off, ())) fun p2 =>
              Expr.load i64 (Arg.var p2.fst) fun rv =>
                Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool (by simp))
                  (Arg.var rv, Arg.var b, ())) fun c => Expr.jnz (Arg.var c.fst) eT eF) m := by
  dsimp only [wp, Op.wp, OpCode.wp, lift2, vals, Arg.val]
  exact ⟨base, h1, v, by rw [bf_mul_stride]; exact h2, hT, hF⟩

public theorem brep_vk_bsp_verify_faces_wp (Γ : Env)
    (hInf : Γ.Has "brep_vk_bsp_eval_inf" brepVkBspEvalInfSpec)
    (hProj : Γ.Has "brep_vk_proj_uv" brepVkProjUvSpec)
    (hEar : Γ.Has "brep_vk_bridge_and_earclip_face" brepVkBridgeAndEarclipFaceSpec)
    (hFs : Γ.Has "brep_vk_bsp_eval_face_side" brepVkBspEvalFaceSideSpec) :
    ∀ xs m Q X, brepVkBspVerifyFacesSpec xs m Q X →
      Func.wp Γ brep_vk_bsp_verify_faces.body xs m Q X := by
  dsimp only [brep_vk_bsp_verify_faces]
  rintro ⟨hdrPtr, bufsPtr, workPtr, bspPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, pCap, sCap, epCap, elCap, rCap, hCap, tCap, bCap, nodes, R,
      hPwf, _hPlanar, hNdPlBnd, hm0, hRoR, hQ⟩
  have hShWf := hPwf.1; have hAllGrid := hPwf.2.2.1
  have hnvLen := hShWf.1; have hnfLen := hShWf.2.2.1
  have hnlLen := hShWf.2.2.2.1; have hnhLen := hShWf.2.2.2.2.1
  have hnfMax : sh.hdr.nFaces ≤ 65536 := hShWf.2.2.2.2.2.2.2.2.2.2.1
  have hnlMax : sh.hdr.nLoops ≤ 65536 := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnhMax : sh.hdr.nHes ≤ 2097152 := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFaceWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoopWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHeWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨fp, sn, ss, sl, ep, el, ev, eo, tmpWs0, epWs0, elWs0, evWs0,
    hp56, hs56, hep56, hel56, hTmpL0, hEpL0, hElL0, hEvL0, hmF0⟩ := bf_vf_unpack hm0
  let w12 := [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
    ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap]
  let rW0 := VkPolyWordsBuf fp pCap ⋆ VkPolyWordsBuf sn sCap ⋆
    VkPolyWordsBuf ss sCap ⋆ VkPolyWordsBuf sl sCap
  let bspR := VkPolyBspBufAt bspPtr bCap nodes ⋆ R
  have hFail : ∀ rc tmpWs epWs elWs evWs ml, (rc = 5#64 ∨ rc = 6#64) →
      tmpWs.length = 10 → epWs.length = 2 * epCap → elWs.length = 2 * elCap → evWs.length = epCap →
      bfVfMem workPtr ep el ev eo rCap hCap tCap w12 tmpWs epWs elWs evWs rW0 bspR ml →
      Q (rc, ()) ml := fun rc _ _ _ _ ml hrc h1 h2 h3 h4 hm =>
    hQ rc ml (Or.inr hrc) (bf_vf_pack hp56 hs56 hep56 hel56 h1 h2 h3 h4 hm)
      (fun h => by rcases hrc with rfl | rfl <;> cases h)
  have hFail60 : Q (6#64, ()) m := hFail 6#64 _ _ _ _ _ (Or.inr rfl) hTmpL0 hEpL0 hElL0 hEvL0 hmF0
  have ⟨_, hLb0, hLbCnt, hNodesRo0⟩ := bf_vf_bspRo hmF0
  have hNN56 : nodes.length < 2 ^ 56 := hNodesRo0.1
  rcases bf_vf_shellRo hRoR hmF0 with ⟨_, _, _, _, _, hHdrRo0, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases hHdrRo0 with ⟨_, _, _, _, _, _, _, _, _, _, lnf0, _, _, _, _, _⟩
  dsimp only [Func.wp, brep_vk_bsp_verify_faces_body]
  apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 lnf0
  apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 hLbCnt
  apply bf_wp_cmp_jnz; · (intro _; exact hFail60)
  intro hcGe3; apply bf_wp_cmp_jnz; · (intro _; exact hFail60)
  intro hcLeMax
  have hNnGe3 : 3 ≤ nodes.length := by
    have := vkPoly_ult_false hcGe3; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this
    rw [show (3 : BitVec 64).toNat = 3 from rfl] at this; omega
  have hNnMax : nodes.length ≤ bsp3dMaxCount := by
    have := vkPoly_ugt_false hcLeMax; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this
    rw [show (0x0FFFFFFF : BitVec 64).toNat = 0x0FFFFFFF from rfl] at this
    unfold bsp3dMaxCount; omega
  floop_inv (inv := fun (i, ()) ml => m = ml ∧ i.toNat ≤ nodes.length ∧
      ∀ (k : Nat) (hk : k < nodes.length), k < i.toNat → Bsp3DNodeWf nodes.length k (nodes[k]'hk))
    (μ := fun (i, ()) => nodes.length - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ih1 hiLe1 hNdPrev
  constructor
  · intro hcILt; dsimp only [Arg.val] at hcILt
    have hiLt : i.toNat < nodes.length := by
      have := vkPoly_ult_true hcILt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have ⟨_, _, _, _, il64, sol64, cn64, cp64, _, _, _, _, lil, lsol, lcn, lcp⟩ :=
      hNodesRo0.2 i.toNat hiLt
    apply bf_wp_ldBaseF hLb0; · exact lil
    intro Jw ⟨hJw, _⟩
    have hStep1 : Bsp3DNodeWf nodes.length i.toNat (nodes[i.toNat]'hiLt) → Jw.1 () m := fun hCur =>
      hJw () m (by
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply ih1 (i + 1, ()) m (bf_inc_dec hiLt (by omega)); dsimp only
        have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
        refine ⟨rfl, bf_inc_le hiLt (by omega), fun k hk hlt1 => ?_⟩
        rw [hInc] at hlt1; by_cases hlt : k < i.toNat
        · exact hNdPrev k hk hlt
        · have hEq : k = i.toNat := by omega
          subst hEq; exact hCur)
    apply bf_wp_cmp_jnz
    · intro hcIl1
      have hIl1 : (nodes[i.toNat]'hiLt).isLeaf = 1 :=
        (vkPoly_bv64_nat_eq_iff il64 (by decide)).mp (vkPoly_eq_true hcIl1)
      apply bf_wp_ldBaseF_jnz hLb0; · exact lsol
      · (intro _; exact hFail60)
      intro hcSol; apply bf_wp_ldBaseF_jnz hLb0; · exact lcn
      · (intro _; exact hFail60)
      intro hcCn; apply bf_wp_ldBaseF_jnz hLb0; · exact lcp
      · (intro _; exact hFail60)
      intro hcCp
      have hSol : (nodes[i.toNat]'hiLt).solid ≤ 1 := by
        have := vkPoly_ugt_false hcSol; rw [vkPoly_bv64_ofNat_toNat sol64] at this
        rw [show (1 : BitVec 64).toNat = 1 from rfl] at this; omega
      exact hStep1 (Or.inl ⟨hIl1, hSol,
        (vkPoly_bv64_nat_eq_iff cn64 (by decide)).mp (vkPoly_ne_false hcCn),
        (vkPoly_bv64_nat_eq_iff cp64 (by decide)).mp (vkPoly_ne_false hcCp)⟩)
    intro _; apply bf_wp_cmp_jnz
    · intro hcIl0
      have hIl0 : (nodes[i.toNat]'hiLt).isLeaf = 0 :=
        (vkPoly_bv64_nat_eq_iff il64 (by decide)).mp (vkPoly_eq_true hcIl0)
      apply bf_wp_ldBaseF_jnz hLb0; · exact lsol
      · (intro _; exact hFail60)
      intro hcSol0; apply bf_wp_ldBaseF_vv_jnz hLb0; · exact lcn
      · (intro _; exact hFail60)
      intro hcCnGt; apply bf_wp_ldBaseF_vv_jnz hLb0; · exact lcn
      · (intro _; exact hFail60)
      intro hcCnLt; apply bf_wp_ldBaseF_vv_jnz hLb0; · exact lcp
      · (intro _; exact hFail60)
      intro hcCpGt; apply bf_wp_ldBaseF_vv_jnz hLb0; · exact lcp
      · (intro _; exact hFail60)
      intro hcCpLt
      have hCnGt := vkPoly_ule_false hcCnGt; dsimp only at hCnGt
      rw [vkPoly_bv64_ofNat_toNat cn64] at hCnGt
      have hCnLt := vkPoly_uge_false hcCnLt
      rw [vkPoly_bv64_ofNat_toNat cn64, vkPoly_bv64_ofNat_toNat (by omega)] at hCnLt
      have hCpGt := vkPoly_ule_false hcCpGt; dsimp only at hCpGt
      rw [vkPoly_bv64_ofNat_toNat cp64] at hCpGt
      have hCpLt := vkPoly_uge_false hcCpLt
      rw [vkPoly_bv64_ofNat_toNat cp64, vkPoly_bv64_ofNat_toNat (by omega)] at hCpLt
      exact hStep1 (Or.inr ⟨hIl0,
        (vkPoly_bv64_nat_eq_iff sol64 (by decide)).mp (vkPoly_ne_false hcSol0),
        by omega, by omega, by omega, by omega, hNdPlBnd i.toNat hiLt hIl0⟩)
    intro _; exact hFail60
  intro hcIGe1; dsimp only [Arg.val] at hcIGe1
  have hiEq1 : i.toNat = nodes.length := by
    have := vkPoly_ult_false hcIGe1; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hFlatWf : Bsp3DFlatWf nodes := ⟨by omega, hNnMax, fun k hk => hNdPrev k hk (by omega)⟩
  apply vkPoly_wp_load64 hLb0; apply wp_call_of_spec; apply hInf; dsimp only [vals, Arg.val]
  refine ⟨nodes, hNodesRo0, by rw [vkPoly_bv64_ofNat_toNat (by omega)], ?_⟩
  apply bf_wp_cmp_jnz; · (intro _; exact hFail60)
  intro hcInf0
  have hInfEq0 : vkPolyBspEvalInf nodes = 0 := by
    have hLe2 := bf_evalInfFuel_le2 nodes (nodes.length + 1) 0
    exact (vkPoly_bv64_nat_eq_iff (by unfold vkPolyBspEvalInf; omega) (by decide)).mp
      (vkPoly_ne_false hcInf0)
  floop_inv (inv := fun (f, ()) ml => f.toNat ≤ sh.hdr.nFaces ∧
      (∀ (k : Nat) (hk : k < sh.faces.length), k < f.toNat →
        let pl := (sh.surfs.getD (sh.faces.getD k default).surfId default).toPlane3D
        ∃ (px py pz : Int), pl.a * px + pl.b * py + pl.c * pz + pl.d * 3 = 0 ∧
          vkPolyBspEvalFaceSide nodes ⟨px, py, pz, 3, pl.a, pl.b, pl.c, -1⟩ = 1 ∧
          vkPolyBspEvalFaceSide nodes ⟨px, py, pz, 3, pl.a, pl.b, pl.c, 1⟩ = 0) ∧
      ∃ tmpWs epWs elWs evWs, tmpWs.length = 10 ∧ epWs.length = 2 * epCap ∧
        elWs.length = 2 * elCap ∧ evWs.length = epCap ∧
        bfVfMem workPtr ep el ev eo rCap hCap tCap w12 tmpWs epWs elWs evWs rW0 bspR ml)
    (μ := fun (f, ()) => sh.hdr.nFaces - f.toNat)
  · fjump; exact ⟨Nat.zero_le _, fun _ _ h => False.elim (Nat.not_lt_zero _ h),
      tmpWs0, epWs0, elWs0, evWs0, hTmpL0, hEpL0, hElL0, hEvL0, hmF0⟩
  rename_i ml ihF hfLe hWitPrev tmpWs epWs elWs evWs hTmpL hEpL hElL hEvL hmF
  constructor
  · intro hcFLt; dsimp only [Arg.val] at hcFLt
    have hfLt : f.toNat < sh.hdr.nFaces := by
      have := vkPoly_ult_true hcFLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have hfFL : f.toNat < sh.faces.length := by omega
    have ⟨hSidLt, _, hBddNeg, hBddPos⟩ := bf_surf_plane_bdd hPwf hfFL
    rcases bf_vf_shellRo hRoR hmF with ⟨_, sPtr, _, _, _, _, _, _, _, _, _,
      _, _, lsP, _, lfP, _, _, _, _, _, _, _, _, _, _, _, hSRo, hFRo, _, _⟩
    have ⟨sid64, flp64, nlc64, _, lsid, lflp, lnlc, _⟩ := hFRo f.toNat hfFL
    have ⟨_, _, hFlpLe, hNlcLe⟩ := hFaceWf f.toNat hfFL
    have ⟨_, p0I, p1I, p2I, p3I, oriI, _, _, _, lp0, lp1, lp2, lp3, lori, _, _⟩ :=
      hSRo (sh.faces[f.toNat]'hfFL).surfId hSidLt
    have hSBase : sPtr + BitVec.ofNat 64 (sh.faces[f.toNat]'hfFL).surfId * 64 =
        sPtr + BitVec.ofNat 64 (64 * (sh.faces[f.toNat]'hfFL).surfId) := by
      rw [bf_mul_stride, vkPoly_bv64_ofNat_toNat sid64]; rfl
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 lsP
    apply bf_wp_ldPtrF0 lfP; · exact lsid
    apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hSBase]; exact lp0)
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hSBase]; exact lp1)
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hSBase]; exact lp2)
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [hSBase]; exact lp3)
    intro Jpl ⟨hJpl, _⟩
    suffices hKpl : ∀ pa pb pc pd : BitVec 64,
        (⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ : Plane3D) =
          (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).toPlane3D →
        Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ →
        Jpl.1 (pa, pb, pc, pd, ()) ml by
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      refine ⟨_, by rw [hSBase]; exact lori, ⟨fun hcNeg => ?_, fun hcPos => ?_⟩⟩
      · have hNeg := vkPoly_slt_true hcNeg
        rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at hNeg
        have ⟨hE, hB⟩ := bf_orient_plane_neg hNeg (hBddNeg hNeg); exact hKpl _ _ _ _ hE hB
      · have hPos := vkPoly_slt_false hcPos
        rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at hPos
        have ⟨hE, hB⟩ := bf_orient_plane_pos (by omega) p0I p1I p2I p3I (hBddPos (by omega))
        exact hKpl _ _ _ _ hE hB
    intro pa pb pc pd hPlEq hPlB; apply hJpl
    intro Jaa ⟨hJaa, _⟩; suffices h : ∀ a, Jaa.1 (a, ()) ml from ⟨fun _ => h _, fun _ => h _⟩
    intro aa; apply hJaa
    intro Jab ⟨hJab, _⟩; suffices h : ∀ a, Jab.1 (a, ()) ml from ⟨fun _ => h _, fun _ => h _⟩
    intro ab; apply hJab
    intro Jac ⟨hJac, _⟩; suffices h : ∀ a, Jac.1 (a, ()) ml from ⟨fun _ => h _, fun _ => h _⟩
    intro ac; apply hJac
    intro Jpr ⟨hJpr, _⟩; suffices hKpr : ∀ proj, Jpr.1 (proj, ()) ml by
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]; intro J1 ⟨hJ1, _⟩
      have hB : ∀ J : Cont [i64], (∀ x, J (x, ()) ml) → ∀ Js : Tup Cont [[i64]],
          Closed Γ Q X (Blocks.cons (fun p : Tup Val [i64] =>
            Expr.jump J (Arg.var p.fst, ())) Blocks.nil) Js →
          ∀ x y, (x → Js.1 (y, ()) ml) := fun _ hJ _ ⟨hJs, _⟩ _ _ _ => hJs _ ml (hJ _)
      have hE : J1.1 () ml := hJ1 () ml (by
        intro Jp2 ⟨hJp2, _⟩; intro J2 ⟨hJ2, _⟩
        have hP2 : ∀ x, Jp2.1 (x, ()) ml := fun x => hJp2 _ ml (hKpr x)
        have hE2 : J2.1 () ml := hJ2 () ml fun Js hJs => ⟨hB _ hP2 Js hJs _ _, hB _ hP2 Js hJs _ _⟩
        exact ⟨fun _ => ⟨fun _ Js hJs => ⟨hB _ hP2 Js hJs _ _, hB _ hP2 Js hJs _ _⟩,
          fun _ => hE2⟩, fun _ => hE2⟩)
      exact ⟨fun _ => ⟨fun _ Js hJs => ⟨hB _ hKpr Js hJs _ _, hB _ hKpr Js hJs _ _⟩,
        fun _ => hE⟩, fun _ => hE⟩
    intro proj; apply hJpr
    apply bf_wp_ldPtrF lfP; · exact lflp
    apply bf_wp_ldPtrF lfP; · exact lnlc
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 11 (by omega) rfl rfl hmF)
    apply bf_wp_cmp_vv_jnz
    · (intro _; exact hFail 5#64 _ _ _ _ _ (Or.inl rfl) hTmpL hEpL hElL hEvL hmF)
    intro hcNlcFit
    have hNlcFit : (sh.faces[f.toNat]'hfFL).nLoops ≤ elCap := by
      have := vkPoly_ugt_false hcNlcFit
      rw [vkPoly_bv64_ofNat_toNat nlc64, vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
    floop_inv (inv := fun (ptCur, lk, ()) mlL =>
        lk.toNat ≤ (sh.faces[f.toNat]'hfFL).nLoops ∧ ptCur.toNat ≤ epCap ∧
        ∃ epWsL elWsL evWsL, epWsL.length = 2 * epCap ∧ elWsL.length = 2 * elCap ∧
          evWsL.length = epCap ∧
          (∀ k, k < ptCur.toNat → (evWsL.getD k 0#64).toNat < sh.verts.length) ∧
          bfVfMem workPtr ep el ev eo rCap hCap tCap w12 tmpWs epWsL elWsL evWsL rW0 bspR mlL)
      (μ := fun (_, lk, ()) => (sh.faces[f.toNat]'hfFL).nLoops - lk.toNat)
    · fjump; exact ⟨Nat.zero_le _, Nat.zero_le _, epWs, elWs, evWs, hEpL, hElL, hEvL,
        fun _ h => False.elim (Nat.not_lt_zero _ h), hmF⟩
    rename_i mlL ihLk hlkLe hPtLe epWsL elWsL evWsL hEpLL hElLL hEvLL hEvOkL hmL
    constructor
    · intro hcLkLt; dsimp only [Arg.val] at hcLkLt
      have hlkLt : lk.toNat < (sh.faces[f.toNat]'hfFL).nLoops := by
        have := vkPoly_ult_true hcLkLt; rw [vkPoly_bv64_ofNat_toNat nlc64] at this; exact this
      have hLidN : (BitVec.ofNat 64 (sh.faces[f.toNat]'hfFL).firstLoop + lk).toNat =
          (sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat := by
        rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat flp64]; omega),
          vkPoly_bv64_ofNat_toNat flp64]
      let lid := (sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat
      have hLidLt : lid < sh.loops.length := by omega
      rcases bf_vf_shellRo hRoR hmL with ⟨_, _, _, lPtrL, _, _, _, _, _, _, _,
        _, _, _, _, _, _, llPL, _, lhPL, _, _, _, _, _, _, _, _, _, hLRoL, _⟩
      have ⟨_, fhe64, nhc64, _, _, lfhe, lnhc, _⟩ := hLRoL lid hLidLt
      have ⟨_, _, hFheLe, hNhcLe⟩ := hLoopWf lid hLidLt
      have hFheLt : (sh.loops[lid]'hLidLt).firstHe < sh.hes.length := by omega
      apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 llPL
      apply bf_add_vv; dsimp only; apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
      apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [bf_mul_stride, hLidN]; exact lfhe)
      apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 llPL
      apply bf_add_vv; dsimp only; apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
      apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (by rw [bf_mul_stride, hLidN]; exact lnhc)
      apply bf_add_vv; dsimp only; apply bf_add_vi; dsimp only
      apply vkPoly_wp_load64 (bf_vf_lwh 10 (by omega) rfl rfl hmL)
      apply bf_wp_cmp_vv_jnz
      · (intro _; exact hFail 5#64 _ _ _ _ _ (Or.inl rfl) hTmpL hEpLL hElLL hEvLL hmL)
      intro hcPtFit
      have hPtAddN : (ptCur + BitVec.ofNat 64 (sh.loops[lid]'hLidLt).nHes).toNat =
          ptCur.toNat + (sh.loops[lid]'hLidLt).nHes := by
        rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat nhc64]; omega),
          vkPoly_bv64_ofNat_toNat nhc64]
      have hPtFit : ptCur.toNat + (sh.loops[lid]'hLidLt).nHes ≤ epCap := by
        have := vkPoly_ugt_false hcPtFit
        rw [hPtAddN, vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
      have ⟨hSl0, hmEl1⟩ := vkPoly_st0 lk 2 ptCur (by decide) (by omega) (bf_vf_to_el hmL)
      have hmEl1' := bf_vf_of_el hmEl1
      have ⟨hSl1, hmEl2⟩ := vkPoly_stOff lk 2 1 (BitVec.ofNat 64 (sh.loops[lid]'hLidLt).nHes)
        (by decide) (by simp [hElLL]; omega) (bf_vf_to_el hmEl1')
      have hmEl2' := bf_vf_of_el hmEl2
      apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 7 (by omega) rfl rfl hmL)
      apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only; apply vkPoly_wp_store64 hSl0
      apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 7 (by omega) rfl rfl hmEl1')
      apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only; apply bf_add_vi; dsimp only
      apply vkPoly_wp_store64 hSl1
      floop_inv (inv := fun (ptCur', curH, hk, ()) mlH => hk.toNat ≤ (sh.loops[lid]'hLidLt).nHes ∧
          ptCur'.toNat = ptCur.toNat + hk.toNat ∧ curH.toNat < sh.hes.length ∧
          ∃ epWsH evWsH, epWsH.length = 2 * epCap ∧ evWsH.length = epCap ∧
            (∀ k, k < ptCur'.toNat → (evWsH.getD k 0#64).toNat < sh.verts.length) ∧
            bfVfMem workPtr ep el ev eo rCap hCap tCap w12 tmpWs epWsH
              ((elWsL.set (2 * lk.toNat) ptCur).set (2 * lk.toNat + 1)
                (BitVec.ofNat 64 (sh.loops[lid]'hLidLt).nHes)) evWsH rW0 bspR mlH)
        (μ := fun (_, _, hk, ()) => (sh.loops[lid]'hLidLt).nHes - hk.toNat)
      · fjump; exact ⟨Nat.zero_le _, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega,
          by rw [vkPoly_bv64_ofNat_toNat fhe64]; exact hFheLt, epWsL, evWsL, hEpLL, hEvLL,
          hEvOkL, hmEl2'⟩
      rename_i mlH ihHk hhkLe hPtCurEq hCurHLt epWsH evWsH hEpHL hEvHL hEvOkH hmH
      constructor
      · intro hcHkLt; dsimp only [Arg.val] at hcHkLt
        have hhkLt : hk.toNat < (sh.loops[lid]'hLidLt).nHes := by
          have := vkPoly_ult_true hcHkLt; rw [vkPoly_bv64_ofNat_toNat nhc64] at this; exact this
        rcases bf_vf_shellRo hRoR hmH with ⟨_, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, lhPH, _, _, _, _, _, _, _, _, _, _, hHRoH⟩
        have ⟨vid64, _, _, nx64, _, _, lvid, _, _, _, _, _⟩ := hHRoH curH.toNat hCurHLt
        let vid := (sh.hes[curH.toNat]'hCurHLt).v0
        have hVidLt : vid < sh.verts.length := by have := (hHeWf curH.toNat hCurHLt).1; omega
        have hNxLt : (sh.hes[curH.toNat]'hCurHLt).next < sh.hes.length := by
          have := (hHeWf curH.toNat hCurHLt).2.2.2.2.2.2.1; omega
        have ⟨hStEv, hmEv1⟩ := vkPoly_stFlat ptCur' (BitVec.ofNat 64 vid)
          (by omega) (bf_vf_to_ev hmH)
        have hmEv1' := bf_vf_of_ev hmEv1
        rcases bf_vf_shellRo hRoR hmEv1' with ⟨_, _, _, _, _, _, _, _, _, _, _,
          lvPH1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVRoH1, _, _, _, _⟩
        apply bf_wp_ldPtrF0 lhPH; · exact lvid
        apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 8 (by omega) rfl rfl hmH)
        apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only; apply vkPoly_wp_store64 hStEv
        apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 6 (by omega) rfl rfl hmEv1')
        apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
        apply vkPoly_wp_load64 lvPH1; apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
        apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
        refine ⟨sh.verts[vid]'hVidLt,
          by rw [bf_mul_stride, vkPoly_bv64_ofNat_toNat vid64]; exact hVRoH1 vid hVidLt, ?_⟩
        have ⟨hStPu, hmPu⟩ := vkPoly_st0 ptCur' 2
          (BitVec.ofInt 64 (vkPolyProjUV (sh.verts[vid]'hVidLt) proj.toNat 0))
          (by decide) (by omega) (bf_vf_to_ep hmEv1')
        have hmPu' := bf_vf_of_ep hmPu
        rcases bf_vf_shellRo hRoR hmPu' with ⟨_, _, _, _, _, _, _, _, _, _, _,
          lvPH2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVRoH2, _, _, _, _⟩
        apply vkPoly_wp_store64 hStPu
        apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 6 (by omega) rfl rfl hmPu')
        apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
        apply vkPoly_wp_load64 lvPH2; apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
        apply wp_call_of_spec; apply hProj; dsimp only [vals, Arg.val]
        refine ⟨sh.verts[vid]'hVidLt,
          by rw [bf_mul_stride, vkPoly_bv64_ofNat_toNat vid64]; exact hVRoH2 vid hVidLt, ?_⟩
        have ⟨hStPv, hmPv⟩ := vkPoly_stOff ptCur' 2 1
          (BitVec.ofInt 64 (vkPolyProjUV (sh.verts[vid]'hVidLt) proj.toNat 1))
          (by decide) (by simp [hEpHL]; omega) (bf_vf_to_ep hmPu')
        have hmPv' := bf_vf_of_ep hmPv
        rcases bf_vf_shellRo hRoR hmPv' with ⟨_, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, lhPH3, _, _, _, _, _, _, _, _, _, _, hHRoH3⟩
        have ⟨_, _, _, _, _, _, _, _, _, lnx3, _, _⟩ := hHRoH3 curH.toNat hCurHLt
        apply bf_add_vi; dsimp only; apply vkPoly_wp_store64 hStPv
        apply bf_add_vi; dsimp only; apply bf_wp_ldPtrF lhPH3; · exact lnx3
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply ihHk (ptCur' + 1, BitVec.ofNat 64 (sh.hes[curH.toNat]'hCurHLt).next,
          hk + 1, ()) _ (bf_inc_dec hhkLt (by omega)); dsimp only
        have hIncPt := vkPoly_bv64_add1_toNat (x := ptCur') (by omega)
        have hIncHk := vkPoly_bv64_add1_toNat (x := hk) (by omega)
        refine ⟨bf_inc_le hhkLt (by omega), by omega,
          by rw [vkPoly_bv64_ofNat_toNat nx64]; exact hNxLt,
          _, _, by simp [hEpHL], by simp [hEvHL], fun k hk' => ?_, hmPv'⟩
        rw [hIncPt] at hk'; by_cases heq : k = ptCur'.toNat
        · subst heq; rw [bf_getD_set_eq (by omega), vkPoly_bv64_ofNat_toNat vid64]; exact hVidLt
        · rw [bf_getD_set_ne heq]; exact hEvOkH k (by omega)
      intro hcHkGe; dsimp only [Arg.val] at hcHkGe
      have hhkEq : hk.toNat = (sh.loops[lid]'hLidLt).nHes := by
        have := vkPoly_ult_false hcHkGe; rw [vkPoly_bv64_ofNat_toNat nhc64] at this; omega
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ihLk (ptCur', lk + 1, ()) mlH (bf_inc_dec hlkLt (by omega))
        ⟨bf_inc_le hlkLt (by omega), by rw [hPtCurEq, hhkEq]; exact hPtFit,
          epWsH, _, evWsH, hEpHL, by simp [hElLL], hEvHL, hEvOkH, hmH⟩
    intro hcLkGe; dsimp only [Arg.val] at hcLkGe
    have hlkEq : lk.toNat = (sh.faces[f.toNat]'hfFL).nLoops := by
      have := vkPoly_ult_false hcLkGe; rw [vkPoly_bv64_ofNat_toNat nlc64] at this; omega
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 6 (by omega) rfl rfl hmL)
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 7 (by omega) rfl rfl hmL)
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 9 (by omega) rfl rfl hmL)
    apply wp_call_of_spec; apply hEar; dsimp only [vals, Arg.val]
    let ptsF := (List.range ptCur.toNat).map (fun k =>
      (⟨(epWsL.getD (2 * k) 0#64).toInt, (epWsL.getD (2 * k + 1) 0#64).toInt⟩ : VkPolyPt2Model))
    let lpsF := (List.range (sh.faces[f.toNat]'hfFL).nLoops).map (fun k =>
      (⟨(elWsL.getD (2 * k) 0#64).toNat, (elWsL.getD (2 * k + 1) 0#64).toNat⟩ : VkPolyLoop2Model))
    refine ⟨ptsF, lpsF, rCap, hCap, tCap,
      array64 workPtr (w12 ++ tmpWs) ⋆ array64 ep epWsL ⋆ array64 el elWsL ⋆
        array64 ev evWsL ⋆ rW0 ⋆ bspR,
      by simp only [ptsF, List.length_map, List.length_range],
      by simp only [lpsF, List.length_map, List.length_range, vkPoly_bv64_ofNat_toNat nlc64],
      bf_vf_to_eo hmL, fun mR hRm => ?_, fun rcE tris a2 mE hRcE hmE hOkE => ?_⟩
    · exact ⟨bf_pt2Ro_of_array64 (by omega) (by omega)
          (show (array64 ep epWsL ⋆ (array64 workPtr (w12 ++ tmpWs) ⋆
            array64 el elWsL ⋆ array64 ev evWsL ⋆ rW0 ⋆ bspR)) mR by fperm hRm),
        bf_loop2Ro_of_array64 (by omega) (by omega)
          (show (array64 el elWsL ⋆ (array64 workPtr (w12 ++ tmpWs) ⋆
            array64 ep epWsL ⋆ array64 ev evWsL ⋆ rW0 ⋆ bspR)) mR by fperm hRm)⟩
    have hmE' := bf_vf_of_eo (bf_earOut_weaken hmE)
    have hF6E : Q (6#64, ()) mE := hFail 6#64 _ _ _ _ _ (Or.inr rfl) hTmpL hEpLL hElLL hEvLL hmE'
    apply bf_wp_cmp_jnz; · (intro _; exact hF6E)
    intro hcRc1; have ⟨_, hClipOk⟩ := hOkE (vkPoly_ne_false hcRc1)
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_vf_lwh 9 (by omega) rfl rfl hmE')
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 (bf_earOut_ntris hmE)
    apply bf_wp_cmp_jnz; · (intro _; exact hF6E)
    intro hcNtPos
    have hTrisPos : 0 < tris.length := by
      cases Nat.eq_zero_or_pos tris.length with
      | inl hz => exact absurd (by rw [hz]; rfl) (vkPoly_eq_false hcNtPos) | inr hp => exact hp
    have ⟨tPtr, _, hLtPtr, hLi0, hLi1, hLi2⟩ := bf_earOut_tri0 hTrisPos hmE
    have ⟨hi0Lt, hi1Lt, hi2Lt, _⟩ := hClipOk.2.1 (tris[0]'hTrisPos) (List.getElem_mem _)
    simp only [ptsF, List.length_map, List.length_range] at hi0Lt hi1Lt hi2Lt
    have hEv0Lt := hEvOkL _ hi0Lt; have hEv1Lt := hEvOkL _ hi1Lt; have hEv2Lt := hEvOkL _ hi2Lt
    let v0 := evWsL.getD (tris[0]'hTrisPos).i0 0#64; let v1 := evWsL.getD (tris[0]'hTrisPos).i1 0#64
    let v2 := evWsL.getD (tris[0]'hTrisPos).i2 0#64
    have hLv : ∀ k, k < ptCur.toNat → loadVal mE i64 (ev + BitVec.ofNat 64 k * 8#64) =
        some (evWsL.getD k 0#64) := fun k hk => by
      rw [vkPoly_bv64_mul_stride ev _ 8 (by decide), vkPoly_bv64_ofNat_toNat (by omega)]
      exact bf_load_arr k (by omega) (bf_vf_to_ev hmE')
    have hLw8 := bf_vf_lwh 8 (by omega) rfl rfl hmE'
    have hLw9 := bf_vf_lwh 9 (by omega) rfl rfl hmE'
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 hLw8; apply bf_add_vi; dsimp only
    apply vkPoly_wp_load64 hLw9; apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 hLtPtr
    apply bf_sext32_0; dsimp only; apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
    apply vkPoly_wp_load64 (by simpa using hLi0); apply bf_mul_vi; dsimp only; apply bf_add_vv
    dsimp only; apply vkPoly_wp_load64 (hLv _ hi0Lt)
    apply bf_wp_ldTriEv hLw8 hLw9 hLtPtr (by simpa using hLi1) (hLv _ hi1Lt)
    apply bf_wp_ldTriEv hLw8 hLw9 hLtPtr (by simpa using hLi2) (hLv _ hi2Lt)
    rcases bf_vf_shellRo hRoR hmE' with ⟨_, _, _, _, _, _, _, _, _, _, _,
      lvPE, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVRoE, _, _, _, _⟩
    have ⟨_, _, _, _, l0x, l0y, l0z, _⟩ := hVRoE v0.toNat hEv0Lt
    have ⟨_, _, _, _, l1x, l1y, l1z, _⟩ := hVRoE v1.toNat hEv1Lt
    have ⟨_, _, _, _, l2x, l2y, l2z, _⟩ := hVRoE v2.toNat hEv2Lt
    have ⟨_, _, _, hPxB, hPyB, hPzB, hPl3E⟩ := bf_evalPlane3_bv64
      (hAllGrid v0.toNat hEv0Lt) (hAllGrid v1.toNat hEv1Lt) (hAllGrid v2.toNat hEv2Lt) hPlB
    apply bf_wp_ldBaseF0 lvPE; · exact l0x
    apply bf_wp_ldBaseF0 lvPE; · exact l1x
    apply bf_add_vv; dsimp only; apply bf_wp_ldBaseF0 lvPE; · exact l2x
    apply bf_add_vv; dsimp only; apply bf_wp_ldBaseF lvPE; · exact l0y
    apply bf_wp_ldBaseF lvPE; · exact l1y
    apply bf_add_vv; dsimp only; apply bf_wp_ldBaseF lvPE; · exact l2y
    apply bf_add_vv; dsimp only; apply bf_wp_ldBaseF lvPE; · exact l0z
    apply bf_wp_ldBaseF lvPE; · exact l1z
    apply bf_add_vv; dsimp only; apply bf_wp_ldBaseF lvPE; · exact l2z
    apply bf_add_vv; dsimp only; apply bf_mul_vv; dsimp only; apply bf_mul_vv; dsimp only
    apply bf_add_vv; dsimp only; apply bf_mul_vv; dsimp only; apply bf_add_vv; dsimp only
    apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
    apply bf_wp_cmp_jnz; · (intro _; exact hF6E)
    intro hcOnPl; have hOnPl := congrArg BitVec.toInt (vkPoly_ne_false hcOnPl)
    rw [hPl3E, show (0 : BitVec 64).toInt = 0 from rfl] at hOnPl
    have hPlB0 : Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, 0⟩ := by
      rcases hPlB with ⟨a1, a2, b1, b2, c1, c2, _, _, hNz⟩
      exact ⟨a1, a2, b1, b2, c1, c2, by dsimp only; unfold bsp3dPlaneDBound; omega,
        by dsimp only; unfold bsp3dPlaneDBound; omega, hNz⟩
    apply bf_wp_stFq8 rfl hTmpL hmE'
    intro tmp1 mFq1 hTmp1L h2 h3 h4 h5 h6 h7 h8 h9 hmFq1
    apply bf_wp_eval_sides_tail hFs rfl hTmp1L h2 h3 h4 h5 h6 h7 h8 h9 hFlatWf hNN56 hNdPlBnd
      hPlB0 hPxB hPyB hPzB hmFq1 (fun t' ml' ht' hm' =>
        hFail 6#64 t' epWsL elWsL evWsL ml' (Or.inr rfl) ht' hEpLL hElLL hEvLL hm')
    intro tmp2 mFq2 hTmp2L hSnEq1 hSpEq0 hmFq2
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply ihF (f + 1, ()) mFq2 (bf_inc_dec hfLt (by omega)); dsimp only
    have hIncF := vkPoly_bv64_add1_toNat (x := f) (by omega)
    refine ⟨bf_inc_le hfLt (by omega), fun k hk hlt1 => ?_,
      tmp2, epWsL, elWsL, evWsL, hTmp2L, hEpLL, hElLL, hEvLL, hmFq2⟩
    rw [hIncF] at hlt1; by_cases hlt : k < f.toNat
    · exact hWitPrev k hk hlt
    · have hEq : k = f.toNat := by omega
      subst hEq
      have hSF : (sh.surfs.getD (sh.faces.getD f.toNat default).surfId default).toPlane3D =
          ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ := by
        rw [vkPoly_getD_eq sh.faces hfFL, vkPoly_getD_eq sh.surfs hSidLt, hPlEq]
      rw [hSF]; exact ⟨_, _, _, hOnPl, hSnEq1, hSpEq0⟩
  intro hcFGe; dsimp only [Arg.val] at hcFGe
  have hfEq : f.toNat = sh.hdr.nFaces := by
    have := vkPoly_ult_false hcFGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  exact hQ 1#64 ml (Or.inl rfl) (bf_vf_pack hp56 hs56 hep56 hel56 hTmpL hEpL hElL hEvL hmF)
    (fun _ => ⟨hFlatWf, hInfEq0, fun k hk => hWitPrev k hk (by omega)⟩)

#assert_std3 brep_vk_bsp_verify_faces_wp

/-! ## 3. `34`: `brep_vk_shell_to_bsp_wp` -/

private theorem bf_work_split_vol6 {workPtr : BitVec 64}
    {pCap sCap epCap elCap rCap hCap tCap : Nat} {B : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆ B) m) :
    ∃ Rrest : Mem 64 → Prop,
      (VkPolyWordsBuf (workPtr + 96#64) 2 ⋆ (Rrest ⋆ B)) m ∧
      (∀ (v6 : VkPolyI128Model) (m' : Mem 64),
        (VkPolyI128At (workPtr + 96#64) v6 ⋆ (Rrest ⋆ B)) m' →
        (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆ B) m' ∧
        v6.Wf ∧
        loadVal m' i64 (workPtr + 96#64) = some (BitVec.ofNat 64 v6.lo) ∧
        loadVal m' i64 (workPtr + 104#64) = some (BitVec.ofInt 64 v6.hi)) ∧
      (∀ (P : Mem 64 → Prop), (∀ mB, B mB → P mB) →
        ∀ mRB, (Rrest ⋆ B) mRB → ∃ m1 mB, (Eq m1 ⋆ Eq mB) mRB ∧ P mB) := by
  obtain ⟨mW, mB, hu, hdj,
    ⟨fp, sn, ss, sl, ep, el, ev, eo, tmpWs, h1, h2, h3, h4, hTmpL, hmW⟩, hBm⟩ := sep_iff.mp hm
  let w12 := [fp, BitVec.ofNat 64 pCap, sn, ss, sl, BitVec.ofNat 64 sCap,
    ep, el, ev, eo, BitVec.ofNat 64 epCap, BitVec.ofNat 64 elCap]
  let rBufs := VkPolyWordsBuf fp pCap ⋆ VkPolyWordsBuf sn sCap ⋆
    VkPolyWordsBuf ss sCap ⋆ VkPolyWordsBuf sl sCap ⋆
    VkPolyWordsBuf ep (2 * epCap) ⋆ VkPolyWordsBuf el (2 * elCap) ⋆
    VkPolyWordsBuf ev epCap ⋆ VkPolyEarOutSlots eo rCap hCap tCap
  cases tmpWs with
  | nil => simp at hTmpL
  | cons t0 r1 =>
    cases r1 with
    | nil => simp at hTmpL
    | cons t1 tTail =>
      have hTailL : tTail.length = 8 := by simp at hTmpL; omega
      have hSplit1 : array64 workPtr (w12 ++ t0 :: t1 :: tTail) =
          (array64 workPtr w12 ⋆ array64 (workPtr + 96#64) ([t0, t1] ++ tTail)) := by
        have hA := bf_array64_append workPtr w12 ([t0, t1] ++ tTail)
        have hOff : BitVec.ofNat 64 (8 * w12.length) = 96#64 := rfl
        rw [hOff] at hA; exact hA
      have hSplit2 : array64 (workPtr + 96#64) ([t0, t1] ++ tTail) =
          (array64 (workPtr + 96#64) [t0, t1] ⋆ array64 (workPtr + 112#64) tTail) := by
        have hA := bf_array64_append (workPtr + 96#64) [t0, t1] tTail
        have hOff : workPtr + 96#64 + BitVec.ofNat 64 (8 * [t0, t1].length) =
            workPtr + 112#64 := by
          rw [show BitVec.ofNat 64 (8 * [t0, t1].length) = 16#64 from rfl, BitVec.add_assoc]; rfl
        rw [hOff] at hA; exact hA
      refine ⟨array64 workPtr w12 ⋆ array64 (workPtr + 112#64) tTail ⋆ rBufs, ?_, ?_, ?_⟩
      · have hmW1 : (array64 workPtr (w12 ++ t0 :: t1 :: tTail) ⋆ rBufs) mW := by fperm hmW
        rw [hSplit1, hSplit2] at hmW1
        have hm0 : ((array64 (workPtr + 96#64) [t0, t1] ⋆
            (array64 workPtr w12 ⋆ array64 (workPtr + 112#64) tTail ⋆ rBufs)) ⋆ B) m :=
          sep_iff.mpr ⟨mW, mB, hu, hdj, by fperm hmW1, hBm⟩
        have hm1 : (array64 (workPtr + 96#64) [t0, t1] ⋆
            ((array64 workPtr w12 ⋆ array64 (workPtr + 112#64) tTail ⋆ rBufs) ⋆ B)) m := by
          fperm hm0
        obtain ⟨mV, mRest, huV, hdjV, hArrV, hRest⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨mV, mRest, huV, hdjV, ⟨[t0, t1], rfl, hArrV⟩, hRest⟩
      · intro v6 m' hm'
        obtain ⟨mV, mRB, huV, hdjV, ⟨hV6Wf, hArrV⟩, hmRB⟩ := sep_iff.mp hm'
        have hmA : (array64 (workPtr + 96#64) [BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi] ⋆
            ((array64 workPtr w12 ⋆ array64 (workPtr + 112#64) tTail ⋆ rBufs) ⋆ B)) m' :=
          sep_iff.mpr ⟨mV, mRB, huV, hdjV, hArrV, hmRB⟩
        have hL0 : loadVal m' i64 (workPtr + 96#64) = some (BitVec.ofNat 64 v6.lo) :=
          vkPoly_load_arr_base (by simp) hmA
        have hL1 : loadVal m' i64 (workPtr + 104#64) = some (BitVec.ofInt 64 v6.hi) := by
          have h := bf_load_arr_eq 1 rfl hmA
          have hOff : workPtr + 96#64 + BitVec.ofNat 64 (8 * 1) = workPtr + 104#64 := by
            rw [BitVec.add_assoc]; rfl
          rwa [hOff] at h
        have hmB : (((array64 workPtr w12 ⋆ (array64 (workPtr + 96#64)
            [BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi] ⋆
            array64 (workPtr + 112#64) tTail)) ⋆ rBufs) ⋆ B) m' := by fperm hmA
        have hMerge2 : (array64 (workPtr + 96#64) [BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi] ⋆
            array64 (workPtr + 112#64) tTail) = array64 (workPtr + 96#64)
            ([BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi] ++ tTail) := by
          have hA := bf_array64_append (workPtr + 96#64)
            [BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi] tTail
          have hOff : workPtr + 96#64 +
              BitVec.ofNat 64 (8 * [BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi].length) =
              workPtr + 112#64 := by
            rw [show BitVec.ofNat 64 (8 *
                [BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi].length) = 16#64 from rfl,
              BitVec.add_assoc]; rfl
          rw [hOff] at hA; exact hA.symm
        have hMerge1 : (array64 workPtr w12 ⋆ array64 (workPtr + 96#64)
            ([BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi] ++ tTail)) =
            array64 workPtr (w12 ++ BitVec.ofNat 64 v6.lo :: BitVec.ofInt 64 v6.hi :: tTail) := by
          have hA := bf_array64_append workPtr w12
            ([BitVec.ofNat 64 v6.lo, BitVec.ofInt 64 v6.hi] ++ tTail)
          have hOff : BitVec.ofNat 64 (8 * w12.length) = 96#64 := rfl
          rw [hOff] at hA; exact hA.symm
        rw [hMerge2, hMerge1] at hmB
        obtain ⟨mW', mB', huW', hdjW', hmW', hBm'⟩ := sep_iff.mp hmB
        refine ⟨sep_iff.mpr ⟨mW', mB', huW', hdjW',
          ⟨fp, sn, ss, sl, ep, el, ev, eo,
            BitVec.ofNat 64 v6.lo :: BitVec.ofInt 64 v6.hi :: tTail,
            h1, h2, h3, h4, by simp [hTailL], by fperm hmW'⟩, hBm'⟩, hV6Wf, hL0, hL1⟩
      · intro P hP mRB hmRB
        obtain ⟨m1, mB', hu', hdj', _, hBm'⟩ := sep_iff.mp hmRB
        exact ⟨m1, mB', sep_iff.mpr ⟨m1, mB', hu', hdj', rfl, rfl⟩, hP mB' hBm'⟩

private theorem bf_wp_stNode8_convex {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {bspPtr nPtr f pa pb pc pd outLf : BitVec 64} {bCap : Nat}
    {bHdr nWs : List (BitVec 64)} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hL : nWs.length = 8 * bCap) (hf : f.toNat < bCap) (hBsp : bHdr[0]? = some nPtr)
    (hm : (array64 bspPtr bHdr ⋆ (array64 nPtr nWs ⋆ R)) m)
    (hk : ∀ m',
      (array64 bspPtr bHdr ⋆
       (array64 nPtr ((((((((nWs.set (8 * f.toNat) pa).set (8 * f.toNat + 1) pb).set
         (8 * f.toNat + 2) pc).set (8 * f.toNat + 3) pd).set
         (8 * f.toNat + 4) 0#64).set (8 * f.toNat + 5) 0#64).set
         (8 * f.toNat + 6) (f + 1#64)).set (8 * f.toNat + 7) outLf) ⋆ R)) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var bspPtr) fun p0 =>
        Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var f, Arg.imm 64#64, ())) fun p1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p0, Arg.var p1.fst, ())) fun p2 =>
            Expr.store (t := i64) (Arg.var pa) (Arg.var p2.fst)
              (Expr.load i64 (Arg.var bspPtr) fun p3 =>
                Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var f, Arg.imm 64#64, ())) fun p4 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p3, Arg.var p4.fst, ())) fun p5 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p5.fst, Arg.imm 8#64, ()))
                      fun p6 =>
                      Expr.store (t := i64) (Arg.var pb) (Arg.var p6.fst)
                        (Expr.load i64 (Arg.var bspPtr) fun p7 =>
                          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var f, Arg.imm 64#64, ()))
                            fun p8 =>
                            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p7, Arg.var p8.fst, ()))
                              fun p9 =>
                              Expr.let_ (Op.mk (OpCode.add i64)
                                (Arg.var p9.fst, Arg.imm 16#64, ())) fun p10 =>
                                Expr.store (t := i64) (Arg.var pc) (Arg.var p10.fst)
                                  (Expr.load i64 (Arg.var bspPtr) fun p11 =>
                                    Expr.let_ (Op.mk (OpCode.mul i64)
                                      (Arg.var f, Arg.imm 64#64, ())) fun p12 =>
                                      Expr.let_ (Op.mk (OpCode.add i64)
                                        (Arg.var p11, Arg.var p12.fst, ())) fun p13 =>
                                        Expr.let_ (Op.mk (OpCode.add i64)
                                          (Arg.var p13.fst, Arg.imm 24#64, ())) fun p14 =>
                                          Expr.store (t := i64) (Arg.var pd) (Arg.var p14.fst)
                                            (Expr.load i64 (Arg.var bspPtr) fun p15 =>
                                              Expr.let_ (Op.mk (OpCode.mul i64)
                                                (Arg.var f, Arg.imm 64#64, ())) fun p16 =>
                                                Expr.let_ (Op.mk (OpCode.add i64)
                                                  (Arg.var p15, Arg.var p16.fst, ())) fun p17 =>
                                                  Expr.let_ (Op.mk (OpCode.add i64)
                                                    (Arg.var p17.fst, Arg.imm 32#64, ())) fun p18 =>
                                                    Expr.store (t := i64) (Arg.imm 0#64)
                                                      (Arg.var p18.fst)
                                                      (Expr.load i64 (Arg.var bspPtr) fun p19 =>
                                                        Expr.let_ (Op.mk (OpCode.mul i64)
                                                          (Arg.var f, Arg.imm 64#64, ())) fun p20 =>
                                                          Expr.let_ (Op.mk (OpCode.add i64)
                                                            (Arg.var p19, Arg.var p20.fst, ()))
                                                            fun p21 =>
                                                            Expr.let_ (Op.mk (OpCode.add i64)
                                                              (Arg.var p21.fst, Arg.imm 40#64, ()))
                                                              fun p22 =>
                                                              Expr.store (t := i64) (Arg.imm 0#64)
                                                                (Arg.var p22.fst)
                                                                (Expr.load i64 (Arg.var bspPtr)
                                                                  fun p23 =>
                                                                  Expr.let_ (Op.mk (OpCode.mul i64)
                                                                    (Arg.var f, Arg.imm 64#64, ()))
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
                                                                        Expr.let_ (Op.mk
                                                                          (OpCode.add i64)
                                                                          (Arg.var f, Arg.imm 1#64,
                                                                            ())) fun p27 =>
                                                                          Expr.store (t := i64)
                                                                            (Arg.var p27.fst)
                                                                            (Arg.var p26.fst)
                                                                            (Expr.load i64
                                                                              (Arg.var bspPtr)
                                                                              fun p28 =>
                                                                              Expr.let_ (Op.mk
                                                                                (OpCode.mul i64)
                                                                                (Arg.var f,
                                                                                  Arg.imm 64#64,
                                                                                  ())) fun p29 =>
                                                                                Expr.let_ (Op.mk
                                                                                  (OpCode.add i64)
                                                                                  (Arg.var p28,
                                                                                    Arg.var p29.fst,
                                                                                    ())) fun p30 =>
                                                                                  Expr.let_
                                                                                    (Op.mk
                                                                                      (OpCode.add
                                                                                        i64)
                                                                                      (Arg.var
                                                                                        p30.fst,
                                                                                       Arg.imm
                                                                                         56#64,
                                                                                       ()))
                                                                                    fun p31 =>
                                                                                    Expr.store
                                                                                      (t := i64)
                                                                                      (Arg.var
                                                                                        outLf)
                                                                                      (Arg.var
                                                                                        p31.fst)
                                                                                      k))))))))
        m := by
  have ⟨h1, hm1⟩ := vkPoly_st0 f 8 pa (by decide) (by omega) (vkPoly_sep_swap hm)
  have ⟨h2, hm2⟩ := vkPoly_stOff f 8 1 pb (by decide) (by simp [hL]; omega) hm1
  have ⟨h3, hm3⟩ := vkPoly_stOff f 8 2 pc (by decide) (by simp [hL]; omega) hm2
  have ⟨h4, hm4⟩ := vkPoly_stOff f 8 3 pd (by decide) (by simp [hL]; omega) hm3
  have ⟨h5, hm5⟩ := vkPoly_stOff f 8 4 0#64 (by decide) (by simp [hL]; omega) hm4
  have ⟨h6, hm6⟩ := vkPoly_stOff f 8 5 0#64 (by decide) (by simp [hL]; omega) hm5
  have ⟨h7, hm7⟩ := vkPoly_stOff f 8 6 (f + 1#64) (by decide) (by simp [hL]; omega) hm6
  have ⟨h8, hm8⟩ := vkPoly_stOff f 8 7 outLf (by decide) (by simp [hL]; omega) hm7
  have hB0 : ∀ {A : Mem 64 → Prop} {m0 : Mem 64}, (array64 bspPtr bHdr ⋆ A) m0 →
      loadVal m0 i64 bspPtr = some nPtr := fun hm0 => by
    have h := bf_load_arr_eq 0 hBsp hm0; simpa using h
  exact ⟨_, hB0 hm, h1, _, hB0 (vkPoly_sep_swap hm1), h2,
    _, hB0 (vkPoly_sep_swap hm2), h3, _, hB0 (vkPoly_sep_swap hm3), h4,
    _, hB0 (vkPoly_sep_swap hm4), h5, _, hB0 (vkPoly_sep_swap hm5), h6,
    _, hB0 (vkPoly_sep_swap hm6), h7, _, hB0 (vkPoly_sep_swap hm7), h8, hk _ (vkPoly_sep_swap hm8)⟩

private theorem bf_wp_stNode8_imm {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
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
    have h := bf_load_arr_eq 0 hBsp hm0; simpa using h
  exact ⟨_, hB0 hm, h1, _, hB0 (vkPoly_sep_swap hm1), h2,
    _, hB0 (vkPoly_sep_swap hm2), h3, _, hB0 (vkPoly_sep_swap hm3), h4,
    _, hB0 (vkPoly_sep_swap hm4), h5, _, hB0 (vkPoly_sep_swap hm5), h6,
    _, hB0 (vkPoly_sep_swap hm6), h7, _, hB0 (vkPoly_sep_swap hm7), h8, hk _ (vkPoly_sep_swap hm8)⟩

private theorem bf_decBspNode_set8 (ws : List (BitVec 64)) (idx : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) (hLen : 8 * idx + 7 < ws.length) :
    let ws' := (((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set (8 * idx + 2) v2).set
      (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5).set (8 * idx + 6) v6).set
      (8 * idx + 7) v7
    vkPolyDecBspNode ws' idx =
      ⟨v0.toInt, v1.toInt, v2.toInt, v3.toInt, v4.toNat, v5.toNat, v6.toNat, v7.toNat⟩ ∧
    ∀ k, k ≠ idx → vkPolyDecBspNode ws' k = vkPolyDecBspNode ws k := by
  dsimp only; unfold vkPolyDecBspNode
  constructor
  · rw [bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_eq (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_eq (by simp; omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_eq (by simp; omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_ne (by omega), bf_getD_set_eq (by simp; omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_ne (by omega),
      bf_getD_set_eq (by simp; omega),
      bf_getD_set_ne (by omega), bf_getD_set_ne (by omega), bf_getD_set_eq (by simp; omega),
      bf_getD_set_ne (by omega), bf_getD_set_eq (by simp; omega),
      bf_getD_set_eq (by simp; omega)]
  · intro k hne
    have hAt : ∀ a, a < 8 → ((((((((ws.set (8 * idx) v0).set (8 * idx + 1) v1).set
        (8 * idx + 2) v2).set (8 * idx + 3) v3).set (8 * idx + 4) v4).set (8 * idx + 5) v5).set
        (8 * idx + 6) v6).set (8 * idx + 7) v7).getD (8 * k + a) 0#64 = ws.getD (8 * k + a) 0#64 :=
      fun a ha => by
        rw [bf_getD_set_ne (show 8 * k + a ≠ 8 * idx + 7 by omega),
          bf_getD_set_ne (show 8 * k + a ≠ 8 * idx + 6 by omega),
          bf_getD_set_ne (show 8 * k + a ≠ 8 * idx + 5 by omega),
          bf_getD_set_ne (show 8 * k + a ≠ 8 * idx + 4 by omega),
          bf_getD_set_ne (show 8 * k + a ≠ 8 * idx + 3 by omega),
          bf_getD_set_ne (show 8 * k + a ≠ 8 * idx + 2 by omega),
          bf_getD_set_ne (show 8 * k + a ≠ 8 * idx + 1 by omega),
          bf_getD_set_ne (show 8 * k + a ≠ 8 * idx by omega)]
    have h0 := hAt 0 (by omega); simp only [Nat.add_zero] at h0
    rw [h0, hAt 1 (by omega), hAt 2 (by omega), hAt 3 (by omega),
      hAt 4 (by omega), hAt 5 (by omega), hAt 6 (by omega), hAt 7 (by omega)]

public theorem brep_vk_shell_to_bsp_wp (Γ : Env)
    (hWf : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec)
    (hChk : Γ.Has "brep_vk_bsp_check_planar" brepVkBspCheckPlanarSpec)
    (hVol : Γ.Has "brep_vk_shell_signed_vol6" brepVkShellSignedVol6Spec)
    (hNc : Γ.Has "brep_vk_bsp_build_nonconvex" brepVkBspBuildNonconvexSpec)
    (hVf : Γ.Has "brep_vk_bsp_verify_faces" brepVkBspVerifyFacesSpec) :
    ∀ xs m Q X, brepVkShellToBspSpec xs m Q X →
      Func.wp Γ brep_vk_shell_to_bsp.body xs m Q X := by
  dsimp only [brep_vk_shell_to_bsp]
  rintro ⟨hdrPtr, bufsPtr, workPtr, bspPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, pCap, sCap, epCap, elCap, rCap, hCap, tCap, bCap, initNodes, R, hm0, hRoR, hQ⟩
  have hRoM : ∀ ml, (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
      VkPolyBspBufAt bspPtr bCap initNodes ⋆ R) ml → VkPolyShellRoAt hdrPtr bufsPtr sh caps ml :=
    fun ml hml => by
      obtain ⟨m1, mR, hu, hdj, _, hRm⟩ := sep_iff.mp hml
      exact vkPoly_shellRo_frame (A := Eq m1)
        (sep_iff.mpr ⟨m1, mR, hu, hdj, rfl, rfl⟩) (hRoR mR hRm)
  dsimp only [Func.wp, brep_vk_shell_to_bsp_body]
  apply wp_call_of_spec; apply hWf; dsimp only [vals, Arg.val]
  refine ⟨sh, caps, hRoM m hm0, fun rcWf hRcWf hWfIff => ?_⟩
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro _; exact hQ 6#64 initNodes m (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hm0
      (fun h => by cases h)
  intro hcWf1
  have hShWf : VkPolyShellWf sh := (hWfIff.mp (vkPoly_ne_false hcWf1)).1
  have hnfLen := hShWf.2.2.1; have hnfMax : sh.hdr.nFaces ≤ 65536 := hShWf.2.2.2.2.2.2.2.2.2.2.1
  apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val]
  refine ⟨sh, caps, hRoM m hm0, hShWf, fun chk hChkRc hChkOk hChkNc => ?_⟩
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro hcGt1
    have hGt1 : chk = 4#64 ∨ chk = 6#64 := by
      rcases hChkRc with rfl | rfl | rfl | rfl
      · exfalso; have := vkPoly_ugt_true hcGt1; simp at this
      · exfalso; have := vkPoly_ugt_true hcGt1; simp at this
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hGt1 with rfl | rfl
    · exact hQ 4#64 initNodes m (Or.inr (Or.inr (Or.inl rfl))) hm0 (fun h => by cases h)
    · exact hQ 6#64 initNodes m (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hm0 (fun h => by cases h)
  intro hcLe1
  have hChk01 : chk = 0#64 ∨ chk = 1#64 := by
    rcases hChkRc with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; have := vkPoly_ugt_false hcLe1; simp at this
    · exfalso; have := vkPoly_ugt_false hcLe1; simp at this
  have ⟨hPwf, hPlanar⟩ := hChkOk hChk01
  have hRo0 := hRoM m hm0
  rcases hRo0 with ⟨_, _, _, _, _, hHdrRo0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩
  rcases hHdrRo0 with ⟨_, _, _, _, _, _, _, _, _, _, lnf0, _, _, _, _, _⟩
  apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 lnf0
  -- Split `work->vol6_tmp` and call `brep_vk_shell_signed_vol6`
  have hm0S : (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
      (VkPolyBspBufAt bspPtr bCap initNodes ⋆ R)) m := by fperm hm0
  have ⟨Rrest, hmVol0, hMergeVol, hRestB⟩ := bf_work_split_vol6 hm0S
  apply bf_add_vi; dsimp only
  apply wp_call_of_spec; apply hVol; dsimp only [vals, Arg.val]
  refine ⟨sh, caps, Rrest ⋆ (VkPolyBspBufAt bspPtr bCap initNodes ⋆ R), hPwf, hmVol0,
    fun mRB hmRB => ?_, fun v6 m1 hm1 hV6Eq => ?_⟩
  · have ⟨m1, mB, hEq, hRoB⟩ := hRestB (VkPolyShellRoAt hdrPtr bufsPtr sh caps)
      (fun mB hmB => by
        obtain ⟨m2, mR, hu2, hdj2, _, hRm⟩ := sep_iff.mp hmB
        exact vkPoly_shellRo_frame (A := Eq m2) (sep_iff.mpr ⟨m2, mR, hu2, hdj2, rfl, rfl⟩)
          (hRoR mR hRm)) mRB hmRB
    exact vkPoly_shellRo_frame (A := Eq m1) hEq hRoB
  have ⟨hm1', hV6Wf, hLlo, hLhi⟩ := hMergeVol v6 m1 hm1
  have hm1W : (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
      VkPolyBspBufAt bspPtr bCap initNodes ⋆ R) m1 := by fperm hm1'
  have hVolGt0 : ∀ (v6 : VkPolyI128Model), v6.Wf → v6.val = vkPolyShellSignedVol6 sh →
      0 ≤ v6.hi → (v6.hi = 0 → v6.lo ≠ 0) → 0 < vkPolyShellSignedVol6 sh := fun v6 _ hEq h1 h2 => by
    unfold VkPolyI128Model.val at hEq; omega
  -- Check `vol6.hi < 0` then join group for `vol6.hi == 0 && vol6.lo == 0`
  dsimp only
  apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 hLhi
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro _; exact hQ 3#64 initNodes m1 (Or.inr (Or.inl rfl)) hm1W (fun h => by cases h)
  intro hcHiGe0
  have hHiGe0 : 0 ≤ v6.hi := by
    have := vkPoly_slt_false hcHiGe0
    rw [vkPoly_bv64_ofInt_toInt ⟨hV6Wf.2.1, hV6Wf.2.2⟩,
      show (0 : BitVec 64).toInt = 0 from rfl] at this; omega
  apply bf_wp_group0 (P := fun ml' => m1 = ml' ∧ 0 < vkPolyShellSignedVol6 sh)
  · rintro ml' ⟨rfl, hVolPos⟩
    -- Join after convex / non-convex BSP construction
    apply bf_wp_group0
      (P := fun mlB => ∃ outNodes : List Bsp3DNodeModel,
        (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆
         VkPolyBspBufAt bspPtr bCap outNodes ⋆ R) mlB ∧
        (∀ (i : Nat) (hi : i < outNodes.length),
          (outNodes[i]'hi).isLeaf = 0 → (outNodes[i]'hi).plane.Bounded) ∧
        (VkPolyShellConvex sh → outNodes = minkpBuildHspaceNodes (vkPolyShellPlanes sh)))
    · rintro mlB ⟨outNodes, hmB, hOutBnd, hConvEq⟩
      apply wp_call_of_spec; apply hVf; dsimp only [vals, Arg.val]
      refine ⟨sh, caps, pCap, sCap, epCap, elCap, rCap, hCap, tCap, bCap, outNodes, R,
        hPwf, hPlanar, hOutBnd, hmB, hRoR, fun rcV mV hRcV hmV hVfOk => ?_⟩
      refine hQ rcV outNodes mV ?_ hmV (fun h1 => ?_)
      · rcases hRcV with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · have ⟨hFw, hInf0, hFaces⟩ := hVfOk h1
        exact ⟨hPwf, hVolPos, hPlanar, hFw, hInf0, hFaces, hConvEq⟩
    · intro Jb hJb
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcChkNe0
        -- Convex branch: emit right-linear half-space chain `minkpBuildHspaceNodes`
        have hm1A : (VkPolyBspBufAt bspPtr bCap initNodes ⋆
            (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆ R)) m1 := by
          fperm hm1W
        obtain ⟨mB0, mWR0, huB0, hdjB0,
          ⟨nPtr, nWs0, pad0, hb56, hInitLe, hPad64, hNWsL0, _, hmB0⟩, hmWR0⟩ := sep_iff.mp hm1A
        let bHdr0 := [nPtr, BitVec.ofNat 64 bCap, BitVec.ofNat 64 initNodes.length,
          BitVec.ofNat 64 pad0]
        have hmBsp0 : (array64 bspPtr bHdr0 ⋆ (array64 nPtr nWs0 ⋆
            (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆ R))) m1 := by
          have h0 : ((array64 bspPtr bHdr0 ⋆ array64 nPtr nWs0) ⋆
              (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆ R)) m1 :=
            sep_iff.mpr ⟨mB0, mWR0, huB0, hdjB0, hmB0, hmWR0⟩
          fperm h0
        have hTotN : (BitVec.ofNat 64 sh.hdr.nFaces + (2 : BitVec 64)).toNat =
            sh.hdr.nFaces + 2 := by
          rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat (by omega),
            show (2 : BitVec 64).toNat = 2 from rfl]; omega),
            vkPoly_bv64_ofNat_toNat (by omega), show (2 : BitVec 64).toNat = 2 from rfl]
        have hOutLfN : (BitVec.ofNat 64 sh.hdr.nFaces + (1 : BitVec 64)).toNat =
            sh.hdr.nFaces + 1 := by
          rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat (by omega),
            show (1 : BitVec 64).toNat = 1 from rfl]; omega),
            vkPoly_bv64_ofNat_toNat (by omega), show (1 : BitVec 64).toNat = 1 from rfl]
        apply bf_add_vi; dsimp only; apply bf_add_vi; dsimp only
        apply vkPoly_wp_load64 (bf_load_arr_eq 1 rfl hmBsp0)
        apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply vkPoly_wp_jnz
        · intro _; exact hQ 5#64 initNodes m1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hm1W
            (fun h => by cases h)
        intro hcCapOk
        have hCapOk : sh.hdr.nFaces + 2 ≤ bCap := by
          have := vkPoly_ult_false hcCapOk
          rw [vkPoly_bv64_ofNat_toNat (by omega), hTotN] at this; omega
        apply bf_add_vi; dsimp only
        -- Loop `f < nf` writing internal half-space nodes
        floop_inv
          (inv := fun (f, ()) mlC =>
            f.toNat ≤ sh.hdr.nFaces ∧ ∃ nWsC, nWsC.length = 8 * bCap ∧
            (∀ k, k < f.toNat →
              vkPolyDecBspNode nWsC k =
                minkpInternalNode ((vkPolyShellPlanes sh).getD k default) (k + 1)
                  (sh.hdr.nFaces + 1)) ∧
            (array64 bspPtr bHdr0 ⋆ (array64 nPtr nWsC ⋆
              (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆ R))) mlC)
          (μ := fun (f, ()) => sh.hdr.nFaces - f.toNat)
        · fjump; exact ⟨Nat.zero_le _, nWs0, hNWsL0, fun _ h => False.elim (Nat.not_lt_zero _ h),
            hmBsp0⟩
        rename_i mlC ihC hfLe nWsC hNCL hPrevC hmC
        constructor
        · intro hcFLt
          dsimp only [Arg.val] at hcFLt
          have hfLt : f.toNat < sh.hdr.nFaces := by
            have := vkPoly_ult_true hcFLt
            rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
          have hfFL : f.toNat < sh.faces.length := by omega
          have hRoC : VkPolyShellRoAt hdrPtr bufsPtr sh caps mlC := by
            have hR1 : ((array64 bspPtr bHdr0 ⋆ array64 nPtr nWsC ⋆
                VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap) ⋆ R) mlC := by
              fperm hmC
            obtain ⟨m1', mR', hu', hdj', _, hRm'⟩ := sep_iff.mp hR1
            exact vkPoly_shellRo_frame (A := Eq m1') (sep_iff.mpr ⟨m1', mR', hu', hdj', rfl, rfl⟩)
              (hRoR mR' hRm')
          have ⟨hSidLt, _, hBddNeg, hBddPos⟩ := bf_surf_plane_bdd hPwf hfFL
          rcases hRoC with ⟨_, sPtr, fPtr, _, _, _, _, _, _, _, _,
            _, _, lsP, _, lfP, _, _, _, _, _, _, _, _, _, _, _, hSRo, hFRo, _, _⟩
          have ⟨sid64, _, _, _, lsid, _, _, _⟩ := hFRo f.toNat hfFL
          have ⟨_, p0I, p1I, p2I, p3I, oriI, _, _, _, lp0, lp1, lp2, lp3, lori, _, _⟩ :=
            hSRo (sh.faces[f.toNat]'hfFL).surfId hSidLt
          have hSBase : sPtr + BitVec.ofNat 64 (sh.faces[f.toNat]'hfFL).surfId * 64#64 =
              sPtr + BitVec.ofNat 64 (64 * (sh.faces[f.toNat]'hfFL).surfId) := by
            rw [vkPoly_bv64_mul_stride sPtr _ 64 (by decide), vkPoly_bv64_ofNat_toNat sid64]
          apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 lsP
          apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 lfP
          apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
          apply vkPoly_wp_load64 (by change loadVal mlC i64 (fPtr + f * 32#64) = _
                                     rw [vkPoly_bv64_mul_stride fPtr f 32 (by decide)]; exact lsid)
          apply bf_mul_vi; dsimp only; apply bf_add_vv; dsimp only
          apply bf_add_vi; dsimp only
          apply vkPoly_wp_load64 (by
            change loadVal mlC i64 (sPtr + _ * 64#64 + 8#64) = _; rw [hSBase]; exact lp0)
          apply bf_add_vi; dsimp only
          apply vkPoly_wp_load64 (by
            change loadVal mlC i64 (sPtr + _ * 64#64 + 16#64) = _; rw [hSBase]; exact lp1)
          apply bf_add_vi; dsimp only
          apply vkPoly_wp_load64 (by
            change loadVal mlC i64 (sPtr + _ * 64#64 + 24#64) = _; rw [hSBase]; exact lp2)
          apply bf_add_vi; dsimp only
          apply vkPoly_wp_load64 (by
            change loadVal mlC i64 (sPtr + _ * 64#64 + 32#64) = _; rw [hSBase]; exact lp3)
          apply bf_wp_group4
            (P := fun pa pb pc pd ml' => mlC = ml' ∧
              (⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ : Plane3D) =
                (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).toPlane3D)
          · rintro pa pb pc pd ml' ⟨rfl, hPlEq⟩
            apply bf_wp_stNode8_convex (bCap := bCap) (f := f) (pa := pa) (pb := pb) (pc := pc)
              (pd := pd) (outLf := BitVec.ofNat 64 sh.hdr.nFaces + 1) hNCL (by omega) rfl hmC
            intro mlC' hmC'
            have ⟨hDecCur, hDecOth⟩ := bf_decBspNode_set8 nWsC f.toNat pa pb pc pd 0#64 0#64
              (f + 1#64) (BitVec.ofNat 64 sh.hdr.nFaces + 1) (by omega)
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            apply ihC (f + 1, ()) mlC' (bf_inc_dec hfLt (by omega)); dsimp only
            have hIncF := vkPoly_bv64_add1_toNat (x := f) (by omega)
            refine ⟨bf_inc_le hfLt (by omega), _, by simp [hNCL], fun k hk => ?_, hmC'⟩
            rw [hIncF] at hk; by_cases hlt : k < f.toNat
            · rw [hDecOth k (by omega)]; exact hPrevC k hlt
            · have hEq : k = f.toNat := by omega
              subst hEq
              rw [hDecCur, show (0#64 : BitVec 64).toNat = 0 from rfl,
                show (1#64 : BitVec 64) = 1 from rfl, hIncF, hOutLfN]
              have hPlGet : (vkPolyShellPlanes sh).getD f.toNat default =
                  ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ := by
                unfold vkPolyShellPlanes
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by rw [List.length_map]; exact hfFL), Option.getD_some,
                  List.getElem_map, vkPoly_getD_eq sh.surfs hSidLt, hPlEq]
              rw [hPlGet]; rfl
          · intro Jpl hJpl
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            refine ⟨_, by
                change loadVal mlC i64 (sPtr + _ * 64#64 + 40#64) = _
                rw [hSBase]; exact lori,
              ⟨?_, ?_⟩⟩
            · intro hcNeg
              have hNeg : (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).orient < 0 := by
                have := vkPoly_slt_true hcNeg
                rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at this
                exact this
              rcases hBddNeg hNeg with ⟨a1, a2, b1, b2, c1, c2, d1, d2, _⟩
              unfold bsp3dCoordBound at a1 a2 b1 b2 c1 c2; unfold bsp3dPlaneDBound at d1 d2
              dsimp only at a1 a2 b1 b2 c1 c2 d1 d2
              apply hJpl _ _ _ _ mlC ⟨rfl, ?_⟩
              rw [bf_sub_neg (by omega) (by omega), bf_sub_neg (by omega) (by omega),
                bf_sub_neg (by omega) (by omega), bf_sub_neg (by omega) (by omega)]
              unfold VkPolySurfModel.toPlane3D; simp [hNeg]
            · intro hcPos
              have hPos : 0 ≤ (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).orient := by
                have := vkPoly_slt_false hcPos
                rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at this
                exact this
              apply hJpl _ _ _ _ mlC ⟨rfl, ?_⟩
              rw [vkPoly_bv64_ofInt_toInt p0I, vkPoly_bv64_ofInt_toInt p1I,
                vkPoly_bv64_ofInt_toInt p2I, vkPoly_bv64_ofInt_toInt p3I]
              unfold VkPolySurfModel.toPlane3D
              simp only [show ¬ (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).orient < 0 by
                omega, ↓reduceIte]
        intro hcFGe
        dsimp only [Arg.val] at hcFGe
        have hfEq : f.toNat = sh.hdr.nFaces := by
          have := vkPoly_ult_false hcFGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
        -- Write `nodes[nf] = IN`, `nodes[nf+1] = OUT`, `out_bsp->count = nf + 2`
        apply bf_wp_stNode8_imm (bCap := bCap) (u := BitVec.ofNat 64 sh.hdr.nFaces)
          (v0 := 0#64) (v1 := 0#64) (v2 := 0#64) (v3 := 0#64)
          (v4 := 1#64) (v5 := 1#64) (v6 := 0#64) (v7 := 0#64)
          hNCL (by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega) rfl hmC
        intro mlC1 hmC1
        apply bf_wp_stNode8_imm (bCap := bCap) (u := BitVec.ofNat 64 sh.hdr.nFaces + 1)
          (v0 := 0#64) (v1 := 0#64) (v2 := 0#64) (v3 := 0#64)
          (v4 := 1#64) (v5 := 0#64) (v6 := 0#64) (v7 := 0#64)
          (by simp [hNCL]) (by rw [hOutLfN]; omega) rfl hmC1
        intro mlC2 hmC2
        have ⟨hStCnt, hmC3⟩ := vkPoly_stIdx 2 (BitVec.ofNat 64 sh.hdr.nFaces + 2)
          (by simp [bHdr0]) hmC2
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨hStCnt, hJb _ ⟨minkpBuildHspaceNodes (vkPolyShellPlanes sh), ?_, ?_, fun _ => rfl⟩⟩
        · let nWsIn := (((((((nWsC.set (8 * (BitVec.ofNat 64 sh.hdr.nFaces).toNat) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces).toNat + 1) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces).toNat + 2) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces).toNat + 3) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces).toNat + 4) 1#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces).toNat + 5) 1#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces).toNat + 6) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces).toNat + 7) 0#64
          let nWsFin := (((((((nWsIn.set (8 * (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat + 1) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat + 2) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat + 3) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat + 4) 1#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat + 5) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat + 6) 0#64).set
              (8 * (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat + 7) 0#64
          have hListEq : (List.range (sh.hdr.nFaces + 2)).map (vkPolyDecBspNode nWsFin) =
              minkpBuildHspaceNodes (vkPolyShellPlanes sh) := by
            have ⟨hInEq, hInOth⟩ := bf_decBspNode_set8 nWsC (BitVec.ofNat 64 sh.hdr.nFaces).toNat
              0#64 0#64 0#64 0#64 1#64 1#64 0#64 0#64
              (by rw [vkPoly_bv64_ofNat_toNat (by omega)]; omega)
            have ⟨hOutEq, hOutOth⟩ := bf_decBspNode_set8 nWsIn
              (BitVec.ofNat 64 sh.hdr.nFaces + 1).toNat
              0#64 0#64 0#64 0#64 1#64 0#64 0#64 0#64
              (by simp [nWsIn, hNCL]; omega)
            have hNfN : (BitVec.ofNat 64 sh.hdr.nFaces).toNat = sh.hdr.nFaces :=
              vkPoly_bv64_ofNat_toNat (by omega)
            rw [hNfN] at hInEq hInOth
            rw [hOutLfN] at hOutEq hOutOth
            have hLenPl : (vkPolyShellPlanes sh).length = sh.hdr.nFaces := by
              unfold vkPolyShellPlanes; rw [List.length_map, hnfLen]
            apply List.ext_getElem
            · unfold minkpBuildHspaceNodes; simp [hLenPl]
            · intro k hk1 hk2
              have hkLt : k < sh.hdr.nFaces + 2 := by simp at hk1; exact hk1
              simp only [List.getElem_map, List.getElem_range]
              unfold minkpBuildHspaceNodes at hk2 ⊢; dsimp only [nWsFin] at hk2 ⊢
              rw [hOutLfN]
              by_cases h1 : k < sh.hdr.nFaces
              · rw [hOutOth k (by omega)]; dsimp only [nWsIn]; rw [hNfN, hInOth k (by omega),
                  hPrevC k (by omega), List.getElem_append_left (by simp [hLenPl]; exact h1)]
                simp [hLenPl]
              · by_cases h2 : k = sh.hdr.nFaces
                · subst h2
                  rw [hOutOth sh.hdr.nFaces (by omega)]; dsimp only [nWsIn]; rw [hNfN, hInEq,
                    List.getElem_append_right (by simp [hLenPl])]
                  simp [hLenPl]; rfl
                · have h3 : k = sh.hdr.nFaces + 1 := by omega
                  subst h3
                  rw [hOutEq, List.getElem_append_right (by simp [hLenPl])]
                  simp [hLenPl]; rfl
          have hLenM : (minkpBuildHspaceNodes (vkPolyShellPlanes sh)).length =
              sh.hdr.nFaces + 2 := by
            unfold minkpBuildHspaceNodes vkPolyShellPlanes; simp [hnfLen]
          have hEqTot : BitVec.ofNat 64 sh.hdr.nFaces + 2 =
              BitVec.ofNat 64 (minkpBuildHspaceNodes (vkPolyShellPlanes sh)).length := by
            rw [hLenM]; apply BitVec.eq_of_toNat_eq; rw [hTotN, vkPoly_bv64_ofNat_toNat (by omega)]
          have hEqH : bHdr0.set 2 (BitVec.ofNat 64 sh.hdr.nFaces + 2) =
              [nPtr, BitVec.ofNat 64 bCap,
               BitVec.ofNat 64 (minkpBuildHspaceNodes (vkPolyShellPlanes sh)).length,
               BitVec.ofNat 64 pad0] := by simp only [bHdr0, List.set, hEqTot]
          rw [hEqH] at hmC3
          have hC4 : ((array64 bspPtr [nPtr, BitVec.ofNat 64 bCap,
              BitVec.ofNat 64 (minkpBuildHspaceNodes (vkPolyShellPlanes sh)).length,
              BitVec.ofNat 64 pad0] ⋆ array64 nPtr nWsFin) ⋆
              (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆ R))
              (storeMem mlC2 i64 (bspPtr + BitVec.ofNat 64 (8 * 2))
                (BitVec.ofNat 64 sh.hdr.nFaces + 2)) := by
            fperm hmC3
          obtain ⟨mB', mWR', hu', hdj', hB', hWR'⟩ := sep_iff.mp hC4
          have hOut : (VkPolyBspBufAt bspPtr bCap (minkpBuildHspaceNodes (vkPolyShellPlanes sh)) ⋆
              (VkPolyBspWorkSlots workPtr pCap sCap epCap elCap rCap hCap tCap ⋆ R))
              (storeMem mlC2 i64 (bspPtr + BitVec.ofNat 64 (8 * 2))
                (BitVec.ofNat 64 sh.hdr.nFaces + 2)) :=
            sep_iff.mpr ⟨mB', mWR', hu', hdj', ⟨nPtr, nWsFin, pad0, hb56, by omega, hPad64,
              by simp [nWsFin, nWsIn, hNCL], by rw [hLenM, hListEq], hB'⟩, hWR'⟩
          fperm hOut
        · intro idx hi hIl0
          have hLenPl : (vkPolyShellPlanes sh).length = sh.hdr.nFaces := by
            unfold vkPolyShellPlanes; rw [List.length_map, hnfLen]
          unfold minkpBuildHspaceNodes at hi hIl0 ⊢
          by_cases h1 : idx < sh.hdr.nFaces
          · rw [List.getElem_append_left (by simp [hLenPl]; exact h1)] at hIl0 ⊢
            simp only [List.getElem_map, List.getElem_range]
            have hSid := (bf_surf_plane_bdd hPwf (by omega : idx < sh.faces.length)).1
            have hPlEq : (vkPolyShellPlanes sh).getD idx default =
                (sh.surfs[(sh.faces[idx]'(by omega)).surfId]'hSid).toPlane3D := by
              unfold vkPolyShellPlanes
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_map]; omega), Option.getD_some,
                List.getElem_map, vkPoly_getD_eq sh.surfs hSid]
            rw [hPlEq]; exact (bf_surf_plane_bdd hPwf (by omega : idx < sh.faces.length)).2.1
          · rw [List.getElem_append_right (by simp [hLenPl]; omega)] at hIl0
            have hLt2 : idx - sh.hdr.nFaces < 2 := by simp [hLenPl] at hi; omega
            have hCases : idx - sh.hdr.nFaces = 0 ∨ idx - sh.hdr.nFaces = 1 := by omega
            rcases hCases with hc | hc <;> simp [hLenPl, hc, minkpLeafIn, minkpLeafOut] at hIl0
      -- Non-convex branch: `chk = 0`, call `brep_vk_bsp_build_nonconvex`
      intro hcChk0
      have hChkZ : chk = 0#64 := vkPoly_ne_false hcChk0
      have hNotConv : ¬ VkPolyShellConvex sh := hChkNc hChkZ
      apply wp_call_of_spec; apply hNc; dsimp only [vals, Arg.val]
      refine ⟨sh, caps, pCap, sCap, epCap, elCap, rCap, hCap, tCap, bCap, initNodes, R,
        hPwf, hm1W, hRoR, fun rcNc outNodes mNc hRcNc hmNc hNcBnd => ?_⟩
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcNe1
        have hRc5 : rcNc = 5#64 := by
          rcases hRcNc with rfl | rfl
          · exact absurd rfl (vkPoly_ne_true hcNe1)
          · rfl
        rw [hRc5]
        exact hQ 5#64 outNodes mNc (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hmNc
          (fun h => by cases h)
      intro hcEq1
      have hRc1 : rcNc = 1#64 := vkPoly_ne_false hcEq1
      exact hJb mNc ⟨outNodes, hmNc, hNcBnd hRc1, fun hC => absurd hC hNotConv⟩
  · intro Jv hJv
    apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 hLhi
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro hcHi0
      have hHi0 : v6.hi = 0 := by
        have := congrArg BitVec.toInt (vkPoly_eq_true hcHi0)
        rw [vkPoly_bv64_ofInt_toInt ⟨hV6Wf.2.1, hV6Wf.2.2⟩,
          show (0 : BitVec 64).toInt = 0 from rfl] at this; exact this
      apply bf_add_vi; dsimp only; apply vkPoly_wp_load64 hLlo
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro _; exact hQ 3#64 initNodes m1 (Or.inr (Or.inl rfl)) hm1W (fun h => by cases h)
      intro hcLoNe0
      have hLoNe0 : v6.lo ≠ 0 := fun hz =>
        vkPoly_eq_false hcLoNe0 (by rw [hz]; rfl)
      exact hJv m1 ⟨rfl, hVolGt0 v6 hV6Wf hV6Eq hHiGe0 (fun _ => hLoNe0)⟩
    intro hcHiNe0
    have hHiNe0 : v6.hi ≠ 0 := fun hz =>
      vkPoly_eq_false hcHiNe0 (by rw [hz]; rfl)
    exact hJv m1 ⟨rfl, hVolGt0 v6 hV6Wf hV6Eq hHiGe0 (fun h => absurd h hHiNe0)⟩

#assert_std3 brep_vk_shell_to_bsp_wp

end LeanQbe.T.Examples.BRep.Proofs
