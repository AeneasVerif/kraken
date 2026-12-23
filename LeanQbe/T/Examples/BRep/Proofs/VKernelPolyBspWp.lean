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
# FrameCalc V2.10 Exact Polyhedral BSP & Planarity WP Proofs (`26`–`30`, `32`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
* `26`: `brep_vk_shell_signed_vol6_wp`
* `27`: `brep_vk_bsp_eval_inf_wp`
* `28`: `brep_vk_bsp_eval_face_side_wp`
* `29`: `brep_vk_face_side_mask_wp`
* `30`: `brep_vk_bsp_pick_split_wp`
* `32`: `brep_vk_bsp_check_planar_wp`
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

private theorem bsp_ld_nd {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {off : Nat} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (base + BitVec.ofNat 64 (64 * i.toNat) + BitVec.ofNat 64 off) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * 64#64 + BitVec.ofNat 64 off)) k) m := by
  rw [vkPoly_bv64_mul_stride base i 64 (by decide)]; exact ⟨v, h, hk⟩

private theorem bsp_ld_nd0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {base i : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 (base + BitVec.ofNat 64 (64 * i.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var (base + i * 64#64)) k) m := by
  rw [vkPoly_bv64_mul_stride base i 64 (by decide)]; exact ⟨v, h, hk⟩

private theorem bsp_slt_iff {a b : Int} (ha : vkPolyInI64 a) (hb : vkPolyInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b :=
  vkPoly_bv64_slt_int ha hb

private theorem bsp_i64_0 : vkPolyInI64 0 := ⟨by decide, by decide⟩

private theorem bsp_evalInf_step (nodes : List Bsp3DNodeModel) (fuel idx : Nat) :
    vkPolyBspEvalInfFuel nodes (fuel + 1) idx =
      if idx < nodes.length then
        let nd := nodes.getD idx default
        if nd.isLeaf = 1 then if nd.solid ≤ 1 then nd.solid else 2
        else
          let s := vkPolyPlaneInfSign nd.a nd.b nd.c
          if s < 0 then vkPolyBspEvalInfFuel nodes fuel nd.childNeg
          else if s > 0 then vkPolyBspEvalInfFuel nodes fuel nd.childPos
          else 2
      else 2 := rfl

private theorem bsp_inf_sign_eq {a b c : Int}
    (ha : vkPolyInI64 a) (hb : vkPolyInI64 b) (hc : vkPolyInI64 c) :
    (if (BitVec.ofInt 64 0).slt (BitVec.ofInt 64 c) then (1#64 : BitVec 64)
     else if (BitVec.ofInt 64 c).slt (BitVec.ofInt 64 0) then 0#64 - 1#64
     else if (BitVec.ofInt 64 0).slt (BitVec.ofInt 64 b) then 1#64
     else if (BitVec.ofInt 64 b).slt (BitVec.ofInt 64 0) then 0#64 - 1#64
     else if (BitVec.ofInt 64 0).slt (BitVec.ofInt 64 a) then 1#64
     else if (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 0) then 0#64 - 1#64
     else 0#64) = BitVec.ofInt 64 (vkPolyPlaneInfSign a b c) := by
  unfold vkPolyPlaneInfSign
  simp only [bsp_slt_iff bsp_i64_0 hc, bsp_slt_iff hc bsp_i64_0,
    bsp_slt_iff bsp_i64_0 hb, bsp_slt_iff hb bsp_i64_0,
    bsp_slt_iff bsp_i64_0 ha, bsp_slt_iff ha bsp_i64_0]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

/-! ## 1. `27`: `brep_vk_bsp_eval_inf_wp` -/

public theorem brep_vk_bsp_eval_inf_wp (Γ : Env) :
    ∀ xs m Q X, brepVkBspEvalInfSpec xs m Q X →
      Func.wp Γ brep_vk_bsp_eval_inf.body xs m Q X := by
  dsimp only [brep_vk_bsp_eval_inf]
  rintro ⟨nodesPtr, nnBv, ⟨⟩⟩ m Q X ⟨nodes, hNodes, hNLen, hQ⟩
  have hNN56 : nnBv.toNat < 2 ^ 56 := hNLen ▸ hNodes.1
  dsimp only [Func.wp, brep_vk_bsp_eval_inf_body]
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hz : nodes.length = 0 := by
        have h : nnBv = 0#64 := by assumption
        have ht := congrArg BitVec.toNat h
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at ht; omega
      have hEval : vkPolyBspEvalInf nodes = 2 := by
        unfold vkPolyBspEvalInf vkPolyBspEvalInfFuel; rw [hz]; rfl
      simpa [hEval] using hQ
  ftactic =>
  have hNPos : 1 ≤ nodes.length := by
    have hne : nnBv ≠ 0#64 := by assumption
    cases Nat.eq_zero_or_pos nnBv.toNat with
    | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hne
    | inr hp => omega
  floop_inv
    (inv := fun (idx, steps, ()) ml =>
      m = ml ∧ steps.toNat ≤ nodes.length + 1 ∧
      vkPolyBspEvalInfFuel nodes (nodes.length + 1 - steps.toNat) idx.toNat =
        vkPolyBspEvalInf nodes)
    (μ := fun (_, steps, ()) => nodes.length + 2 - steps.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, rfl⟩
  rename_i ihSt hStLe hFuelEq
  sym =>
  fsteps_nogrp
  · ftactic =>
      rename_i hcSt
      have hStLeN : steps.toNat ≤ nodes.length := by omega
      have hRem : nodes.length + 1 - steps.toNat = (nodes.length - steps.toNat) + 1 := by omega
      have hGeIdx : nnBv.toNat ≤ idx.toNat := by assumption
      have hFuel2 : vkPolyBspEvalInf nodes = 2 := by
        rw [← hFuelEq, hRem]; unfold vkPolyBspEvalInfFuel
        simp only [show ¬ idx.toNat < nodes.length by omega, ↓reduceIte]
      simpa [hFuel2] using hQ
  · ftactic =>
      rename_i hcSt
      have hStLeN : steps.toNat ≤ nodes.length := by omega
      have hIdxLt : idx.toNat < nodes.length := by omega
      have hRem : nodes.length + 1 - steps.toNat = (nodes.length - steps.toNat) + 1 := by omega
      have ⟨aI, bI, cI, dI, il64, sol64, cn64, cp64, la, lb, lc, _, lil, lsol, lcn, lcp⟩ :=
        hNodes.2 idx.toNat hIdxLt
      have hGetNd : nodes.getD idx.toNat default = nodes[idx.toNat]'hIdxLt :=
        vkPoly_getD_eq nodes hIdxLt
      sym =>
      ftactic => apply bsp_ld_nd lil
      fsteps_nogrp
      · ftactic =>
          have hIl1 : (nodes[idx.toNat]'hIdxLt).isLeaf = 1 :=
            (vkPoly_bv64_nat_eq_iff il64 (by decide)).mp (by assumption)
          sym =>
          ftactic => apply bsp_ld_nd lsol
          fsteps_nogrp
          · ftactic =>
              have hSolLe : (nodes[idx.toNat]'hIdxLt).solid ≤ 1 := by
                have h : (nodes[idx.toNat]'hIdxLt).solid % 2 ^ 64 ≤ BitVec.toNat (1 : BitVec 64) :=
                  by assumption
                rw [Nat.mod_eq_of_lt sol64] at h; exact h
              have hEval : vkPolyBspEvalInf nodes = (nodes[idx.toNat]'hIdxLt).solid := by
                rw [← hFuelEq, hRem]; unfold vkPolyBspEvalInfFuel
                rw [hGetNd]; simp [hIdxLt, hIl1, hSolLe]
              apply bsp_ld_nd lsol; dsimp only [wp, vals, Arg.val]; simpa [hEval] using hQ
          · ftactic =>
              have hSolGt : ¬ (nodes[idx.toNat]'hIdxLt).solid ≤ 1 := by
                have h : ¬ (nodes[idx.toNat]'hIdxLt).solid % 2 ^ 64 ≤
                    BitVec.toNat (1 : BitVec 64) := by assumption
                rw [Nat.mod_eq_of_lt sol64] at h; exact h
              have hEval : vkPolyBspEvalInf nodes = 2 := by
                rw [← hFuelEq, hRem]; unfold vkPolyBspEvalInfFuel
                rw [hGetNd]; simp [hIdxLt, hIl1, hSolGt]
              simpa [hEval] using hQ
      ftactic =>
      have hIlNe1 : (nodes[idx.toNat]'hIdxLt).isLeaf ≠ 1 := fun h =>
        (by assumption : BitVec.ofNat 64 (nodes[idx.toNat]'hIdxLt).isLeaf ≠ 1#64)
          ((vkPoly_bv64_nat_eq_iff il64 (by decide)).mpr h)
      sym =>
      ftactic => apply bsp_ld_nd0 la
      fsteps_nogrp; ftactic => apply bsp_ld_nd lb
      fsteps_nogrp; ftactic => apply bsp_ld_nd lc
      ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (sg, ()) ml' => m = ml' ∧
          sg = BitVec.ofInt 64 (vkPolyPlaneInfSign (nodes[idx.toNat]'hIdxLt).a
            (nodes[idx.toNat]'hIdxLt).b (nodes[idx.toNat]'hIdxLt).c))
      · rintro _Jsg ⟨sg, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
        have hSgI : vkPolyInI64 (vkPolyPlaneInfSign (nodes[idx.toNat]'hIdxLt).a
            (nodes[idx.toNat]'hIdxLt).b (nodes[idx.toNat]'hIdxLt).c) := by
          unfold vkPolyPlaneInfSign
          split <;> try exact ⟨by decide, by decide⟩
          split <;> try exact ⟨by decide, by decide⟩
          split <;> try exact ⟨by decide, by decide⟩
          split <;> try exact ⟨by decide, by decide⟩
          split <;> try exact ⟨by decide, by decide⟩
          split <;> exact ⟨by decide, by decide⟩
        apply wp_join_group (ts := [i64])
          (P := fun (idx', ()) ml2 =>
            m = ml2 ∧
            vkPolyBspEvalInfFuel nodes (nodes.length - steps.toNat) idx'.toNat =
              vkPolyBspEvalInf nodes)
        · rintro _Jidx ⟨idx', ⟨⟩⟩ ml2 ⟨rfl, hFuelNext⟩
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hInc := vkPoly_bv64_add1_toNat (x := steps) (by omega); omega
          ftactic =>
          have hInc := vkPoly_bv64_add1_toNat (x := steps) (by omega)
          refine ⟨rfl, by omega, ?_⟩
          have hSub : nodes.length + 1 - (steps + 1).toNat = nodes.length - steps.toNat := by omega
          rwa [hSub]
        · intro Jidx hJidx
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hLt0 : vkPolyPlaneInfSign (nodes[idx.toNat]'hIdxLt).a
                  (nodes[idx.toNat]'hIdxLt).b (nodes[idx.toNat]'hIdxLt).c < 0 :=
                (vkPoly_bv64_slt_int hSgI bsp_i64_0).mp (by assumption)
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              have hL : loadVal m i64 (nodesPtr + idx * 64 + 48) =
                  some (BitVec.ofNat 64 (nodes[idx.toNat]'hIdxLt).childNeg) := by
                change loadVal m i64 (nodesPtr + idx * 64#64 + 48#64) = _
                rw [vkPoly_bv64_mul_stride nodesPtr idx 64 (by decide)]; exact lcn
              refine ⟨_, hL, hJidx _ m ⟨rfl, ?_⟩⟩
              rw [vkPoly_bv64_ofNat_toNat cn64]
              have hStep : vkPolyBspEvalInfFuel nodes (nodes.length - steps.toNat + 1) idx.toNat =
                  vkPolyBspEvalInfFuel nodes (nodes.length - steps.toNat)
                    (nodes[idx.toNat]'hIdxLt).childNeg := by
                rw [bsp_evalInf_step, hGetNd]; simp only [hIdxLt, hIlNe1, hLt0, ↓reduceIte]
              rw [← hStep, ← hRem, hFuelEq]
          · ftactic =>
              rename_i hcNlt
              have hGt0 : 0 < vkPolyPlaneInfSign (nodes[idx.toNat]'hIdxLt).a
                  (nodes[idx.toNat]'hIdxLt).b (nodes[idx.toNat]'hIdxLt).c :=
                (vkPoly_bv64_slt_int bsp_i64_0 hSgI).mp (by assumption)
              have hNLt0 : ¬ vkPolyPlaneInfSign (nodes[idx.toNat]'hIdxLt).a
                  (nodes[idx.toNat]'hIdxLt).b (nodes[idx.toNat]'hIdxLt).c < 0 := by omega
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              have hL : loadVal m i64 (nodesPtr + idx * 64 + 56) =
                  some (BitVec.ofNat 64 (nodes[idx.toNat]'hIdxLt).childPos) := by
                change loadVal m i64 (nodesPtr + idx * 64#64 + 56#64) = _
                rw [vkPoly_bv64_mul_stride nodesPtr idx 64 (by decide)]; exact lcp
              refine ⟨_, hL, hJidx _ m ⟨rfl, ?_⟩⟩
              rw [vkPoly_bv64_ofNat_toNat cp64]
              have hStep : vkPolyBspEvalInfFuel nodes (nodes.length - steps.toNat + 1) idx.toNat =
                  vkPolyBspEvalInfFuel nodes (nodes.length - steps.toNat)
                    (nodes[idx.toNat]'hIdxLt).childPos := by
                rw [bsp_evalInf_step, hGetNd]; simp only [hIdxLt, hIlNe1, hNLt0, hGt0, ↓reduceIte]
              rw [← hStep, ← hRem, hFuelEq]
          · ftactic =>
              rename_i hcNlt
              have hGe0 := vkPoly_bv64_not_slt_int hSgI bsp_i64_0 hcNlt
              have hLe0 := vkPoly_bv64_not_slt_int bsp_i64_0 hSgI hc
              have hNLt : ¬ vkPolyPlaneInfSign (nodes[idx.toNat]'hIdxLt).a
                  (nodes[idx.toNat]'hIdxLt).b (nodes[idx.toNat]'hIdxLt).c < 0 := by omega
              have hNGt : ¬ 0 < vkPolyPlaneInfSign (nodes[idx.toNat]'hIdxLt).a
                  (nodes[idx.toNat]'hIdxLt).b (nodes[idx.toNat]'hIdxLt).c := by omega
              have hEval : vkPolyBspEvalInf nodes = 2 := by
                rw [← hFuelEq, hRem]; unfold vkPolyBspEvalInfFuel
                rw [hGetNd]; simp only [hIdxLt, hIlNe1, hNLt, hNGt, ↓reduceIte]
              simpa [hEval] using hQ
      · intro Jsg hJsg
        sym =>
        fsteps
        · ftactic =>
            have h1 := (vkPoly_bv64_slt_int bsp_i64_0 cI).mp (by assumption)
            refine ⟨rfl, ?_⟩; unfold vkPolyPlaneInfSign; simp only [h1, ↓reduceIte]; rfl
        · ftactic =>
            rename_i hc1
            have h1 := vkPoly_bv64_not_slt_int bsp_i64_0 cI hc1
            have h2 := (vkPoly_bv64_slt_int cI bsp_i64_0).mp hc
            refine ⟨rfl, ?_⟩; unfold vkPolyPlaneInfSign
            simp only [show ¬ (nodes[idx.toNat]'hIdxLt).c > 0 by omega, h2, ↓reduceIte]; rfl
        · ftactic =>
            rename_i hc1 hc2
            have h1 := vkPoly_bv64_not_slt_int bsp_i64_0 cI hc1
            have h2 := vkPoly_bv64_not_slt_int cI bsp_i64_0 hc2
            have h3 := (vkPoly_bv64_slt_int bsp_i64_0 bI).mp hc
            refine ⟨rfl, ?_⟩; unfold vkPolyPlaneInfSign
            simp only [show ¬ (nodes[idx.toNat]'hIdxLt).c > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).c < 0 by omega, h3, ↓reduceIte]; rfl
        · ftactic =>
            rename_i hc1 hc2 hc3
            have h1 := vkPoly_bv64_not_slt_int bsp_i64_0 cI hc1
            have h2 := vkPoly_bv64_not_slt_int cI bsp_i64_0 hc2
            have h3 := vkPoly_bv64_not_slt_int bsp_i64_0 bI hc3
            have h4 := (vkPoly_bv64_slt_int bI bsp_i64_0).mp hc
            refine ⟨rfl, ?_⟩; unfold vkPolyPlaneInfSign
            simp only [show ¬ (nodes[idx.toNat]'hIdxLt).c > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).c < 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).b > 0 by omega, h4, ↓reduceIte]; rfl
        · ftactic =>
            rename_i hc1 hc2 hc3 hc4
            have h1 := vkPoly_bv64_not_slt_int bsp_i64_0 cI hc1
            have h2 := vkPoly_bv64_not_slt_int cI bsp_i64_0 hc2
            have h3 := vkPoly_bv64_not_slt_int bsp_i64_0 bI hc3
            have h4 := vkPoly_bv64_not_slt_int bI bsp_i64_0 hc4
            have h5 := (vkPoly_bv64_slt_int bsp_i64_0 aI).mp hc
            refine ⟨rfl, ?_⟩; unfold vkPolyPlaneInfSign
            simp only [show ¬ (nodes[idx.toNat]'hIdxLt).c > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).c < 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).b > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).b < 0 by omega, h5, ↓reduceIte]; rfl
        · ftactic =>
            rename_i hc1 hc2 hc3 hc4 hc5
            have h1 := vkPoly_bv64_not_slt_int bsp_i64_0 cI hc1
            have h2 := vkPoly_bv64_not_slt_int cI bsp_i64_0 hc2
            have h3 := vkPoly_bv64_not_slt_int bsp_i64_0 bI hc3
            have h4 := vkPoly_bv64_not_slt_int bI bsp_i64_0 hc4
            have h5 := vkPoly_bv64_not_slt_int bsp_i64_0 aI hc5
            have h6 := (vkPoly_bv64_slt_int aI bsp_i64_0).mp hc
            refine ⟨rfl, ?_⟩; unfold vkPolyPlaneInfSign
            simp only [show ¬ (nodes[idx.toNat]'hIdxLt).c > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).c < 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).b > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).b < 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).a > 0 by omega, h6, ↓reduceIte]; rfl
        · ftactic =>
            rename_i hc1 hc2 hc3 hc4 hc5
            have h1 := vkPoly_bv64_not_slt_int bsp_i64_0 cI hc1
            have h2 := vkPoly_bv64_not_slt_int cI bsp_i64_0 hc2
            have h3 := vkPoly_bv64_not_slt_int bsp_i64_0 bI hc3
            have h4 := vkPoly_bv64_not_slt_int bI bsp_i64_0 hc4
            have h5 := vkPoly_bv64_not_slt_int bsp_i64_0 aI hc5
            have h6 := vkPoly_bv64_not_slt_int aI bsp_i64_0 hc
            refine ⟨rfl, ?_⟩; unfold vkPolyPlaneInfSign
            simp only [show ¬ (nodes[idx.toNat]'hIdxLt).c > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).c < 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).b > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).b < 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).a > 0 by omega,
              show ¬ (nodes[idx.toNat]'hIdxLt).a < 0 by omega, ↓reduceIte]; rfl
  ftactic =>
  have hStEq : steps.toNat = nodes.length + 1 := by omega
  have hEval : vkPolyBspEvalInf nodes = 2 := by
    rw [← hFuelEq, show nodes.length + 1 - steps.toNat = 0 by omega]; rfl
  simpa [hEval] using hQ

#assert_std3 brep_vk_bsp_eval_inf_wp

/-! ## 2. Local Helpers for `26`, `28`–`30`, `32` -/

private theorem bsp_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem bsp_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem bsp_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem bsp_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem bsp_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem bsp_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem bsp_jnz_e {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs}
    (he : c = false → wp Γ Q X e m) (ht : c = true → wp Γ Q X t m) :
    wp Γ Q X (Expr.jnz (Arg.var c) t e) m := ⟨ht, he⟩

private theorem bsp_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem bsp_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem bsp_i128_add_prod {alo ahi xBv cBv : BitVec 64}
    (hB : -(2 ^ 120 : Int) ≤ (alo.toNat : Int) + ahi.toInt * 2 ^ 64 ∧
          (alo.toNat : Int) + ahi.toInt * 2 ^ 64 ≤ 2 ^ 120)
    (hpB : -(2 ^ 56 : Int) ≤ xBv.toInt * cBv.toInt ∧ xBv.toInt * cBv.toInt ≤ 2 ^ 56) :
    let nlo : BitVec 64 := alo + xBv * cBv
    let carry : BitVec 64 := if BitVec.ult nlo alo then 1#64 else 0#64
    let nhi : BitVec 64 := ahi + BitVec.ofInt 64 (vkPolyMul128Hi xBv.toInt cBv.toInt) + carry
    (nlo.toNat : Int) + nhi.toInt * 2 ^ 64 =
      (alo.toNat : Int) + ahi.toInt * 2 ^ 64 + xBv.toInt * cBv.toInt := by
  have hP : ((xBv * cBv).toNat : Int) + vkPolyMul128Hi xBv.toInt cBv.toInt * 2 ^ 64 =
      xBv.toInt * cBv.toInt := by
    have hMul : xBv * cBv = BitVec.ofInt 64 (xBv.toInt * cBv.toInt) := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    rw [hMul, BitVec.toNat_ofInt]
    unfold vkPolyMul128Hi
    have hF : (xBv.toInt * cBv.toInt).fdiv (2 ^ 64 : Int) =
        (xBv.toInt * cBv.toInt) / (2 ^ 64 : Int) :=
      Int.fdiv_eq_ediv_of_nonneg _ (by decide)
    have hMod : ((xBv.toInt * cBv.toInt % (2 ^ 64 : Int)).toNat : Int) =
        xBv.toInt * cBv.toInt % (2 ^ 64 : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hCast : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
    rw [hCast, hF, hMod]; omega
  have hMhiB : -(1 : Int) ≤ vkPolyMul128Hi xBv.toInt cBv.toInt ∧
      vkPolyMul128Hi xBv.toInt cBv.toInt ≤ 0 := by
    have hLt := (xBv * cBv).isLt; omega
  have hAhiB : -(2 ^ 58 : Int) ≤ ahi.toInt ∧ ahi.toInt ≤ 2 ^ 58 := by
    have hLt := alo.isLt; omega
  have hLoSplit : ((alo + xBv * cBv).toNat : Int) +
      (if BitVec.ult (alo + xBv * cBv) alo then (1 : Int) else 0) * 2 ^ 64 =
      (alo.toNat : Int) + ((xBv * cBv).toNat : Int) := by
    have hAdd : (alo + xBv * cBv).toNat = (alo.toNat + (xBv * cBv).toNat) % 2 ^ 64 :=
      BitVec.toNat_add alo (xBv * cBv)
    have h1 := alo.isLt; have h2 := (xBv * cBv).isLt
    by_cases hOv : 2 ^ 64 ≤ alo.toNat + (xBv * cBv).toNat
    · have hMod : (alo.toNat + (xBv * cBv).toNat) % 2 ^ 64 =
          alo.toNat + (xBv * cBv).toNat - 2 ^ 64 := by omega
      have hUlt : BitVec.ult (alo + xBv * cBv) alo = true := by
        simp only [BitVec.ult, decide_eq_true_eq, hAdd, hMod]; omega
      simp only [hUlt, ↓reduceIte, hAdd, hMod]; omega
    · have hMod : (alo.toNat + (xBv * cBv).toNat) % 2 ^ 64 = alo.toNat + (xBv * cBv).toNat := by
        omega
      have hUlt : BitVec.ult (alo + xBv * cBv) alo = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, hAdd, hMod]; omega
      simp only [hUlt, Bool.false_eq_true, ↓reduceIte, hAdd, hMod]; omega
  have hCarInt : (if BitVec.ult (alo + xBv * cBv) alo then (1#64 : BitVec 64) else 0#64).toInt =
      if BitVec.ult (alo + xBv * cBv) alo then (1 : Int) else 0 := by
    split <;> rfl
  have hNhi : (ahi + BitVec.ofInt 64 (vkPolyMul128Hi xBv.toInt cBv.toInt) +
      (if BitVec.ult (alo + xBv * cBv) alo then 1#64 else 0#64)).toInt =
      ahi.toInt + vkPolyMul128Hi xBv.toInt cBv.toInt +
      (if BitVec.ult (alo + xBv * cBv) alo then (1 : Int) else 0) := by
    have h1 : (ahi + BitVec.ofInt 64 (vkPolyMul128Hi xBv.toInt cBv.toInt)).toInt =
        ahi.toInt + vkPolyMul128Hi xBv.toInt cBv.toInt := by
      rw [BitVec.toInt_add, vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩,
        Int.bmod_eq_of_le (by omega) (by omega)]
    rw [BitVec.toInt_add, h1, hCarInt, Int.bmod_eq_of_le (by omega) (by omega)]
  dsimp only
  rw [hNhi]
  have hC : (if BitVec.ult (alo + xBv * cBv) alo then (1 : Int) else 0) = 0 ∨
      (if BitVec.ult (alo + xBv * cBv) alo then (1 : Int) else 0) = 1 := by
    split <;> simp
  omega

private theorem bsp_det3_bounds {a u v : VkPolyVertModel}
    (ha : a.IsIntGrid) (hu : u.IsIntGrid) (hv : v.IsIntGrid) :
    let cx : Int := u.y * v.z - u.z * v.y
    let cy : Int := u.x * v.z - u.z * v.x
    let cz : Int := u.x * v.y - u.y * v.x
    (-(2 ^ 37 : Int) ≤ cx ∧ cx ≤ 2 ^ 37) ∧
    (-(2 ^ 37 : Int) ≤ cy ∧ cy ≤ 2 ^ 37) ∧
    (-(2 ^ 37 : Int) ≤ cz ∧ cz ≤ 2 ^ 37) ∧
    (-(2 ^ 56 : Int) ≤ a.x * cx ∧ a.x * cx ≤ 2 ^ 56) ∧
    (-(2 ^ 56 : Int) ≤ (-a.y) * cy ∧ (-a.y) * cy ≤ 2 ^ 56) ∧
    (-(2 ^ 56 : Int) ≤ a.z * cz ∧ a.z * cz ≤ 2 ^ 56) ∧
    a.x * cx + (-a.y) * cy + a.z * cz = vkPolyDet3Int a.toPt3Int u.toPt3Int v.toPt3Int := by
  have hMul : ∀ p q : Int, -(262144 : Int) ≤ p → p ≤ 262144 → -(262144 : Int) ≤ q → q ≤ 262144 →
      -(2 ^ 36 : Int) ≤ p * q ∧ p * q ≤ 2 ^ 36 := fun p q hp1 hp2 hq1 hq2 => by
    have : p.natAbs * q.natAbs ≤ 262144 * 262144 := Nat.mul_le_mul (by omega) (by omega)
    have hEq := Int.natAbs_mul p q; omega
  have hMul2 : ∀ p q : Int, -(262144 : Int) ≤ p → p ≤ 262144 → -(2 ^ 37 : Int) ≤ q → q ≤ 2 ^ 37 →
      -(2 ^ 56 : Int) ≤ p * q ∧ p * q ≤ 2 ^ 56 := fun p q hp1 hp2 hq1 hq2 => by
    have : p.natAbs * q.natAbs ≤ 262144 * 2 ^ 37 := Nat.mul_le_mul (by omega) (by omega)
    have hEq := Int.natAbs_mul p q; omega
  rcases ha with ⟨_, ax1, ax2, ay1, ay2, az1, az2⟩
  rcases hu with ⟨_, ux1, ux2, uy1, uy2, uz1, uz2⟩
  rcases hv with ⟨_, vx1, vx2, vy1, vy2, vz1, vz2⟩
  unfold vkPolyCoordBound at ax1 ax2 ay1 ay2 az1 az2 ux1 ux2 uy1 uy2 uz1 uz2 vx1 vx2 vy1 vy2 vz1 vz2
  have h1 := hMul u.y v.z uy1 uy2 vz1 vz2; have h2 := hMul u.z v.y uz1 uz2 vy1 vy2
  have h3 := hMul u.x v.z ux1 ux2 vz1 vz2; have h4 := hMul u.z v.x uz1 uz2 vx1 vx2
  have h5 := hMul u.x v.y ux1 ux2 vy1 vy2; have h6 := hMul u.y v.x uy1 uy2 vx1 vx2
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    hMul2 a.x _ ax1 ax2 (by omega) (by omega),
    hMul2 (-a.y) _ (by omega) (by omega) (by omega) (by omega),
    hMul2 a.z _ az1 az2 (by omega) (by omega), ?_⟩
  unfold vkPolyDet3Int VkPolyVertModel.toPt3Int; dsimp only; rw [Int.neg_mul]; omega

private theorem bsp_cross_bv64 {p q r s : Int}
    (hp : -(262144 : Int) ≤ p ∧ p ≤ 262144) (hq : -(262144 : Int) ≤ q ∧ q ≤ 262144)
    (hr : -(262144 : Int) ≤ r ∧ r ≤ 262144) (hs : -(262144 : Int) ≤ s ∧ s ≤ 262144) :
    (BitVec.ofInt 64 p * BitVec.ofInt 64 q - BitVec.ofInt 64 r * BitVec.ofInt 64 s).toInt =
      p * q - r * s := by
  have h1 : p.natAbs * q.natAbs ≤ 262144 * 262144 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : r.natAbs * s.natAbs ≤ 262144 * 262144 := Nat.mul_le_mul (by omega) (by omega)
  have he1 := Int.natAbs_mul p q; have he2 := Int.natAbs_mul r s
  rw [← BitVec.ofInt_mul, ← BitVec.ofInt_mul, BitVec.toInt_sub,
    vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩,
    vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩,
    Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bsp_neg_bv64 {y : Int} (hy : -(262144 : Int) ≤ y ∧ y ≤ 262144) :
    ((0 : BitVec 64) - BitVec.ofInt 64 y).toInt = -y := by
  rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl,
    vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩, Int.bmod_eq_of_le (by omega) (by omega)]; omega

/-! ## 3. `26`: `brep_vk_shell_signed_vol6_wp` -/

private def bspVol6Faces (sh : VkPolyShellModel) (n : Nat) : Int :=
  (List.range n).foldl (fun acc f => acc + vkPolyFaceVol6 sh f) 0

private def bspVol6Loops (sh : VkPolyShellModel) (f n : Nat) : Int :=
  let fc := sh.faces.getD f default
  let lp0 := sh.loops.getD fc.firstLoop default
  let va := (sh.verts.getD (sh.hes.getD lp0.firstHe default).v0 default).toPt3Int
  (List.range n).foldl (fun acc lk =>
    let lp := sh.loops.getD (fc.firstLoop + lk) default
    acc + (List.range lp.nHes).foldl (fun acc2 hk =>
      let he := sh.hes.getD (lp.firstHe + hk) default
      let u := (sh.verts.getD he.v0 default).toPt3Int
      let v := (sh.verts.getD he.v1 default).toPt3Int
      acc2 + vkPolyDet3Int va u v) 0) 0

private def bspVol6Hes (sh : VkPolyShellModel) (f lk n : Nat) : Int :=
  let fc := sh.faces.getD f default
  let lp0 := sh.loops.getD fc.firstLoop default
  let va := (sh.verts.getD (sh.hes.getD lp0.firstHe default).v0 default).toPt3Int
  let lp := sh.loops.getD (fc.firstLoop + lk) default
  (List.range n).foldl (fun acc2 hk =>
    let he := sh.hes.getD (lp.firstHe + hk) default
    let u := (sh.verts.getD he.v0 default).toPt3Int
    let v := (sh.verts.getD he.v1 default).toPt3Int
    acc2 + vkPolyDet3Int va u v) 0

public theorem brep_vk_shell_signed_vol6_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vk_mul128_hi" brepVkMul128HiSpec) :
    ∀ xs m Q X, brepVkShellSignedVol6Spec xs m Q X →
      Func.wp Γ brep_vk_shell_signed_vol6.body xs m Q X := by
  dsimp only [brep_vk_shell_signed_vol6]
  rintro ⟨hdrPtr, bufsPtr, outPtr, ⟨⟩⟩ m Q X ⟨sh, caps, R, hPwf, hm0, hRoR, hQ⟩
  obtain ⟨mO, mR0, hu0, hdj0, ⟨oWs0, hoL0, hoArr0⟩, hRm0⟩ := sep_iff.mp hm0
  have hRoM : VkPolyShellRoAt hdrPtr bufsPtr sh caps m :=
    vkPoly_shellRo_frame (A := Eq mO) (sep_iff.mpr ⟨mO, mR0, hu0, hdj0, rfl, rfl⟩)
      (hRoR mR0 hRm0)
  have hShWf := hPwf.1; have hAllGrid := hPwf.2.2.1
  have hnvLen := hShWf.1; have hnfLen := hShWf.2.2.1
  have hnlLen := hShWf.2.2.2.1; have hnhLen := hShWf.2.2.2.2.1
  have hnfMax : sh.hdr.nFaces ≤ 65536 := hShWf.2.2.2.2.2.2.2.2.2.2.1
  have hnlMax : sh.hdr.nLoops ≤ 65536 := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnhMax : sh.hdr.nHes ≤ vkPolyMaxHes := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold vkPolyMaxHes at hnhMax
  have hFaceWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoopWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHeWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hRoM with ⟨vPtr, _, fPtr, lPtr, hPtr, hHdrRo, _, _, _, _, _,
    lvP, _, _, _, lfP, _, llP, _, lhP, _, _, _, _, _, _, hVRo, _, hFRo, hLRo, hHRo⟩
  rcases hHdrRo with ⟨_, _, _, _, _, _, _, _, _, _, lnf, _, _, _, _, _⟩
  dsimp only [Func.wp, brep_vk_shell_signed_vol6_body]
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lnf
  -- Outer loop `f < nf`
  floop_inv
    (inv := fun (alo, ahi, f, ()) ml =>
      m = ml ∧ f.toNat ≤ sh.hdr.nFaces ∧
      (alo.toNat : Int) + ahi.toInt * 2 ^ 64 = bspVol6Faces sh f.toNat ∧
      -((f.toNat : Int) * 2 ^ 97) ≤ (alo.toNat : Int) + ahi.toInt * 2 ^ 64 ∧
      (alo.toNat : Int) + ahi.toInt * 2 ^ 64 ≤ (f.toNat : Int) * 2 ^ 97)
    (μ := fun (_, _, f, ()) => sh.hdr.nFaces - f.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, rfl, by simp, by simp⟩
  rename_i ihF hfLe hValF hBF1 hBF2
  constructor
  · intro hcFLt
    dsimp only [Arg.val] at hcFLt
    have hfLt : f.toNat < sh.hdr.nFaces := by
      have := vkPoly_ult_true hcFLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have hfFL : f.toNat < sh.faces.length := by omega
    have ⟨_, flp64, nlc64, _, _, lflp, lnlc, _⟩ := hFRo f.toNat hfFL
    have ⟨_, hNlcGe1, hFlpLe, hNlcLe⟩ := hFaceWf f.toNat hfFL
    have hFlpLt : (sh.faces[f.toNat]'hfFL).firstLoop < sh.loops.length := by omega
    have ⟨_, fhe064, _, _, _, lfhe0, _, _⟩ := hLRo _ hFlpLt
    have ⟨_, hNhe0Ge3, hFhe0Le, hNhe0Le⟩ := hLoopWf _ hFlpLt
    have hFhe0Lt :
        (sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop]'hFlpLt).firstHe < sh.hes.length := by
      omega
    have ⟨vanc64, _, _, _, _, _, lvanc, _, _, _, _, _⟩ := hHRo _ hFhe0Lt
    let vanc := (sh.hes[(sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop]'hFlpLt).firstHe]'hFhe0Lt).v0
    have hVancLt : vanc < sh.verts.length := by have := (hHeWf _ hFhe0Lt).1; omega
    have ⟨axI, ayI, azI, _, lax, lay, laz, _⟩ := hVRo vanc hVancLt
    have hVancGrid := hAllGrid vanc hVancLt
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lfP
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (fPtr + f * 32#64 + 8#64) = _
                               rw [vkPoly_bv64_mul_stride fPtr f 32 (by decide)]; exact lflp)
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lfP
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (fPtr + f * 32#64 + 16#64) = _
                               rw [vkPoly_bv64_mul_stride fPtr f 32 (by decide)]; exact lnlc)
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lhP
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 llP
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (lPtr + _ * 32#64 + 8#64) = _
                               rw [vkPoly_bv64_mul_stride lPtr _ 32 (by decide),
                                 vkPoly_bv64_ofNat_toNat flp64]; exact lfhe0)
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (hPtr + _ * 48#64) = _
                               rw [vkPoly_bv64_mul_stride hPtr _ 48 (by decide),
                                 vkPoly_bv64_ofNat_toNat fhe064]; exact lvanc)
    apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64) = _
                               rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                 vkPoly_bv64_ofNat_toNat vanc64]; exact lax)
    apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64 + 8#64) = _
                               rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                 vkPoly_bv64_ofNat_toNat vanc64]; exact lay)
    apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64 + 16#64) = _
                               rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                 vkPoly_bv64_ofNat_toNat vanc64]; exact laz)
    -- Middle loop `lk < nlc`
    floop_inv
      (inv := fun (alo1, ahi1, lk, ()) ml =>
        m = ml ∧ lk.toNat ≤ (sh.faces[f.toNat]'hfFL).nLoops ∧
        (alo1.toNat : Int) + ahi1.toInt * 2 ^ 64 =
          bspVol6Faces sh f.toNat + bspVol6Loops sh f.toNat lk.toNat ∧
        -((f.toNat : Int) * 2 ^ 97 + (lk.toNat : Int) * 2 ^ 80) ≤
          (alo1.toNat : Int) + ahi1.toInt * 2 ^ 64 ∧
        (alo1.toNat : Int) + ahi1.toInt * 2 ^ 64 ≤
          (f.toNat : Int) * 2 ^ 97 + (lk.toNat : Int) * 2 ^ 80)
      (μ := fun (_, _, lk, ()) => (sh.faces[f.toNat]'hfFL).nLoops - lk.toNat)
    · fjump
      refine ⟨rfl, Nat.zero_le _, ?_, ?_, ?_⟩
      · rw [show (0 : BitVec 64).toNat = 0 from rfl]; unfold bspVol6Loops; simpa using hValF
      · rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega
      · rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega
    rename_i ihLk hlkLe hValLk hBLk1 hBLk2
    constructor
    · intro hcLkLt
      dsimp only [Arg.val] at hcLkLt
      have hlkLt : lk.toNat < (sh.faces[f.toNat]'hfFL).nLoops := by
        have := vkPoly_ult_true hcLkLt; rw [vkPoly_bv64_ofNat_toNat nlc64] at this; exact this
      have hLidN : (BitVec.ofNat 64 (sh.faces[f.toNat]'hfFL).firstLoop + lk).toNat =
          (sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat := by
        rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat flp64]; omega),
          vkPoly_bv64_ofNat_toNat flp64]
      have hLidLt : (sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat < sh.loops.length := by omega
      have ⟨_, fhe64, nhc64, _, _, lfhe, lnhc, _⟩ := hLRo _ hLidLt
      have ⟨_, _, hFheLe, hNhcLe⟩ := hLoopWf _ hLidLt
      apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 llP
      apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only
      apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
      apply vkPoly_wp_load64 (by change loadVal m i64 (lPtr + _ * 32#64 + 8#64) = _
                                 rw [vkPoly_bv64_mul_stride lPtr _ 32 (by decide), hLidN]
                                 exact lfhe)
      apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 llP
      apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only
      apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
      apply vkPoly_wp_load64 (by change loadVal m i64 (lPtr + _ * 32#64 + 16#64) = _
                                 rw [vkPoly_bv64_mul_stride lPtr _ 32 (by decide), hLidN]
                                 exact lnhc)
      -- Inner loop `hk < nhc`
      floop_inv
        (inv := fun (alo2, ahi2, hk, ()) ml =>
          m = ml ∧
          hk.toNat ≤ (sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat]'hLidLt).nHes ∧
          (alo2.toNat : Int) + ahi2.toInt * 2 ^ 64 =
            bspVol6Faces sh f.toNat + bspVol6Loops sh f.toNat lk.toNat +
              bspVol6Hes sh f.toNat lk.toNat hk.toNat ∧
          -((f.toNat : Int) * 2 ^ 97 + (lk.toNat : Int) * 2 ^ 80 + (hk.toNat : Int) * 2 ^ 58) ≤
            (alo2.toNat : Int) + ahi2.toInt * 2 ^ 64 ∧
          (alo2.toNat : Int) + ahi2.toInt * 2 ^ 64 ≤
            (f.toNat : Int) * 2 ^ 97 + (lk.toNat : Int) * 2 ^ 80 + (hk.toNat : Int) * 2 ^ 58)
        (μ := fun (_, _, hk, ()) =>
          (sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat]'hLidLt).nHes - hk.toNat)
      · fjump
        refine ⟨rfl, Nat.zero_le _, ?_, ?_, ?_⟩
        · rw [show (0 : BitVec 64).toNat = 0 from rfl]; unfold bspVol6Hes; simpa using hValLk
        · rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega
        · rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega
      rename_i ihHk hhkLe hValHk hBHk1 hBHk2
      constructor
      · intro hcHkLt
        dsimp only [Arg.val] at hcHkLt
        have hhkLt : hk.toNat <
            (sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat]'hLidLt).nHes := by
          have := vkPoly_ult_true hcHkLt; rw [vkPoly_bv64_ofNat_toNat nhc64] at this; exact this
        have hHidN : (BitVec.ofNat 64
            (sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat]'hLidLt).firstHe + hk).toNat =
            (sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat]'hLidLt).firstHe +
              hk.toNat := by
          rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat fhe64]; omega),
            vkPoly_bv64_ofNat_toNat fhe64]
        let hid := (sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat]'hLidLt).firstHe +
          hk.toNat
        have hHidLt : hid < sh.hes.length := by omega
        have ⟨vu64, vv64, _, _, _, _, lvu, lvv, _, _, _, _⟩ := hHRo hid hHidLt
        let vu := (sh.hes[hid]'hHidLt).v0
        let vv := (sh.hes[hid]'hHidLt).v1
        have hVuLt : vu < sh.verts.length := by have := (hHeWf hid hHidLt).1; omega
        have hVvLt : vv < sh.verts.length := by have := (hHeWf hid hHidLt).2.1; omega
        have ⟨_, _, _, _, lux, luy, luz, _⟩ := hVRo vu hVuLt
        have ⟨_, _, _, _, lvx, lvy, lvz, _⟩ := hVRo vv hVvLt
        have hVuGrid := hAllGrid vu hVuLt; have hVvGrid := hAllGrid vv hVvLt
        have ⟨hCxB, hCyB, hCzB, hP1B, hP2B, hP3B, hDetEq⟩ :=
          bsp_det3_bounds hVancGrid hVuGrid hVvGrid
        -- Load `vu, vv` and `(ux, uy, uz, vx, vy, vz)`
        apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lhP
        apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
        apply vkPoly_wp_load64 (by change loadVal m i64 (hPtr + _ * 48#64) = _
                                   rw [vkPoly_bv64_mul_stride hPtr _ 48 (by decide), hHidN]
                                   exact lvu)
        apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lhP
        apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
        apply bsp_add_vi; dsimp only
        apply vkPoly_wp_load64 (by change loadVal m i64 (hPtr + _ * 48#64 + 8#64) = _
                                   rw [vkPoly_bv64_mul_stride hPtr _ 48 (by decide), hHidN]
                                   exact lvv)
        apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
        apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64) = _
                                   rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                     vkPoly_bv64_ofNat_toNat vu64]; exact lux)
        apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
        apply bsp_add_vi; dsimp only
        apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64 + 8#64) = _
                                   rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                     vkPoly_bv64_ofNat_toNat vu64]; exact luy)
        apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
        apply bsp_add_vi; dsimp only
        apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64 + 16#64) = _
                                   rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                     vkPoly_bv64_ofNat_toNat vu64]; exact luz)
        apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
        apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64) = _
                                   rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                     vkPoly_bv64_ofNat_toNat vv64]; exact lvx)
        apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
        apply bsp_add_vi; dsimp only
        apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64 + 8#64) = _
                                   rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                     vkPoly_bv64_ofNat_toNat vv64]; exact lvy)
        apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
        apply bsp_add_vi; dsimp only
        apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64 + 16#64) = _
                                   rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                     vkPoly_bv64_ofNat_toNat vv64]; exact lvz)
        -- Compute `cx, cy, cz` and 1st carry-add (`ax * cx`)
        apply bsp_mul_vv; dsimp only; apply bsp_mul_vv; dsimp only; apply bsp_sub_vv; dsimp only
        apply bsp_mul_vv; dsimp only; apply bsp_mul_vv; dsimp only; apply bsp_sub_vv; dsimp only
        apply bsp_mul_vv; dsimp only; apply bsp_mul_vv; dsimp only; apply bsp_sub_vv; dsimp only
        apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only
        have hCxEq : (BitVec.ofInt 64 (sh.verts[vu]'hVuLt).y *
            BitVec.ofInt 64 (sh.verts[vv]'hVvLt).z -
            BitVec.ofInt 64 (sh.verts[vu]'hVuLt).z *
            BitVec.ofInt 64 (sh.verts[vv]'hVvLt).y).toInt =
            (sh.verts[vu]'hVuLt).y * (sh.verts[vv]'hVvLt).z -
            (sh.verts[vu]'hVuLt).z * (sh.verts[vv]'hVvLt).y :=
          bsp_cross_bv64 ⟨hVuGrid.2.2.2.1, hVuGrid.2.2.2.2.1⟩
            ⟨hVvGrid.2.2.2.2.2.1, hVvGrid.2.2.2.2.2.2⟩
            ⟨hVuGrid.2.2.2.2.2.1, hVuGrid.2.2.2.2.2.2⟩ ⟨hVvGrid.2.2.2.1, hVvGrid.2.2.2.2.1⟩
        have hCyEq : (BitVec.ofInt 64 (sh.verts[vu]'hVuLt).x *
            BitVec.ofInt 64 (sh.verts[vv]'hVvLt).z -
            BitVec.ofInt 64 (sh.verts[vu]'hVuLt).z *
            BitVec.ofInt 64 (sh.verts[vv]'hVvLt).x).toInt =
            (sh.verts[vu]'hVuLt).x * (sh.verts[vv]'hVvLt).z -
            (sh.verts[vu]'hVuLt).z * (sh.verts[vv]'hVvLt).x :=
          bsp_cross_bv64 ⟨hVuGrid.2.1, hVuGrid.2.2.1⟩
            ⟨hVvGrid.2.2.2.2.2.1, hVvGrid.2.2.2.2.2.2⟩
            ⟨hVuGrid.2.2.2.2.2.1, hVuGrid.2.2.2.2.2.2⟩ ⟨hVvGrid.2.1, hVvGrid.2.2.1⟩
        have hCzEq : (BitVec.ofInt 64 (sh.verts[vu]'hVuLt).x *
            BitVec.ofInt 64 (sh.verts[vv]'hVvLt).y -
            BitVec.ofInt 64 (sh.verts[vu]'hVuLt).y *
            BitVec.ofInt 64 (sh.verts[vv]'hVvLt).x).toInt =
            (sh.verts[vu]'hVuLt).x * (sh.verts[vv]'hVvLt).y -
            (sh.verts[vu]'hVuLt).y * (sh.verts[vv]'hVvLt).x :=
          bsp_cross_bv64 ⟨hVuGrid.2.1, hVuGrid.2.2.1⟩ ⟨hVvGrid.2.2.2.1, hVvGrid.2.2.2.2.1⟩
            ⟨hVuGrid.2.2.2.1, hVuGrid.2.2.2.2.1⟩ ⟨hVvGrid.2.1, hVvGrid.2.2.1⟩
        have hNayEq : ((0 : BitVec 64) - BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).y).toInt =
            -(sh.verts[vanc]'hVancLt).y := bsp_neg_bv64 ⟨hVancGrid.2.2.2.1, hVancGrid.2.2.2.2.1⟩
        let cxBv := BitVec.ofInt 64 (sh.verts[vu]'hVuLt).y *
          BitVec.ofInt 64 (sh.verts[vv]'hVvLt).z -
          BitVec.ofInt 64 (sh.verts[vu]'hVuLt).z * BitVec.ofInt 64 (sh.verts[vv]'hVvLt).y
        let cyBv := BitVec.ofInt 64 (sh.verts[vu]'hVuLt).x *
          BitVec.ofInt 64 (sh.verts[vv]'hVvLt).z -
          BitVec.ofInt 64 (sh.verts[vu]'hVuLt).z * BitVec.ofInt 64 (sh.verts[vv]'hVvLt).x
        let czBv := BitVec.ofInt 64 (sh.verts[vu]'hVuLt).x *
          BitVec.ofInt 64 (sh.verts[vv]'hVvLt).y -
          BitVec.ofInt 64 (sh.verts[vu]'hVuLt).y * BitVec.ofInt 64 (sh.verts[vv]'hVvLt).x
        let nlo0 := alo2 + BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).x * cxBv
        let nlo1 := nlo0 + ((0 : BitVec 64) - BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).y) * cyBv
        let nlo2 := nlo1 + BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).z * czBv
        apply wp_join_group (ts := [i64])
          (P := fun (c0, ()) ml' => m = ml' ∧ c0 = if BitVec.ult nlo0 alo2 then 1#64 else 0#64)
        · rintro _Jc0 ⟨c0, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
          simp only [Blocks.get]
          apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
          apply bsp_add_vv; dsimp only; apply bsp_add_vv; dsimp only
          have hP1Val : (BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).x).toInt * cxBv.toInt =
              (sh.verts[vanc]'hVancLt).x * ((sh.verts[vu]'hVuLt).y * (sh.verts[vv]'hVvLt).z -
                (sh.verts[vu]'hVuLt).z * (sh.verts[vv]'hVvLt).y) := by
            rw [vkPoly_bv64_ofInt_toInt axI, hCxEq]
          have hP2Val : ((0 : BitVec 64) - BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).y).toInt *
              cyBv.toInt = (-(sh.verts[vanc]'hVancLt).y) *
              ((sh.verts[vu]'hVuLt).x * (sh.verts[vv]'hVvLt).z -
                (sh.verts[vu]'hVuLt).z * (sh.verts[vv]'hVvLt).x) := by
            rw [hNayEq, hCyEq]
          have hP3Val : (BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).z).toInt * czBv.toInt =
              (sh.verts[vanc]'hVancLt).z * ((sh.verts[vu]'hVuLt).x * (sh.verts[vv]'hVvLt).y -
                (sh.verts[vu]'hVuLt).y * (sh.verts[vv]'hVvLt).x) := by
            rw [vkPoly_bv64_ofInt_toInt azI, hCzEq]
          have hAcc1 := bsp_i128_add_prod (alo := alo2) (ahi := ahi2)
            (xBv := BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).x) (cBv := cxBv)
            ⟨by omega, by omega⟩ (by rw [hP1Val]; exact hP1B)
          dsimp only at hAcc1; rw [hP1Val] at hAcc1
          apply bsp_sub_iv; dsimp only; apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only
          apply wp_join_group (ts := [i64])
            (P := fun (c1, ()) ml' => m = ml' ∧ c1 = if BitVec.ult nlo1 nlo0 then 1#64 else 0#64)
          · rintro _Jc1 ⟨c1, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
            simp only [Blocks.get]
            apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
            apply bsp_add_vv; dsimp only; apply bsp_add_vv; dsimp only
            have hAcc2 := bsp_i128_add_prod (alo := nlo0)
              (ahi := ahi2 + BitVec.ofInt 64 (vkPolyMul128Hi
                (BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).x).toInt cxBv.toInt) +
                if BitVec.ult nlo0 alo2 then 1#64 else 0#64)
              (xBv := (0 : BitVec 64) - BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).y) (cBv := cyBv)
              ⟨by rw [hAcc1]; omega, by rw [hAcc1]; omega⟩
              (by rw [hP2Val]; exact hP2B)
            dsimp only at hAcc2; rw [hP2Val, hAcc1] at hAcc2
            apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only
            apply wp_join_group (ts := [i64])
              (P := fun (c2, ()) ml' => m = ml' ∧ c2 = if BitVec.ult nlo2 nlo1 then 1#64 else 0#64)
            · rintro _Jc2 ⟨c2, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
              simp only [Blocks.get]
              apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              have hAcc3 := bsp_i128_add_prod (alo := nlo1)
                (ahi := ahi2 + BitVec.ofInt 64 (vkPolyMul128Hi
                  (BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).x).toInt cxBv.toInt) +
                  (if BitVec.ult nlo0 alo2 then 1#64 else 0#64) +
                  BitVec.ofInt 64 (vkPolyMul128Hi
                    ((0 : BitVec 64) - BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).y).toInt
                    cyBv.toInt) +
                  if BitVec.ult nlo1 nlo0 then 1#64 else 0#64)
                (xBv := BitVec.ofInt 64 (sh.verts[vanc]'hVancLt).z) (cBv := czBv)
                ⟨by rw [hAcc2]; omega, by rw [hAcc2]; omega⟩
                (by rw [hP3Val]; exact hP3B)
              dsimp only at hAcc3; rw [hP3Val, hAcc2] at hAcc3
              apply ihHk (_, _, hk + 1, ()) m (bsp_inc_dec hhkLt (by omega))
              dsimp only
              have hInc := vkPoly_bv64_add1_toNat (x := hk) (by omega)
              refine ⟨rfl, bsp_inc_le hhkLt (by omega), ?_,
                by change -_ ≤ (nlo2.toNat : Int) + _ * 2 ^ 64; rw [hInc, hAcc3]; omega,
                by change (nlo2.toNat : Int) + _ * 2 ^ 64 ≤ _; rw [hInc, hAcc3]; omega⟩
              have hStep : bspVol6Hes sh f.toNat lk.toNat (hk.toNat + 1) =
                  bspVol6Hes sh f.toNat lk.toNat hk.toNat +
                    vkPolyDet3Int (sh.verts[vanc]'hVancLt).toPt3Int
                      (sh.verts[vu]'hVuLt).toPt3Int (sh.verts[vv]'hVvLt).toPt3Int := by
                unfold bspVol6Hes
                rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                rw [vkPoly_getD_eq sh.faces hfFL, vkPoly_getD_eq sh.loops hFlpLt,
                  vkPoly_getD_eq sh.hes hFhe0Lt, vkPoly_getD_eq sh.verts hVancLt,
                  vkPoly_getD_eq sh.loops hLidLt, vkPoly_getD_eq sh.hes hHidLt,
                  vkPoly_getD_eq sh.verts hVuLt, vkPoly_getD_eq sh.verts hVvLt]
              change (nlo2.toNat : Int) + _ * 2 ^ 64 = _
              rw [hInc, hStep, hAcc3, hValHk, ← hDetEq]; omega
            · intro Jc2 hJc2; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              refine ⟨fun h => hJc2 _ m ⟨rfl, ?_⟩, fun h => hJc2 _ m ⟨rfl, ?_⟩⟩
              · have ht : BitVec.ult nlo2 nlo1 = true := decide_eq_true (vkPoly_ult_true h)
                rw [ht]; rfl
              · have hf : BitVec.ult nlo2 nlo1 = false := decide_eq_false (vkPoly_ult_false h)
                rw [hf]; rfl
          · intro Jc1 hJc1; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            refine ⟨fun h => hJc1 _ m ⟨rfl, ?_⟩, fun h => hJc1 _ m ⟨rfl, ?_⟩⟩
            · have ht : BitVec.ult nlo1 nlo0 = true := decide_eq_true (vkPoly_ult_true h)
              rw [ht]; rfl
            · have hf : BitVec.ult nlo1 nlo0 = false := decide_eq_false (vkPoly_ult_false h)
              rw [hf]; rfl
        · intro Jc0 hJc0; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          refine ⟨fun h => hJc0 _ m ⟨rfl, ?_⟩, fun h => hJc0 _ m ⟨rfl, ?_⟩⟩
          · have ht : BitVec.ult nlo0 alo2 = true := decide_eq_true (vkPoly_ult_true h)
            rw [ht]; rfl
          · have hf : BitVec.ult nlo0 alo2 = false := decide_eq_false (vkPoly_ult_false h)
            rw [hf]; rfl
      intro hcHkGe
      dsimp only [Arg.val] at hcHkGe
      have hhkEq : hk.toNat =
          (sh.loops[(sh.faces[f.toNat]'hfFL).firstLoop + lk.toNat]'hLidLt).nHes := by
        have := vkPoly_ult_false hcHkGe; rw [vkPoly_bv64_ofNat_toNat nhc64] at this; omega
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply ihLk (alo2, ahi2, lk + 1, ()) m (bsp_inc_dec hlkLt (by omega))
      dsimp only
      have hInc := vkPoly_bv64_add1_toNat (x := lk) (by omega)
      have hLkStep : bspVol6Loops sh f.toNat (lk.toNat + 1) =
          bspVol6Loops sh f.toNat lk.toNat + bspVol6Hes sh f.toNat lk.toNat hk.toNat := by
        unfold bspVol6Loops bspVol6Hes
        rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
        rw [vkPoly_getD_eq sh.faces hfFL, vkPoly_getD_eq sh.loops hLidLt, hhkEq]
      refine ⟨rfl, bsp_inc_le hlkLt (by omega), by rw [hInc, hLkStep]; omega,
        by rw [hInc]; omega, by rw [hInc]; omega⟩
    intro hcLkGe
    dsimp only [Arg.val] at hcLkGe
    have hlkEq : lk.toNat = (sh.faces[f.toNat]'hfFL).nLoops := by
      have := vkPoly_ult_false hcLkGe; rw [vkPoly_bv64_ofNat_toNat nlc64] at this; omega
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply ihF (alo1, ahi1, f + 1, ()) m (bsp_inc_dec hfLt (by omega))
    dsimp only
    have hInc := vkPoly_bv64_add1_toNat (x := f) (by omega)
    have hFStep : bspVol6Faces sh (f.toNat + 1) =
        bspVol6Faces sh f.toNat + bspVol6Loops sh f.toNat lk.toNat := by
      unfold bspVol6Faces bspVol6Loops vkPolyFaceVol6
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
      rw [vkPoly_getD_eq sh.faces hfFL, hlkEq]
    refine ⟨rfl, bsp_inc_le hfLt (by omega), by rw [hInc, hFStep]; omega,
      by rw [hInc]; omega, by rw [hInc]; omega⟩
  intro hcFGe
  dsimp only [Arg.val] at hcFGe
  have hfEq : f.toNat = sh.hdr.nFaces := by
    have := vkPoly_ult_false hcFGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hmOut0 : (array64 outPtr oWs0 ⋆ R) m := sep_iff.mpr ⟨mO, mR0, hu0, hdj0, hoArr0, hRm0⟩
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  have ⟨hO1, hm1⟩ := vkPoly_stBase alo (by omega) hmOut0
  have ⟨hO2, hm2⟩ := vkPoly_stIdx 1 ahi (by simp [hoL0]) hm1
  have hEqL : (oWs0.set 0 alo).set 1 ahi = [alo, ahi] := by
    cases oWs0 with
    | nil => simp at hoL0
    | cons w0 r1 =>
      cases r1 with
      | nil => simp at hoL0
      | cons w1 r2 =>
        cases r2 with
        | nil => rfl
        | cons _ _ => simp at hoL0
  rw [hEqL] at hm2
  refine ⟨hO1, hO2, hQ ⟨alo.toNat, ahi.toInt⟩ _ ?_ ?_⟩
  · obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hm2
    refine sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨⟨alo.isLt, vkPoly_bv64_toInt_inRange ahi⟩, ?_⟩, h2⟩
    simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt] using h1
  · unfold VkPolyI128Model.val vkPolyShellSignedVol6
    dsimp only; rw [Int.add_comm, hValF, hfEq, ← hnfLen]; rfl

#assert_std3 brep_vk_shell_signed_vol6_wp

/-! ## 4. `28`: `brep_vk_bsp_eval_face_side_wp` -/

private theorem bsp_evalFaceSide_step (nodes : List Bsp3DNodeModel)
    (q : VkPolyFaceSideQueryModel) (fuel idx : Nat) :
    vkPolyBspEvalFaceSideFuel nodes q (fuel + 1) idx =
      if idx < nodes.length then
        let nd := nodes.getD idx default
        if nd.isLeaf = 1 then if nd.solid ≤ 1 then nd.solid else 2
        else
          let v := nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w
          if v < 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childNeg
          else if v > 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childPos
          else
            let dot := q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz)
            if dot < 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childNeg
            else if dot > 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childPos
            else
              let sg := vkPolyPlaneInfSign nd.a nd.b nd.c
              if sg < 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childNeg
              else if sg > 0 then vkPolyBspEvalFaceSideFuel nodes q fuel nd.childPos
              else 2
      else 2 := rfl

private theorem bsp_dot4_bv64 (a b c d x y z w : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 x + BitVec.ofInt 64 b * BitVec.ofInt 64 y +
    BitVec.ofInt 64 c * BitVec.ofInt 64 z + BitVec.ofInt 64 d * BitVec.ofInt 64 w =
    BitVec.ofInt 64 (a * x + b * y + c * z + d * w) := by
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add]

private theorem bsp_dot3_bv64 (ds a b c x y z : Int) :
    BitVec.ofInt 64 ds * (BitVec.ofInt 64 a * BitVec.ofInt 64 x +
      BitVec.ofInt 64 b * BitVec.ofInt 64 y + BitVec.ofInt 64 c * BitVec.ofInt 64 z) =
    BitVec.ofInt 64 (ds * (a * x + b * y + c * z)) := by
  simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add]

public theorem brep_vk_bsp_eval_face_side_wp (Γ : Env) :
    ∀ xs m Q X, brepVkBspEvalFaceSideSpec xs m Q X →
      Func.wp Γ brep_vk_bsp_eval_face_side.body xs m Q X := by
  dsimp only [brep_vk_bsp_eval_face_side]
  rintro ⟨nodesPtr, nnBv, qPtr, ⟨⟩⟩ m Q X ⟨nodes, q, hNodes, hQRo, hNLen, hInBnd, hQ⟩
  have hNN56 : nnBv.toNat < 2 ^ 56 := hNLen ▸ hNodes.1
  rcases hQRo with ⟨pxI, pyI, pzI, wI, nxI, nyI, nzI, dsI,
    lpx, lpy, lpz, lw, lnx, lny, lnz, lds⟩
  dsimp only [Func.wp, brep_vk_bsp_eval_face_side_body]
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro hcZ
    have hz : nodes.length = 0 := by
      have ht := congrArg BitVec.toNat (vkPoly_eq_true hcZ); simp at ht; omega
    have hEv : vkPolyBspEvalFaceSide nodes q = 2 := by
      unfold vkPolyBspEvalFaceSide vkPolyBspEvalFaceSideFuel; rw [hz]; rfl
    simpa [hEv] using hQ
  intro _
  apply vkPoly_wp_load64 lpx
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lpy
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lpz
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lw
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lnx
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lny
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lnz
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lds
  floop_inv
    (inv := fun (idx, steps, ()) ml =>
      m = ml ∧ steps.toNat ≤ nodes.length + 1 ∧
      vkPolyBspEvalFaceSideFuel nodes q (nodes.length + 1 - steps.toNat) idx.toNat =
        vkPolyBspEvalFaceSide nodes q)
    (μ := fun (_, steps, ()) => nodes.length + 2 - steps.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, rfl⟩
  rename_i ihSt hStLe hFuelEq
  constructor
  · intro hcStLe
    dsimp only [Arg.val] at hcStLe
    have hStLeN : steps.toNat ≤ nodes.length := by have := vkPoly_ule_true hcStLe; omega
    have hRem : nodes.length + 1 - steps.toNat = (nodes.length - steps.toNat) + 1 := by omega
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro hcGe
      have hGe : nodes.length ≤ idx.toNat := by have := vkPoly_uge_true hcGe; omega
      have hEv : vkPolyBspEvalFaceSide nodes q = 2 := by
        rw [← hFuelEq, hRem, bsp_evalFaceSide_step]
        simp only [show ¬ idx.toNat < nodes.length by omega, ↓reduceIte]
      simpa [hEv] using hQ
    intro hcLtIdx
    have hIdxLt : idx.toNat < nodes.length := by have := vkPoly_uge_false hcLtIdx; omega
    have ⟨aI, bI, cI, dI, il64, sol64, cn64, cp64, la, lb, lc, ld, lil, lsol, lcn, lcp⟩ :=
      hNodes.2 idx.toNat hIdxLt
    have hGetNd : nodes.getD idx.toNat default = nodes[idx.toNat]'hIdxLt :=
      vkPoly_getD_eq nodes hIdxLt
    have hLcn : loadVal m i64 (nodesPtr + idx * 64 + 48) =
        some (BitVec.ofNat 64 (nodes[idx.toNat]'hIdxLt).childNeg) := by
      change loadVal m i64 (nodesPtr + idx * 64#64 + 48#64) = _
      rw [vkPoly_bv64_mul_stride nodesPtr idx 64 (by decide)]; exact lcn
    have hLcp : loadVal m i64 (nodesPtr + idx * 64 + 56) =
        some (BitVec.ofNat 64 (nodes[idx.toNat]'hIdxLt).childPos) := by
      change loadVal m i64 (nodesPtr + idx * 64#64 + 56#64) = _
      rw [vkPoly_bv64_mul_stride nodesPtr idx 64 (by decide)]; exact lcp
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply bsp_ld_nd lil
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro hcIl1
      have hIl1 : (nodes[idx.toNat]'hIdxLt).isLeaf = 1 :=
        (vkPoly_bv64_nat_eq_iff il64 (by decide)).mp (vkPoly_eq_true hcIl1)
      apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
      apply bsp_ld_nd lsol
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcSolLe
        have hSolLe : (nodes[idx.toNat]'hIdxLt).solid ≤ 1 := by
          have := vkPoly_ule_true hcSolLe
          rw [vkPoly_bv64_ofNat_toNat sol64, show (1 : BitVec 64).toNat = 1 from rfl] at this
          exact this
        have hEv : vkPolyBspEvalFaceSide nodes q = (nodes[idx.toNat]'hIdxLt).solid := by
          rw [← hFuelEq, hRem, bsp_evalFaceSide_step, hGetNd]; simp [hIdxLt, hIl1, hSolLe]
        apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
        apply bsp_ld_nd lsol; dsimp only [wp, vals, Arg.val]; simpa [hEv] using hQ
      · intro hcSolGt
        have hSolGt : ¬ (nodes[idx.toNat]'hIdxLt).solid ≤ 1 := by
          have := vkPoly_ule_false hcSolGt
          rw [vkPoly_bv64_ofNat_toNat sol64, show (1 : BitVec 64).toNat = 1 from rfl] at this
          exact this
        have hEv : vkPolyBspEvalFaceSide nodes q = 2 := by
          rw [← hFuelEq, hRem, bsp_evalFaceSide_step, hGetNd]; simp [hIdxLt, hIl1, hSolGt]
        simpa [hEv] using hQ
    intro hcIlNe1
    have hIlNe1 : (nodes[idx.toNat]'hIdxLt).isLeaf ≠ 1 := fun h =>
      vkPoly_eq_false hcIlNe1 ((vkPoly_bv64_nat_eq_iff il64 (by decide)).mpr h)
    have ⟨hValI, hDotI⟩ := hInBnd idx.toNat hIdxLt hIlNe1
    let nd := nodes[idx.toNat]'hIdxLt
    have hValEq : BitVec.ofInt 64 nd.a * BitVec.ofInt 64 q.px +
        BitVec.ofInt 64 nd.b * BitVec.ofInt 64 q.py +
        BitVec.ofInt 64 nd.c * BitVec.ofInt 64 q.pz +
        BitVec.ofInt 64 nd.d * BitVec.ofInt 64 q.w =
        BitVec.ofInt 64 (nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w) :=
      bsp_dot4_bv64 _ _ _ _ _ _ _ _
    have hDotEq : BitVec.ofInt 64 q.dirS * (BitVec.ofInt 64 nd.a * BitVec.ofInt 64 q.nx +
        BitVec.ofInt 64 nd.b * BitVec.ofInt 64 q.ny +
        BitVec.ofInt 64 nd.c * BitVec.ofInt 64 q.nz) =
        BitVec.ofInt 64 (q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz)) :=
      bsp_dot3_bv64 _ _ _ _ _ _ _
    -- Load pa, pb, pc, pd & compute val
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_ld_nd0 la
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply bsp_ld_nd lb
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply bsp_ld_nd lc
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply bsp_ld_nd ld
    apply bsp_mul_vv; dsimp only; apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only
    apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only
    apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only
    apply wp_join_group (ts := [i64])
      (P := fun (idx', ()) ml' => m = ml' ∧
        vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) idx'.toNat =
          vkPolyBspEvalFaceSide nodes q)
    · rintro _Jidx ⟨idx', ⟨⟩⟩ ml' ⟨rfl, hFuelNext⟩
      simp only [Blocks.get]; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have hInc := vkPoly_bv64_add1_toNat (x := steps) (by omega)
      apply ihSt (idx', steps + 1, ()) m (by dsimp only; omega)
      dsimp only; refine ⟨rfl, by omega, ?_⟩
      rwa [show nodes.length + 1 - (steps + 1).toNat = nodes.length - steps.toNat by omega]
    · intro Jidx hJidx
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcVLt
        have hVLt : nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 := by
          have := vkPoly_slt_true hcVLt
          rw [hValEq, vkPoly_bv64_ofInt_toInt hValI,
            show (0 : BitVec 64).toInt = 0 from rfl] at this
          exact this
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨_, hLcn, hJidx _ m ⟨rfl, ?_⟩⟩
        rw [vkPoly_bv64_ofNat_toNat cn64]
        have hStep : vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat + 1) idx.toNat =
            vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) nd.childNeg := by
          rw [bsp_evalFaceSide_step, hGetNd]; simp only [hIdxLt, hIlNe1, ↓reduceIte]
          change (if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 then _ else _) = _
          simp only [hVLt, ↓reduceIte]; rfl
        rw [← hStep, ← hRem, hFuelEq]
      intro hcVGe
      have hVGe : 0 ≤ nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w := by
        have := vkPoly_slt_false hcVGe
        rw [hValEq, vkPoly_bv64_ofInt_toInt hValI, show (0 : BitVec 64).toInt = 0 from rfl] at this
        exact this
      have hVNLt : ¬ nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 := by omega
      intro Js1 ⟨hJs1, _⟩
      have hJ1 : ∀ v : BitVec 64,
          vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) v.toNat =
            vkPolyBspEvalFaceSide nodes q → Js1.1 (v, ()) m :=
        fun v hv => hJs1 _ m (hJidx _ m ⟨rfl, hv⟩)
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcVGt
        have hVGt : 0 < nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w := by
          have := vkPoly_sgt_true hcVGt
          rw [hValEq, vkPoly_bv64_ofInt_toInt hValI,
            show (0 : BitVec 64).toInt = 0 from rfl] at this
          exact this
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨_, hLcp, hJ1 _ ?_⟩
        rw [vkPoly_bv64_ofNat_toNat cp64]
        have hStep : vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat + 1) idx.toNat =
            vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) nd.childPos := by
          rw [bsp_evalFaceSide_step, hGetNd]; simp only [hIdxLt, hIlNe1, ↓reduceIte]
          change (if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 then _
            else if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w > 0 then _ else _) = _
          simp only [hVNLt, hVGt, ↓reduceIte]; rfl
        rw [← hStep, ← hRem, hFuelEq]
      intro hcVLe
      have hVNGt : ¬ nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w > 0 := by
        have := vkPoly_sgt_false hcVLe
        rw [hValEq, vkPoly_bv64_ofInt_toInt hValI, show (0 : BitVec 64).toInt = 0 from rfl] at this
        dsimp only [nd] at *; omega
      apply bsp_mul_vv; dsimp only; apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only
      apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_mul_vv; dsimp only
      intro Js2 ⟨hJs2, _⟩
      have hJ2 : ∀ v : BitVec 64,
          vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) v.toNat =
            vkPolyBspEvalFaceSide nodes q → Js2.1 (v, ()) m :=
        fun v hv => hJs2 _ m (hJ1 v hv)
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcDLt
        have hDLt : q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) < 0 := by
          have := vkPoly_slt_true hcDLt
          rw [hDotEq, vkPoly_bv64_ofInt_toInt hDotI,
            show (0 : BitVec 64).toInt = 0 from rfl] at this
          exact this
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨_, hLcn, hJ2 _ ?_⟩
        rw [vkPoly_bv64_ofNat_toNat cn64]
        have hStep : vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat + 1) idx.toNat =
            vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) nd.childNeg := by
          rw [bsp_evalFaceSide_step, hGetNd]; simp only [hIdxLt, hIlNe1, ↓reduceIte]
          change (if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 then _
            else if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w > 0 then _
            else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) < 0 then _ else _) = _
          simp only [hVNLt, hVNGt, hDLt, ↓reduceIte]; rfl
        rw [← hStep, ← hRem, hFuelEq]
      intro hcDGe
      have hDNLt : ¬ q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) < 0 := by
        have := vkPoly_slt_false hcDGe
        rw [hDotEq, vkPoly_bv64_ofInt_toInt hDotI, show (0 : BitVec 64).toInt = 0 from rfl] at this
        dsimp only [nd] at *; omega
      intro Js3 ⟨hJs3, _⟩
      have hJ3 : ∀ v : BitVec 64,
          vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) v.toNat =
            vkPolyBspEvalFaceSide nodes q → Js3.1 (v, ()) m :=
        fun v hv => hJs3 _ m (hJ2 v hv)
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcDGt
        have hDGt : 0 < q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) := by
          have := vkPoly_sgt_true hcDGt
          rw [hDotEq, vkPoly_bv64_ofInt_toInt hDotI,
            show (0 : BitVec 64).toInt = 0 from rfl] at this
          exact this
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨_, hLcp, hJ3 _ ?_⟩
        rw [vkPoly_bv64_ofNat_toNat cp64]
        have hStep : vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat + 1) idx.toNat =
            vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) nd.childPos := by
          rw [bsp_evalFaceSide_step, hGetNd]; simp only [hIdxLt, hIlNe1, ↓reduceIte]
          change (if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 then _
            else if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w > 0 then _
            else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) < 0 then _
            else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) > 0 then _ else _) = _
          simp only [hVNLt, hVNGt, hDNLt, hDGt, ↓reduceIte]; rfl
        rw [← hStep, ← hRem, hFuelEq]
      intro hcDLe
      have hDNGt : ¬ q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) > 0 := by
        have := vkPoly_sgt_false hcDLe
        rw [hDotEq, vkPoly_bv64_ofInt_toInt hDotI, show (0 : BitVec 64).toInt = 0 from rfl] at this
        dsimp only [nd] at *; omega
      -- Lexicographic SoS tie-breaker `sg = vkPolyPlaneInfSign nd.a nd.b nd.c`
      apply wp_join_group (ts := [i64])
        (P := fun (sg, ()) ml' => m = ml' ∧
          sg = BitVec.ofInt 64 (vkPolyPlaneInfSign nd.a nd.b nd.c))
      · rintro _Jsg ⟨sg, ⟨⟩⟩ ml' ⟨rfl, rfl⟩
        simp only [Blocks.get]
        have hSgI : vkPolyInI64 (vkPolyPlaneInfSign nd.a nd.b nd.c) := by
          unfold vkPolyPlaneInfSign
          split <;> try exact ⟨by decide, by decide⟩
          split <;> try exact ⟨by decide, by decide⟩
          split <;> try exact ⟨by decide, by decide⟩
          split <;> try exact ⟨by decide, by decide⟩
          split <;> try exact ⟨by decide, by decide⟩
          split <;> exact ⟨by decide, by decide⟩
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        intro Js4 ⟨hJs4, _⟩
        have hJ4 : ∀ v : BitVec 64,
            vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) v.toNat =
              vkPolyBspEvalFaceSide nodes q → Js4.1 (v, ()) m :=
          fun v hv => hJs4 _ m (hJ3 v hv)
        refine ⟨fun hcSLt => ?_, fun hcSGe => ?_⟩
        · have hSLt : vkPolyPlaneInfSign nd.a nd.b nd.c < 0 := by
            have := vkPoly_slt_true hcSLt
            rw [vkPoly_bv64_ofInt_toInt hSgI, show (0 : BitVec 64).toInt = 0 from rfl] at this
            exact this
          refine ⟨_, hLcn, hJ4 _ ?_⟩
          rw [vkPoly_bv64_ofNat_toNat cn64]
          have hStep :
              vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat + 1) idx.toNat =
              vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) nd.childNeg := by
            rw [bsp_evalFaceSide_step, hGetNd]; simp only [hIdxLt, hIlNe1, ↓reduceIte]
            change (if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 then _
              else if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w > 0 then _
              else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) < 0 then _
              else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) > 0 then _
              else if vkPolyPlaneInfSign nd.a nd.b nd.c < 0 then _ else _) = _
            simp only [hVNLt, hVNGt, hDNLt, hDNGt, hSLt, ↓reduceIte]; rfl
          rw [← hStep, ← hRem, hFuelEq]
        · have hSNLt : ¬ vkPolyPlaneInfSign nd.a nd.b nd.c < 0 := by
            have := vkPoly_slt_false hcSGe
            rw [vkPoly_bv64_ofInt_toInt hSgI, show (0 : BitVec 64).toInt = 0 from rfl] at this
            omega
          refine ⟨fun hcSGt => ?_, fun hcSLe => ?_⟩
          · have hSGt : vkPolyPlaneInfSign nd.a nd.b nd.c > 0 := by
              have := vkPoly_sgt_true hcSGt
              rw [vkPoly_bv64_ofInt_toInt hSgI, show (0 : BitVec 64).toInt = 0 from rfl] at this
              exact this
            refine ⟨_, hLcp, hJ4 _ ?_⟩
            rw [vkPoly_bv64_ofNat_toNat cp64]
            have hStep :
                vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat + 1) idx.toNat =
                vkPolyBspEvalFaceSideFuel nodes q (nodes.length - steps.toNat) nd.childPos := by
              rw [bsp_evalFaceSide_step, hGetNd]; simp only [hIdxLt, hIlNe1, ↓reduceIte]
              change (if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 then _
                else if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w > 0 then _
                else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) < 0 then _
                else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) > 0 then _
                else if vkPolyPlaneInfSign nd.a nd.b nd.c < 0 then _
                else if vkPolyPlaneInfSign nd.a nd.b nd.c > 0 then _ else _) = _
              simp only [hVNLt, hVNGt, hDNLt, hDNGt, hSNLt, hSGt, ↓reduceIte]; rfl
            rw [← hStep, ← hRem, hFuelEq]
          · have hSNGt : ¬ vkPolyPlaneInfSign nd.a nd.b nd.c > 0 := by
              have := vkPoly_sgt_false hcSLe
              rw [vkPoly_bv64_ofInt_toInt hSgI, show (0 : BitVec 64).toInt = 0 from rfl] at this
              omega
            have hEv : vkPolyBspEvalFaceSide nodes q = 2 := by
              rw [← hFuelEq, hRem, bsp_evalFaceSide_step, hGetNd]
              simp only [hIdxLt, hIlNe1, ↓reduceIte]
              change (if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w < 0 then _
                else if nd.a * q.px + nd.b * q.py + nd.c * q.pz + nd.d * q.w > 0 then _
                else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) < 0 then _
                else if q.dirS * (nd.a * q.nx + nd.b * q.ny + nd.c * q.nz) > 0 then _
                else if vkPolyPlaneInfSign nd.a nd.b nd.c < 0 then _
                else if vkPolyPlaneInfSign nd.a nd.b nd.c > 0 then _ else _) = _
              simp only [hVNLt, hVNGt, hDNLt, hDNGt, hSNLt, hSNGt, ↓reduceIte]
            simpa [hEv] using hQ
      · intro Jsg hJsg
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨fun hc1 => hJsg _ m ⟨rfl, ?_⟩, fun hc1 => ?_⟩
        · have h1 : nd.c > 0 := by
            have := vkPoly_sgt_true hc1
            rw [vkPoly_bv64_ofInt_toInt cI, show (0 : BitVec 64).toInt = 0 from rfl] at this
            dsimp only [nd]; omega
          unfold vkPolyPlaneInfSign; simp only [h1, ↓reduceIte]; rfl
        · have h1 : ¬ nd.c > 0 := by
            have := vkPoly_sgt_false hc1
            rw [vkPoly_bv64_ofInt_toInt cI, show (0 : BitVec 64).toInt = 0 from rfl] at this
            dsimp only [nd]; omega
          intro Jg1 ⟨hJg1, _⟩
          refine ⟨fun hc2 => hJg1 _ m (hJsg _ m ⟨rfl, ?_⟩), fun hc2 => ?_⟩
          · have h2 : nd.c < 0 := by
              have := vkPoly_slt_true hc2
              rw [vkPoly_bv64_ofInt_toInt cI, show (0 : BitVec 64).toInt = 0 from rfl] at this
              dsimp only [nd]; omega
            unfold vkPolyPlaneInfSign; simp only [h1, h2, ↓reduceIte]; rfl
          · have h2 : ¬ nd.c < 0 := by
              have := vkPoly_slt_false hc2
              rw [vkPoly_bv64_ofInt_toInt cI, show (0 : BitVec 64).toInt = 0 from rfl] at this
              dsimp only [nd]; omega
            intro Jg2 ⟨hJg2, _⟩
            refine ⟨fun hc3 => hJg2 _ m (hJg1 _ m (hJsg _ m ⟨rfl, ?_⟩)), fun hc3 => ?_⟩
            · have h3 : nd.b > 0 := by
                have := vkPoly_sgt_true hc3
                rw [vkPoly_bv64_ofInt_toInt bI, show (0 : BitVec 64).toInt = 0 from rfl] at this
                dsimp only [nd]; omega
              unfold vkPolyPlaneInfSign; simp only [h1, h2, h3, ↓reduceIte]; rfl
            · have h3 : ¬ nd.b > 0 := by
                have := vkPoly_sgt_false hc3
                rw [vkPoly_bv64_ofInt_toInt bI, show (0 : BitVec 64).toInt = 0 from rfl] at this
                dsimp only [nd]; omega
              intro Jg3 ⟨hJg3, _⟩
              refine ⟨fun hc4 => hJg3 _ m (hJg2 _ m (hJg1 _ m (hJsg _ m ⟨rfl, ?_⟩))), fun hc4 => ?_⟩
              · have h4 : nd.b < 0 := by
                  have := vkPoly_slt_true hc4
                  rw [vkPoly_bv64_ofInt_toInt bI, show (0 : BitVec 64).toInt = 0 from rfl] at this
                  dsimp only [nd]; omega
                unfold vkPolyPlaneInfSign; simp only [h1, h2, h3, h4, ↓reduceIte]; rfl
              · have h4 : ¬ nd.b < 0 := by
                  have := vkPoly_slt_false hc4
                  rw [vkPoly_bv64_ofInt_toInt bI, show (0 : BitVec 64).toInt = 0 from rfl] at this
                  dsimp only [nd]; omega
                intro Jg4 ⟨hJg4, _⟩
                refine ⟨fun hc5 => hJg4 _ m (hJg3 _ m (hJg2 _ m (hJg1 _ m (hJsg _ m ⟨rfl, ?_⟩)))),
                  fun hc5 => ?_⟩
                · have h5 : nd.a > 0 := by
                    have := vkPoly_sgt_true hc5
                    rw [vkPoly_bv64_ofInt_toInt aI, show (0 : BitVec 64).toInt = 0 from rfl] at this
                    dsimp only [nd]; omega
                  unfold vkPolyPlaneInfSign; simp only [h1, h2, h3, h4, h5, ↓reduceIte]; rfl
                · have h5 : ¬ nd.a > 0 := by
                    have := vkPoly_sgt_false hc5
                    rw [vkPoly_bv64_ofInt_toInt aI, show (0 : BitVec 64).toInt = 0 from rfl] at this
                    dsimp only [nd]; omega
                  intro Jg5 ⟨hJg5, _⟩
                  have hGo : ∀ v : BitVec 64,
                      v = BitVec.ofInt 64 (vkPolyPlaneInfSign nd.a nd.b nd.c) →
                      Jg5.1 (v, ()) m :=
                    fun v hv => hJg5 _ m (hJg4 _ m (hJg3 _ m (hJg2 _ m (hJg1 _ m
                      (hJsg _ m ⟨rfl, hv⟩)))))
                  refine ⟨fun hc6 => hGo _ ?_, fun hc6 => hGo _ ?_⟩
                  · have h6 : nd.a < 0 := by
                      have := vkPoly_slt_true hc6
                      rw [vkPoly_bv64_ofInt_toInt aI,
                        show (0 : BitVec 64).toInt = 0 from rfl] at this
                      dsimp only [nd]; omega
                    unfold vkPolyPlaneInfSign; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; rfl
                  · have h6 : ¬ nd.a < 0 := by
                      have := vkPoly_slt_false hc6
                      rw [vkPoly_bv64_ofInt_toInt aI,
                        show (0 : BitVec 64).toInt = 0 from rfl] at this
                      dsimp only [nd]; omega
                    unfold vkPolyPlaneInfSign; simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; rfl
  intro hcStGt
  dsimp only [Arg.val] at hcStGt
  have hStEq : steps.toNat = nodes.length + 1 := by have := vkPoly_ule_false hcStGt; omega
  have hEv : vkPolyBspEvalFaceSide nodes q = 2 := by
    rw [← hFuelEq, show nodes.length + 1 - steps.toNat = 0 by omega]; rfl
  simpa [hEv] using hQ

#assert_std3 brep_vk_bsp_eval_face_side_wp

/-! ## 5. `29`: `brep_vk_face_side_mask_wp` -/

private theorem bsp_mask_or1 {m : BitVec 64} (hm : m.toNat ≤ 3) :
    (m ||| 1#64).toNat ≤ 3 ∧ (m ||| 1#64) ≠ 0#64 := by
  have hCases : m = 0#64 ∨ m = 1#64 ∨ m = 2#64 ∨ m = 3#64 := by
    have h0 : m.toNat = 0 ∨ m.toNat = 1 ∨ m.toNat = 2 ∨ m.toNat = 3 := by omega
    rcases h0 with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases hCases with rfl | rfl | rfl | rfl <;> decide

private theorem bsp_mask_or2 {m : BitVec 64} (hm : m.toNat ≤ 3) :
    (m ||| 2#64).toNat ≤ 3 ∧ (m ||| 2#64) ≠ 0#64 := by
  have hCases : m = 0#64 ∨ m = 1#64 ∨ m = 2#64 ∨ m = 3#64 := by
    have h0 : m.toNat = 0 ∨ m.toNat = 1 ∨ m.toNat = 2 ∨ m.toNat = 3 := by omega
    rcases h0 with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases hCases with rfl | rfl | rfl | rfl <;> decide

private theorem bsp_evalPlane_bv64 {v : VkPolyVertModel} {pa pb pc pd : BitVec 64}
    (hv : v.IsIntGrid) (hPl : Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩) :
    (pa * BitVec.ofInt 64 v.x + pb * BitVec.ofInt 64 v.y +
      pc * BitVec.ofInt 64 v.z + pd).toInt =
      evalPlaneInt v.toPt3Int ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ := by
  rcases hv with ⟨_, x1, x2, y1, y2, z1, z2⟩
  rcases hPl with ⟨a1, a2, b1, b2, c1, c2, d1, d2, _⟩
  unfold vkPolyCoordBound at x1 x2 y1 y2 z1 z2
  unfold bsp3dCoordBound at a1 a2 b1 b2 c1 c2
  unfold bsp3dPlaneDBound at d1 d2
  dsimp only at a1 a2 b1 b2 c1 c2 d1 d2
  have hB : ∀ p q : Int, -(2 ^ 38 : Int) ≤ p → p ≤ 2 ^ 38 → -(262144 : Int) ≤ q → q ≤ 262144 →
      -(2 ^ 56 : Int) ≤ p * q ∧ p * q ≤ 2 ^ 56 := fun p q hp1 hp2 hq1 hq2 => by
    have : p.natAbs * q.natAbs ≤ 2 ^ 38 * 262144 := Nat.mul_le_mul (by omega) (by omega)
    have hEq := Int.natAbs_mul p q; omega
  have h1 := hB pa.toInt v.x (by omega) (by omega) x1 x2
  have h2 := hB pb.toInt v.y (by omega) (by omega) y1 y2
  have h3 := hB pc.toInt v.z (by omega) (by omega) z1 z2
  have hEq : pa * BitVec.ofInt 64 v.x + pb * BitVec.ofInt 64 v.y +
      pc * BitVec.ofInt 64 v.z + pd =
      BitVec.ofInt 64 (pa.toInt * v.x + pb.toInt * v.y + pc.toInt * v.z + pd.toInt) := by
    calc pa * BitVec.ofInt 64 v.x + pb * BitVec.ofInt 64 v.y + pc * BitVec.ofInt 64 v.z + pd
        = BitVec.ofInt 64 pa.toInt * BitVec.ofInt 64 v.x +
          BitVec.ofInt 64 pb.toInt * BitVec.ofInt 64 v.y +
          BitVec.ofInt 64 pc.toInt * BitVec.ofInt 64 v.z + BitVec.ofInt 64 pd.toInt := by
          simp only [BitVec.ofInt_toInt]
      _ = BitVec.ofInt 64 (pa.toInt * v.x + pb.toInt * v.y + pc.toInt * v.z + pd.toInt) := by
          simp only [← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  rw [hEq, vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩]
  rfl

public theorem brep_vk_face_side_mask_wp (Γ : Env) :
    ∀ xs m Q X, brepVkFaceSideMaskSpec xs m Q X →
      Func.wp Γ brep_vk_face_side_mask.body xs m Q X := by
  dsimp only [brep_vk_face_side_mask]
  rintro ⟨bufsPtr, fBv, paBv, pbBv, pcBv, pdBv, ⟨⟩⟩ m Q X
    ⟨hdrPtr, sh, caps, hRo, hShWf, hAllGrid, hfLt, hPlBnd, hQ⟩
  have hnvLen := hShWf.1; have hnlLen := hShWf.2.2.2.1; have hnhLen := hShWf.2.2.2.2.1
  have hFaceWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLoopWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hHeWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnlMax : sh.hdr.nLoops ≤ 65536 := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnhMax : sh.hdr.nHes ≤ vkPolyMaxHes := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold vkPolyMaxHes at hnhMax
  rcases hRo with ⟨vPtr, _, fPtr, lPtr, hPtr, _, _, _, _, _, _,
    lvP, _, _, _, lfP, _, llP, _, lhP, _, _, _, _, _, _, hVRo, _, hFRo, hLRo, hHRo⟩
  have ⟨_, flp64, nlc64, _, _, lflp, lnlc, _⟩ := hFRo fBv.toNat hfLt
  have ⟨_, _, hFlpLe, hNlcLe⟩ := hFaceWf fBv.toNat hfLt
  dsimp only [Func.wp, brep_vk_face_side_mask_body]
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lfP
  apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
  apply vkPoly_wp_load64 (by change loadVal m i64 (fPtr + fBv * 32#64 + 8#64) = _
                             rw [vkPoly_bv64_mul_stride fPtr fBv 32 (by decide)]; exact lflp)
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lfP
  apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
  apply vkPoly_wp_load64 (by change loadVal m i64 (fPtr + fBv * 32#64 + 16#64) = _
                             rw [vkPoly_bv64_mul_stride fPtr fBv 32 (by decide)]; exact lnlc)
  -- Outer loop `lk < nlc`
  floop_inv
    (inv := fun (mask, lk, ()) ml =>
      m = ml ∧ lk.toNat ≤ (sh.faces[fBv.toNat]'hfLt).nLoops ∧ mask.toNat ≤ 3 ∧
      (mask = 0#64 ↔ ∀ lk', lk' < lk.toNat →
        let lp := sh.loops.getD ((sh.faces[fBv.toNat]'hfLt).firstLoop + lk') default
        ∀ hk', hk' < lp.nHes →
          evalPlaneInt (sh.verts.getD (sh.hes.getD (lp.firstHe + hk') default).v0 default).toPt3Int
            ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩ = 0))
    (μ := fun (_, lk, ()) => (sh.faces[fBv.toNat]'hfLt).nLoops - lk.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, by decide,
      ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl⟩⟩
  rename_i ihLk hlkLe hMskLe hMskIff
  constructor
  · intro hcLkLt
    dsimp only [Arg.val] at hcLkLt
    have hlkLt : lk.toNat < (sh.faces[fBv.toNat]'hfLt).nLoops := by
      have := vkPoly_ult_true hcLkLt; rw [vkPoly_bv64_ofNat_toNat nlc64] at this; exact this
    have hLidN : (BitVec.ofNat 64 (sh.faces[fBv.toNat]'hfLt).firstLoop + lk).toNat =
        (sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat := by
      rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat flp64]; omega),
        vkPoly_bv64_ofNat_toNat flp64]
    have hLidLt : (sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat < sh.loops.length := by omega
    have ⟨_, fhe64, nhc64, _, _, lfhe, lnhc, _⟩ := hLRo _ hLidLt
    have ⟨_, _, hFheLe, hNhcLe⟩ := hLoopWf _ hLidLt
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 llP
    apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only
    apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (lPtr + _ * 32#64 + 8#64) = _
                               rw [vkPoly_bv64_mul_stride lPtr _ 32 (by decide), hLidN]; exact lfhe)
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 llP
    apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only
    apply bsp_add_vv; dsimp only; apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (lPtr + _ * 32#64 + 16#64) = _
                               rw [vkPoly_bv64_mul_stride lPtr _ 32 (by decide), hLidN]; exact lnhc)
    -- Inner loop `hk < nhc`
    floop_inv
      (inv := fun (mask', hk, ()) ml =>
        m = ml ∧
        hk.toNat ≤ (sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt).nHes ∧
        mask'.toNat ≤ 3 ∧
        (mask' = 0#64 ↔ (mask = 0#64 ∧
          ∀ hk', hk' < hk.toNat →
            let lp := sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt
            evalPlaneInt
              (sh.verts.getD (sh.hes.getD (lp.firstHe + hk') default).v0 default).toPt3Int
              ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩ = 0)))
      (μ := fun (_, hk, ()) =>
        (sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt).nHes - hk.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, hMskLe,
        ⟨fun h => ⟨h, fun _ h0 => False.elim (Nat.not_lt_zero _ h0)⟩, fun ⟨h, _⟩ => h⟩⟩
    rename_i ihHk hhkLe hMsk'Le hMsk'Iff
    constructor
    · intro hcHkLt
      dsimp only [Arg.val] at hcHkLt
      have hhkLt : hk.toNat <
          (sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt).nHes := by
        have := vkPoly_ult_true hcHkLt; rw [vkPoly_bv64_ofNat_toNat nhc64] at this; exact this
      have hHidN : (BitVec.ofNat 64
          (sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt).firstHe + hk).toNat =
          (sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt).firstHe +
            hk.toNat := by
        rw [vkPoly_bv64_add_toNat (by rw [vkPoly_bv64_ofNat_toNat fhe64]; omega),
          vkPoly_bv64_ofNat_toNat fhe64]
      let hid := (sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt).firstHe +
        hk.toNat
      have hHidLt : hid < sh.hes.length := by omega
      have ⟨vid64, _, _, _, _, _, lvid, _, _, _, _, _⟩ := hHRo hid hHidLt
      let vid := (sh.hes[hid]'hHidLt).v0
      have hVidLt : vid < sh.verts.length := by have := (hHeWf hid hHidLt).1; omega
      have ⟨_, _, _, _, lvx, lvy, lvz, _⟩ := hVRo vid hVidLt
      have hEvEq := bsp_evalPlane_bv64 (hAllGrid vid hVidLt) hPlBnd
      have hV0Eq : sh.verts.getD (sh.hes.getD
          ((sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt).firstHe + hk.toNat)
          default).v0 default = sh.verts[vid]'hVidLt := by
        rw [vkPoly_getD_eq sh.hes hHidLt, vkPoly_getD_eq sh.verts hVidLt]
      apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lhP
      apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
      apply vkPoly_wp_load64 (by
        change loadVal m i64 (hPtr + _ * 48#64) = _
        rw [vkPoly_bv64_mul_stride hPtr _ 48 (by decide), hHidN]; exact lvid)
      apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
      apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64) = _
                                 rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                   vkPoly_bv64_ofNat_toNat vid64]; exact lvx)
      apply bsp_mul_vv; dsimp only
      apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
      apply bsp_add_vi; dsimp only
      apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64 + 8#64) = _
                                 rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                   vkPoly_bv64_ofNat_toNat vid64]; exact lvy)
      apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only
      apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
      apply bsp_add_vi; dsimp only
      apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + _ * 32#64 + 16#64) = _
                                 rw [vkPoly_bv64_mul_stride vPtr _ 32 (by decide),
                                   vkPoly_bv64_ofNat_toNat vid64]; exact lvz)
      apply bsp_mul_vv; dsimp only; apply bsp_add_vv; dsimp only; apply bsp_add_vv; dsimp only
      apply wp_join_group (ts := [i64])
        (P := fun (m1, ()) ml' => m = ml' ∧ m1.toNat ≤ 3 ∧
          (m1 = 0#64 ↔ mask' = 0#64 ∧
            0 ≤ evalPlaneInt (sh.verts[vid]'hVidLt).toPt3Int
              ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩))
      · rintro _Jm1 ⟨m1, ⟨⟩⟩ ml' ⟨rfl, hm1Le, hm1Iff⟩
        simp only [Blocks.get]
        apply wp_join_group (ts := [i64])
          (P := fun (m2, ()) ml' => m = ml' ∧ m2.toNat ≤ 3 ∧
            (m2 = 0#64 ↔ mask' = 0#64 ∧
              evalPlaneInt (sh.verts[vid]'hVidLt).toPt3Int
                ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩ = 0))
        · rintro _Jm2 ⟨m2, ⟨⟩⟩ ml' ⟨rfl, hm2Le, hm2Iff⟩
          simp only [Blocks.get]
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          apply ihHk (m2, hk + 1, ()) m (bsp_inc_dec hhkLt (by omega))
          dsimp only
          have hInc := vkPoly_bv64_add1_toNat (x := hk) (by omega)
          refine ⟨rfl, bsp_inc_le hhkLt (by omega), hm2Le, ?_⟩
          rw [hm2Iff, hMsk'Iff]
          constructor
          · rintro ⟨⟨hm0, hPrev⟩, hCur⟩
            refine ⟨hm0, fun hk' hlt1 => ?_⟩
            by_cases hlt : hk' < hk.toNat
            · exact hPrev hk' hlt
            · have hEq : hk' = hk.toNat := by omega
              subst hEq; rw [hV0Eq]; exact hCur
          · rintro ⟨hm0, hAll⟩
            refine ⟨⟨hm0, fun hk' hlt => hAll hk' (by omega)⟩, ?_⟩
            have := hAll hk.toNat (by omega); rwa [hV0Eq] at this
        · intro Jm2 hJm2
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          constructor
          · intro hcGt0
            have hGt : 0 < evalPlaneInt (sh.verts[vid]'hVidLt).toPt3Int
                ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩ := by
              have := vkPoly_sgt_true hcGt0
              rw [show (0 : BitVec 64).toInt = 0 from rfl, hEvEq] at this
              exact this
            have ⟨hL, hNe⟩ := bsp_mask_or2 hm1Le
            exact hJm2 _ m ⟨rfl, hL, ⟨fun h => absurd h hNe, fun ⟨_, heq⟩ => by omega⟩⟩
          · intro hcLe0
            have hLe : evalPlaneInt (sh.verts[vid]'hVidLt).toPt3Int
                ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩ ≤ 0 := by
              have := vkPoly_sgt_false hcLe0
              rw [show (0 : BitVec 64).toInt = 0 from rfl, hEvEq] at this
              exact this
            exact hJm2 _ m ⟨rfl, hm1Le, by
              rw [hm1Iff]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩⟩
      · intro Jm1 hJm1
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        constructor
        · intro hcLt0
          have hLt : evalPlaneInt (sh.verts[vid]'hVidLt).toPt3Int
              ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩ < 0 := by
            have := vkPoly_slt_true hcLt0
            rw [show (0 : BitVec 64).toInt = 0 from rfl, hEvEq] at this
            exact this
          have ⟨hL, hNe⟩ := bsp_mask_or1 hMsk'Le
          exact hJm1 _ m ⟨rfl, hL, ⟨fun h => absurd h hNe, fun ⟨_, hge⟩ => by omega⟩⟩
        · intro hcGe0
          have hGe : 0 ≤ evalPlaneInt (sh.verts[vid]'hVidLt).toPt3Int
              ⟨paBv.toInt, pbBv.toInt, pcBv.toInt, pdBv.toInt⟩ := by
            have := vkPoly_slt_false hcGe0
            rw [show (0 : BitVec 64).toInt = 0 from rfl, hEvEq] at this
            exact this
          exact hJm1 _ m ⟨rfl, hMsk'Le, ⟨fun h => ⟨h, hGe⟩, fun ⟨h, _⟩ => h⟩⟩
    intro hcHkGe
    dsimp only [Arg.val] at hcHkGe
    have hhkEq : hk.toNat =
        (sh.loops[(sh.faces[fBv.toNat]'hfLt).firstLoop + lk.toNat]'hLidLt).nHes := by
      have := vkPoly_ult_false hcHkGe; rw [vkPoly_bv64_ofNat_toNat nhc64] at this; omega
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply ihLk (mask', lk + 1, ()) m (bsp_inc_dec hlkLt (by omega))
    dsimp only
    have hInc := vkPoly_bv64_add1_toNat (x := lk) (by omega)
    refine ⟨rfl, bsp_inc_le hlkLt (by omega), hMsk'Le, ?_⟩
    rw [hMsk'Iff, hMskIff]
    constructor
    · rintro ⟨hPrev, hCur⟩ lk' hlt1 hk' hhk'
      by_cases hlt : lk' < lk.toNat
      · exact hPrev lk' hlt hk' hhk'
      · have hEq : lk' = lk.toNat := by omega
        subst hEq; rw [vkPoly_getD_eq sh.loops hLidLt] at hhk' ⊢
        exact hCur hk' (by omega)
    · intro hAll
      refine ⟨fun lk' hlt => hAll lk' (by omega), fun hk' hhk' => ?_⟩
      have := hAll lk.toNat (by omega) hk'
      rw [vkPoly_getD_eq sh.loops hLidLt] at this
      exact this (by omega)
  intro hcLkGe
  dsimp only [Arg.val] at hcLkGe
  have hlkEq : lk.toNat = (sh.faces[fBv.toNat]'hfLt).nLoops := by
    have := vkPoly_ult_false hcLkGe; rw [vkPoly_bv64_ofNat_toNat nlc64] at this; omega
  exact hQ mask hMskLe (by
    rw [hMskIff, vkPoly_getD_eq sh.faces hfLt, hlkEq])

#assert_std3 brep_vk_face_side_mask_wp

/-! ## 6. `30`: `brep_vk_bsp_pick_split_wp` -/

private theorem bsp_surf_plane_bdd {sh : VkPolyShellModel} (hWf : VkPolyShellWf sh)
    {sid : Nat} (hsid : sid < sh.surfs.length)
    (hKind : (sh.surfs[sid]'hsid).kind = vkPolySurfPlane) :
    let sf := sh.surfs[sid]'hsid
    Plane3D.Bounded sf.toPlane3D ∧
    (sf.orient < 0 → Plane3D.Bounded ⟨-sf.p0, -sf.p1, -sf.p2, -sf.p3⟩) ∧
    (0 ≤ sf.orient → Plane3D.Bounded ⟨sf.p0, sf.p1, sf.p2, sf.p3⟩) := by
  have hS := hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sid hsid
  rcases hS with ⟨_, _, _, _, _, hPl⟩
  rcases hPl hKind with ⟨p0a, p0b, p1a, p1b, p2a, p2b, hNz, p3a, p3b⟩
  unfold vkPolyCoordBound at p0a p0b p1a p1b p2a p2b
  unfold vkPolyPlaneDBound at p3a p3b
  have hPos : Plane3D.Bounded ⟨(sh.surfs[sid]'hsid).p0, (sh.surfs[sid]'hsid).p1,
      (sh.surfs[sid]'hsid).p2, (sh.surfs[sid]'hsid).p3⟩ := by
    unfold Plane3D.Bounded bsp3dCoordBound bsp3dPlaneDBound; dsimp only
    exact ⟨p0a, p0b, p1a, p1b, p2a, p2b, p3a, p3b, hNz⟩
  have hNeg : Plane3D.Bounded ⟨-(sh.surfs[sid]'hsid).p0, -(sh.surfs[sid]'hsid).p1,
      -(sh.surfs[sid]'hsid).p2, -(sh.surfs[sid]'hsid).p3⟩ := by
    unfold Plane3D.Bounded bsp3dCoordBound bsp3dPlaneDBound Plane3D.NonZero; dsimp only
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rcases hNz with h | h | h <;> omega
  refine ⟨?_, fun _ => hNeg, fun _ => hPos⟩
  unfold VkPolySurfModel.toPlane3D; split; exact hNeg; exact hPos

public theorem brep_vk_bsp_pick_split_wp (Γ : Env)
    (hMask : Γ.Has "brep_vk_face_side_mask" brepVkFaceSideMaskSpec) :
    ∀ xs m Q X, brepVkBspPickSplitSpec xs m Q X →
      Func.wp Γ brep_vk_bsp_pick_split.body xs m Q X := by
  dsimp only [brep_vk_bsp_pick_split]
  rintro ⟨bufsPtr, poolPtr, stBv, lenBv, ⟨⟩⟩ m Q X
    ⟨hdrPtr, sh, caps, pool, hRo, hPwf, hPool, hLenGe1, hStLenLe, hPoolLt, hQ⟩
  have hPLen58 := hPool.1
  have hShWf := hPwf.1; have hnsLen := hShWf.2.1
  have hFaceWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRoSave := hRo
  rcases hRo with ⟨_, sPtr, fPtr, _, _, _, _, _, _, _, _,
    _, _, lsP, _, lfP, _, _, _, _, _, _, _, _, _, _, _, hSRo, hFRo, _, _⟩
  dsimp only [Func.wp, brep_vk_bsp_pick_split_body]
  apply bsp_add_vi; dsimp only
  floop_inv
    (inv := fun (bestIdx, _bestStr, ci, ()) ml =>
      m = ml ∧ ci.toNat ≤ lenBv.toNat ∧ bestIdx.toNat < lenBv.toNat)
    (μ := fun (_, _, ci, ()) => lenBv.toNat - ci.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega⟩
  rename_i ihC hciLe hBestLt
  constructor
  · intro hcCiLt
    dsimp only [Arg.val] at hcCiLt
    have hciLt : ci.toNat < lenBv.toNat := vkPoly_ult_true hcCiLt
    have hIdxN : (stBv + ci).toNat = stBv.toNat + ci.toNat :=
      vkPoly_bv64_add_toNat (by omega)
    have hIdxPL : stBv.toNat + ci.toNat < pool.length := by omega
    have ⟨cf64, lcf⟩ := hPool.2 (stBv.toNat + ci.toNat) hIdxPL
    let cf := pool[stBv.toNat + ci.toNat]'hIdxPL
    have hCfLt : cf < sh.faces.length := by
      have := hPoolLt ci.toNat hciLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdxPL, Option.getD_some] at this
      exact this
    have ⟨sid64, _, _, _, lsid, _, _, _⟩ := hFRo cf hCfLt
    have hSidLt : (sh.faces[cf]'hCfLt).surfId < sh.surfs.length := by
      have := (hFaceWf cf hCfLt).1; omega
    have hKind : (sh.surfs[(sh.faces[cf]'hCfLt).surfId]'hSidLt).kind = vkPolySurfPlane := by
      have := hPwf.2.2.2 cf hCfLt; rwa [vkPoly_getD_eq sh.surfs hSidLt] at this
    have ⟨_, p0I, p1I, p2I, p3I, oriI, _, _, _, lp0, lp1, lp2, lp3, lori, _, _⟩ := hSRo _ hSidLt
    have ⟨_, hBddNeg, hBddPos⟩ := bsp_surf_plane_bdd hShWf hSidLt hKind
    apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (poolPtr + (stBv + ci) * 8#64) = _
      rw [vkPoly_bv64_mul_stride poolPtr _ 8 (by decide), hIdxN]; exact lcf)
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lsP
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lfP
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (fPtr + _ * 32#64) = _
                               rw [vkPoly_bv64_mul_stride fPtr _ 32 (by decide),
                                 vkPoly_bv64_ofNat_toNat cf64]; exact lsid)
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    have hSBase : sPtr + BitVec.ofNat 64 (sh.faces[cf]'hCfLt).surfId * 64#64 =
        sPtr + BitVec.ofNat 64 (64 * (sh.faces[cf]'hCfLt).surfId) := by
      rw [vkPoly_bv64_mul_stride sPtr _ 64 (by decide), vkPoly_bv64_ofNat_toNat sid64]
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (sPtr + _ * 64#64 + 8#64) = _; rw [hSBase]; exact lp0)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (sPtr + _ * 64#64 + 16#64) = _; rw [hSBase]; exact lp1)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (sPtr + _ * 64#64 + 24#64) = _; rw [hSBase]; exact lp2)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (sPtr + _ * 64#64 + 32#64) = _; rw [hSBase]; exact lp3)
    apply wp_join_group (ts := [i64, i64, i64, i64])
      (P := fun (pa, pb, pc, pd, ()) ml' => m = ml' ∧
        Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩)
    · rintro _Jpl ⟨pa, pb, pc, pd, ⟨⟩⟩ ml' ⟨rfl, hPlB⟩
      simp only [Blocks.get]
      floop_inv
        (inv := fun (_nStr, oi, ()) ml => m = ml ∧ oi.toNat ≤ lenBv.toNat)
        (μ := fun (_, oi, ()) => lenBv.toNat - oi.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _⟩
      rename_i ihO hoiLe
      constructor
      · intro hcOiLt
        dsimp only [Arg.val] at hcOiLt
        have hoiLt : oi.toNat < lenBv.toNat := vkPoly_ult_true hcOiLt
        have hOIdxN : (stBv + oi).toNat = stBv.toNat + oi.toNat :=
          vkPoly_bv64_add_toNat (by omega)
        have hOIdxPL : stBv.toNat + oi.toNat < pool.length := by omega
        have ⟨of64, lof⟩ := hPool.2 (stBv.toNat + oi.toNat) hOIdxPL
        have hOfLt : pool[stBv.toNat + oi.toNat]'hOIdxPL < sh.faces.length := by
          have := hPoolLt oi.toNat hoiLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hOIdxPL,
            Option.getD_some] at this
          exact this
        apply wp_join_group (ts := [i64]) (P := fun _ ml' => m = ml')
        · rintro _Jn ⟨nStr', ⟨⟩⟩ ml' rfl
          simp only [Blocks.get]; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          apply ihO (nStr', oi + 1, ()) m (bsp_inc_dec hoiLt (by omega))
          exact ⟨rfl, bsp_inc_le hoiLt (by omega)⟩
        · intro Jn hJn
          apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          apply bsp_jnz_e (fun _ => by dsimp only [wp]; exact hJn _ m rfl)
          intro _
          intro Js ⟨hJs, _⟩
          apply bsp_add_vv; dsimp only; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
          apply vkPoly_wp_load64 (by change loadVal m i64 (poolPtr + (stBv + oi) * 8#64) = _
                                     rw [vkPoly_bv64_mul_stride poolPtr _ 8 (by decide), hOIdxN]
                                     exact lof)
          apply wp_call_of_spec; apply hMask; dsimp only [vals, Arg.val]
          refine ⟨hdrPtr, sh, caps, hRoSave, hShWf, hPwf.2.2.1,
            by rw [vkPoly_bv64_ofNat_toNat of64]; exact hOfLt, hPlB, fun _ _ _ => ?_⟩
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ⟨fun _ => hJs _ m (hJn _ m rfl), fun _ => hJs _ m (hJn _ m rfl)⟩
      intro _
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      intro Jb ⟨hJb, _⟩
      have hGo : ∀ bi bs : BitVec 64, bi.toNat < lenBv.toNat → Jb.1 (bi, bs, ()) m :=
        fun bi bs hbi => hJb _ m (by
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          apply ihC (bi, bs, ci + 1, ()) m (bsp_inc_dec hciLt (by omega))
          exact ⟨rfl, bsp_inc_le hciLt (by omega), hbi⟩)
      exact ⟨fun _ => hGo ci _ hciLt, fun _ => hGo bestIdx _ hBestLt⟩
    · intro Jpl hJpl
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      refine ⟨_, by change loadVal m i64 (sPtr + _ * 64#64 + 40#64) = _; rw [hSBase]; exact lori,
        ⟨?_, ?_⟩⟩
      · intro hcNeg
        have hNeg : (sh.surfs[(sh.faces[cf]'hCfLt).surfId]'hSidLt).orient < 0 := by
          have := vkPoly_slt_true hcNeg
          rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at this
          exact this
        have hB := hBddNeg hNeg
        have hSub : ∀ v : Int, -(2 ^ 56 : Int) ≤ v → v ≤ 2 ^ 56 →
            ((0 : BitVec 64) - BitVec.ofInt 64 v).toInt = -v := fun v h1 h2 => by
          rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl,
            vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩, Int.bmod_eq_of_le (by omega) (by omega)]
          omega
        rcases hB with ⟨a1, a2, b1, b2, c1, c2, d1, d2, hNz⟩
        unfold bsp3dCoordBound at a1 a2 b1 b2 c1 c2
        unfold bsp3dPlaneDBound at d1 d2
        dsimp only at a1 a2 b1 b2 c1 c2 d1 d2
        apply hJpl _ m ⟨rfl, ?_⟩
        dsimp only [Arg.val]
        rw [hSub _ (by omega) (by omega), hSub _ (by omega) (by omega),
          hSub _ (by omega) (by omega), hSub _ (by omega) (by omega)]
        exact ⟨a1, a2, b1, b2, c1, c2, d1, d2, hNz⟩
      · intro hcPos
        have hPos : 0 ≤ (sh.surfs[(sh.faces[cf]'hCfLt).surfId]'hSidLt).orient := by
          have := vkPoly_slt_false hcPos
          rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at this
          exact this
        apply hJpl _ m ⟨rfl, ?_⟩
        dsimp only [Arg.val]
        rw [vkPoly_bv64_ofInt_toInt p0I, vkPoly_bv64_ofInt_toInt p1I,
          vkPoly_bv64_ofInt_toInt p2I, vkPoly_bv64_ofInt_toInt p3I]
        exact hBddPos hPos
  intro _
  exact hQ bestIdx hBestLt

#assert_std3 brep_vk_bsp_pick_split_wp

/-! ## 7. `32`: `brep_vk_bsp_check_planar_wp` -/

private theorem bsp_coord_span_le {x : Int} (hI : vkPolyInI64 x)
    (hLe : (BitVec.ofInt 64 x + 262144#64).toNat ≤ 524288) :
    -vkPolyCoordBound ≤ x ∧ x ≤ vkPolyCoordBound := by
  have hAdd : BitVec.ofInt 64 x + 262144#64 = BitVec.ofInt 64 (x + 262144) := by
    rw [show (262144#64 : BitVec 64) = BitVec.ofInt 64 262144 from rfl, ← BitVec.ofInt_add]
  rw [hAdd, BitVec.toNat_ofInt] at hLe
  have hMod : ((x + 262144) % (2 ^ 64 : Int)).toNat =
      if 0 ≤ x + 262144 then (x + 262144).toNat else (x + 262144 + 2 ^ 64).toNat := by
    rcases hI with ⟨h1, h2⟩
    by_cases h0 : 0 ≤ x + 262144
    · simp only [h0, ↓reduceIte]; rw [Int.emod_eq_of_lt h0 (by omega)]
    · simp only [h0, ↓reduceIte]
      have hShift : (x + 262144) % (2 ^ 64 : Int) = x + 262144 + 2 ^ 64 := by omega
      rw [hShift]
  have hCast : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  rw [hCast, hMod] at hLe; rcases hI with ⟨h1, h2⟩
  unfold vkPolyCoordBound; split at hLe <;> omega

public theorem brep_vk_bsp_check_planar_wp (Γ : Env)
    (hMask : Γ.Has "brep_vk_face_side_mask" brepVkFaceSideMaskSpec) :
    ∀ xs m Q X, brepVkBspCheckPlanarSpec xs m Q X →
      Func.wp Γ brep_vk_bsp_check_planar.body xs m Q X := by
  dsimp only [brep_vk_bsp_check_planar]
  rintro ⟨hdrPtr, bufsPtr, ⟨⟩⟩ m Q X ⟨sh, caps, hRo, hShWf, hQ⟩
  have hRoSave := hRo
  have hnvLen := hShWf.1; have hnsLen := hShWf.2.1; have hnfLen := hShWf.2.2.1
  have hnvMax : sh.hdr.nVerts ≤ 65536 := hShWf.2.2.2.2.2.2.1
  have hnfMax : sh.hdr.nFaces ≤ 65536 := hShWf.2.2.2.2.2.2.2.2.2.2.1
  have hFaceWf := hShWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hRo with ⟨vPtr, sPtr, fPtr, _, _, hHdrRo, _, _, _, _, _,
    lvP, _, lsP, _, lfP, _, _, _, _, _, _, _, _, _, _, hVRo, hSRo, hFRo, _, _⟩
  rcases hHdrRo with ⟨_, _, _, _, _, _, nsh64, _, lnv, _, lnf, _, _, _, lnsh, _⟩
  dsimp only [Func.wp, brep_vk_bsp_check_planar_body]
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lnsh
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro _; exact hQ 4#64 (Or.inr (Or.inr (Or.inl rfl)))
      (fun h => by rcases h with h | h <;> cases h)
      (fun h => by cases h)
  intro hcShEq1
  have hNsh1 : sh.hdr.nShells = 1 :=
    (vkPoly_bv64_nat_eq_iff nsh64 (by decide)).mp (vkPoly_ne_false hcShEq1)
  apply vkPoly_wp_load64 lnv
  apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lnf
  -- Loop 1: check all vertices are integer-grid (`w = 1, |x,y,z| ≤ 2^18`)
  floop_inv
    (inv := fun (i, ()) ml =>
      m = ml ∧ i.toNat ≤ sh.hdr.nVerts ∧
      ∀ (k : Nat) (hk : k < sh.verts.length), k < i.toNat → (sh.verts[k]'hk).IsIntGrid)
    (μ := fun (i, ()) => sh.hdr.nVerts - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  rename_i ihV hiLe hGridPrev
  constructor
  · intro hcILt
    dsimp only [Arg.val] at hcILt
    have hiLt : i.toNat < sh.hdr.nVerts := by
      have := vkPoly_ult_true hcILt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have hiVL : i.toNat < sh.verts.length := by omega
    have ⟨vxI, vyI, vzI, vwI, lvx, lvy, lvz, lvw⟩ := hVRo i.toNat hiVL
    have hVBase : vPtr + i * 32#64 = vPtr + BitVec.ofNat 64 (32 * i.toNat) :=
      vkPoly_bv64_mul_stride vPtr i 32 (by decide)
    apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + i * 32#64 + 24#64) = _
                               rw [hVBase]; exact lvw)
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro _; exact hQ 6#64 (Or.inr (Or.inr (Or.inr rfl)))
        (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
    intro hcW1
    have hW1 : (sh.verts[i.toNat]'hiVL).w = 1 := by
      have := congrArg BitVec.toInt (vkPoly_ne_false hcW1)
      rw [vkPoly_bv64_ofInt_toInt vwI, show (1 : BitVec 64).toInt = 1 from rfl] at this; exact this
    apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + i * 32#64) = _; rw [hVBase]; exact lvx)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro _; exact hQ 6#64 (Or.inr (Or.inr (Or.inr rfl)))
        (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
    intro hcXOk
    have hXOk := bsp_coord_span_le vxI (by
      have h := vkPoly_ugt_false hcXOk
      rw [show (524288 : BitVec 64).toNat = 524288 from rfl] at h
      exact Nat.le_of_not_lt h)
    apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + i * 32#64 + 8#64) = _
                               rw [hVBase]; exact lvy)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro _; exact hQ 6#64 (Or.inr (Or.inr (Or.inr rfl)))
        (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
    intro hcYOk
    have hYOk := bsp_coord_span_le vyI (by
      have h := vkPoly_ugt_false hcYOk
      rw [show (524288 : BitVec 64).toNat = 524288 from rfl] at h
      exact Nat.le_of_not_lt h)
    apply vkPoly_wp_load64 lvP; apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (vPtr + i * 32#64 + 16#64) = _
                               rw [hVBase]; exact lvz)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro _; exact hQ 6#64 (Or.inr (Or.inr (Or.inr rfl)))
        (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
    intro hcZOk
    have hZOk := bsp_coord_span_le vzI (by
      have h := vkPoly_ugt_false hcZOk
      rw [show (524288 : BitVec 64).toNat = 524288 from rfl] at h
      exact Nat.le_of_not_lt h)
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply ihV (i + 1, ()) m (bsp_inc_dec hiLt (by omega))
    dsimp only
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    refine ⟨rfl, bsp_inc_le hiLt (by omega), fun k hk hlt1 => ?_⟩
    rw [hInc] at hlt1
    by_cases hlt : k < i.toNat
    · exact hGridPrev k hk hlt
    · have hEq : k = i.toNat := by omega
      subst hEq; exact ⟨hW1, hXOk.1, hXOk.2, hYOk.1, hYOk.2, hZOk.1, hZOk.2⟩
  intro hcIGe
  dsimp only [Arg.val] at hcIGe
  have hiEq : i.toNat = sh.hdr.nVerts := by
    have := vkPoly_ult_false hcIGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hAllGrid : ∀ (k : Nat) (hk : k < sh.verts.length), (sh.verts[k]'hk).IsIntGrid :=
    fun k hk => hGridPrev k hk (by omega)
  -- Loop 2: verify every face is planar & test convexity
  floop_inv
    (inv := fun (isConv, f, ()) ml =>
      m = ml ∧ f.toNat ≤ sh.hdr.nFaces ∧ (isConv = 0#64 ∨ isConv = 1#64) ∧
      (∀ (k : Nat) (hk : k < sh.faces.length), k < f.toNat →
        (sh.surfs.getD (sh.faces[k]'hk).surfId default).kind = vkPolySurfPlane) ∧
      (∀ k, k < f.toNat →
        let fc := sh.faces.getD k default
        let pl := (sh.surfs.getD fc.surfId default).toPlane3D
        ∀ lk, lk < fc.nLoops →
          let lp := sh.loops.getD (fc.firstLoop + lk) default
          ∀ hk, hk < lp.nHes →
            evalPlaneInt (sh.verts.getD (sh.hes.getD (lp.firstHe + hk) default).v0 default).toPt3Int
              pl = 0) ∧
      (isConv = 0#64 → ¬ VkPolyShellConvex sh))
    (μ := fun (_, f, ()) => sh.hdr.nFaces - f.toNat)
  · fjump
    exact ⟨rfl, Nat.zero_le _, Or.inr rfl,
      fun _ _ hk => False.elim (Nat.not_lt_zero _ hk),
      fun _ hk => False.elim (Nat.not_lt_zero _ hk),
      fun h => by cases h⟩
  rename_i ihF hfLe hConv01 hKindsPrev hPlanPrev hNotConv
  constructor
  · intro hcFLt
    dsimp only [Arg.val] at hcFLt
    have hfLt : f.toNat < sh.hdr.nFaces := by
      have := vkPoly_ult_true hcFLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have hfFL : f.toNat < sh.faces.length := by omega
    have ⟨sid64, _, _, _, lsid, _, _, _⟩ := hFRo f.toNat hfFL
    have hSidLt : (sh.faces[f.toNat]'hfFL).surfId < sh.surfs.length := by
      have := (hFaceWf f.toNat hfFL).1; omega
    have ⟨sk64, p0I, p1I, p2I, p3I, oriI, _, _, lsk, lp0, lp1, lp2, lp3, lori, _, _⟩ :=
      hSRo _ hSidLt
    have hSBase : sPtr + BitVec.ofNat 64 (sh.faces[f.toNat]'hfFL).surfId * 64#64 =
        sPtr + BitVec.ofNat 64 (64 * (sh.faces[f.toNat]'hfFL).surfId) := by
      rw [vkPoly_bv64_mul_stride sPtr _ 64 (by decide), vkPoly_bv64_ofNat_toNat sid64]
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lsP
    apply bsp_add_vi; dsimp only; apply vkPoly_wp_load64 lfP
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (fPtr + f * 32#64) = _
                               rw [vkPoly_bv64_mul_stride fPtr f 32 (by decide)]; exact lsid)
    apply bsp_mul_vi; dsimp only; apply bsp_add_vv; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (sPtr + _ * 64#64) = _; rw [hSBase]; exact lsk)
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro _; exact hQ 4#64 (Or.inr (Or.inr (Or.inl rfl)))
        (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
    intro hcKindPl
    have hKind : (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).kind = vkPolySurfPlane :=
      (vkPoly_bv64_nat_eq_iff sk64 (by decide)).mp (vkPoly_ne_false hcKindPl)
    have ⟨_, hBddNeg, hBddPos⟩ := bsp_surf_plane_bdd hShWf hSidLt hKind
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (sPtr + _ * 64#64 + 8#64) = _; rw [hSBase]; exact lp0)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (sPtr + _ * 64#64 + 16#64) = _; rw [hSBase]; exact lp1)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (sPtr + _ * 64#64 + 24#64) = _; rw [hSBase]; exact lp2)
    apply bsp_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (sPtr + _ * 64#64 + 32#64) = _; rw [hSBase]; exact lp3)
    apply wp_join_group (ts := [i64, i64, i64, i64])
      (P := fun (pa, pb, pc, pd, ()) ml' => m = ml' ∧
        (⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ : Plane3D) =
          (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).toPlane3D ∧
        Plane3D.Bounded ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩)
    · rintro _Jpl ⟨pa, pb, pc, pd, ⟨⟩⟩ ml' ⟨rfl, hPlEq, hPlB⟩
      simp only [Blocks.get]
      apply wp_call_of_spec; apply hMask; dsimp only [vals, Arg.val]
      refine ⟨hdrPtr, sh, caps, hRoSave, hShWf, hAllGrid, hfFL, hPlB, fun msk _ hMsk0 => ?_⟩
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro _; exact hQ 6#64 (Or.inr (Or.inr (Or.inr rfl)))
          (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
      intro hcMskZ
      have hFacePlan := hMsk0.mp (vkPoly_ne_false hcMskZ)
      have hInc := vkPoly_bv64_add1_toNat (x := f) (by omega)
      apply wp_join_group (ts := [i64])
        (P := fun (ic', ()) ml2 => m = ml2 ∧ (ic' = 0#64 ∨ ic' = 1#64) ∧
          (ic' = 0#64 → ¬ VkPolyShellConvex sh))
      · rintro _Jic ⟨ic', ⟨⟩⟩ ml2 ⟨rfl, hic01, hicNC⟩
        simp only [Blocks.get]; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply ihF (ic', f + 1, ()) m (bsp_inc_dec hfLt (by omega))
        dsimp only
        refine ⟨rfl, bsp_inc_le hfLt (by omega), hic01, fun k hk hlt1 => ?_,
          fun k hlt1 => ?_, hicNC⟩
        · rw [hInc] at hlt1
          by_cases hlt : k < f.toNat
          · exact hKindsPrev k hk hlt
          · have hEq : k = f.toNat := by omega
            subst hEq; rw [vkPoly_getD_eq sh.surfs hSidLt]; exact hKind
        · rw [hInc] at hlt1
          by_cases hlt : k < f.toNat
          · exact hPlanPrev k hlt
          · have hEq : k = f.toNat := by omega
            subst hEq
            have hSF : (sh.surfs.getD (sh.faces.getD f.toNat default).surfId default).toPlane3D =
                ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ := by
              rw [vkPoly_getD_eq sh.faces hfFL, vkPoly_getD_eq sh.surfs hSidLt, hPlEq]
            rw [hSF]; exact hFacePlan
      · intro Jic hJic
        apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply bsp_jnz_e (fun _ => by
          dsimp only [wp]; exact hJic (isConv, ()) m ⟨rfl, hConv01, hNotConv⟩)
        intro _
        floop_inv
          (inv := fun (ic2, vi, ()) ml2 =>
            m = ml2 ∧ vi.toNat ≤ sh.hdr.nVerts ∧ (ic2 = 0#64 ∨ ic2 = 1#64) ∧
            (ic2 = 0#64 → ¬ VkPolyShellConvex sh))
          (μ := fun (_, vi, ()) => sh.hdr.nVerts - vi.toNat)
        · fjump; exact ⟨rfl, Nat.zero_le _, hConv01, hNotConv⟩
        rename_i ihVi hviLe hic201 hic2NC
        constructor
        · intro hcViLt
          dsimp only [Arg.val] at hcViLt
          have hviLt : vi.toNat < sh.hdr.nVerts := by
            have := vkPoly_ult_true hcViLt
            rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
          have hviVL : vi.toNat < sh.verts.length := by omega
          have ⟨_, _, _, _, lvx, lvy, lvz, _⟩ := hVRo vi.toNat hviVL
          have hVBase : vPtr + vi * 32#64 = vPtr + BitVec.ofNat 64 (32 * vi.toNat) :=
            vkPoly_bv64_mul_stride vPtr vi 32 (by decide)
          have hEvEq := bsp_evalPlane_bv64 (hAllGrid vi.toNat hviVL) hPlB
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          intro Jc ⟨hJc, _⟩
          refine ⟨_, lvP,
            _, by change loadVal m i64 (vPtr + vi * 32#64) = _; rw [hVBase]; exact lvx,
            _, lvP,
            _, by change loadVal m i64 (vPtr + vi * 32#64 + 8#64) = _; rw [hVBase]; exact lvy,
            _, lvP,
            _, by change loadVal m i64 (vPtr + vi * 32#64 + 16#64) = _; rw [hVBase]; exact lvz,
            ⟨fun hcGt => hJc _ m ?_, fun _ => hJc _ m ?_⟩⟩
          · have hGt : 0 < evalPlaneInt (sh.verts[vi.toNat]'hviVL).toPt3Int
                ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩ := by
              have := vkPoly_sgt_true hcGt
              rw [show (0 : BitVec 64).toInt = 0 from rfl, hEvEq] at this; exact this
            have hNC : ¬ VkPolyShellConvex sh := fun hC => by
              have hLe := hC f.toNat hfFL vi.toNat hviVL
              rw [vkPoly_getD_eq sh.verts hviVL, vkPoly_getD_eq sh.faces hfFL,
                vkPoly_getD_eq sh.surfs hSidLt, ← hPlEq] at hLe
              omega
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            exact ihVi (0#64, vi + 1, ()) m (bsp_inc_dec hviLt (by omega))
              ⟨rfl, bsp_inc_le hviLt (by omega), Or.inl rfl, fun _ => hNC⟩
          · dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            exact ihVi (ic2, vi + 1, ()) m (bsp_inc_dec hviLt (by omega))
              ⟨rfl, bsp_inc_le hviLt (by omega), hic201, hic2NC⟩
        intro _
        exact hJic _ m ⟨rfl, hic201, hic2NC⟩
    · intro Jpl hJpl
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      refine ⟨_, by change loadVal m i64 (sPtr + _ * 64#64 + 40#64) = _; rw [hSBase]; exact lori,
        ⟨?_, ?_⟩⟩
      · intro hcNeg
        have hNeg : (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).orient < 0 := by
          have := vkPoly_slt_true hcNeg
          rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at this
          exact this
        have hB := hBddNeg hNeg
        have hSub : ∀ v : Int, -(2 ^ 56 : Int) ≤ v → v ≤ 2 ^ 56 →
            ((0 : BitVec 64) - BitVec.ofInt 64 v).toInt = -v := fun v h1 h2 => by
          rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl,
            vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩, Int.bmod_eq_of_le (by omega) (by omega)]
          omega
        rcases hB with ⟨a1, a2, b1, b2, c1, c2, d1, d2, hNz⟩
        unfold bsp3dCoordBound at a1 a2 b1 b2 c1 c2
        unfold bsp3dPlaneDBound at d1 d2
        dsimp only at a1 a2 b1 b2 c1 c2 d1 d2
        apply hJpl _ m ⟨rfl, ?_, ?_⟩
        · dsimp only [Arg.val]
          rw [hSub _ (by omega) (by omega), hSub _ (by omega) (by omega),
            hSub _ (by omega) (by omega), hSub _ (by omega) (by omega)]
          unfold VkPolySurfModel.toPlane3D; simp [hNeg]
        · dsimp only [Arg.val]
          rw [hSub _ (by omega) (by omega), hSub _ (by omega) (by omega),
            hSub _ (by omega) (by omega), hSub _ (by omega) (by omega)]
          exact ⟨a1, a2, b1, b2, c1, c2, d1, d2, hNz⟩
      · intro hcPos
        have hPos : 0 ≤ (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).orient := by
          have := vkPoly_slt_false hcPos
          rw [vkPoly_bv64_ofInt_toInt oriI, show (0 : BitVec 64).toInt = 0 from rfl] at this
          exact this
        apply hJpl _ m ⟨rfl, ?_, ?_⟩
        · dsimp only [Arg.val]
          rw [vkPoly_bv64_ofInt_toInt p0I, vkPoly_bv64_ofInt_toInt p1I,
            vkPoly_bv64_ofInt_toInt p2I, vkPoly_bv64_ofInt_toInt p3I]
          unfold VkPolySurfModel.toPlane3D
          simp only [show ¬ (sh.surfs[(sh.faces[f.toNat]'hfFL).surfId]'hSidLt).orient < 0 by omega,
            ↓reduceIte]
        · dsimp only [Arg.val]
          rw [vkPoly_bv64_ofInt_toInt p0I, vkPoly_bv64_ofInt_toInt p1I,
            vkPoly_bv64_ofInt_toInt p2I, vkPoly_bv64_ofInt_toInt p3I]
          exact hBddPos hPos
  intro hcFGe
  dsimp only [Arg.val] at hcFGe
  have hfEq : f.toNat = sh.hdr.nFaces := by
    have := vkPoly_ult_false hcFGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  exact hQ isConv (by rcases hConv01 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
    (fun _ => ⟨⟨hShWf, hNsh1, hAllGrid, fun k hk => hKindsPrev k hk (by omega)⟩,
      fun k hk => hPlanPrev k (by omega)⟩)
    hNotConv

#assert_std3 brep_vk_bsp_check_planar_wp

end LeanQbe.T.Examples.BRep.Proofs
