/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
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
# FrameCalc V2.10 Function `6` (`brep_vkcad3d_classify_csg_q`) WP Proof (100% Tier-1)
  (`BRep/Proofs/VKernelCad3DCsgWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols).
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
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. CSG Model, BitVec Select, & Slab WP Helpers -/

private theorem vkCad3d_eval_csg_aux_append (surfs : List VkabSurfModel)
    (pt : VkCad3dRatPt3Model) (xs ys : List VkabCsgNodeModel) (acc : List Int) :
    vkCad3dEvalCsgAuxQ surfs pt (xs ++ ys) acc =
      vkCad3dEvalCsgAuxQ surfs pt ys (vkCad3dEvalCsgAuxQ surfs pt xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append, vkCad3dEvalCsgAuxQ, ih]

private theorem vkCad3d_eval_csg_aux_len (surfs : List VkabSurfModel)
    (pt : VkCad3dRatPt3Model) (xs : List VkabCsgNodeModel) (acc : List Int) :
    (vkCad3dEvalCsgAuxQ surfs pt xs acc).length = acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [vkCad3dEvalCsgAuxQ]
  | cons x rest ih =>
    simp only [vkCad3dEvalCsgAuxQ, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem vkCad3d_eval_csg_step_range (surfs : List VkabSurfModel)
    (pt : VkCad3dRatPt3Model) (acc : List Int) (nd : VkabCsgNodeModel)
    (hAcc : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1) :
    -1 ≤ vkCad3dEvalCsgNodeStepQ surfs pt acc nd ∧
    vkCad3dEvalCsgNodeStepQ surfs pt acc nd ≤ 1 := by
  have hGet : ∀ k : Nat, -1 ≤ acc.getD k 1 ∧ acc.getD k 1 ≤ 1 := fun k => by
    simp only [List.getD]
    by_cases hk : k < acc.length
    · rw [List.getElem?_eq_getElem hk]; exact hAcc _ (List.getElem_mem hk)
    · rw [List.getElem?_eq_none (by omega)]; dsimp only [Option.getD]; omega
  unfold vkCad3dEvalCsgNodeStepQ
  by_cases h0 : nd.op = vkabCsgLeaf
  · simp only [h0, ↓reduceIte]
    have hBase : -1 ≤ vkCad3dSurfEvalSignQ (surfs.getD nd.leftIdx default)
        pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx ∧
        vkCad3dSurfEvalSignQ (surfs.getD nd.leftIdx default)
        pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx ≤ 1 := by
      unfold vkCad3dSurfEvalSignQ vkCad3dIntSign
      by_cases hi : nd.rightIdx = 0 <;> simp only [hi, ↓reduceIte] <;>
        (split <;> (try split) <;> omega)
    by_cases hs : nd.hasSlab = 0
    · simp only [hs, ↓reduceIte]; exact hBase
    · simp only [hs, ↓reduceIte]; split <;> (try split) <;> (try split) <;> omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : nd.op = vkabCsgUnion
    · simp only [h1, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
      split <;> omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : nd.op = vkabCsgInter
      · simp only [h2, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
        split <;> omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : nd.op = vkabCsgDiff
        · simp only [h3, ↓reduceIte]; have := hGet nd.leftIdx; have := hGet nd.rightIdx
          split <;> omega
        · simp only [h3, ↓reduceIte]; have := hGet nd.leftIdx; omega

private theorem vkCad3d_eval_csg_aux_range (surfs : List VkabSurfModel)
    (pt : VkCad3dRatPt3Model) (xs : List VkabCsgNodeModel) (acc : List Int)
    (hAcc : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1) :
    ∀ v ∈ vkCad3dEvalCsgAuxQ surfs pt xs acc, -1 ≤ v ∧ v ≤ 1 := by
  induction xs generalizing acc with
  | nil => exact hAcc
  | cons x rest ih =>
    apply ih; intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hAcc v h1
    · rw [List.mem_singleton.mp h2]; exact vkCad3d_eval_csg_step_range surfs pt acc x hAcc

private theorem vkCad3d_eval_csg_take_succ (surfs : List VkabSurfModel)
    (pt : VkCad3dRatPt3Model) (nodes : List VkabCsgNodeModel) (i : Nat) (hi : i < nodes.length) :
    vkCad3dEvalCsgAuxQ surfs pt (nodes.take (i + 1)) [] =
      vkCad3dEvalCsgAuxQ surfs pt (nodes.take i) [] ++
        [vkCad3dEvalCsgNodeStepQ surfs pt
          (vkCad3dEvalCsgAuxQ surfs pt (nodes.take i) []) (nodes[i]'hi)] := by
  rw [List.take_succ_eq_append_getElem hi, vkCad3d_eval_csg_aux_append]; rfl

private theorem vkCad3d_surfRoAt_of_eq {P : Mem 64 → Prop} {m mR : Mem 64}
    {p : BitVec 64} {s : VkabSurfModel}
    (hm : (P ⋆ Eq mR) m) (hS : VkCad3dSurfRoAt p s mR) : VkCad3dSurfRoAt p s m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  rcases hS with ⟨hIn, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩
  exact ⟨hIn, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6,
    loadVal_frame hEq l7, loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10,
    loadVal_frame hEq l11, loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14,
    loadVal_frame hEq l15, loadVal_frame hEq l16⟩

private theorem vkCad3d_csg_node_loads {nPtr : BitVec 64} {nodes : List VkabCsgNodeModel}
    {i : BitVec 64} {P : Mem 64 → Prop} {mR ml : Mem 64} (hiLt : i.toNat < nodes.length)
    (hNA : ∀ (k : Nat) (hk : k < nodes.length),
      VkCad3dCsgNodeRoAt (nPtr + BitVec.ofNat 64 (64 * k)) (nodes[k]'hk) mR)
    (hm : (P ⋆ Eq mR) ml) :
    let nd := nodes[i.toNat]'hiLt
    let p := nPtr + i * 64#64
    nd.op < 2 ^ 64 ∧ nd.leftIdx < 2 ^ 64 ∧ nd.rightIdx < 2 ^ 64 ∧ nd.hasSlab < 2 ^ 64 ∧
    vkCad3dInI64 nd.zLo ∧ vkCad3dInI64 nd.zHi ∧
    loadVal ml i64 p = some (BitVec.ofNat 64 nd.op) ∧
    loadVal ml i64 (p + 8#64) = some (BitVec.ofNat 64 nd.leftIdx) ∧
    loadVal ml i64 (p + 16#64) = some (BitVec.ofNat 64 nd.rightIdx) ∧
    loadVal ml i64 (p + 24#64) = some (BitVec.ofNat 64 nd.hasSlab) ∧
    loadVal ml i64 (p + 32#64) = some (BitVec.ofInt 64 nd.zLo) ∧
    loadVal ml i64 (p + 40#64) = some (BitVec.ofInt 64 nd.zHi) := by
  have hEq : (Eq mR ⋆ P) ml := by fperm hm
  rcases hNA i.toNat hiLt with ⟨a1, a2, a3, a4, a5, a6, l0, l1, l2, l3, l4, l5⟩
  have hAddr := vkCad3d_bv64_mul_off nPtr i 64
  rw [← hAddr] at l0 l1 l2 l3 l4 l5
  exact ⟨a1, a2, a3, a4, a5, a6, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5⟩

private theorem vkCad3d_csg_getD_eq {xs : List Int} {k : Nat} (hk : k < xs.length) :
    xs.getD k 1 = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

private theorem vkCad3d_csg_surf_getD_eq {xs : List VkabSurfModel} {k : Nat} (hk : k < xs.length) :
    xs.getD k default = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

private theorem vkCad3d_csg_leaf_sign_range (s : VkabSurfModel) (px py pz : Int) (q inw : Nat) :
    -1 ≤ vkCad3dSurfEvalSignQ s px py pz q inw ∧ vkCad3dSurfEvalSignQ s px py pz q inw ≤ 1 := by
  unfold vkCad3dSurfEvalSignQ vkCad3dIntSign
  by_cases hi0 : inw = 0 <;> simp only [hi0, ↓reduceIte] <;> (split <;> (try split) <;> omega)

private theorem vkCad3d_csg_range_inI64 {v : Int} (h : -1 ≤ v ∧ v ≤ 1) : vkCad3dInI64 v := by
  unfold vkCad3dInI64; omega

private theorem vkCad3d_csg_mod64 {n : Nat} (h : n < 2 ^ 64) : n % 2 ^ 64 = n :=
  Nat.mod_eq_of_lt h

private theorem vkCad3d_csg_slt_select_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a b : Int} (ha : vkCad3dInI64 a) (hb : vkCad3dInI64 b)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (body (BitVec.ofInt 64 (if a < b then a else b), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b), ()) }
          fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 a), ()))
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 b), ())))) m := by
  apply wp_join_group (ts := [i64])
    (P := fun (r, ()) ml => m = ml ∧ r = BitVec.ofInt 64 (if a < b then a else b))
  · rintro _J ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  · intro _J _hJ
    sym =>
    fsteps_nogrp
    · ftactic => exact ⟨rfl, by simp only [(vkCad3d_bv64_slt_iff ha hb).mp hc, ↓reduceIte]⟩
    · ftactic => exact ⟨rfl, by simp only [vkCad3d_bv64_slt_false ha hb hc, ↓reduceIte]⟩

private theorem vkCad3d_csg_sgt_select_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a b : Int} (ha : vkCad3dInI64 a) (hb : vkCad3dInI64 b)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (body (BitVec.ofInt 64 (if b < a then a else b), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b), ()) }
          fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 a), ()))
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 b), ())))) m := by
  apply wp_join_group (ts := [i64])
    (P := fun (r, ()) ml => m = ml ∧ r = BitVec.ofInt 64 (if b < a then a else b))
  · rintro _J ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  · intro _J _hJ
    sym =>
    fsteps_nogrp
    · ftactic => exact ⟨rfl, by simp only [(vkCad3d_bv64_slt_iff hb ha).mp hc, ↓reduceIte]⟩
    · ftactic => exact ⟨rfl, by simp only [vkCad3d_bv64_slt_false hb ha hc, ↓reduceIte]⟩

private theorem vkCad3d_csg_slab_if_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {lzV qzLo qzHi : Int} (hLzI : vkCad3dInI64 lzV)
    (hzloI : vkCad3dInI64 qzLo) (hzhiI : vkCad3dInI64 qzHi)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont :
      let slabS : Int :=
        if lzV < qzLo ∨ qzHi < lzV then 1
        else if lzV = qzLo ∨ lzV = qzHi then 0 else -1
      wp Γ Q X (body (BitVec.ofInt 64 slabS, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 lzV), Arg.var (BitVec.ofInt 64 qzLo), ()) }
          fun c1 =>
          Expr.jnz (Arg.var c1.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                         args := (Arg.var (BitVec.ofInt 64 lzV),
                                  Arg.var (BitVec.ofInt 64 qzHi), ()) }
             fun c2 =>
             Expr.jnz (Arg.var c2.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
               (Expr.group (sig := [[i64]])
                 (fun _ => Blocks.cons (fun s3 => Expr.jump Js.fst (Arg.var s3.fst, ())) Blocks.nil)
                 (fun Js3 =>
                   Expr.let_ { sig := [i64, i64],
                               code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                               args := (Arg.var (BitVec.ofInt 64 lzV),
                                        Arg.var (BitVec.ofInt 64 qzLo),
                                        ()) } fun c3 =>
                   Expr.jnz (Arg.var c3.fst) (Expr.jump Js3.fst (Arg.imm 0, ()))
                     (Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var (BitVec.ofInt 64 lzV),
                                           Arg.var (BitVec.ofInt 64 qzHi), ()) } fun c4 =>
                      Expr.jnz (Arg.var c4.fst) (Expr.jump Js3.fst (Arg.imm 0, ()))
                        (Expr.jump Js3.fst (Arg.var ((0 : BitVec 64) - 1), ())))))))) m := by
  let slabS : Int :=
    if lzV < qzLo ∨ qzHi < lzV then 1 else if lzV = qzLo ∨ lzV = qzHi then 0 else -1
  apply wp_join_group (ts := [i64]) (P := fun (ss, ()) ml => m = ml ∧ ss = BitVec.ofInt 64 slabS)
  · rintro _Js ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  · intro _Js _hJs
    sym =>
    fsteps_nogrp
    · ftactic =>
        have h1l : lzV < qzLo := (vkCad3d_bv64_slt_iff hLzI hzloI).mp hc
        exact ⟨rfl, by dsimp only [slabS]; simp only [Or.inl h1l, ↓reduceIte]; rfl⟩
    · ftactic =>
        have h2l : qzHi < lzV := (vkCad3d_bv64_slt_iff hzhiI hLzI).mp hc
        exact ⟨rfl, by dsimp only [slabS]; simp only [Or.inr h2l, ↓reduceIte]; rfl⟩
    ftactic =>
    rename_i hN1
    have hNo : ¬ (lzV < qzLo ∨ qzHi < lzV) := by
      have := vkCad3d_bv64_slt_false hLzI hzloI hN1; have := vkCad3d_bv64_slt_false hzhiI hLzI hc
      omega
    apply wp_join_group (ts := [i64]) (P := fun (s3, ()) ml => m = ml ∧ s3 = BitVec.ofInt 64 slabS)
    · rintro _Js3 ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
    · intro _Js3 _hJs3
      sym =>
      fsteps_nogrp
      · ftactic =>
          have he1 : lzV = qzLo := (vkCad3d_bv64_ofInt_eq_iff hLzI hzloI).mp hc
          exact ⟨rfl, by dsimp only [slabS]; simp only [hNo, Or.inl he1, ↓reduceIte]; rfl⟩
      · ftactic =>
          have he2 : lzV = qzHi := (vkCad3d_bv64_ofInt_eq_iff hLzI hzhiI).mp hc
          exact ⟨rfl, by dsimp only [slabS]; simp only [hNo, Or.inr he2, ↓reduceIte]; rfl⟩
      ftactic =>
      rename_i hNe1
      have hNe : ¬ (lzV = qzLo ∨ lzV = qzHi) := fun h => by
        rcases h with h | h
        · exact hNe1 ((vkCad3d_bv64_ofInt_eq_iff hLzI hzloI).mpr h)
        · exact hc ((vkCad3d_bv64_ofInt_eq_iff hLzI hzhiI).mpr h)
      exact ⟨rfl, by dsimp only [slabS]; simp only [hNo, hNe, ↓reduceIte]; rfl⟩

/-! ## 2. Factored Node-Step & Finish Helpers -/

private theorem vkCad3d_csg_binop_facts {surfs : List VkabSurfModel} {pt : VkCad3dRatPt3Model}
    {acc : List Int} {nd : VkabCsgNodeModel} {i : Nat}
    (hLen : acc.length = i) (hL : nd.leftIdx < i) (hR : nd.rightIdx < i) :
    (nd.op = vkabCsgUnion →
      VkCad3dCsgNodeValid surfs.length i nd ∧
      vkCad3dEvalCsgNodeStepQ surfs pt acc nd =
        if acc[nd.rightIdx]'(by omega) < acc[nd.leftIdx]'(by omega)
        then acc[nd.rightIdx]'(by omega) else acc[nd.leftIdx]'(by omega)) ∧
    (nd.op = vkabCsgInter →
      VkCad3dCsgNodeValid surfs.length i nd ∧
      vkCad3dEvalCsgNodeStepQ surfs pt acc nd =
        if acc[nd.leftIdx]'(by omega) < acc[nd.rightIdx]'(by omega)
        then acc[nd.rightIdx]'(by omega) else acc[nd.leftIdx]'(by omega)) ∧
    (nd.op = vkabCsgDiff →
      VkCad3dCsgNodeValid surfs.length i nd ∧
      vkCad3dEvalCsgNodeStepQ surfs pt acc nd =
        if acc[nd.leftIdx]'(by omega) < -(acc[nd.rightIdx]'(by omega))
        then -(acc[nd.rightIdx]'(by omega)) else acc[nd.leftIdx]'(by omega)) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · unfold VkCad3dCsgNodeValid vkCad3dEvalCsgNodeStepQ
    simp only [h1, show vkabCsgUnion ≠ vkabCsgLeaf by decide, ↓reduceIte]
    rw [vkCad3d_csg_getD_eq (by omega : nd.leftIdx < acc.length),
      vkCad3d_csg_getD_eq (by omega : nd.rightIdx < acc.length)]
    exact ⟨⟨hL, hR⟩, rfl⟩
  · unfold VkCad3dCsgNodeValid vkCad3dEvalCsgNodeStepQ
    simp only [h2, show vkabCsgInter ≠ vkabCsgLeaf by decide,
      show vkabCsgInter ≠ vkabCsgUnion by decide, ↓reduceIte]
    rw [vkCad3d_csg_getD_eq (by omega : nd.leftIdx < acc.length),
      vkCad3d_csg_getD_eq (by omega : nd.rightIdx < acc.length)]
    exact ⟨⟨hL, hR⟩, rfl⟩
  · unfold VkCad3dCsgNodeValid vkCad3dEvalCsgNodeStepQ
    simp only [h3, show vkabCsgDiff ≠ vkabCsgLeaf by decide,
      show vkabCsgDiff ≠ vkabCsgUnion by decide,
      show vkabCsgDiff ≠ vkabCsgInter by decide, ↓reduceIte]
    rw [vkCad3d_csg_getD_eq (by omega : nd.leftIdx < acc.length),
      vkCad3d_csg_getD_eq (by omega : nd.rightIdx < acc.length)]
    exact ⟨⟨hL, hR⟩, rfl⟩

private theorem vkCad3d_csg_comp_facts {surfs : List VkabSurfModel} {pt : VkCad3dRatPt3Model}
    {acc : List Int} {nd : VkabCsgNodeModel} {i : Nat}
    (hLen : acc.length = i) (hL : nd.leftIdx < i) (hOp : nd.op = vkabCsgComp) :
    VkCad3dCsgNodeValid surfs.length i nd ∧
    vkCad3dEvalCsgNodeStepQ surfs pt acc nd = -(acc[nd.leftIdx]'(by omega)) := by
  unfold VkCad3dCsgNodeValid vkCad3dEvalCsgNodeStepQ
  simp only [hOp, show vkabCsgComp ≠ vkabCsgLeaf by decide,
    show vkabCsgComp ≠ vkabCsgUnion by decide, show vkabCsgComp ≠ vkabCsgInter by decide,
    show vkabCsgComp ≠ vkabCsgDiff by decide, or_self, ↓reduceIte]
  rw [vkCad3d_csg_getD_eq (by omega : nd.leftIdx < acc.length)]; exact ⟨hL, rfl⟩

private theorem vkCad3d_csg_bad_binop {ns i : Nat} {nd : VkabCsgNodeModel}
    (hOp : nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨ nd.op = vkabCsgDiff)
    (hBad : i ≤ nd.leftIdx ∨ i ≤ nd.rightIdx) : ¬ VkCad3dCsgNodeValid ns i nd := by
  unfold VkCad3dCsgNodeValid
  have hNe0 : nd.op ≠ vkabCsgLeaf := by
    unfold vkabCsgLeaf vkabCsgUnion vkabCsgInter vkabCsgDiff at *; omega
  simp only [hNe0, hOp, ↓reduceIte]; omega

private theorem vkCad3d_csg_bad_comp {ns i : Nat} {nd : VkabCsgNodeModel}
    (hOp : nd.op = vkabCsgComp) (hBad : i ≤ nd.leftIdx) : ¬ VkCad3dCsgNodeValid ns i nd := by
  unfold VkCad3dCsgNodeValid
  simp only [hOp, show vkabCsgComp ≠ vkabCsgLeaf by decide,
    show vkabCsgComp ≠ vkabCsgUnion by decide, show vkabCsgComp ≠ vkabCsgInter by decide,
    show vkabCsgComp ≠ vkabCsgDiff by decide, or_self, ↓reduceIte]; omega

private theorem vkCad3d_csg_slab_inI64 {q : Nat} {z : Int}
    (_hq : q ≤ vkCad3dMaxQ) (hz : vkCad3dInSlab z) : vkCad3dInI64 ((q : Int) * z) := by
  unfold vkCad3dInSlab vkCad3dSlabBound vkCad3dInI64 vkCad3dMaxQ at *
  have := vkCad3d_surf_prod_bound (a := (q : Int)) (A := 4) (b := z) (B := 1125899906842624)
    (by omega) hz
  omega

private theorem vkCad3d_csg_leaf_slab_facts {sol : VkabSolidDescModel} {pt : VkCad3dRatPt3Model}
    {i : Nat} {hiLt : i < sol.nodes.length}
    (hOp0 : (sol.nodes[i]'hiLt).op = vkabCsgLeaf)
    (hlLt : (sol.nodes[i]'hiLt).leftIdx < sol.surfs.length)
    (hrLe : (sol.nodes[i]'hiLt).rightIdx ≤ 1)
    (hsl1 : (sol.nodes[i]'hiLt).hasSlab = 1)
    (hZloB : vkCad3dInSlab (sol.nodes[i]'hiLt).zLo)
    (hZhiB : vkCad3dInSlab (sol.nodes[i]'hiLt).zHi)
    (hzLt : (sol.nodes[i]'hiLt).zLo < (sol.nodes[i]'hiLt).zHi)
    (hSv : VkabSurfValid (sol.surfs[(sol.nodes[i]'hiLt).leftIdx]'hlLt))
    (hPt : vkCad3dRatPt3Valid pt) (hpxR : vkCad3dInI64 pt.xQ)
    (hpyR : vkCad3dInI64 pt.yQ) (hpzR : vkCad3dInI64 pt.zQ) (acc : List Int) :
    let nd := sol.nodes[i]'hiLt
    let sf := sol.surfs[nd.leftIdx]'hlLt
    let lzV : Int := (vkCad3dSurfLocalQ sf pt.xQ pt.yQ pt.zQ pt.q).2.2
    let baseV := vkCad3dSurfEvalSignQ sf pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx
    let qzlo : Int := (pt.q : Int) * nd.zLo
    let qzhi : Int := (pt.q : Int) * nd.zHi
    let slabS : Int :=
      if lzV < qzlo ∨ qzhi < lzV then 1 else if lzV = qzlo ∨ lzV = qzhi then 0 else -1
    vkCad3dInI64 lzV ∧ vkCad3dInI64 qzlo ∧ vkCad3dInI64 qzhi ∧
    vkCad3dInI64 baseV ∧ vkCad3dInI64 slabS ∧
    ((BitVec.ofInt 64 pt.xQ - BitVec.ofNat 64 pt.q * BitVec.ofInt 64 sf.cx) *
        BitVec.ofInt 64 sf.wx +
     (BitVec.ofInt 64 pt.yQ - BitVec.ofNat 64 pt.q * BitVec.ofInt 64 sf.cy) *
        BitVec.ofInt 64 sf.wy +
     (BitVec.ofInt 64 pt.zQ - BitVec.ofNat 64 pt.q * BitVec.ofInt 64 sf.cz) *
        BitVec.ofInt 64 sf.wz =
     BitVec.ofInt 64 lzV) ∧
    (BitVec.ofNat 64 pt.q * BitVec.ofInt 64 nd.zLo = BitVec.ofInt 64 qzlo) ∧
    (BitVec.ofNat 64 pt.q * BitVec.ofInt 64 nd.zHi = BitVec.ofInt 64 qzhi) ∧
    vkCad3dEvalCsgNodeStepQ sol.surfs pt acc nd = (if baseV < slabS then slabS else baseV) ∧
    VkCad3dCsgNodeValid sol.surfs.length i nd ∧
    (nd.op = vkabCsgLeaf → VkabSurfValid (sol.surfs.getD nd.leftIdx default)) := by
  dsimp only
  have hLzR := (vkCad3d_surf_local_q_bounds hSv ⟨hPt.1, hPt.2.1⟩ hPt.2.2.1 hPt.2.2.2.1
    hPt.2.2.2.2).2.2.2.2.2.1
  have hq64 : pt.q < 2 ^ 64 := by have := hPt.2.1; unfold vkCad3dMaxQ at this; omega
  have hqN := vkCad3d_bv64_ofNat_toNat hq64
  have hLzBv := vkCad3d_bv64_local_dot_q (BitVec.ofInt 64 pt.xQ) (BitVec.ofInt 64 pt.yQ)
    (BitVec.ofInt 64 pt.zQ) (BitVec.ofNat 64 pt.q)
    (sol.surfs[(sol.nodes[i]'hiLt).leftIdx]'hlLt).cx
    (sol.surfs[(sol.nodes[i]'hiLt).leftIdx]'hlLt).cy
    (sol.surfs[(sol.nodes[i]'hiLt).leftIdx]'hlLt).cz
    (sol.surfs[(sol.nodes[i]'hiLt).leftIdx]'hlLt).wx
    (sol.surfs[(sol.nodes[i]'hiLt).leftIdx]'hlLt).wy
    (sol.surfs[(sol.nodes[i]'hiLt).leftIdx]'hlLt).wz
      (by rw [hqN]; have := hPt.2.1; unfold vkCad3dMaxQ at this; omega)
  rw [hqN, vkCad3d_bv64_ofInt_toInt hpxR, vkCad3d_bv64_ofInt_toInt hpyR,
    vkCad3d_bv64_ofInt_toInt hpzR] at hLzBv
  have hqCast : BitVec.ofNat 64 pt.q = BitVec.ofInt 64 (pt.q : Int) := rfl
  refine ⟨by unfold vkCad3dSurfLocalQ vkCad3dInI64 at *; dsimp only; omega,
    vkCad3d_csg_slab_inI64 hPt.2.1 hZloB, vkCad3d_csg_slab_inI64 hPt.2.1 hZhiB,
    vkCad3d_csg_range_inI64 (vkCad3d_csg_leaf_sign_range _ pt.xQ pt.yQ pt.zQ pt.q _),
    by unfold vkCad3dInI64; split <;> (try split) <;> omega, hLzBv,
    by rw [hqCast, vkCad3d_bv64_ofInt_mul], by rw [hqCast, vkCad3d_bv64_ofInt_mul],
    ?_, ?_, fun _ => by rw [vkCad3d_csg_surf_getD_eq hlLt]; exact hSv⟩
  · unfold vkCad3dEvalCsgNodeStepQ
    simp only [hOp0, hsl1, ↓reduceIte, vkCad3d_csg_surf_getD_eq hlLt]; rfl
  · unfold VkCad3dCsgNodeValid; simp only [hOp0, hsl1, ↓reduceIte]
    exact ⟨hlLt, hrLe, by omega, fun _ => ⟨hZloB, hZhiB, hzLt⟩⟩

private theorem vkCad3d_csg_eval_q_shift_ok {x : BitVec 64} {q : Nat}
    (hq : q ≤ vkCad3dMaxQ)
    (h : ¬ ((16384 : BitVec 64).toNat * (q % 2 ^ 64) % 2 ^ 64 * (2 : BitVec 64).toNat % 2 ^ 64 <
      (x.toNat + (16384 : BitVec 64).toNat * (q % 2 ^ 64)) % 2 ^ 64)) :
    vkCad3dInScaledQ q x.toInt := by
  have h1 : (BitVec.ofNat 64 q).toNat = q % 2 ^ 64 := BitVec.toNat_ofNat q 64
  have h2 := vkCad3d_eval_q_shift_ok (x := x) (qBv := BitVec.ofNat 64 q)
    (by rw [h1, Nat.mod_eq_of_lt (by unfold vkCad3dMaxQ at hq; omega)]; exact hq)
    (by rw [h1]; exact h)
  rwa [h1, Nat.mod_eq_of_lt (by unfold vkCad3dMaxQ at hq; omega)] at h2

private theorem vkCad3d_csg_eval_q_shift_fail {x : BitVec 64} {q : Nat}
    (hq : q ≤ vkCad3dMaxQ)
    (h : (16384 : BitVec 64).toNat * (q % 2 ^ 64) % 2 ^ 64 * (2 : BitVec 64).toNat % 2 ^ 64 <
      (x.toNat + (16384 : BitVec 64).toNat * (q % 2 ^ 64)) % 2 ^ 64) :
    ¬ vkCad3dInScaledQ q x.toInt := by
  have h1 : (BitVec.ofNat 64 q).toNat = q % 2 ^ 64 := BitVec.toNat_ofNat q 64
  have h2 := vkCad3d_eval_q_shift_fail (x := x) (qBv := BitVec.ofNat 64 q)
    (by rw [h1, Nat.mod_eq_of_lt (by unfold vkCad3dMaxQ at hq; omega)]; exact hq)
    (by rw [h1]; exact h)
  rwa [h1, Nat.mod_eq_of_lt (by unfold vkCad3dMaxQ at hq; omega)] at h2

private theorem vkCad3d_csg_finish_wp {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {ml mR : Mem 64} {scrPtr outPtr : BitVec 64} {sol : VkabSolidDescModel}
    {pt : VkCad3dRatPt3Model} {R : Mem 64 → Prop} {scrCapBv : BitVec 64}
    (hNnPos : 0 < sol.nodes.length) (hNnMax : sol.nodes.length ≤ vkabMaxNodes)
    (hSolOk : VkCad3dSolidDescValid sol) (hPtOk : vkCad3dRatPt3Valid pt)
    (hCapOk : sol.nodes.length ≤ scrCapBv.toNat) (hRm : R mR)
    (hMemL : (array64 scrPtr ((vkCad3dEvalCsgAuxQ sol.surfs pt sol.nodes []).map
        (BitVec.ofInt 64)) ⋆
      VkCad3dWord64Slots (scrPtr + BitVec.ofNat 64 (8 * sol.nodes.length))
        (scrCapBv.toNat - sol.nodes.length) ⋆ VkCad3dWord64Slots outPtr 1 ⋆ Eq mR) ml)
    (hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
      (rc = 1#64 ↔ VkCad3dSolidDescValid sol ∧ vkCad3dRatPt3Valid pt ∧
        sol.nodes.length ≤ scrCapBv.toNat) →
      (rc = 1#64 → (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆
        cell64 outPtr (BitVec.ofInt 64 (vkCad3dClassifyCsgQ sol pt)) ⋆ R) m') →
      (rc ≠ 1#64 → (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆
        VkCad3dWord64Slots outPtr 1 ⋆ R) m') → Q (rc, ()) m')) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                   args := (Arg.var (BitVec.ofNat 64 sol.nodes.length), Arg.imm 1, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p1.fst, Arg.imm 8, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var scrPtr, Arg.var p2.fst, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) fun fin =>
       Expr.store (t := i64) (Arg.var fin) (Arg.var outPtr) (Expr.ret (Arg.imm 1, ()))) ml := by
  let acc := vkCad3dEvalCsgAuxQ sol.surfs pt sol.nodes []
  have hAccLen : acc.length = sol.nodes.length := by
    dsimp only [acc]; rw [vkCad3d_eval_csg_aux_len, List.length_nil, Nat.zero_add]
  have hLast : sol.nodes.length - 1 < acc.length := by omega
  have hNnN := vkCad3d_bv64_ofNat_toNat
    (by unfold vkabMaxNodes at hNnMax; omega : sol.nodes.length < 2 ^ 64)
  have lFin := vkCad3d_array64_load (i := sol.nodes.length - 1)
    (by rw [List.length_map]; exact hLast) (fperm% hMemL : (array64 scrPtr _ ⋆ _) ml)
  have hFinAddr : scrPtr + (BitVec.ofNat 64 sol.nodes.length - 1#64) * 8#64 =
      scrPtr + BitVec.ofNat 64 (8 * (sol.nodes.length - 1)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hsub : (BitVec.ofNat 64 sol.nodes.length - 1#64).toNat = sol.nodes.length - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hNnN]; exact hNnPos)), hNnN]; rfl
    rw [BitVec.toNat_mul, hsub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mul_comm]
  have hClsEq : acc[sol.nodes.length - 1]'hLast = vkCad3dClassifyCsgQ sol pt := by
    unfold vkCad3dClassifyCsgQ; exact (vkCad3d_csg_getD_eq hLast).symm
  rw [← hFinAddr, List.getElem_map, hClsEq] at lFin
  have hJoin := vkCad3d_word64Slots_join (ws := acc.map (BitVec.ofInt 64))
    (rem := scrCapBv.toNat - sol.nodes.length) (by rw [List.length_map, hAccLen]; fperm hMemL)
  rw [List.length_map, hAccLen,
    show sol.nodes.length + (scrCapBv.toNat - sol.nodes.length) = scrCapBv.toNat by omega] at hJoin
  obtain ⟨stOut, hmOut⟩ := vkCad3d_word64Slots_one_store
    (BitVec.ofInt 64 (vkCad3dClassifyCsgQ sol pt))
    (fperm% hJoin : (VkCad3dWord64Slots outPtr 1 ⋆ _) ml)
  have hmR := vkCad3d_sep_eq_weaken (fperm% hmOut :
    ((VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆
      cell64 outPtr (BitVec.ofInt 64 (vkCad3dClassifyCsgQ sol pt))) ⋆ Eq mR) _) hRm
  clear hMemL hJoin hRm hAccLen hNnN hFinAddr hClsEq
  sym =>
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lFin
  fsteps_nogrp; ftactic => apply vkCad3d_wp_store64 stOut
  fsteps_nogrp; ftactic =>
  exact hHold.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hSolOk, hPtOk, hCapOk⟩, fun _ => rfl⟩
    (fun _ => by fperm hmR) (fun h => absurd rfl h)

/-! ## 3. Function `6`: `vkCad3d_classify_csg_q_wp` -/

private theorem vkCad3d_csg_mk_fail {sol : VkabSolidDescModel} {pt : VkCad3dRatPt3Model}
    {scrPtr outPtr : BitVec 64} {scrCapBv : BitVec 64} {R : Mem 64 → Prop} {mR : Mem 64}
    {Q : Post [i64]} (hRm : R mR) (hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
      (rc = 1#64 ↔ VkCad3dSolidDescValid sol ∧ vkCad3dRatPt3Valid pt ∧
        sol.nodes.length ≤ scrCapBv.toNat) →
      (rc = 1#64 → (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆
        cell64 outPtr (BitVec.ofInt 64 (vkCad3dClassifyCsgQ sol pt)) ⋆ R) m') →
      (rc ≠ 1#64 → (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆
        VkCad3dWord64Slots outPtr 1 ⋆ R) m') → Q (rc, ()) m')) :
    ∀ {rc : BitVec 64} {m' : Mem 64}, (rc = 3#64 ∨ rc = 5#64) →
      ¬ (VkCad3dSolidDescValid sol ∧ vkCad3dRatPt3Valid pt ∧ sol.nodes.length ≤ scrCapBv.toNat) →
      (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆ VkCad3dWord64Slots outPtr 1 ⋆ Eq mR) m' →
      Q (rc, ()) m' := fun {rc m'} hrc hN hm' =>
  have hNe : rc ≠ 1#64 := by rcases hrc with rfl | rfl <;> decide
  have hW := vkCad3d_sep_eq_weaken (fperm% hm' :
    ((VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆ VkCad3dWord64Slots outPtr 1) ⋆ Eq mR) m') hRm
  hHold.val rc m' (Or.inr hrc) ⟨fun h => absurd h hNe, fun h => absurd h hN⟩
    (fun h => absurd h hNe) (fun _ => by fperm hW)

private theorem vkCad3d_csg_load_acc {scrPtr : BitVec 64} {acc : List Int} {n k : Nat}
    {P : Mem 64 → Prop} {ml : Mem 64} (hLen : acc.length = n) (hk : k < n) (hk64 : k < 2 ^ 64)
    (hm : (array64 scrPtr (acc.map (BitVec.ofInt 64)) ⋆ P) ml) :
    loadVal ml i64 (scrPtr + BitVec.ofNat 64 k * 8) =
      some (BitVec.ofInt 64 (acc[k]'(by omega))) := by
  have lA := vkCad3d_array64_load (i := k) (by rw [List.length_map, hLen]; exact hk) hm
  rw [List.getElem_map] at lA
  have ha := vkCad3d_bv64_mul_off scrPtr (BitVec.ofNat 64 k) 8
  rw [vkCad3d_bv64_ofNat_toNat hk64] at ha
  change loadVal ml i64 (scrPtr + BitVec.ofNat 64 k * 8#64) = _; rw [ha]; exact lA

private theorem vkCad3d_csg_join_scr {scrPtr outPtr : BitVec 64} {acc : List Int}
    {i cap : Nat} {mR ml : Mem 64} (hLen : acc.length = i) (hiLe : i ≤ cap)
    (hmL : (array64 scrPtr (acc.map (BitVec.ofInt 64)) ⋆
      VkCad3dWord64Slots (scrPtr + BitVec.ofNat 64 (8 * i)) (cap - i) ⋆
      VkCad3dWord64Slots outPtr 1 ⋆ Eq mR) ml) :
    (VkCad3dWord64Slots scrPtr cap ⋆ VkCad3dWord64Slots outPtr 1 ⋆ Eq mR) ml := by
  have h1 := vkCad3d_word64Slots_join (ws := acc.map (BitVec.ofInt 64)) (rem := cap - i)
    (by rw [List.length_map, hLen]; fperm hmL)
  rw [List.length_map, hLen, show i + (cap - i) = cap by omega] at h1; fperm h1

private theorem vkCad3d_csg_nat_eq_iff {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 k ↔ a = k :=
  ⟨fun h => by have := congrArg BitVec.toNat h
               rw [vkCad3d_bv64_ofNat_toNat ha, vkCad3d_bv64_ofNat_toNat hk] at this; exact this,
   fun h => by rw [h]⟩

/-- 6. `brep_vkcad3d_classify_csg_q`: exact bottom-up CSG DAG sign `{-1, 0, +1}` at `pt`. -/
public theorem vkCad3d_classify_csg_q_wp (Γ : Env)
    (hEval : Γ.Has "brep_vkcad3d_eval_surf_sign_q" vkCad3dEvalSurfSignQSpec) :
    ∀ xs m Q X, vkCad3dClassifyCsgQSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_classify_csg_q.body xs m Q X := by
  dsimp [brep_vkcad3d_classify_csg_q, vkCad3dClassifyCsgQSpec]
  rintro ⟨solPtr, ptPtr, scrPtr, scrCapBv, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hSolNe, hPtNe, hScrNe, hOutNe, sol, pt, R, hMem, hRo, hQ⟩)
  · unfold Func.wp brep_vkcad3d_classify_csg_q_body
    rcases hNull with rfl | rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  dsimp only at hSolNe hPtNe hScrNe hOutNe hMem hRo hQ
  have hHold : VkCad3dHold _ := ⟨hQ⟩; clear hQ
  obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hMem :
    ((VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆ VkCad3dWord64Slots outPtr 1) ⋆ R) m)
  have hMemEq : (VkCad3dWord64Slots scrPtr scrCapBv.toNat ⋆
      VkCad3dWord64Slots outPtr 1 ⋆ Eq mR) m := by
    fperm (sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩)
  clear hMem mW huW hdjW hWm
  have hRoR := hRo mR emp (by fperm hRm); clear hRo
  rcases hRoR.1 with
    ⟨sPtr, nPtr, hsPNe, hnPNe, hNs56, hNn57, lsP, lNs, lnP, lNn, hSurfsR, hNodesR⟩
  rcases hRoR.2 with ⟨hpxR, hpyR, hpzR, hq64, lpx, lpy, lpz, lq⟩
  have hMfr := (fperm% hMemEq : (Eq mR ⋆ _) m)
  have lsPm := loadVal_frame hMfr lsP; have lNsm := loadVal_frame hMfr lNs
  have lnPm := loadVal_frame hMfr lnP; have lNnm := loadVal_frame hMfr lNn
  have lpxm := loadVal_frame hMfr lpx; have lpym := loadVal_frame hMfr lpy
  have lpzm := loadVal_frame hMfr lpz; have lqm := loadVal_frame hMfr lq
  clear hMfr lsP lNs lnP lNn lpx lpy lpz lq
  have hF3 : VkCad3dHold _ := ⟨fun m' => vkCad3d_csg_mk_fail hRm hHold (m' := m') (Or.inl rfl)⟩
  have hF5 : VkCad3dHold _ := ⟨fun m' => vkCad3d_csg_mk_fail hRm hHold (m' := m') (Or.inr rfl)⟩
  have hNsN := vkCad3d_bv64_ofNat_toNat (by omega : sol.surfs.length < 2 ^ 64)
  have hNnN := vkCad3d_bv64_ofNat_toNat (by omega : sol.nodes.length < 2 ^ 64)
  have hqN := vkCad3d_bv64_ofNat_toNat hq64
  unfold Func.wp brep_vkcad3d_classify_csg_q_body
  sym =>
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lNsm
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lNnm
  fsteps_nogrp
  · ftactic =>
      exact hF3.val m (fun h => by
        have h0 := congrArg BitVec.toNat hc; rw [hNsN] at h0
        change sol.surfs.length = 0 at h0; have := h.1.1; omega) hMemEq
  · ftactic =>
      rw [vkCad3d_csg_mod64 (by omega), show (16384 : BitVec 64).toNat = 16384 from rfl] at hc
      exact hF3.val m (fun h => by have := h.1.2.1; unfold vkabMaxCount at this; omega) hMemEq
  · ftactic =>
      exact hF3.val m (fun h => by
        have h0 := congrArg BitVec.toNat hc; rw [hNnN] at h0
        change sol.nodes.length = 0 at h0; have := h.1.2.2.1; omega) hMemEq
  · ftactic =>
      rw [vkCad3d_csg_mod64 (by omega), show (256 : BitVec 64).toNat = 256 from rfl] at hc
      exact hF3.val m (fun h => by have := h.1.2.2.2.1; unfold vkabMaxNodes at this; omega) hMemEq
  ftactic =>
  rename_i _ _ _ _ hNsNe0 hNsLe0 hNnNe0
  rw [vkCad3d_csg_mod64 (by omega), show (16384 : BitVec 64).toNat = 16384 from rfl] at hNsLe0
  rw [vkCad3d_csg_mod64 (by omega), show (256 : BitVec 64).toNat = 256 from rfl] at hc
  have hNsPos : 0 < sol.surfs.length := Nat.pos_of_ne_zero fun h0 => hNsNe0 (by rw [h0]; rfl)
  have hNsMax : sol.surfs.length ≤ vkabMaxCount := by unfold vkabMaxCount; omega
  have hNnPos : 0 < sol.nodes.length := Nat.pos_of_ne_zero fun h0 => hNnNe0 (by rw [h0]; rfl)
  have hNnMax : sol.nodes.length ≤ vkabMaxNodes := by unfold vkabMaxNodes; omega
  clear hNsNe0 hNsLe0 hNnNe0 hc hSolNe hScrNe hOutNe lNsm lNnm hNsN hNnN
  sym =>
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lsPm
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lnPm
  fsteps_nogrp
  · ftactic => exact hF5.val m (fun h => by have := h.2.2; omega) hMemEq
  ftactic =>
  rename_i _ _
  have hCapOk : sol.nodes.length ≤ scrCapBv.toNat := by omega
  clear hF5 hc
  sym =>
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lqm
  fsteps_nogrp
  · ftactic =>
      exact hF3.val m (fun h => by
        have h0 := congrArg BitVec.toNat hc; rw [hqN] at h0
        change pt.q = 0 at h0; have := h.2.1.1; omega) hMemEq
  · ftactic =>
      rw [vkCad3d_csg_mod64 hq64, show (4 : BitVec 64).toNat = 4 from rfl] at hc
      exact hF3.val m (fun h => by have := h.2.1.2.1; unfold vkCad3dMaxQ at this; omega) hMemEq
  ftactic =>
  rename_i hqNe0; rw [vkCad3d_csg_mod64 hq64, show (4 : BitVec 64).toNat = 4 from rfl] at hc
  have hqLo : 1 ≤ pt.q := Nat.pos_of_ne_zero fun h0 => hqNe0 (by rw [h0]; rfl)
  have hqHi : pt.q ≤ vkCad3dMaxQ := by unfold vkCad3dMaxQ; omega
  clear hqNe0 hc lqm
  sym =>
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lpxm
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lpym
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lpzm
  fsteps_nogrp
  · ftactic =>
      have hF := vkCad3d_csg_eval_q_shift_fail hqHi hc; rw [vkCad3d_bv64_ofInt_toInt hpxR] at hF
      exact hF3.val m (fun h => hF h.2.1.2.2.1) hMemEq
  · ftactic =>
      have hF := vkCad3d_csg_eval_q_shift_fail hqHi hc; rw [vkCad3d_bv64_ofInt_toInt hpyR] at hF
      exact hF3.val m (fun h => hF h.2.1.2.2.2.1) hMemEq
  · ftactic =>
      have hF := vkCad3d_csg_eval_q_shift_fail hqHi hc; rw [vkCad3d_bv64_ofInt_toInt hpzR] at hF
      exact hF3.val m (fun h => hF h.2.1.2.2.2.2) hMemEq
  ftactic =>
  rename_i hPxO hPyO
  have hPxB := vkCad3d_csg_eval_q_shift_ok hqHi hPxO; rw [vkCad3d_bv64_ofInt_toInt hpxR] at hPxB
  have hPyB := vkCad3d_csg_eval_q_shift_ok hqHi hPyO; rw [vkCad3d_bv64_ofInt_toInt hpyR] at hPyB
  have hPzB := vkCad3d_csg_eval_q_shift_ok hqHi hc; rw [vkCad3d_bv64_ofInt_toInt hpzR] at hPzB
  have hPtOk : vkCad3dRatPt3Valid pt := ⟨hqLo, hqHi, hPxB, hPyB, hPzB⟩
  clear hPxO hPyO hc lpxm lpym lpzm hPtNe hq64 hqLo hqHi hPxB hPyB hPzB
  sym =>
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lsPm
  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lnPm
  fsteps_nogrp
  ftactic =>
  clear lsPm lnPm hsPNe hnPNe
  floop_inv
    (inv := fun (i, ()) ml => i.toNat ≤ sol.nodes.length ∧
      let acc := vkCad3dEvalCsgAuxQ sol.surfs pt (sol.nodes.take i.toNat) []
      (array64 scrPtr (acc.map (BitVec.ofInt 64)) ⋆
       VkCad3dWord64Slots (scrPtr + BitVec.ofNat 64 (8 * i.toNat)) (scrCapBv.toNat - i.toNat) ⋆
       VkCad3dWord64Slots outPtr 1 ⋆ Eq mR) ml ∧
      ∀ (k : Nat) (hk : k < i.toNat) (hkL : k < sol.nodes.length),
        let nd := sol.nodes[k]'hkL
        VkCad3dCsgNodeValid sol.surfs.length k nd ∧
        (nd.op = vkabCsgLeaf → VkabSurfValid (sol.surfs.getD nd.leftIdx default)))
    (μ := fun (i, ()) => sol.nodes.length - i.toNat)
  · fjump
    refine ⟨Nat.zero_le _, ?_, fun _ hk _ => by simp at hk⟩
    have h0N : (0 : BitVec 64).toNat = 0 := rfl
    simp only [h0N, List.take_zero, vkCad3dEvalCsgAuxQ, List.map_nil, array64,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMemEq
  · rename_i i ml ih hiLe hmL hPrev
    sym =>
    fsteps_nogrp
    · ftactic =>
      have hiLt : i.toNat < sol.nodes.length := by omega
      have hi1 := vkCad3d_bv64_add1_toNat (x := i) (by omega)
      let acc := vkCad3dEvalCsgAuxQ sol.surfs pt (sol.nodes.take i.toNat) []
      let nd := sol.nodes[i.toNat]'hiLt; let stepV := vkCad3dEvalCsgNodeStepQ sol.surfs pt acc nd
      have hAccLen : acc.length = i.toNat := by
        dsimp only [acc]; rw [vkCad3d_eval_csg_aux_len, List.length_nil, Nat.zero_add,
          List.length_take_of_le (by omega)]
      have hAccRng : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1 :=
        vkCad3d_eval_csg_aux_range _ _ _ [] (fun _ h => by cases h)
      have hJoin := vkCad3d_csg_join_scr hAccLen (by omega) hmL
      obtain ⟨hOp64, hL64, hR64, hSl64, hzLoI, hzHiI, lOp, lL, lR, lSl, lZlo, lZhi⟩ :=
        vkCad3d_csg_node_loads hiLt hNodesR (fperm% hmL : (_ ⋆ Eq mR) ml)
      have hLN := vkCad3d_bv64_ofNat_toNat hL64; have hRN := vkCad3d_bv64_ofNat_toNat hR64
      have hSlN := vkCad3d_bv64_ofNat_toNat hSl64
      have hOpEq := fun k hk => vkCad3d_csg_nat_eq_iff hOp64 (k := k) hk
      have hLoadAcc := fun (k : Nat) (hk : k < i.toNat) =>
        vkCad3d_csg_load_acc (k := k) hAccLen hk (Nat.lt_trans hk i.isLt)
          (fperm% hmL : (array64 scrPtr _ ⋆ _) ml)
      sym =>
      fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lOp
      fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lL
      fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lR
      fsteps_nogrp; ftactic =>
      clear lOp lL lR
      let Pnd : Tup Val [i64] → Mem 64 → Prop := fun (r, ()) ml' =>
        ml = ml' ∧ r = BitVec.ofInt 64 stepV ∧ VkCad3dCsgNodeValid sol.surfs.length i.toNat nd ∧
        (nd.op = vkabCsgLeaf → VkabSurfValid (sol.surfs.getD nd.leftIdx default))
      apply wp_join_group (ts := [i64]) (P := Pnd)
      · rintro _Jr ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl, hNdV, hSfV⟩
        have hSt := vkCad3d_word64Slots_store_at (base := scrPtr)
          (ws := acc.map (BitVec.ofInt 64)) (rem := scrCapBv.toNat - i.toNat - 1)
          (BitVec.ofInt 64 stepV)
          (by rw [List.length_map, hAccLen,
                show scrCapBv.toNat - i.toNat - 1 + 1 = scrCapBv.toNat - i.toNat by omega]
              fperm hmL)
        rw [List.length_map, hAccLen, ← vkCad3d_bv64_mul_off scrPtr i 8] at hSt
        sym =>
        fsteps_nogrp; ftactic => apply vkCad3d_wp_store64 hSt.1
        fsteps_nogrp
        · ftactic => omega
        · ftactic =>
          refine ⟨by omega, ?_, fun k hk hkL => ?_⟩
          · rw [hi1, vkCad3d_eval_csg_take_succ sol.surfs pt sol.nodes i.toNat hiLt,
              List.map_append, List.map_singleton,
              show scrCapBv.toNat - (i.toNat + 1) = scrCapBv.toNat - i.toNat - 1 by omega]
            dsimp only [acc, stepV, nd] at hSt; exact (fperm% hSt.2)
          · by_cases hki : k = i.toNat
            · subst hki; exact ⟨hNdV, hSfV⟩
            · exact hPrev k (by omega) hkL
      · intro _Jr _hJr
        have hBadNd : VkCad3dHold (¬ VkCad3dCsgNodeValid sol.surfs.length i.toNat nd →
            Q (3#64, ()) ml) :=
          ⟨fun hN => hF3.val ml (fun h => hN (h.1.2.2.2.2 i.toNat hiLt).1) hJoin⟩
        have hF3' : VkCad3dHold (¬ VkCad3dSolidDescValid sol → Q (3#64, ()) ml) :=
          ⟨fun hN => hF3.val ml (fun h => hN h.1) hJoin⟩
        clear hMemEq hPrev ih hHold hCapOk hRm hNodesR hF3 hJoin
        sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i h0; have hOp0 : nd.op = vkabCsgLeaf := (hOpEq 0 (by decide)).mp h0
            rw [vkCad3d_csg_mod64 (by omega), vkCad3d_csg_mod64 hL64] at hc
            exact hBadNd.val (by simp [VkCad3dCsgNodeValid, hOp0]; dsimp only [nd]; omega)
        · ftactic =>
            rename_i h0 _; have hOp0 : nd.op = vkabCsgLeaf := (hOpEq 0 (by decide)).mp h0
            have h1 : (1 : BitVec 64).toNat = 1 := rfl; rw [vkCad3d_csg_mod64 hR64, h1] at hc
            exact hBadNd.val (by simp [VkCad3dCsgNodeValid, hOp0]; dsimp only [nd]; omega)
        · ftactic =>
            rename_i h0 hlOk; have hOp0 : nd.op = vkabCsgLeaf := (hOpEq 0 (by decide)).mp h0
            have h1 : (1 : BitVec 64).toNat = 1 := rfl
            rw [vkCad3d_csg_mod64 (by omega), vkCad3d_csg_mod64 hL64] at hlOk
            rw [vkCad3d_csg_mod64 hR64, h1] at hc
            have hlLt : nd.leftIdx < sol.surfs.length := by dsimp only [nd]; omega
            have hrLe : nd.rightIdx ≤ 1 := by dsimp only [nd]; omega
            obtain ⟨hSpNe, hSroR⟩ := hSurfsR nd.leftIdx hlLt
            have hSro := vkCad3d_surfRoAt_of_eq (fperm% hmL : (_ ⋆ Eq mR) ml) hSroR
            have hSaddr := vkCad3d_bv64_mul_off sPtr (BitVec.ofNat 64 nd.leftIdx) 128
            rw [hLN] at hSaddr; rw [← hSaddr] at hSro hSpNe
            clear h0 hlOk hc hLoadAcc hAccRng hAccLen hSurfsR hmL hSaddr hSroR
            apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, vkCad3dEvalSurfSignQSpec]
            refine Or.inr ⟨hSpNe, by rw [hqN]; exact hPtOk.1, by rw [hqN]; exact hPtOk.2.1,
              by rw [hRN]; exact hrLe, sol.surfs[nd.leftIdx]'hlLt, hSro, fun r hOkR hErrR => ?_⟩
            rw [hqN, hRN, vkCad3d_bv64_ofInt_toInt hpxR, vkCad3d_bv64_ofInt_toInt hpyR,
              vkCad3d_bv64_ofInt_toInt hpzR] at hOkR
            rw [hqN, vkCad3d_bv64_ofInt_toInt hpxR, vkCad3d_bv64_ofInt_toInt hpyR,
              vkCad3d_bv64_ofInt_toInt hpzR] at hErrR
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hNv : ¬ VkabSurfValid (sol.surfs[nd.leftIdx]'hlLt) := fun hv => by
                  have hrE := hOkR ⟨hv, hPtOk.2.2.1, hPtOk.2.2.2.1, hPtOk.2.2.2.2⟩; rw [hrE] at hc
                  have hRg := vkCad3d_csg_leaf_sign_range (sol.surfs[nd.leftIdx]'hlLt)
                    pt.xQ pt.yQ pt.zQ pt.q nd.rightIdx
                  have := congrArg BitVec.toInt hc
                  rw [vkCad3d_bv64_ofInt_toInt (vkCad3d_csg_range_inI64 hRg)] at this
                  have h2i : (2 : BitVec 64).toInt = 2 := rfl; rw [h2i] at this; omega
                exact hF3'.val fun h => hNv (by
                  have h2 := (h.2.2.2.2 i.toNat hiLt).2 hOp0
                  rw [vkCad3d_csg_surf_getD_eq hlLt] at h2; exact h2)
            ftactic =>
            have hSv : VkabSurfValid (sol.surfs[nd.leftIdx]'hlLt) :=
              Classical.byContradiction fun hNv => hc (hErrR fun h => hNv h.1)
            have hrEq := hOkR ⟨hSv, hPtOk.2.2.1, hPtOk.2.2.2.1, hPtOk.2.2.2.2⟩; subst hrEq
            clear hOkR hErrR hc hSpNe hF3'
            apply wp_join_group (ts := [i64]) (P := Pnd)
            · rintro _Jsl ⟨_, ⟨⟩⟩ _ h; sym => fsteps_nogrp
            · intro _Jsl _hJsl
              sym =>
              fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lSl
              fsteps_nogrp
              · ftactic =>
                  have hslNe : nd.hasSlab ≠ 0 := fun h0 => hc (by rw [h0]; rfl)
                  sym =>
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lSl
                  fsteps_nogrp
                  · ftactic =>
                      have h1b : (1 : BitVec 64).toNat = 1 := rfl
                      rw [vkCad3d_csg_mod64 hSl64, h1b] at hc
                      exact hBadNd.val (by simp [VkCad3dCsgNodeValid, hOp0]; dsimp only [nd]; omega)
                  ftactic =>
                  have h1b : (1 : BitVec 64).toNat = 1 := rfl
                  rw [vkCad3d_csg_mod64 hSl64, h1b] at hc
                  have hsl1 : nd.hasSlab = 1 := by dsimp only [nd] at hslNe ⊢; omega
                  sym =>
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lZlo
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lZhi
                  fsteps_nogrp
                  · ftactic =>
                      have hGe : nd.zHi ≤ nd.zLo := (vkCad3d_bv64_sle_iff hzHiI hzLoI).mp hc
                      exact hBadNd.val fun h1v => by
                        unfold VkCad3dCsgNodeValid at h1v; simp only [hOp0, ↓reduceIte] at h1v
                        have hZ : nd.zLo < nd.zHi := (h1v.2.2.2 hsl1).2.2
                        dsimp only [nd] at hGe hZ; omega
                  · ftactic =>
                      exact hBadNd.val fun h1v => by
                        unfold VkCad3dCsgNodeValid at h1v; simp only [hOp0, ↓reduceIte] at h1v
                        exact vkCad3d_bv64_shift_fail hzLoI (B := 1125899906842624) (by decide) hc
                          (h1v.2.2.2 hsl1).1
                  · ftactic =>
                      exact hBadNd.val fun h1v => by
                        unfold VkCad3dCsgNodeValid at h1v; simp only [hOp0, ↓reduceIte] at h1v
                        exact vkCad3d_bv64_shift_fail hzHiI (B := 1125899906842624) (by decide) hc
                          (h1v.2.2.2 hsl1).2.1
                  ftactic =>
                  rename_i hZltF hZloO
                  have hzLt : nd.zLo < nd.zHi := by
                    have hNle : ¬ nd.zHi ≤ nd.zLo := fun h => by
                      rw [(vkCad3d_bv64_sle_iff hzHiI hzLoI).mpr h] at hZltF; cases hZltF
                    dsimp only [nd] at hNle ⊢; omega
                  have hZloB := vkCad3d_bv64_shift_ok hzLoI (B := 1125899906842624)
                    (by decide) hZloO
                  have hZhiB := vkCad3d_bv64_shift_ok hzHiI (B := 1125899906842624) (by decide) hc
                  rcases hSro with ⟨_, _, _, _, lcx, lcy, lcz, _, _, _, _, _, _,
                    lwx, lwy, lwz, _, _⟩
                  obtain ⟨hLzI, hQzloI, hQzhiI, hBaseI, hSlabI, hLzEq, hQloEq, hQhiEq, hStV,
                    hNdOk, hLsOk⟩ := vkCad3d_csg_leaf_slab_facts hOp0 hlLt hrLe hsl1 hZloB hZhiB
                    hzLt hSv hPtOk hpxR hpyR hpzR acc
                  sym =>
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcx
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwx
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcy
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwy
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lcz
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 lwz
                  fsteps_nogrp; ftactic =>
                  rw [hLzEq, hQloEq, hQhiEq]; apply vkCad3d_csg_slab_if_wp hLzI hQzloI hQzhiI
                  apply vkCad3d_csg_sgt_select_wp hSlabI hBaseI; sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, by dsimp only [stepV]; rw [hStV], hNdOk, hLsOk⟩
              · ftactic =>
                  have hsl0 : nd.hasSlab = 0 := by
                    have := congrArg BitVec.toNat hc; rwa [hSlN] at this
                  refine ⟨rfl, ?_, ?_, fun _ => by rw [vkCad3d_csg_surf_getD_eq hlLt]; exact hSv⟩
                  · dsimp only [stepV]; unfold vkCad3dEvalCsgNodeStepQ
                    simp only [hOp0, hsl0, ↓reduceIte, vkCad3d_csg_surf_getD_eq hlLt]; rfl
                  · unfold VkCad3dCsgNodeValid; simp only [hOp0, hsl0, ↓reduceIte]
                    exact ⟨hlLt, hrLe, by omega, fun h => by omega⟩
        · ftactic =>
            have hN0 : nd.op ≠ vkabCsgLeaf := fun h => hc ((hOpEq 0 (by decide)).mpr h)
            clear hSurfsR hmL hEval lSl lZlo lZhi hzLoI hzHiI hSl64 hSlN hpxR hpyR hpzR hPtOk
              hF3' hc
            apply wp_join_group (ts := [i64]) (P := Pnd)
            · rintro _Je ⟨_, ⟨⟩⟩ _ h; sym => fsteps_nogrp
            · intro _Je _hJe
              sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i h1; rw [vkCad3d_csg_mod64 hL64] at hc
                  exact hBadNd.val (vkCad3d_csg_bad_binop (Or.inl ((hOpEq 1 (by decide)).mp h1))
                    (Or.inl (by dsimp only [nd]; omega)))
              · ftactic =>
                  rename_i h1 _; rw [vkCad3d_csg_mod64 hR64] at hc
                  exact hBadNd.val (vkCad3d_csg_bad_binop (Or.inl ((hOpEq 1 (by decide)).mp h1))
                    (Or.inr (by dsimp only [nd]; omega)))
              · ftactic =>
                  rename_i h1 hlOk; rw [vkCad3d_csg_mod64 hL64] at hlOk
                  rw [vkCad3d_csg_mod64 hR64] at hc
                  have hlI : nd.leftIdx < i.toNat := by dsimp only [nd]; omega
                  have hrI : nd.rightIdx < i.toNat := by dsimp only [nd]; omega
                  obtain ⟨hNdOk, hStV⟩ := (vkCad3d_csg_binop_facts (surfs := sol.surfs) (pt := pt)
                    hAccLen hlI hrI).1 ((hOpEq 1 (by decide)).mp h1)
                  have hSaI := vkCad3d_csg_range_inI64
                    (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hlI)))
                  have hSbI := vkCad3d_csg_range_inI64
                    (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hrI)))
                  sym =>
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 (hLoadAcc nd.leftIdx hlI)
                  fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 (hLoadAcc nd.rightIdx hrI)
                  fsteps_nogrp; ftactic =>
                    apply vkCad3d_csg_slt_select_wp hSbI hSaI; sym => fsteps_nogrp; ftactic =>
                    exact ⟨rfl, by dsimp only [stepV]; rw [hStV], hNdOk, fun h => absurd h hN0⟩
              · ftactic =>
                  have hN1 : nd.op ≠ vkabCsgUnion := fun h => hc ((hOpEq 1 (by decide)).mpr h)
                  clear hc; apply wp_join_group (ts := [i64]) (P := Pnd)
                  · rintro _Je2 ⟨_, ⟨⟩⟩ _ h; sym => fsteps_nogrp
                  · intro _Je2 _hJe2
                    sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i h2; rw [vkCad3d_csg_mod64 hL64] at hc
                        exact hBadNd.val (vkCad3d_csg_bad_binop
                          (Or.inr (Or.inl ((hOpEq 2 (by decide)).mp h2)))
                          (Or.inl (by dsimp only [nd]; omega)))
                    · ftactic =>
                        rename_i h2 _; rw [vkCad3d_csg_mod64 hR64] at hc
                        exact hBadNd.val (vkCad3d_csg_bad_binop
                          (Or.inr (Or.inl ((hOpEq 2 (by decide)).mp h2)))
                          (Or.inr (by dsimp only [nd]; omega)))
                    · ftactic =>
                        rename_i h2 hlOk; rw [vkCad3d_csg_mod64 hL64] at hlOk
                        rw [vkCad3d_csg_mod64 hR64] at hc
                        have hlI : nd.leftIdx < i.toNat := by dsimp only [nd]; omega
                        have hrI : nd.rightIdx < i.toNat := by dsimp only [nd]; omega
                        obtain ⟨hNdOk, hStV⟩ := (vkCad3d_csg_binop_facts (surfs := sol.surfs)
                          (pt := pt) hAccLen hlI hrI).2.1 ((hOpEq 2 (by decide)).mp h2)
                        have hSaI := vkCad3d_csg_range_inI64
                          (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hlI)))
                        have hSbI := vkCad3d_csg_range_inI64
                          (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hrI)))
                        sym =>
                        fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 (hLoadAcc nd.leftIdx hlI)
                        fsteps_nogrp; ftactic => apply vkCad3d_wp_load64 (hLoadAcc nd.rightIdx hrI)
                        fsteps_nogrp; ftactic =>
                          apply vkCad3d_csg_sgt_select_wp hSbI hSaI; sym => fsteps_nogrp; ftactic =>
                          exact ⟨rfl, by dsimp only [stepV]; rw [hStV],
                            hNdOk, fun h => absurd h hN0⟩
                    · ftactic =>
                        have hN2 : nd.op ≠ vkabCsgInter := fun h => hc ((hOpEq 2 (by decide)).mpr h)
                        clear hc; apply wp_join_group (ts := [i64]) (P := Pnd)
                        · rintro _Je3 ⟨_, ⟨⟩⟩ _ h; sym => fsteps_nogrp
                        · intro _Je3 _hJe3
                          sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i h3; rw [vkCad3d_csg_mod64 hL64] at hc
                              exact hBadNd.val (vkCad3d_csg_bad_binop
                                (Or.inr (Or.inr ((hOpEq 3 (by decide)).mp h3)))
                                (Or.inl (by dsimp only [nd]; omega)))
                          · ftactic =>
                              rename_i h3 _; rw [vkCad3d_csg_mod64 hR64] at hc
                              exact hBadNd.val (vkCad3d_csg_bad_binop
                                (Or.inr (Or.inr ((hOpEq 3 (by decide)).mp h3)))
                                (Or.inr (by dsimp only [nd]; omega)))
                          · ftactic =>
                              rename_i h3 hlOk; rw [vkCad3d_csg_mod64 hL64] at hlOk
                              rw [vkCad3d_csg_mod64 hR64] at hc
                              have hlI : nd.leftIdx < i.toNat := by dsimp only [nd]; omega
                              have hrI : nd.rightIdx < i.toNat := by dsimp only [nd]; omega
                              obtain ⟨hNdOk, hStV⟩ := (vkCad3d_csg_binop_facts (surfs := sol.surfs)
                                (pt := pt) hAccLen hlI hrI).2.2 ((hOpEq 3 (by decide)).mp h3)
                              have hSaI := vkCad3d_csg_range_inI64
                                (hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hlI)))
                              have hSbR := hAccRng _ (List.getElem_mem (by rw [hAccLen]; exact hrI))
                              have hNSbI :
                                  vkCad3dInI64 (-(acc[nd.rightIdx]'(by rw [hAccLen]; exact hrI))) :=
                                by unfold vkCad3dInI64; omega
                              sym =>
                              fsteps_nogrp
                              ftactic => apply vkCad3d_wp_load64 (hLoadAcc nd.leftIdx hlI)
                              fsteps_nogrp
                              ftactic => apply vkCad3d_wp_load64 (hLoadAcc nd.rightIdx hrI)
                              fsteps_nogrp; ftactic =>
                                rw [vkCad3d_bv64_neg_ofInt]
                                apply vkCad3d_csg_sgt_select_wp hNSbI hSaI
                                sym => fsteps_nogrp; ftactic =>
                                exact ⟨rfl, by dsimp only [stepV]; rw [hStV],
                                  hNdOk, fun h => absurd h hN0⟩
                          · ftactic =>
                              rename_i _ h4; rw [vkCad3d_csg_mod64 hL64] at hc
                              exact hBadNd.val (vkCad3d_csg_bad_comp ((hOpEq 4 (by decide)).mp h4)
                                (by dsimp only [nd]; omega))
                          · ftactic =>
                              rename_i _ h4; rw [vkCad3d_csg_mod64 hL64] at hc
                              have hlI : nd.leftIdx < i.toNat := by dsimp only [nd]; omega
                              obtain ⟨hNdOk, hStV⟩ := vkCad3d_csg_comp_facts (surfs := sol.surfs)
                                (pt := pt) hAccLen hlI ((hOpEq 4 (by decide)).mp h4)
                              sym =>
                              fsteps_nogrp
                              ftactic => apply vkCad3d_wp_load64 (hLoadAcc nd.leftIdx hlI)
                              fsteps_nogrp; ftactic =>
                                rw [vkCad3d_bv64_neg_ofInt]
                                exact ⟨rfl, by dsimp only [stepV]; rw [hStV],
                                  hNdOk, fun h => absurd h hN0⟩
                          · ftactic =>
                              rename_i h3
                              have hN3 : nd.op ≠ vkabCsgDiff :=
                                fun h => h3 ((hOpEq 3 (by decide)).mpr h)
                              have hN4 : nd.op ≠ vkabCsgComp :=
                                fun h => hc ((hOpEq 4 (by decide)).mpr h)
                              exact hBadNd.val (by
                                unfold VkCad3dCsgNodeValid
                                simp only [hN0, hN1, hN2, hN3, hN4, or_self, ↓reduceIte]; exact id)
    · ftactic =>
      have hiEq : i.toNat = sol.nodes.length := by omega
      rw [hiEq, List.take_length] at hmL
      exact vkCad3d_csg_finish_wp hNnPos hNnMax
        ⟨hNsPos, hNsMax, hNnPos, hNnMax, fun k hk => hPrev k (by omega) hk⟩
        hPtOk hCapOk hRm hmL hHold

#assert_std3 vkCad3d_classify_csg_q_wp

end LeanQbe.T.Examples.BRep.Proofs
