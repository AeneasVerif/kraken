/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolConicWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCurveWp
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
# FrameCalc V2.10 Layer 3 CSG & Face Selection WP Proofs (`11`, `13`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedBoolCsgWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `100%` `#assert_std3`) WP proofs for Fns `11` & `13`:
11. `vkcb_classify_csg_q_wp`
13. `vkcb_select_bool_faces_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. CSG Model & Scratch-Array Separation Helpers -/

private theorem vkcb_eval_csg_aux_append (surfs : List VkabSurfModel) (px py pz : Int) (q : Nat)
    (xs ys : List VkabCsgNodeModel) (acc : List Int) :
    vkcbEvalCsgAuxQ surfs px py pz q (xs ++ ys) acc =
      vkcbEvalCsgAuxQ surfs px py pz q ys (vkcbEvalCsgAuxQ surfs px py pz q xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih => simp only [List.cons_append, vkcbEvalCsgAuxQ, ih]

private theorem vkcb_eval_csg_aux_len (surfs : List VkabSurfModel) (px py pz : Int) (q : Nat)
    (xs : List VkabCsgNodeModel) (acc : List Int) :
    (vkcbEvalCsgAuxQ surfs px py pz q xs acc).length = acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [vkcbEvalCsgAuxQ]
  | cons x rest ih =>
    simp only [vkcbEvalCsgAuxQ, ih, List.length_append, List.length_cons, List.length_nil]; omega

private theorem vkcb_eval_csg_take_succ (surfs : List VkabSurfModel) (px py pz : Int) (q : Nat)
    (nodes : List VkabCsgNodeModel) (i : Nat) (hi : i < nodes.length) :
    vkcbEvalCsgAuxQ surfs px py pz q (nodes.take (i + 1)) [] =
      vkcbEvalCsgAuxQ surfs px py pz q (nodes.take i) [] ++
        [vkcbEvalCsgNodeStepQ surfs px py pz q
          (vkcbEvalCsgAuxQ surfs px py pz q (nodes.take i) []) (nodes[i]'hi)] := by
  rw [List.take_succ_eq_append_getElem hi, vkcb_eval_csg_aux_append]; rfl

private theorem vkcb_leaf_sign_range (s : VkabSurfModel) (px py pz : Int) (q inward : Nat) :
    -1 ≤ vkcbSurfEvalSignQ s px py pz q inward ∧
    vkcbSurfEvalSignQ s px py pz q inward ≤ 1 := by
  unfold vkcbSurfEvalSignQ vkcbIntSign
  by_cases hi : inward = 0 <;> simp only [hi, ↓reduceIte] <;> (split <;> (try split) <;> omega)

private theorem vkcb_eval_csg_step_range (surfs : List VkabSurfModel) (px py pz : Int) (q : Nat)
    (acc : List Int) (nd : VkabCsgNodeModel) (hAcc : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1) :
    -1 ≤ vkcbEvalCsgNodeStepQ surfs px py pz q acc nd ∧
    vkcbEvalCsgNodeStepQ surfs px py pz q acc nd ≤ 1 := by
  have hGet : ∀ k : Nat, -1 ≤ acc.getD k 1 ∧ acc.getD k 1 ≤ 1 := fun k => by
    simp only [List.getD]
    by_cases hk : k < acc.length
    · rw [List.getElem?_eq_getElem hk]; exact hAcc _ (List.getElem_mem hk)
    · rw [List.getElem?_eq_none (by omega)]; dsimp only [Option.getD]; omega
  unfold vkcbEvalCsgNodeStepQ
  by_cases h0 : nd.op = vkabCsgLeaf
  · simp only [h0, ↓reduceIte]
    have hBase := vkcb_leaf_sign_range (surfs.getD nd.leftIdx default) px py pz q nd.rightIdx
    by_cases hs : nd.hasSlab = 0
    · simp only [hs, ↓reduceIte]; exact hBase
    · simp only [hs, ↓reduceIte]; split <;> (try split) <;> (try split) <;> omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : nd.op = vkabCsgUnion
    · simp only [h1, ↓reduceIte]
      have := hGet nd.leftIdx; have := hGet nd.rightIdx; split <;> omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : nd.op = vkabCsgInter
      · simp only [h2, ↓reduceIte]
        have := hGet nd.leftIdx; have := hGet nd.rightIdx; split <;> omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : nd.op = vkabCsgDiff
        · simp only [h3, ↓reduceIte]
          have := hGet nd.leftIdx; have := hGet nd.rightIdx; split <;> omega
        · simp only [h3, ↓reduceIte]; have := hGet nd.leftIdx; omega

public theorem vkcb_eval_csg_aux_range (surfs : List VkabSurfModel) (px py pz : Int) (q : Nat)
    (xs : List VkabCsgNodeModel) (acc : List Int) (hAcc : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1) :
    ∀ v ∈ vkcbEvalCsgAuxQ surfs px py pz q xs acc, -1 ≤ v ∧ v ≤ 1 := by
  induction xs generalizing acc with
  | nil => exact hAcc
  | cons x rest ih =>
    apply ih; intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · exact hAcc v h1
    · rw [List.mem_singleton.mp h2]; exact vkcb_eval_csg_step_range surfs px py pz q acc x hAcc

public theorem vkcb_classify_csg_q_range (sol : VkabSolidDescModel) (px py pz : Int) (q : Nat) :
    -1 ≤ vkcbClassifyCsgQ sol px py pz q ∧ vkcbClassifyCsgQ sol px py pz q ≤ 1 := by
  unfold vkcbClassifyCsgQ
  have hAll := vkcb_eval_csg_aux_range sol.surfs px py pz q sol.nodes [] (fun _ h => by cases h)
  simp only [List.getD]
  by_cases hl :
      sol.nodes.length - 1 < (vkcbEvalCsgAuxQ sol.surfs px py pz q sol.nodes []).length
  · rw [List.getElem?_eq_getElem hl]; exact hAll _ (List.getElem_mem hl)
  · rw [List.getElem?_eq_none (by omega)]; dsimp [Option.getD]; omega

private theorem vkcb_i64Array_load {base : BitVec 64} {xs : List Int} {i : Nat}
    (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkcbI64ArrayAt base xs ⋆ R) m) :
    vkcbInI64 (xs[i]'hi) ∧
    loadVal m i64 (base + BitVec.ofNat 64 (8 * i)) = some (BitVec.ofInt 64 (xs[i]'hi)) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    calc xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
      _ = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  rw [hsp, vkcb_i64Array_append, List.length_take_of_le (by omega)] at hm
  simp only [VkcbI64ArrayAt] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨hIn, hC⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => vkcbInI64 (xs[i]'hi) ∧
        cell64 (base + BitVec.ofNat 64 (8 * i)) (BitVec.ofInt 64 (xs[i]'hi)) mx) ⋆ _) m)
  exact ⟨hIn, loadVal_cell64 (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hRest⟩)⟩

private theorem vkcb_csg_load_acc {bufPtr : BitVec 64} {acc : List Int} {idx : Nat}
    (hidx64 : idx < 2 ^ 64) (hLt : idx < acc.length) {R : Mem 64 → Prop} {ml : Mem 64}
    (hMl : (VkcbI64ArrayAt bufPtr acc ⋆ R) ml) :
    vkcbInI64 (acc[idx]'hLt) ∧
    loadVal ml i64 (bufPtr + BitVec.ofNat 64 idx * 8#64) =
      some (BitVec.ofInt 64 (acc[idx]'hLt)) := by
  have ⟨hIn, hL⟩ := vkcb_i64Array_load hLt hMl
  have hA := vkcb_bv64_mul_off bufPtr (BitVec.ofNat 64 idx) 8
  rw [vkcb_bv64_ofNat_toNat hidx64] at hA; rw [hA]; exact ⟨hIn, hL⟩

public theorem vkcb_i64Array_join_slots {base : BitVec 64} {xs : List Int} {rem : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkcbI64ArrayAt base xs ⋆
           VkcbWord64Slots (base + BitVec.ofNat 64 (8 * xs.length)) rem ⋆ R) m) :
    (VkcbWord64Slots base (xs.length + rem) ⋆ R) m := by
  rw [vkcb_word64Slots_append]
  have h1 := vkcb_word64Slots_of_i64Array (fperm% hm :
    (VkcbI64ArrayAt base xs ⋆
      (VkcbWord64Slots (base + BitVec.ofNat 64 (8 * xs.length)) rem ⋆ R)) m)
  fperm h1

private theorem vkcb_csg_slt_select_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a b : Int} (ha : vkcbInI64 a) (hb : vkcbInI64 b)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (body (BitVec.ofInt 64 (if a < b then a else b), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil)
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
      · ftactic => exact ⟨rfl, by simp only [(vkcb_bv64_slt_iff ha hb).mp hc, ↓reduceIte]⟩
      · ftactic => exact ⟨rfl, by simp only [vkcb_bv64_slt_false ha hb hc, ↓reduceIte]⟩

private theorem vkcb_csg_sgt_select_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a b : Int} (ha : vkcbInI64 a) (hb : vkcbInI64 b)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (body (BitVec.ofInt 64 (if a < b then b else a), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 a), Arg.var (BitVec.ofInt 64 b), ()) }
          fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 b), ()))
            (Expr.jump Js.fst (Arg.var (BitVec.ofInt 64 a), ())))) m := by
  apply wp_join_group (ts := [i64])
    (P := fun (r, ()) ml => m = ml ∧ r = BitVec.ofInt 64 (if a < b then b else a))
  · rintro _J ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  · intro _J _hJ
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, by simp only [(vkcb_bv64_slt_iff ha hb).mp hc, ↓reduceIte]⟩
      · ftactic => exact ⟨rfl, by simp only [vkcb_bv64_slt_false ha hb hc, ↓reduceIte]⟩

private theorem wp_while_nat {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {init : Tup (Arg Val) ts}
    (I : Tup Val ts → Mem 64 → Prop) (V : Tup Val ts → Mem 64 → Nat)
    (hInit : I (vals init) m)
    (hStep : ∀ (J : Cont ts) (xs : Tup Val ts) (ml : Mem 64), I xs ml →
      (∀ ys ml', I ys ml' ∧ V ys ml' < V xs ml → J ys ml') →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) ml) :
    wp Γ Q X (Expr.group (sig := [ts]) bodies (fun Js => Expr.jump Js.1 init)) m :=
  LeanQbe.T.FC.Ext.wp_loop_inv I V
    (fun _ hJ => hJ (vals init) m hInit)
    (fun J xs ml hi ih => hStep J xs ml hi fun ys ml' ⟨hi', hlt⟩ => ih ys ml' hlt hi')

private theorem vkcb_wp_passthru1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64]}
    {body : Tup Cont [[i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ())) Blocks.nil) body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

/-! ## 2. CSG Slab & Pure Node-Validation Helpers -/

private theorem vkcb_csg_slab_if_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ml : Mem 64} {J : Cont [i64]} {base lz qzlo qzhi : Int}
    (hBase : vkcbInI64 base) (hLz : vkcbInI64 lz) (hLo : vkcbInI64 qzlo) (hHi : vkcbInI64 qzhi)
    (hJ : J (BitVec.ofInt 64 (let s : Int := if lz < qzlo ∨ qzhi < lz then 1
        else if lz = qzlo ∨ lz = qzhi then 0 else -1
        if base < s then s else base), ()) ml) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun sl =>
          .group (sig := [[i64]])
            (fun _ => Blocks.cons (fun r => Expr.jump J (Arg.var r.1, ())) Blocks.nil)
            (fun Jm =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                          args := (Arg.var (BitVec.ofInt 64 base), Arg.var sl.1, ()) } fun cm =>
              Expr.jnz (Arg.var cm.1)
                (Expr.jump Jm.1 (Arg.var sl.1, ()))
                (Expr.jump Jm.1 (Arg.var (BitVec.ofInt 64 base), ())))) Blocks.nil)
        (fun Js =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var (BitVec.ofInt 64 lz), Arg.var (BitVec.ofInt 64 qzlo), ()) }
          fun c1 =>
          Expr.jnz (Arg.var c1.1) (Expr.jump Js.1 (Arg.imm 1, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                         args := (Arg.var (BitVec.ofInt 64 lz),
                           Arg.var (BitVec.ofInt 64 qzhi), ()) } fun c2 =>
              Expr.jnz (Arg.var c2.1) (Expr.jump Js.1 (Arg.imm 1, ()))
                (.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun p => Expr.jump Js.1 (Arg.var p.1, ())) Blocks.nil)
                  (fun Js2 =>
                    Expr.let_ { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                args := (Arg.var (BitVec.ofInt 64 lz),
                                  Arg.var (BitVec.ofInt 64 qzlo), ()) } fun c3 =>
                    Expr.jnz (Arg.var c3.1) (Expr.jump Js2.1 (Arg.imm 0, ()))
                      (Expr.let_ { sig := [i64, i64],
                                   code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                   args := (Arg.var (BitVec.ofInt 64 lz),
                                     Arg.var (BitVec.ofInt 64 qzhi), ()) } fun c4 =>
                        Expr.jnz (Arg.var c4.1) (Expr.jump Js2.1 (Arg.imm 0, ()))
                          (Expr.jump Js2.1 (Arg.var (0#64 - 1#64), ())))))))) ml := by
  let slabS : Int :=
    if lz < qzlo ∨ qzhi < lz then 1 else if lz = qzlo ∨ lz = qzhi then 0 else -1
  have hSlabIn : vkcbInI64 slabS := by
    dsimp [slabS]; unfold vkcbInI64; split <;> (try split) <;> omega
  apply wp_join_group (ts := [i64])
    (P := fun (slBv, ()) ml2 => ml2 = ml ∧ slBv = BitVec.ofInt 64 slabS)
  · rintro _Js ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact vkcb_csg_sgt_select_wp hBase hSlabIn hJ
  intro _Js _hJs
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt := (vkcb_bv64_slt_iff hLz hLo).mp hc
        exact ⟨rfl, by dsimp only [slabS]; simp only [hlt, true_or, ↓reduceIte]; rfl⟩
    · ftactic =>
        have hgt := (vkcb_bv64_slt_iff hHi hLz).mp hc
        exact ⟨rfl, by dsimp only [slabS]; simp only [hgt, or_true, ↓reduceIte]; rfl⟩
    ftactic =>
      rename_i hnl
      have hnl' := vkcb_bv64_slt_false hLz hLo hnl
      have hng' := vkcb_bv64_slt_false hHi hLz hc
      apply vkcb_wp_passthru1 _hJs; intro _Js2 _hJs2
      sym =>
        fsteps_nogrp
        · ftactic =>
            have heq := (vkcb_bv64_ofInt_eq_iff hLz hLo).mp hc
            refine ⟨rfl, ?_⟩; dsimp only [slabS]; simp only [hnl', hng', or_self, ↓reduceIte]
            simp only [heq, true_or, ↓reduceIte]; rfl
        · ftactic =>
            have heq := (vkcb_bv64_ofInt_eq_iff hLz hHi).mp hc
            refine ⟨rfl, ?_⟩; dsimp only [slabS]; simp only [hnl', hng', or_self, ↓reduceIte]
            simp only [heq, or_true, ↓reduceIte]; rfl
        · ftactic =>
            rename_i hne1
            have hne1' : lz ≠ qzlo := fun e => hne1 ((vkcb_bv64_ofInt_eq_iff hLz hLo).mpr e)
            have hne2' : lz ≠ qzhi := fun e => hc ((vkcb_bv64_ofInt_eq_iff hLz hHi).mpr e)
            refine ⟨rfl, ?_⟩; dsimp only [slabS]
            simp only [hnl', hng', hne1', hne2', or_self, ↓reduceIte]; rfl

private theorem vkcb_csg_op_eq {op k : Nat} (hop64 : op < 2 ^ 64)
    (hc : BitVec.ofNat 64 op = BitVec.ofNat 64 k) (hk64 : k < 2 ^ 64 := by decide) : op = k := by
  have := congrArg BitVec.toNat hc
  rw [vkcb_bv64_ofNat_toNat hop64, vkcb_bv64_ofNat_toNat hk64] at this; exact this

private theorem vkcb_csg_invalid_node_fail {sol : VkabSolidDescModel} {q i : Nat}
    (hi : i < sol.nodes.length) (hN : ¬ VkcbCsgNodeValid sol.surfs.length i (sol.nodes[i]'hi)) :
    ¬ VkcbSolidDescValidForQ sol q := fun h => hN (h.2.2.2.2 i hi).1

private theorem vkcb_csg_leaf_slab_bounds {s : VkabSurfModel} {nd : VkabCsgNodeModel}
    {px py pz : Int} {q : Nat}
    (hEvOk : VkcbSurfEvalQValid s px py pz q) (hq1 : 1 ≤ q) (hqMax : q ≤ 4096)
    (hzloR : vkcbInI64 nd.zLo) (hzhiR : vkcbInI64 nd.zHi)
    (hltBv : (BitVec.ofInt 64 nd.zHi).sle (BitVec.ofInt 64 nd.zLo) = false)
    (hloO : ¬ BitVec.toNat (536870912#64) <
      ((BitVec.ofInt 64 nd.zLo).toNat + BitVec.toNat (268435456#64)) % 2 ^ 64)
    (hhiO : ¬ BitVec.toNat (536870912#64) <
      ((BitVec.ofInt 64 nd.zHi).toNat + BitVec.toNat (268435456#64)) % 2 ^ 64) :
    nd.zLo < nd.zHi ∧ vkcbInSlab nd.zLo ∧ vkcbInSlab nd.zHi ∧
    vkcbInI64 ((px - (q : Int) * s.cx) * s.wx + (py - (q : Int) * s.cy) * s.wy +
      (pz - (q : Int) * s.cz) * s.wz) ∧
    vkcbInI64 ((q : Int) * nd.zLo) ∧ vkcbInI64 ((q : Int) * nd.zHi) := by
  have hZlt : nd.zLo < nd.zHi := by
    have hnsle : ¬ (BitVec.ofInt 64 nd.zHi).toInt ≤ (BitVec.ofInt 64 nd.zLo).toInt := fun hle => by
      have := BitVec.sle_iff_toInt_le.mpr hle; rw [hltBv] at this; cases this
    rw [vkcb_bv64_ofInt_toInt hzloR, vkcb_bv64_ofInt_toInt hzhiR] at hnsle; omega
  have hZloB : vkcbInSlab nd.zLo := vkcb_bv64_shift_ok hzloR (B := 268435456) (by decide) hloO
  have hZhiB : vkcbInSlab nd.zHi := vkcb_bv64_shift_ok hzhiR (B := 268435456) (by decide) hhiO
  have hBnds := vkcb_surf_local_q_bounds hEvOk
  have hLzIn : vkcbInI64 ((px - (q : Int) * s.cx) * s.wx + (py - (q : Int) * s.cy) * s.wy +
      (pz - (q : Int) * s.cz) * s.wz) := by unfold vkcbInI64; have := hBnds.2.2.2.2.2.1; omega
  have hQzloIn : vkcbInI64 ((q : Int) * nd.zLo) := by
    have := vkcb_surf_prod_bound (A := 4096) (B := 268435456) (a := (q : Int)) (b := nd.zLo)
      ⟨by omega, by omega⟩ hZloB
    unfold vkcbInI64; omega
  have hQzhiIn : vkcbInI64 ((q : Int) * nd.zHi) := by
    have := vkcb_surf_prod_bound (A := 4096) (B := 268435456) (a := (q : Int)) (b := nd.zHi)
      ⟨by omega, by omega⟩ hZhiB
    unfold vkcbInI64; omega
  exact ⟨hZlt, hZloB, hZhiB, hLzIn, hQzloIn, hQzhiIn⟩

private theorem vkcb_csg_binop_fail {ns i : Nat} {nd : VkabCsgNodeModel}
    (hop : nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨ nd.op = vkabCsgDiff)
    (hBad : ¬ (nd.leftIdx < i ∧ nd.rightIdx < i)) : ¬ VkcbCsgNodeValid ns i nd := by
  intro hV; unfold VkcbCsgNodeValid at hV
  rcases hop with h | h | h <;>
    simp [h, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter, vkabCsgDiff] at hV <;> omega

private theorem vkcb_csg_binop_ok {surfs : List VkabSurfModel} {px py pz : Int} {q i : Nat}
    {acc : List Int} {nd : VkabCsgNodeModel} (hAccLen : acc.length = i)
    (hL : nd.leftIdx < i) (hR : nd.rightIdx < i)
    (hOp : nd.op = vkabCsgUnion ∨ nd.op = vkabCsgInter ∨ nd.op = vkabCsgDiff) :
    VkcbCsgNodeValid surfs.length i nd ∧
    (nd.op = vkabCsgLeaf →
      let s := surfs.getD nd.leftIdx default
      VkabSurfValid s ∧ q * s.frameScale ≤ vkcbMaxQS) ∧
    (nd.op = vkabCsgUnion → vkcbEvalCsgNodeStepQ surfs px py pz q acc nd =
      if acc[nd.rightIdx]'(by omega) < acc[nd.leftIdx]'(by omega)
      then acc[nd.rightIdx]'(by omega) else acc[nd.leftIdx]'(by omega)) ∧
    (nd.op = vkabCsgInter → vkcbEvalCsgNodeStepQ surfs px py pz q acc nd =
      if acc[nd.leftIdx]'(by omega) < acc[nd.rightIdx]'(by omega)
      then acc[nd.rightIdx]'(by omega) else acc[nd.leftIdx]'(by omega)) ∧
    (nd.op = vkabCsgDiff → vkcbEvalCsgNodeStepQ surfs px py pz q acc nd =
      if acc[nd.leftIdx]'(by omega) < -(acc[nd.rightIdx]'(by omega))
      then -(acc[nd.rightIdx]'(by omega)) else acc[nd.leftIdx]'(by omega)) := by
  have hLL : nd.leftIdx < acc.length := by omega
  have hRL : nd.rightIdx < acc.length := by omega
  rcases hOp with h | h | h
  · refine ⟨by unfold VkcbCsgNodeValid; simp [h, vkabCsgLeaf, vkabCsgUnion, hL, hR],
      by simp [h, vkabCsgLeaf, vkabCsgUnion],
      fun _ => by unfold vkcbEvalCsgNodeStepQ; simp [h, vkabCsgLeaf, vkabCsgUnion, List.getD,
        List.getElem?_eq_getElem hLL, List.getElem?_eq_getElem hRL],
      by simp [h, vkabCsgUnion, vkabCsgInter], by simp [h, vkabCsgUnion, vkabCsgDiff]⟩
  · refine ⟨by unfold VkcbCsgNodeValid; simp [h, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter, hL, hR],
      by simp [h, vkabCsgLeaf, vkabCsgInter], by simp [h, vkabCsgUnion, vkabCsgInter],
      fun _ => by unfold vkcbEvalCsgNodeStepQ; simp [h, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter,
        List.getD, List.getElem?_eq_getElem hLL, List.getElem?_eq_getElem hRL],
      by simp [h, vkabCsgInter, vkabCsgDiff]⟩
  · refine ⟨by unfold VkcbCsgNodeValid; simp [h, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter,
        vkabCsgDiff, hL, hR], by simp [h, vkabCsgLeaf, vkabCsgDiff],
      by simp [h, vkabCsgUnion, vkabCsgDiff], by simp [h, vkabCsgInter, vkabCsgDiff],
      fun _ => by unfold vkcbEvalCsgNodeStepQ; simp [h, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter,
        vkabCsgDiff, List.getD, List.getElem?_eq_getElem hLL, List.getElem?_eq_getElem hRL]⟩

private theorem vkcb_csg_comp_ok {surfs : List VkabSurfModel} {px py pz : Int} {q i : Nat}
    {acc : List Int} {nd : VkabCsgNodeModel} (hAccLen : acc.length = i)
    (hL : nd.leftIdx < i) (hOp : nd.op = vkabCsgComp) :
    VkcbCsgNodeValid surfs.length i nd ∧
    (nd.op = vkabCsgLeaf →
      let s := surfs.getD nd.leftIdx default
      VkabSurfValid s ∧ q * s.frameScale ≤ vkcbMaxQS) ∧
    vkcbEvalCsgNodeStepQ surfs px py pz q acc nd = -(acc[nd.leftIdx]'(by omega)) := by
  have hLL : nd.leftIdx < acc.length := by omega
  refine ⟨by unfold VkcbCsgNodeValid; simp [hOp, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter,
      vkabCsgDiff, vkabCsgComp, hL], by simp [hOp, vkabCsgLeaf, vkabCsgComp],
    by unfold vkcbEvalCsgNodeStepQ; simp [hOp, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter,
      vkabCsgDiff, vkabCsgComp, List.getD, List.getElem?_eq_getElem hLL]⟩

private theorem vkcb_csg_leaf_bad {ns i : Nat} {nd : VkabCsgNodeModel} (h0 : nd.op = vkabCsgLeaf)
    (hBad : ¬ (nd.leftIdx < ns ∧ nd.rightIdx ≤ 1 ∧ nd.hasSlab ≤ 1 ∧
      (nd.hasSlab = 1 → vkcbInSlab nd.zLo ∧ vkcbInSlab nd.zHi ∧ nd.zLo < nd.zHi))) :
    ¬ VkcbCsgNodeValid ns i nd := by
  intro hV; unfold VkcbCsgNodeValid at hV; simp only [h0, ↓reduceIte] at hV; exact hBad hV

private theorem vkcb_csg_leaf_err_contra {sol : VkabSolidDescModel} {px py pz : Int} {q i : Nat}
    {rcE : BitVec 64} (hi : i < sol.nodes.length) (hop0 : (sol.nodes[i]'hi).op = vkabCsgLeaf)
    (hLLt : (sol.nodes[i]'hi).leftIdx < sol.surfs.length) (hRLe : (sol.nodes[i]'hi).rightIdx ≤ 1)
    (hr64 : (sol.nodes[i]'hi).rightIdx < 2 ^ 64)
    (hq1 : 1 ≤ q) (hqMax : q ≤ 4096) (hpxB : vkcbInScaledQ q px) (hpyB : vkcbInScaledQ q py)
    (hpzB : vkcbInScaledQ q pz) (hc : rcE = 2#64) (hSolV : VkcbSolidDescValidForQ sol q)
    (hOkE : VkcbSurfEvalQValid (sol.surfs[(sol.nodes[i]'hi).leftIdx]'hLLt) px py pz q ∧
      (BitVec.ofNat 64 (sol.nodes[i]'hi).rightIdx).toNat ≤ 1 →
      rcE = BitVec.ofInt 64 (vkcbSurfEvalSignQ (sol.surfs[(sol.nodes[i]'hi).leftIdx]'hLLt)
        px py pz q (BitVec.ofNat 64 (sol.nodes[i]'hi).rightIdx).toNat)) : False := by
  have ⟨hSV, hQS⟩ := (hSolV.2.2.2.2 i hi).2 hop0
  have hGetS : sol.surfs.getD (sol.nodes[i]'hi).leftIdx default =
      sol.surfs[(sol.nodes[i]'hi).leftIdx]'hLLt := by
    rw [List.getD, List.getElem?_eq_getElem hLLt]; rfl
  rw [hGetS] at hSV hQS
  have hrN := vkcb_bv64_ofNat_toNat hr64
  have hEqR := hOkE (by rw [hrN]; exact ⟨⟨hSV, hq1, hqMax, hQS, hpxB, hpyB, hpzB⟩, hRLe⟩)
  rw [hc, hrN] at hEqR
  have hRng := vkcb_leaf_sign_range (sol.surfs[(sol.nodes[i]'hi).leftIdx]'hLLt) px py pz q
    (sol.nodes[i]'hi).rightIdx
  have hToI := congrArg BitVec.toInt hEqR
  rw [vkcb_bv64_ofInt_toInt (by unfold vkcbInI64; omega)] at hToI
  change (2 : Int) = _ at hToI; omega

private theorem vkcb_csg_finish_res {sol : VkabSolidDescModel} {px py pz : Int} {q : Nat}
    (hNnPos : 0 < sol.nodes.length) (hAccLen : (vkcbEvalCsgAuxQ sol.surfs px py pz q
      (sol.nodes.take sol.nodes.length) []).length = sol.nodes.length) :
    BitVec.ofInt 64 ((vkcbEvalCsgAuxQ sol.surfs px py pz q (sol.nodes.take sol.nodes.length) [])[
      sol.nodes.length - 1]'(by omega)) =
    BitVec.ofInt 64 (vkcbClassifyCsgQ sol px py pz q) := by
  have hAccEq : vkcbEvalCsgAuxQ sol.surfs px py pz q (sol.nodes.take sol.nodes.length) [] =
      vkcbEvalCsgAuxQ sol.surfs px py pz q sol.nodes [] := by rw [List.take_length]
  unfold vkcbClassifyCsgQ
  rw [List.getD, List.getElem?_eq_getElem (by rw [← hAccEq]; omega), Option.getD_some]
  congr 1; simp only [hAccEq]

private theorem vkcb_csg_err_pack {sol : VkabSolidDescModel} {px py pz qBv bufPtr : BitVec 64}
    {cap : Nat} {R : Mem 64 → Prop} {mR : Mem 64} {Q : Post [i64]}
    (hRmR : R mR)
    (hQ : ∀ rc m', (VkcbWord64Slots bufPtr cap ⋆ R) m' ∧
      (let vb := 1 ≤ qBv.toNat ∧ qBv.toNat ≤ vkcbMaxQ ∧ vkcbInScaledQ qBv.toNat px.toInt ∧
         vkcbInScaledQ qBv.toNat py.toInt ∧ vkcbInScaledQ qBv.toNat pz.toInt ∧
         VkcbSolidDescValidForQ sol qBv.toNat
       (vb ∧ sol.nodes.length ≤ cap →
          rc = BitVec.ofInt 64 (vkcbClassifyCsgQ sol px.toInt py.toInt pz.toInt qBv.toNat)) ∧
       (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
        0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length →
          rc = BitVec.ofInt 64 vkcbCapErr) ∧
       (¬ vb ∧ ¬ (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
        0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length) →
          rc = BitVec.ofInt 64 vkcbEvalErr)) → Q (rc, ()) m') :
    (∀ m', (VkcbWord64Slots bufPtr cap ⋆ Eq mR) m' →
      ¬ (1 ≤ qBv.toNat ∧ qBv.toNat ≤ vkcbMaxQ ∧ vkcbInScaledQ qBv.toNat px.toInt ∧
         vkcbInScaledQ qBv.toNat py.toInt ∧ vkcbInScaledQ qBv.toNat pz.toInt ∧
         VkcbSolidDescValidForQ sol qBv.toNat ∧ sol.nodes.length ≤ cap) →
      ¬ (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
         0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length) →
      Q (2#64, ()) m') ∧
    (∀ m', (VkcbWord64Slots bufPtr cap ⋆ Eq mR) m' →
      0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
      0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length →
      Q (5#64, ()) m') :=
  ⟨fun m' hm' hN1 hN2 => hQ 2#64 m' ⟨vkcb_sep_eq_weaken hm' hRmR,
    fun h => absurd ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
      h.1.2.2.2.2.2, h.2⟩ hN1, fun h => absurd h hN2, fun _ => rfl⟩,
   fun m' hm' hCap => hQ 5#64 m' ⟨vkcb_sep_eq_weaken hm' hRmR,
    fun h => by omega, fun _ => rfl, fun h => absurd hCap h.2⟩⟩

private theorem vkcb_csg_binop_loads {sol : VkabSolidDescModel} {px py pz : Int} {q : Nat}
    {bufPtr iBv : BitVec 64} {cap : Nat} {mR ml : Mem 64} {acc : List Int}
    (hiLt : iBv.toNat < sol.nodes.length) (hAccLen : acc.length = iBv.toNat)
    (hl64 : (sol.nodes[iBv.toNat]'hiLt).leftIdx < 2 ^ 64)
    (hr64 : (sol.nodes[iBv.toNat]'hiLt).rightIdx < 2 ^ 64)
    (hlLt : ¬ iBv.toNat ≤ (sol.nodes[iBv.toNat]'hiLt).leftIdx % 2 ^ 64)
    (hrLt : ¬ iBv.toNat ≤ (sol.nodes[iBv.toNat]'hiLt).rightIdx % 2 ^ 64)
    (hOp : (sol.nodes[iBv.toNat]'hiLt).op = vkabCsgUnion ∨
      (sol.nodes[iBv.toNat]'hiLt).op = vkabCsgInter ∨
      (sol.nodes[iBv.toNat]'hiLt).op = vkabCsgDiff)
    (hMl : (VkcbI64ArrayAt bufPtr acc ⋆ VkcbWord64Slots
      (bufPtr + BitVec.ofNat 64 (8 * iBv.toNat)) (cap - iBv.toNat) ⋆ Eq mR) ml) :
    ∃ (hL : (sol.nodes[iBv.toNat]'hiLt).leftIdx < acc.length)
      (hR : (sol.nodes[iBv.toNat]'hiLt).rightIdx < acc.length),
      vkcbInI64 (acc[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hL) ∧
      loadVal ml i64 (bufPtr + BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).leftIdx * 8#64) =
        some (BitVec.ofInt 64 (acc[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hL)) ∧
      vkcbInI64 (acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR) ∧
      loadVal ml i64 (bufPtr + BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).rightIdx * 8#64) =
        some (BitVec.ofInt 64 (acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR)) ∧
      VkcbCsgNodeValid sol.surfs.length iBv.toNat (sol.nodes[iBv.toNat]'hiLt) ∧
      ((sol.nodes[iBv.toNat]'hiLt).op = vkabCsgLeaf →
        let s := sol.surfs.getD (sol.nodes[iBv.toNat]'hiLt).leftIdx default
        VkabSurfValid s ∧ q * s.frameScale ≤ vkcbMaxQS) ∧
      ((sol.nodes[iBv.toNat]'hiLt).op = vkabCsgUnion →
        vkcbEvalCsgNodeStepQ sol.surfs px py pz q acc (sol.nodes[iBv.toNat]'hiLt) =
        if acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR <
           acc[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hL
        then acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR
        else acc[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hL) ∧
      ((sol.nodes[iBv.toNat]'hiLt).op = vkabCsgInter →
        vkcbEvalCsgNodeStepQ sol.surfs px py pz q acc (sol.nodes[iBv.toNat]'hiLt) =
        if acc[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hL <
           acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR
        then acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR
        else acc[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hL) ∧
      ((sol.nodes[iBv.toNat]'hiLt).op = vkabCsgDiff →
        vkcbEvalCsgNodeStepQ sol.surfs px py pz q acc (sol.nodes[iBv.toNat]'hiLt) =
        if acc[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hL <
           -(acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR)
        then -(acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR)
        else acc[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hL) := by
  have hLLt : (sol.nodes[iBv.toNat]'hiLt).leftIdx < iBv.toNat := by
    rw [Nat.mod_eq_of_lt hl64] at hlLt; omega
  have hRLt : (sol.nodes[iBv.toNat]'hiLt).rightIdx < iBv.toNat := by
    rw [Nat.mod_eq_of_lt hr64] at hrLt; omega
  have hL : (sol.nodes[iBv.toNat]'hiLt).leftIdx < acc.length := by omega
  have hR : (sol.nodes[iBv.toNat]'hiLt).rightIdx < acc.length := by omega
  have ⟨hSaIn, lSa⟩ := vkcb_csg_load_acc hl64 hL (fperm% hMl : (VkcbI64ArrayAt bufPtr acc ⋆ _) ml)
  have ⟨hSbIn, lSb⟩ := vkcb_csg_load_acc hr64 hR (fperm% hMl : (VkcbI64ArrayAt bufPtr acc ⋆ _) ml)
  have hSt := vkcb_csg_binop_ok (surfs := sol.surfs) (px := px) (py := py) (pz := pz) (q := q)
    hAccLen hLLt hRLt hOp
  exact ⟨hL, hR, hSaIn, lSa, hSbIn, lSb, hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2⟩

private theorem vkcb_csg_store_buf_at {bufPtr iBv : BitVec 64} {acc : List Int} {cap : Nat}
    {v : Int} {mR ml : Mem 64} (hAccLen : acc.length = iBv.toNat) (hCap : iBv.toNat < cap)
    (hv : vkcbInI64 v)
    (hMl : (VkcbI64ArrayAt bufPtr acc ⋆ VkcbWord64Slots
      (bufPtr + BitVec.ofNat 64 (8 * iBv.toNat)) (cap - iBv.toNat) ⋆ Eq mR) ml) :
    storeOk ml i64 (bufPtr + iBv * 8#64) ∧
    (VkcbI64ArrayAt bufPtr (acc ++ [v]) ⋆ VkcbWord64Slots
      (bufPtr + BitVec.ofNat 64 (8 * (iBv.toNat + 1))) (cap - (iBv.toNat + 1)) ⋆ Eq mR)
      (storeMem ml i64 (bufPtr + iBv * 8#64) (BitVec.ofInt 64 v)) := by
  have hRem : cap - iBv.toNat = (cap - (iBv.toNat + 1)) + 1 := by omega
  have hMl' : (VkcbI64ArrayAt bufPtr acc ⋆ VkcbWord64Slots
      (bufPtr + BitVec.ofNat 64 (8 * acc.length)) ((cap - (iBv.toNat + 1)) + 1) ⋆ Eq mR) ml := by
    rw [hAccLen, ← hRem]; exact hMl
  obtain ⟨hOk, hSt⟩ := vkcb_word64Slots_store_i64_at hv hMl'
  have hA := vkcb_bv64_mul_off bufPtr iBv 8
  rw [hAccLen] at hOk hSt; rw [← hA] at hOk hSt; exact ⟨hOk, hSt⟩

public theorem vkcb_csg_hdr_bounds {ns nn : Nat} (hns64 : ns < 2 ^ 64) (hnn64 : nn < 2 ^ 64)
    (hnsNe0 : BitVec.ofNat 64 ns ≠ 0#64) (hnsLe : ¬ BitVec.toNat (16384#64) < ns % 2 ^ 64)
    (hnnNe0 : BitVec.ofNat 64 nn ≠ 0#64) (hnnLe : ¬ BitVec.toNat (256#64) < nn % 2 ^ 64) :
    0 < ns ∧ ns ≤ vkabMaxCount ∧ 0 < nn ∧ nn ≤ vkabMaxNodes := by
  have h1 : ns ≠ 0 := fun e => hnsNe0 (by rw [e])
  have h2 : nn ≠ 0 := fun e => hnnNe0 (by rw [e])
  have h16 : BitVec.toNat (16384#64) = 16384 := rfl
  have h25 : BitVec.toNat (256#64) = 256 := rfl
  rw [h16, Nat.mod_eq_of_lt hns64] at hnsLe; rw [h25, Nat.mod_eq_of_lt hnn64] at hnnLe
  unfold vkabMaxCount vkabMaxNodes; omega

private theorem vkcb_csg_bi_fail {sol : VkabSolidDescModel} {q : Nat} {iBv : BitVec 64}
    {hiLt : iBv.toNat < sol.nodes.length} (hop64 : (sol.nodes[iBv.toNat]'hiLt).op < 2 ^ 64)
    (hidx64 : ∀ b : Bool, (if b then (sol.nodes[iBv.toNat]'hiLt).leftIdx else
      (sol.nodes[iBv.toNat]'hiLt).rightIdx) < 2 ^ 64)
    (k : Nat) (hk : k = vkabCsgUnion ∨ k = vkabCsgInter ∨ k = vkabCsgDiff)
    (hC : BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op = BitVec.ofNat 64 k)
    (b : Bool)
    (hc : iBv.toNat ≤ (if b then (sol.nodes[iBv.toNat]'hiLt).leftIdx else
      (sol.nodes[iBv.toNat]'hiLt).rightIdx) % 2 ^ 64) : ¬ VkcbSolidDescValidForQ sol q := by
  have hk64 : k < 2 ^ 64 := by rcases hk with rfl | rfl | rfl <;> decide
  have hop := vkcb_csg_op_eq hop64 hC hk64
  have hOp : (sol.nodes[iBv.toNat]'hiLt).op = vkabCsgUnion ∨
      (sol.nodes[iBv.toNat]'hiLt).op = vkabCsgInter ∨
      (sol.nodes[iBv.toNat]'hiLt).op = vkabCsgDiff := by
    rcases hk with rfl | rfl | rfl
    · exact Or.inl hop
    · exact Or.inr (Or.inl hop)
    · exact Or.inr (Or.inr hop)
  exact vkcb_csg_invalid_node_fail hiLt (vkcb_csg_binop_fail hOp (by
    have h64 := hidx64 b; rw [Nat.mod_eq_of_lt h64] at hc; cases b <;> dsimp at hc <;> omega))

private theorem vkcb_csg_leaf_bad_fail {sol : VkabSolidDescModel} {q : Nat} {iBv : BitVec 64}
    {hiLt : iBv.toNat < sol.nodes.length} (hop64 : (sol.nodes[iBv.toNat]'hiLt).op < 2 ^ 64)
    (hC : BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op = 0#64)
    (hBad : ¬ ((sol.nodes[iBv.toNat]'hiLt).leftIdx < sol.surfs.length ∧
      (sol.nodes[iBv.toNat]'hiLt).rightIdx ≤ 1 ∧ (sol.nodes[iBv.toNat]'hiLt).hasSlab ≤ 1 ∧
      ((sol.nodes[iBv.toNat]'hiLt).hasSlab = 1 →
        vkcbInSlab (sol.nodes[iBv.toNat]'hiLt).zLo ∧
        vkcbInSlab (sol.nodes[iBv.toNat]'hiLt).zHi ∧
        (sol.nodes[iBv.toNat]'hiLt).zLo < (sol.nodes[iBv.toNat]'hiLt).zHi))) :
    ¬ VkcbSolidDescValidForQ sol q :=
  vkcb_csg_invalid_node_fail hiLt (vkcb_csg_leaf_bad (vkcb_csg_op_eq hop64 hC) hBad)

private theorem vkcb_csg_leaf_setup {sol : VkabSolidDescModel} {sPtr bufPtr iBv : BitVec 64}
    {cap : Nat} {mR ml : Mem 64} {acc : List Int} {hiLt : iBv.toNat < sol.nodes.length}
    (hns64 : sol.surfs.length < 2 ^ 64)
    (hl64 : (sol.nodes[iBv.toNat]'hiLt).leftIdx < 2 ^ 64)
    (hr64 : (sol.nodes[iBv.toNat]'hiLt).rightIdx < 2 ^ 64)
    (hlLt : ¬ sol.surfs.length % 2 ^ 64 ≤ (sol.nodes[iBv.toNat]'hiLt).leftIdx % 2 ^ 64)
    (hrLe : ¬ BitVec.toNat (1#64) < (sol.nodes[iBv.toNat]'hiLt).rightIdx % 2 ^ 64)
    (hSurfsRo : ∀ (i : Nat) (hi : i < sol.surfs.length),
      sPtr + BitVec.ofNat 64 (128 * i) ≠ 0#64 ∧
      VkcbSurfRoAt (sPtr + BitVec.ofNat 64 (128 * i)) (sol.surfs[i]'hi) mR)
    (hEqMl : (Eq mR ⋆ (VkcbI64ArrayAt bufPtr acc ⋆ VkcbWord64Slots
      (bufPtr + BitVec.ofNat 64 (8 * iBv.toNat)) (cap - iBv.toNat))) ml) :
    ∃ (hLLt : (sol.nodes[iBv.toNat]'hiLt).leftIdx < sol.surfs.length),
      (sol.nodes[iBv.toNat]'hiLt).rightIdx ≤ 1 ∧
      sPtr + BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).leftIdx * 128#64 ≠ 0#64 ∧
      VkcbSurfRoAt (sPtr + BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).leftIdx * 128#64)
        (sol.surfs[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hLLt) ml ∧
      sol.surfs.getD (sol.nodes[iBv.toNat]'hiLt).leftIdx default =
        sol.surfs[(sol.nodes[iBv.toNat]'hiLt).leftIdx]'hLLt := by
  have hLLt : (sol.nodes[iBv.toNat]'hiLt).leftIdx < sol.surfs.length := by
    rw [Nat.mod_eq_of_lt hl64, Nat.mod_eq_of_lt hns64] at hlLt; omega
  have hRLe : (sol.nodes[iBv.toNat]'hiLt).rightIdx ≤ 1 := by
    rw [show BitVec.toNat (1#64) = 1 from rfl, Nat.mod_eq_of_lt hr64] at hrLe; omega
  have hAddrS := vkcb_bv64_mul_off sPtr (BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).leftIdx) 128
  rw [vkcb_bv64_ofNat_toNat hl64] at hAddrS
  have ⟨hsNe0, hsRo⟩ := hSurfsRo _ hLLt
  rw [← hAddrS] at hsNe0 hsRo
  have hsM := vkcb_surfRoAt_of_eq (fperm% hEqMl :
    ((VkcbI64ArrayAt bufPtr acc ⋆ VkcbWord64Slots
      (bufPtr + BitVec.ofNat 64 (8 * iBv.toNat)) (cap - iBv.toNat)) ⋆ Eq mR) ml) hsRo
  exact ⟨hLLt, hRLe, hsNe0, hsM, by rw [List.getD, List.getElem?_eq_getElem hLLt]; rfl⟩

private theorem vkcb_csg_exit_load {sol : VkabSolidDescModel} {px py pz : Int} {q cap : Nat}
    {bufPtr iBv : BitVec 64} {mR ml : Mem 64}
    (hnn64 : sol.nodes.length < 2 ^ 64) (hNnPos : 0 < sol.nodes.length)
    (hiLe : iBv.toNat ≤ sol.nodes.length) (hc : ¬ iBv.toNat < sol.nodes.length % 2 ^ 64)
    (hMl : (VkcbI64ArrayAt bufPtr (vkcbEvalCsgAuxQ sol.surfs px py pz q
      (sol.nodes.take iBv.toNat) []) ⋆ VkcbWord64Slots
      (bufPtr + BitVec.ofNat 64 (8 * iBv.toNat)) (cap - iBv.toNat) ⋆ Eq mR) ml) :
    iBv.toNat = sol.nodes.length ∧
    loadVal ml i64 (bufPtr + (BitVec.ofNat 64 sol.nodes.length - 1#64) * 8#64) =
      some (BitVec.ofInt 64 (vkcbClassifyCsgQ sol px py pz q)) := by
  have hiEq : iBv.toNat = sol.nodes.length := by rw [Nat.mod_eq_of_lt hnn64] at hc; omega
  rw [hiEq, List.take_length] at hMl
  have hLen : (vkcbEvalCsgAuxQ sol.surfs px py pz q sol.nodes []).length = sol.nodes.length := by
    rw [vkcb_eval_csg_aux_len, List.length_nil, Nat.zero_add]
  have ⟨_, lLast⟩ := vkcb_i64Array_load (i := sol.nodes.length - 1) (by omega)
    (fperm% hMl : (VkcbI64ArrayAt bufPtr _ ⋆ _) ml)
  have hSub1 : (BitVec.ofNat 64 sol.nodes.length - 1#64).toNat = sol.nodes.length - 1 := by
    rw [BitVec.toNat_sub, vkcb_bv64_ofNat_toNat hnn64]
    change (2 ^ 64 - 1 + sol.nodes.length) % 2 ^ 64 = _; omega
  have hAddrLast := vkcb_bv64_mul_off bufPtr (BitVec.ofNat 64 sol.nodes.length - 1#64) 8
  rw [hSub1] at hAddrLast; rw [← hAddrLast] at lLast
  refine ⟨hiEq, ?_⟩; unfold vkcbClassifyCsgQ
  rw [List.getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact lLast

private theorem vkcb_csg_comp_bad_fail {sol : VkabSolidDescModel} {q : Nat} {iBv : BitVec 64}
    {hiLt : iBv.toNat < sol.nodes.length} (hop64 : (sol.nodes[iBv.toNat]'hiLt).op < 2 ^ 64)
    (hl64 : (sol.nodes[iBv.toNat]'hiLt).leftIdx < 2 ^ 64)
    (hC : BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op = 4#64)
    (hc : iBv.toNat ≤ (sol.nodes[iBv.toNat]'hiLt).leftIdx % 2 ^ 64) :
    ¬ VkcbSolidDescValidForQ sol q :=
  vkcb_csg_invalid_node_fail hiLt (by
    intro hV; have hop4 := vkcb_csg_op_eq hop64 hC
    unfold VkcbCsgNodeValid at hV
    simp only [hop4, vkabCsgLeaf, vkabCsgUnion, vkabCsgInter, vkabCsgDiff, vkabCsgComp,
      Nat.reduceEqDiff, or_self, ↓reduceIte] at hV
    rw [Nat.mod_eq_of_lt hl64] at hc; omega)

private theorem vkcb_csg_op_bad_fail {sol : VkabSolidDescModel} {q : Nat} {iBv : BitVec 64}
    {hiLt : iBv.toNat < sol.nodes.length}
    (h0 : BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op ≠ 0#64)
    (h1 : BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op ≠ 1#64)
    (h2 : BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op ≠ 2#64)
    (h3 : BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op ≠ 3#64)
    (h4 : BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op ≠ 4#64) :
    ¬ VkcbSolidDescValidForQ sol q :=
  vkcb_csg_invalid_node_fail hiLt (by
    intro hV
    have hn : ∀ k, BitVec.ofNat 64 (sol.nodes[iBv.toNat]'hiLt).op ≠ BitVec.ofNat 64 k →
        (sol.nodes[iBv.toNat]'hiLt).op ≠ k := fun k hne e => hne (by rw [e])
    have := hn 0 h0; have := hn 1 h1; have := hn 2 h2; have := hn 3 h3; have := hn 4 h4
    unfold VkcbCsgNodeValid vkabCsgLeaf vkabCsgUnion vkabCsgInter vkabCsgDiff vkabCsgComp at hV
    simp [*] at hV)

private theorem vkcb_csg_uge_ret2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : b.toNat ≤ a.toNat → Q (2#64, ()) m) (hk : a.toNat < b.toNat → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp .uge i64 .bool rfl) (.var a, .var b, ()))
      fun c => .jnz (.var c.1) (.ret (.imm 2#64, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨fun h => hFail (BitVec.ule_iff_le.mp h),
    fun h => hk (Classical.byContradiction fun hle => by
    have := BitVec.ule_iff_le.mpr (Nat.le_of_not_lt hle); rw [this] at h; exact nomatch h)⟩

private theorem vkcb_csg_ld64_idx8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base idx v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hLd : loadVal m i64 (base + idx * 8#64) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 8#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .load i64 (.var q.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, hLd, hk⟩

private theorem vkcb_csg_jnz_eq_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x imm : BitVec 64} {t e : Expr Val Cont rs}
    (hT : x = imm → wp Γ Q X t m) (hF : x ≠ imm → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var x, .imm imm, ()))
      fun p => .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (of_decide_eq_false h)⟩

private theorem vkcb_csg_ld64_idx_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base idx off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hLd : loadVal m i64 (base + idx * 64#64 + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 64#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .let_ (Op.mk (OpCode.add i64) (.var q.1, .imm off, ())) fun a =>
       .load i64 (.var a.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, hLd, hk⟩

private theorem vkcb_csg_ld64_idx0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base idx v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hLd : loadVal m i64 (base + idx * 64#64) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 64#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .load i64 (.var q.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, hLd, hk⟩

/-! ## 3. Function `11`: `brep_vkcb_classify_csg_q` WP Proof -/

/-- 11. `brep_vkcb_classify_csg_q`: exact bottom-up CSG DAG rational point classifier. -/
public theorem vkcb_classify_csg_q_wp (Γ : Env)
    (hEval : Γ.Has "brep_vkcb_eval_surf_sign_q" vkcbEvalSurfSignQSpec) :
    ∀ xs m Q X, vkcbClassifyCsgQSpec xs m Q X →
      Func.wp Γ brep_vkcb_classify_csg_q.body xs m Q X := by
  dsimp [brep_vkcb_classify_csg_q, vkcbClassifyCsgQSpec]
  rintro ⟨solPtr, px, py, pz, qBv, scrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hSolNe, hScrNe, sol, bufPtr, cap, R, mR, hBufNe, hRmR, hSolRo, hScrRo,
      hMem0, hQ⟩)
  · unfold Func.wp brep_vkcb_classify_csg_q_body
    rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  dsimp only at hQ
  have hHold : VkcbHold _ := ⟨hQ⟩; have hErrP := vkcb_csg_err_pack hRmR hHold.val; clear hQ
  have hErr2 : VkcbHold _ := ⟨hErrP.1⟩; have hErr5 : VkcbHold _ := ⟨hErrP.2⟩; clear hErrP
  rcases hSolRo with ⟨sPtr, nPtr, _, _, hns56, hnn57, lSurfs, lNS, lNodes, lNN, hSurfsRo, hNodesRo⟩
  rcases hScrRo with ⟨hcap60, lBuf, lCap⟩
  have hEq0 : (Eq mR ⋆ VkcbWord64Slots bufPtr cap) m := by fperm hMem0
  have hns64 : sol.surfs.length < 2 ^ 64 := by omega
  have hnn64 : sol.nodes.length < 2 ^ 64 := by omega
  have hcap64 : cap < 2 ^ 64 := by omega
  have h16384 : (16384 : BitVec 64).toNat = 16384 := rfl
  have h256 : (256 : BitVec 64).toNat = 256 := rfl
  have h4096 : (4096 : BitVec 64).toNat = 4096 := rfl
  have h1n : (1 : BitVec 64).toNat = 1 := rfl
  unfold Func.wp brep_vkcb_classify_csg_q_body
  sym =>
    fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lBuf)
    fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lNS)
    fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lNN)
    fsteps_nogrp
    · ftactic =>
        have h0 : sol.surfs.length = 0 := vkcb_csg_op_eq hns64 hc
        exact hErr2.val m hMem0 (fun h => by have := h.2.2.2.2.2.1.1; omega) (fun h => by omega)
    · ftactic =>
        rw [h16384, Nat.mod_eq_of_lt hns64] at hc
        exact hErr2.val m hMem0 (fun h => by
          have := h.2.2.2.2.2.1.2.1; unfold vkabMaxCount at this; omega) (fun h => by omega)
    · ftactic =>
        have h0 : sol.nodes.length = 0 := vkcb_csg_op_eq hnn64 hc
        exact hErr2.val m hMem0 (fun h => by have := h.2.2.2.2.2.1.2.2.1; omega) (fun h => by omega)
    · ftactic =>
        rw [h256, Nat.mod_eq_of_lt hnn64] at hc
        exact hErr2.val m hMem0 (fun h => by
          have := h.2.2.2.2.2.1.2.2.2.1; unfold vkabMaxNodes at this; omega) (fun h => by omega)
    ftactic =>
      rename_i hnsNe0 hnsLe hnnNe0
      have ⟨hNsPos, hNsMax, hNnPos, hNnMax⟩ :=
        vkcb_csg_hdr_bounds hns64 hnn64 hnsNe0 hnsLe hnnNe0 hc
      sym =>
        fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lSurfs)
        fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lNodes)
        fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lCap)
        fsteps_nogrp
        · ftactic =>
            rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hc
            exact hErr5.val m hMem0 ⟨hNsPos, hNsMax, hNnPos, hNnMax, by omega⟩
        · ftactic =>
            rename_i hCO; rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hCO
            exact hErr2.val m hMem0 (fun h => by have := h.1; subst hc; simp at this)
              (fun h => by omega)
        · ftactic =>
            rename_i hCO _; rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hCO
            exact hErr2.val m hMem0 (fun h => by
              have := h.2.1; unfold vkcbMaxQ at this; rw [h4096] at hc; omega) (fun h => by omega)
        · ftactic =>
            rename_i hCO _ hqL; rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hCO
            exact hErr2.val m hMem0 (fun h => vkcb_scaled_shift_fail h.1
              (by rw [h4096] at hqL; omega) hc h.2.2.1) (fun h => by omega)
        · ftactic =>
            rename_i hCO _ hqL _; rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hCO
            exact hErr2.val m hMem0 (fun h => vkcb_scaled_shift_fail h.1
              (by rw [h4096] at hqL; omega) hc h.2.2.2.1) (fun h => by omega)
        · ftactic =>
            rename_i hCO _ hqL _ _; rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hCO
            exact hErr2.val m hMem0 (fun h => vkcb_scaled_shift_fail h.1
              (by rw [h4096] at hqL; omega) hc h.2.2.2.2.1) (fun h => by omega)
        ftactic =>
          rename_i hCO hqN hqL hpxO hpyO
          rw [Nat.mod_eq_of_lt hcap64, Nat.mod_eq_of_lt hnn64] at hCO
          have hNotCap : ¬ (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
              0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length) :=
            fun h => by omega
          have hq1 : 1 ≤ qBv.toNat := by
            have : qBv.toNat ≠ 0 := fun e => hqN (BitVec.eq_of_toNat_eq (by rw [e]; rfl)); omega
          have hqMax : qBv.toNat ≤ 4096 := by rw [h4096] at hqL; omega
          have hpxB := vkcb_scaled_shift_ok hq1 hqMax hpxO
          have hpyB := vkcb_scaled_shift_ok hq1 hqMax hpyO
          have hpzB := vkcb_scaled_shift_ok hq1 hqMax hc
          sym =>
            fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lSurfs)
            fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lNodes)
            fsteps_nogrp; ftactic => apply vkcb_wp_load64 (loadVal_frame hEq0 lBuf)
            fsteps_nogrp; ftactic =>
              apply wp_while_nat (ts := [i64])
                (I := fun (iBv, ()) ml => iBv.toNat ≤ sol.nodes.length ∧
                  (∀ (j : Nat) (hj : j < iBv.toNat) (hjL : j < sol.nodes.length),
                    let nd := sol.nodes[j]'hjL
                    VkcbCsgNodeValid sol.surfs.length j nd ∧
                    (nd.op = vkabCsgLeaf → let s := sol.surfs.getD nd.leftIdx default
                      VkabSurfValid s ∧ qBv.toNat * s.frameScale ≤ vkcbMaxQS)) ∧
                  let acc := vkcbEvalCsgAuxQ sol.surfs px.toInt py.toInt pz.toInt qBv.toNat
                    (sol.nodes.take iBv.toNat) []
                  (VkcbI64ArrayAt bufPtr acc ⋆ VkcbWord64Slots
                    (bufPtr + BitVec.ofNat 64 (8 * iBv.toNat)) (cap - iBv.toNat) ⋆ Eq mR) ml)
                (V := fun (iBv, ()) _ => sol.nodes.length - iBv.toNat)
              · refine ⟨Nat.zero_le _, fun _ hj _ => by simp [Arg.val] at hj, ?_⟩
                simp only [Arg.val, show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero,
                  vkcbEvalCsgAuxQ, VkcbI64ArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
                fperm hMem0
              rintro _Jl ⟨iBv, ⟨⟩⟩ ml ⟨hiLe, hPrevValid, hMl⟩ _hJl
              have hPrevH : VkcbHold _ := ⟨hPrevValid⟩; clear hPrevValid
              dsimp only at hMl
              let acc := vkcbEvalCsgAuxQ sol.surfs px.toInt py.toInt pz.toInt qBv.toNat
                (sol.nodes.take iBv.toNat) []
              have hAccLen : acc.length = iBv.toNat := by
                dsimp [acc]; rw [vkcb_eval_csg_aux_len, List.length_nil, Nat.zero_add,
                  List.length_take_of_le hiLe]
              have hAccRng : ∀ v ∈ acc, -1 ≤ v ∧ v ≤ 1 :=
                vkcb_eval_csg_aux_range sol.surfs px.toInt py.toInt pz.toInt qBv.toNat
                  (sol.nodes.take iBv.toNat) [] (fun _ h => by cases h)
              have hMlSlots : (VkcbWord64Slots bufPtr cap ⋆ Eq mR) ml := by
                have h1 := vkcb_i64Array_join_slots (rem := cap - iBv.toNat)
                  (by rw [hAccLen]; exact hMl)
                rw [hAccLen, Nat.add_sub_cancel' (by omega)] at h1; exact h1
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hiLt : iBv.toNat < sol.nodes.length := by
                    rw [Nat.mod_eq_of_lt hnn64] at hc; omega
                  have hAddrN := vkcb_bv64_mul_off nPtr iBv 64
                  have hNdRo := hNodesRo iBv.toNat hiLt; rw [← hAddrN] at hNdRo
                  have hEqMl : (Eq mR ⋆ (VkcbI64ArrayAt bufPtr acc ⋆ VkcbWord64Slots
                      (bufPtr + BitVec.ofNat 64 (8 * iBv.toNat)) (cap - iBv.toNat))) ml := by
                    fperm hMl
                  rcases hNdRo with ⟨hop64, hl64, hr64, hsl64, hzloR, hzhiR,
                    lop, ll, lr, lsl, lzlo, lzhi⟩
                  let nd := sol.nodes[iBv.toNat]'hiLt
                  have hlN := vkcb_bv64_ofNat_toNat hl64; have hrN := vkcb_bv64_ofNat_toNat hr64
                  have hStepIn64 : vkcbInI64 (vkcbEvalCsgNodeStepQ sol.surfs px.toInt py.toInt
                      pz.toInt qBv.toNat acc nd) := by
                    have := vkcb_eval_csg_step_range sol.surfs px.toInt py.toInt pz.toInt
                      qBv.toNat acc nd hAccRng
                    unfold vkcbInI64; omega
                  apply vkcb_csg_ld64_idx0 (loadVal_frame hEqMl lop)
                  apply vkcb_csg_ld64_idx_off (loadVal_frame hEqMl ll)
                  apply vkcb_csg_ld64_idx_off (loadVal_frame hEqMl lr)
                  apply wp_join_group (ts := [i64])
                    (P := fun (resBv, ()) ml1 => ml1 = ml ∧
                      VkcbCsgNodeValid sol.surfs.length iBv.toNat nd ∧
                      (nd.op = vkabCsgLeaf → let s := sol.surfs.getD nd.leftIdx default
                        VkabSurfValid s ∧ qBv.toNat * s.frameScale ≤ vkcbMaxQS) ∧
                      resBv = BitVec.ofInt 64 (vkcbEvalCsgNodeStepQ sol.surfs px.toInt py.toInt
                        pz.toInt qBv.toNat acc nd))
                  · rintro _J ⟨resBv, ⟨⟩⟩ ml ⟨rfl, hNdV, hLfV, rfl⟩
                    obtain ⟨hOkSt, hSt⟩ :=
                      vkcb_csg_store_buf_at hAccLen (by omega) hStepIn64 hMl
                    sym =>
                      fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOkSt
                      fsteps_nogrp; ftactic =>
                        have hi1 := vkcb_bv64_add1_toNat (x := iBv) (by omega)
                        refine ⟨⟨by omega, fun j hj hjL => ?_, ?_⟩, by omega⟩
                        · by_cases hjeq : j = iBv.toNat
                          · subst hjeq; exact ⟨hNdV, hLfV⟩
                          · exact hPrevH.val j (by omega) hjL
                        · rw [hi1, vkcb_eval_csg_take_succ sol.surfs px.toInt py.toInt
                            pz.toInt qBv.toNat sol.nodes iBv.toNat hiLt]; exact hSt
                  intro _J _hJ
                  have hLR64 : ∀ b : Bool, (if b then nd.leftIdx else nd.rightIdx) < 2 ^ 64 :=
                    fun b => by cases b <;> assumption
                  apply vkcb_csg_jnz_eq_imm
                  · intro hop0C
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hErr2.val ml hMlSlots (fun h => vkcb_csg_leaf_bad_fail hop64 hop0C
                            (fun hL => by rw [Nat.mod_eq_of_lt hl64,
                              Nat.mod_eq_of_lt hns64] at hc; omega) h.2.2.2.2.2.1) hNotCap
                      · ftactic =>
                          exact hErr2.val ml hMlSlots (fun h => vkcb_csg_leaf_bad_fail hop64 hop0C
                            (fun hL => by rw [h1n, Nat.mod_eq_of_lt hr64] at hc; omega)
                            h.2.2.2.2.2.1) hNotCap
                      · ftactic =>
                          rename_i hlLt
                          have hop0 : nd.op = vkabCsgLeaf := vkcb_csg_op_eq hop64 hop0C
                          obtain ⟨hLLt, hRLe, hsNe0, hsM, hGetS⟩ :=
                            vkcb_csg_leaf_setup hns64 hl64 hr64 hlLt hc hSurfsRo hEqMl
                          apply wp_call_of_spec; apply hEval
                          dsimp only [vals, Arg.val, vkcbEvalSurfSignQSpec]
                          refine Or.inr ⟨hsNe0, sol.surfs[nd.leftIdx]'hLLt, hsM,
                            fun rcE hOkE hErrE => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hErr2.val ml hMlSlots (fun h =>
                                  vkcb_csg_leaf_err_contra hiLt hop0 hLLt hRLe hr64 hq1 hqMax hpxB
                                    hpyB hpzB hc h.2.2.2.2.2.1 hOkE) hNotCap
                            ftactic =>
                              have hEvOk : VkcbSurfEvalQValid (sol.surfs[nd.leftIdx]'hLLt)
                                  px.toInt py.toInt pz.toInt qBv.toNat :=
                                Classical.byContradiction fun hN => hc (hErrE fun h => hN h.1)
                              have hRcEq : rcE = BitVec.ofInt 64 (vkcbSurfEvalSignQ
                                  (sol.surfs[nd.leftIdx]'hLLt) px.toInt py.toInt pz.toInt
                                  qBv.toNat nd.rightIdx) := by
                                have := hOkE ⟨hEvOk, by rw [hrN]; exact hRLe⟩; rwa [hrN] at this
                              subst hRcEq
                              have hBaseIn64 : vkcbInI64 (vkcbSurfEvalSignQ
                                  (sol.surfs[nd.leftIdx]'hLLt) px.toInt py.toInt pz.toInt
                                  qBv.toNat nd.rightIdx) := by
                                have := vkcb_leaf_sign_range (sol.surfs[nd.leftIdx]'hLLt)
                                  px.toInt py.toInt pz.toInt qBv.toNat nd.rightIdx
                                unfold vkcbInI64; omega
                              apply vkcb_wp_passthru1 _hJ; intro _Jsl _hJsl
                              apply vkcb_csg_ld64_idx_off (loadVal_frame hEqMl lsl)
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hslNe0 : nd.hasSlab ≠ 0 := fun e =>
                                      hc (by dsimp only [nd] at e; rw [e]; rfl)
                                    apply vkcb_csg_ld64_idx_off (loadVal_frame hEqMl lsl)
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact hErr2.val ml hMlSlots (fun h =>
                                            vkcb_csg_leaf_bad_fail hop64 hop0C (fun hL => by
                                              rw [h1n, Nat.mod_eq_of_lt hsl64] at hc; omega)
                                            h.2.2.2.2.2.1) hNotCap
                                      ftactic =>
                                        have hsl1 : nd.hasSlab = 1 := by
                                          rw [h1n, Nat.mod_eq_of_lt hsl64] at hc
                                          dsimp only [nd] at hslNe0 ⊢; omega
                                        apply vkcb_csg_ld64_idx_off (loadVal_frame hEqMl lzlo)
                                        apply vkcb_csg_ld64_idx_off (loadVal_frame hEqMl lzhi)
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              exact hErr2.val ml hMlSlots (fun h =>
                                                vkcb_csg_leaf_bad_fail hop64 hop0C
                                                  (fun hL => by
                                                    have hlt := (hL.2.2.2 hsl1).2.2
                                                    have hle := BitVec.sle_iff_toInt_le.mp hc
                                                    rw [vkcb_bv64_ofInt_toInt hzloR,
                                                      vkcb_bv64_ofInt_toInt hzhiR] at hle
                                                    omega) h.2.2.2.2.2.1) hNotCap
                                          · ftactic =>
                                              exact hErr2.val ml hMlSlots (fun h =>
                                                vkcb_csg_leaf_bad_fail hop64 hop0C
                                                  (fun hL => vkcb_bv64_shift_fail hzloR
                                                    (B := 268435456) (by decide) hc
                                                    (hL.2.2.2 hsl1).1) h.2.2.2.2.2.1) hNotCap
                                          · ftactic =>
                                              exact hErr2.val ml hMlSlots (fun h =>
                                                vkcb_csg_leaf_bad_fail hop64 hop0C
                                                  (fun hL => vkcb_bv64_shift_fail hzhiR
                                                    (B := 268435456) (by decide) hc
                                                    (hL.2.2.2 hsl1).2.1) h.2.2.2.2.2.1)
                                                hNotCap
                                          ftactic =>
                                            rename_i hltBv hloO
                                            have ⟨hZlt, hZloB, hZhiB, hLzIn, hQzloIn,
                                              hQzhiIn⟩ := vkcb_csg_leaf_slab_bounds hEvOk hq1
                                              hqMax hzloR hzhiR hltBv hloO hc
                                            rcases hsM with ⟨_, _, _, _, lscx, lscy, lscz, _,
                                              _, _, _, _, _, lswx, lswy, lswz, _, _⟩
                                            have hqIntEq : qBv = BitVec.ofInt 64
                                                (qBv.toNat : Int) := by
                                              rw [BitVec.ofInt_natCast]
                                              exact (BitVec.eq_of_toNat_eq (by simp)).symm
                                            let w := fun {a v k} (h : loadVal ml i64 a =
                                                some v) => vkcb_wp_load64 (rs := [i64])
                                              (Γ := Γ) (Q := Q) (X := X) (k := k) h
                                            sym =>
                                              fsteps_nogrp; ftactic => apply w lscx
                                              fsteps_nogrp; ftactic => apply w lswx
                                              fsteps_nogrp; ftactic => apply w lscy
                                              fsteps_nogrp; ftactic => apply w lswy
                                              fsteps_nogrp; ftactic => apply w lscz
                                              fsteps_nogrp; ftactic => apply w lswz
                                              fsteps_nogrp; ftactic =>
                                                generalize hBE : vkcbSurfEvalSignQ
                                                  (sol.surfs[nd.leftIdx]'hLLt) px.toInt
                                                  py.toInt pz.toInt qBv.toNat nd.rightIdx =
                                                  baseV at hBaseIn64 ⊢
                                                rw [(BitVec.ofInt_toInt (x := px)).symm,
                                                  (BitVec.ofInt_toInt (x := py)).symm,
                                                  (BitVec.ofInt_toInt (x := pz)).symm,
                                                  hqIntEq]
                                                simp only [vkcb_bv64_ofInt_sub,
                                                  vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                                apply vkcb_csg_slab_if_wp hBaseIn64 hLzIn
                                                  hQzloIn hQzhiIn
                                                exact _hJsl _ ml ⟨rfl,
                                                  by unfold VkcbCsgNodeValid
                                                     simp only [hop0, ↓reduceIte, hsl1]
                                                     exact ⟨hLLt, hRLe, by omega,
                                                       fun _ => ⟨hZloB, hZhiB, hZlt⟩⟩,
                                                  fun _ => by
                                                    rw [hGetS]
                                                    exact ⟨hEvOk.1, hEvOk.2.2.2.1⟩,
                                                  by subst hBE; unfold vkcbEvalCsgNodeStepQ
                                                     dsimp only [nd] at hop0 hsl1 ⊢
                                                     simp only [hop0, ↓reduceIte, hGetS, hsl1,
                                                       Nat.one_ne_zero]; rfl⟩
                                · ftactic =>
                                    have hsl0 : nd.hasSlab = 0 := vkcb_csg_op_eq hsl64 hc
                                    refine ⟨rfl, by
                                      unfold VkcbCsgNodeValid; simp [hop0, hsl0]
                                      exact ⟨hLLt, hRLe⟩, fun _ => by
                                        rw [hGetS]; exact ⟨hEvOk.1, hEvOk.2.2.2.1⟩, by
                                      unfold vkcbEvalCsgNodeStepQ
                                      simp only [hop0, hsl0, ↓reduceIte]; rw [hGetS]⟩
                  · intro h0
                    apply vkcb_wp_passthru1 _hJ; intro _J1 _hJ1
                    apply vkcb_csg_jnz_eq_imm
                    · intro hC
                      apply vkcb_csg_uge_ret2 (fun hc => hErr2.val ml hMlSlots (fun h =>
                        vkcb_csg_bi_fail hop64 hLR64 1 (Or.inl rfl) hC true hc h.2.2.2.2.2.1)
                        hNotCap)
                      intro hlLt
                      apply vkcb_csg_uge_ret2 (fun hc => hErr2.val ml hMlSlots (fun h =>
                        vkcb_csg_bi_fail hop64 hLR64 1 (Or.inl rfl) hC false hc h.2.2.2.2.2.1)
                        hNotCap)
                      intro hrLt
                      dsimp only at hlLt hrLt
                      have hop1 : nd.op = vkabCsgUnion := vkcb_csg_op_eq hop64 hC
                      obtain ⟨_, _, hSaIn, lSa, hSbIn, lSb, hV, hLf, hEqU, _, _⟩ :=
                        vkcb_csg_binop_loads (px := px.toInt) (py := py.toInt)
                          (pz := pz.toInt) (q := qBv.toNat) hiLt hAccLen hl64 hr64
                          (by rw [BitVec.toNat_ofNat] at hlLt; omega)
                          (by rw [BitVec.toNat_ofNat] at hrLt; omega) (Or.inl hop1) hMl
                      apply vkcb_csg_ld64_idx8 lSa
                      apply vkcb_csg_ld64_idx8 lSb
                      apply vkcb_csg_slt_select_wp hSbIn hSaIn
                      dsimp only [wp, vals, Arg.val]
                      exact _hJ1 _ ml ⟨rfl, hV, hLf, congrArg _ (hEqU hop1).symm⟩
                    · intro h1
                      apply vkcb_wp_passthru1 _hJ1; intro _J2 _hJ2
                      apply vkcb_csg_jnz_eq_imm
                      · intro hC
                        apply vkcb_csg_uge_ret2 (fun hc => hErr2.val ml hMlSlots (fun h =>
                          vkcb_csg_bi_fail hop64 hLR64 2 (Or.inr (Or.inl rfl)) hC true hc
                            h.2.2.2.2.2.1) hNotCap)
                        intro hlLt
                        apply vkcb_csg_uge_ret2 (fun hc => hErr2.val ml hMlSlots (fun h =>
                          vkcb_csg_bi_fail hop64 hLR64 2 (Or.inr (Or.inl rfl)) hC false hc
                            h.2.2.2.2.2.1) hNotCap)
                        intro hrLt
                        dsimp only at hlLt hrLt
                        have hop2 : nd.op = vkabCsgInter := vkcb_csg_op_eq hop64 hC
                        obtain ⟨_, _, hSaIn, lSa, hSbIn, lSb, hV, hLf, _, hEqI, _⟩ :=
                          vkcb_csg_binop_loads (px := px.toInt) (py := py.toInt)
                            (pz := pz.toInt) (q := qBv.toNat) hiLt hAccLen hl64 hr64
                            (by rw [BitVec.toNat_ofNat] at hlLt; omega)
                            (by rw [BitVec.toNat_ofNat] at hrLt; omega)
                            (Or.inr (Or.inl hop2)) hMl
                        apply vkcb_csg_ld64_idx8 lSa
                        apply vkcb_csg_ld64_idx8 lSb
                        apply vkcb_csg_sgt_select_wp hSaIn hSbIn
                        dsimp only [wp, vals, Arg.val]
                        exact _hJ2 _ ml ⟨rfl, hV, hLf, congrArg _ (hEqI hop2).symm⟩
                      · intro h2
                        apply vkcb_wp_passthru1 _hJ2; intro _J3 _hJ3
                        apply vkcb_csg_jnz_eq_imm
                        · intro hC
                          apply vkcb_csg_uge_ret2 (fun hc => hErr2.val ml hMlSlots (fun h =>
                            vkcb_csg_bi_fail hop64 hLR64 3 (Or.inr (Or.inr rfl)) hC true hc
                              h.2.2.2.2.2.1) hNotCap)
                          intro hlLt
                          apply vkcb_csg_uge_ret2 (fun hc => hErr2.val ml hMlSlots (fun h =>
                            vkcb_csg_bi_fail hop64 hLR64 3 (Or.inr (Or.inr rfl)) hC false hc
                              h.2.2.2.2.2.1) hNotCap)
                          intro hrLt
                          dsimp only at hlLt hrLt
                          have hop3 : nd.op = vkabCsgDiff := vkcb_csg_op_eq hop64 hC
                          obtain ⟨_, hR, hSaIn, lSa, _, lSb, hV, hLf, _, _, hEqD⟩ :=
                            vkcb_csg_binop_loads (px := px.toInt) (py := py.toInt)
                              (pz := pz.toInt) (q := qBv.toNat) hiLt hAccLen hl64 hr64
                              (by rw [BitVec.toNat_ofNat] at hlLt; omega)
                              (by rw [BitVec.toNat_ofNat] at hrLt; omega)
                              (Or.inr (Or.inr hop3)) hMl
                          have hNsbIn : vkcbInI64
                              (-(acc[(sol.nodes[iBv.toNat]'hiLt).rightIdx]'hR)) := by
                            have := hAccRng _ (List.getElem_mem hR)
                            unfold vkcbInI64; omega
                          apply vkcb_csg_ld64_idx8 lSa
                          apply vkcb_csg_ld64_idx8 lSb
                          dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                          rw [vkcb_bv64_neg_ofInt]
                          apply vkcb_csg_sgt_select_wp hSaIn hNsbIn
                          dsimp only [wp, vals, Arg.val]
                          exact _hJ3 _ ml ⟨rfl, hV, hLf, congrArg _ (hEqD hop3).symm⟩
                        · intro h3
                          apply vkcb_csg_jnz_eq_imm
                          · intro hC
                            apply vkcb_csg_uge_ret2 (fun hc => hErr2.val ml hMlSlots (fun h =>
                              vkcb_csg_comp_bad_fail hop64 hl64 hC hc h.2.2.2.2.2.1) hNotCap)
                            intro hlLt
                            dsimp only at hlLt
                            have hop4 : nd.op = vkabCsgComp := vkcb_csg_op_eq hop64 hC
                            have hLLt : nd.leftIdx < iBv.toNat := by
                              rw [vkcb_bv64_ofNat_toNat hl64] at hlLt; dsimp only [nd]; exact hlLt
                            have ⟨_, lSa⟩ := vkcb_csg_load_acc hl64 (by omega)
                              (fperm% hMl : (VkcbI64ArrayAt bufPtr acc ⋆ _) ml)
                            have hSt := vkcb_csg_comp_ok (surfs := sol.surfs)
                              (px := px.toInt) (py := py.toInt) (pz := pz.toInt)
                              (q := qBv.toNat) hAccLen hLLt hop4
                            apply vkcb_csg_ld64_idx8 lSa
                            dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                            rw [vkcb_bv64_neg_ofInt]
                            exact _hJ3 _ ml ⟨rfl, hSt.1, hSt.2.1, congrArg _ hSt.2.2.symm⟩
                          · intro h4
                            exact hErr2.val ml hMlSlots (fun h =>
                              vkcb_csg_op_bad_fail h0 h1 h2 h3 h4 h.2.2.2.2.2.1) hNotCap
                · ftactic =>
                    obtain ⟨hiEq, lLast⟩ := vkcb_csg_exit_load hnn64 hNnPos hiLe hc hMl
                    have hSolV : VkcbSolidDescValidForQ sol qBv.toNat :=
                      ⟨hNsPos, hNsMax, hNnPos, hNnMax, fun j hj => hPrevH.val j (by omega) hj⟩
                    sym =>
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lLast
                      fsteps_nogrp; ftactic =>
                        exact hHold.val _ ml ⟨vkcb_sep_eq_weaken hMlSlots hRmR, fun _ => rfl,
                          fun h => absurd h hNotCap, fun ⟨hN, _⟩ =>
                            absurd ⟨hq1, hqMax, hpxB, hpyB, hpzB, hSolV⟩ hN⟩

/-! ## 4. Function `13`: `brep_vkcb_select_bool_faces` WP Proof -/

private theorem vkcb_select_flag_a_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ml : Mem 64} {opBv : BitVec 64} {c : Nat} (hopLe : opBv.toNat ≤ 2) (hc64 : c < 2 ^ 64)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (body (BitVec.ofNat 64 (vkcbSelectOneFlag opBv.toNat 0 c), ())) ml) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil)
        (fun Jf =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      args := (Arg.var opBv, Arg.imm 0, ()) } fun co0 =>
          Expr.jnz (Arg.var co0.1)
            (.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p => Expr.jump Jf.1 (Arg.var p.1, ())) Blocks.nil)
              (fun Ja =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                            args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 1, ()) } fun cc1 =>
                Expr.jnz (Arg.var cc1.1) (Expr.jump Ja.1 (Arg.imm 1, ()))
                  (Expr.let_ { sig := [i64, i64],
                               code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                               args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 2, ()) } fun cc2 =>
                    Expr.jnz (Arg.var cc2.1) (Expr.jump Ja.1 (Arg.imm 1, ()))
                      (Expr.jump Ja.1 (Arg.imm 0, ())))))
            (.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p => Expr.jump Jf.1 (Arg.var p.1, ())) Blocks.nil)
              (fun J1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                            args := (Arg.var opBv, Arg.imm 1, ()) } fun co1 =>
                Expr.jnz (Arg.var co1.1)
                  (.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun p => Expr.jump J1.1 (Arg.var p.1, ())) Blocks.nil)
                    (fun Jb =>
                      Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 0, ()) } fun cc0 =>
                      Expr.jnz (Arg.var cc0.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                        (Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                     args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 2, ()) }
                          fun cc2 =>
                          Expr.jnz (Arg.var cc2.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                            (Expr.jump Jb.1 (Arg.imm 0, ())))))
                  (.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun p => Expr.jump J1.1 (Arg.var p.1, ())) Blocks.nil)
                    (fun Jc =>
                      Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 1, ()) } fun cc1 =>
                      Expr.jnz (Arg.var cc1.1) (Expr.jump Jc.1 (Arg.imm 1, ()))
                        (Expr.let_ { sig := [i64, i64],
                                     code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                     args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 3, ()) }
                          fun cc3 =>
                          Expr.jnz (Arg.var cc3.1) (Expr.jump Jc.1 (Arg.imm 1, ()))
                            (Expr.jump Jc.1 (Arg.imm 0, ()))))))))) ml := by
  have hclsN := vkcb_bv64_ofNat_toNat hc64
  apply wp_join_group (ts := [i64])
    (P := fun (flBv, ()) ml1 =>
      ml1 = ml ∧ flBv = BitVec.ofNat 64 (vkcbSelectOneFlag opBv.toNat 0 c))
  · rintro _Jf ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  intro _Jf _hJf
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hop0 : opBv.toNat = 0 := by rw [hc]; rfl
        apply vkcb_wp_passthru1 _hJf; intro _Ja _hJa
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h1 : c = 1 := by have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
              exact ⟨rfl, by simp [vkcbSelectOneFlag, hop0, h1]⟩
          · ftactic =>
              have h2 : c = 2 := by have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
              exact ⟨rfl, by simp [vkcbSelectOneFlag, hop0, h2]⟩
          · ftactic =>
              rename_i hne1
              have h1 : c ≠ 1 := fun e => hne1 (by rw [e]; rfl)
              have h2 : c ≠ 2 := fun e => hc (by rw [e]; rfl)
              exact ⟨rfl, by simp [vkcbSelectOneFlag, hop0, h1, h2]⟩
    ftactic =>
      have hne0 := hc
      apply vkcb_wp_passthru1 _hJf; intro _J1 _hJ1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hop1 : opBv.toNat = 1 := by rw [hc]; rfl
            apply vkcb_wp_passthru1 _hJ1; intro _Jb _hJb
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h0 : c = 0 := by
                    have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
                  exact ⟨rfl, by simp [vkcbSelectOneFlag, hop1, h0]⟩
              · ftactic =>
                  have h2 : c = 2 := by
                    have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
                  exact ⟨rfl, by simp [vkcbSelectOneFlag, hop1, h2]⟩
              · ftactic =>
                  rename_i hne0c
                  have h0 : c ≠ 0 := fun e => hne0c (by rw [e]; rfl)
                  have h2 : c ≠ 2 := fun e => hc (by rw [e]; rfl)
                  exact ⟨rfl, by simp [vkcbSelectOneFlag, hop1, h0, h2]⟩
        ftactic =>
          have hop2 : opBv.toNat = 2 := by
            have hn0 : opBv.toNat ≠ 0 := fun e => hne0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
            have hn1 : opBv.toNat ≠ 1 := fun e => hc (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
            omega
          apply vkcb_wp_passthru1 _hJ1; intro _Jc _hJc
          sym =>
            fsteps_nogrp
            · ftactic =>
                have h1 : c = 1 := by
                  have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
                exact ⟨rfl, by simp [vkcbSelectOneFlag, hop2, h1]⟩
            · ftactic =>
                have h3 : c = 3 := by
                  have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
                exact ⟨rfl, by simp [vkcbSelectOneFlag, hop2, h3]⟩
            · ftactic =>
                rename_i hne1
                have h1 : c ≠ 1 := fun e => hne1 (by rw [e]; rfl)
                have h3 : c ≠ 3 := fun e => hc (by rw [e]; rfl)
                exact ⟨rfl, by simp [vkcbSelectOneFlag, hop2, h1, h3]⟩

private theorem vkcb_select_flag_b_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ml : Mem 64} {opBv : BitVec 64} {c : Nat} (hopLe : opBv.toNat ≤ 2) (hc64 : c < 2 ^ 64)
    {body : Tup Val [i64] → Expr Val Cont rs}
    (hCont : wp Γ Q X (body (BitVec.ofNat 64 (vkcbSelectOneFlag opBv.toNat 1 c), ())) ml) :
    wp Γ Q X
      (.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil)
        (fun Jf =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                      args := (Arg.var opBv, Arg.imm 0, ()) } fun co0 =>
          Expr.jnz (Arg.var co0.1)
            (.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p => Expr.jump Jf.1 (Arg.var p.1, ())) Blocks.nil)
              (fun Ja =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                            args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 1, ()) } fun cc1 =>
                Expr.jnz (Arg.var cc1.1) (Expr.jump Ja.1 (Arg.imm 1, ()))
                  (Expr.jump Ja.1 (Arg.imm 0, ()))))
            (.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p => Expr.jump Jf.1 (Arg.var p.1, ())) Blocks.nil)
              (fun J1 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                            args := (Arg.var opBv, Arg.imm 1, ()) } fun co1 =>
                Expr.jnz (Arg.var co1.1)
                  (.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun p => Expr.jump J1.1 (Arg.var p.1, ())) Blocks.nil)
                    (fun Jb =>
                      Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 0, ()) } fun cc0 =>
                      Expr.jnz (Arg.var cc0.1) (Expr.jump Jb.1 (Arg.imm 1, ()))
                        (Expr.jump Jb.1 (Arg.imm 0, ()))))
                  (.group (sig := [[i64]])
                    (fun _ => Blocks.cons (fun p => Expr.jump J1.1 (Arg.var p.1, ())) Blocks.nil)
                    (fun Jc =>
                      Expr.let_ { sig := [i64, i64],
                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool (by decide),
                                  args := (Arg.var (BitVec.ofNat 64 c), Arg.imm 0, ()) } fun cc0 =>
                      Expr.jnz (Arg.var cc0.1) (Expr.jump Jc.1 (Arg.imm 3, ()))
                        (Expr.jump Jc.1 (Arg.imm 0, ())))))))) ml := by
  have hclsN := vkcb_bv64_ofNat_toNat hc64
  apply wp_join_group (ts := [i64])
    (P := fun (flBv, ()) ml1 =>
      ml1 = ml ∧ flBv = BitVec.ofNat 64 (vkcbSelectOneFlag opBv.toNat 1 c))
  · rintro _Jf ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hCont
  intro _Jf _hJf
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hop0 : opBv.toNat = 0 := by rw [hc]; rfl
        apply vkcb_wp_passthru1 _hJf; intro _Ja _hJa
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h1 : c = 1 := by have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
              exact ⟨rfl, by simp [vkcbSelectOneFlag, hop0, h1]⟩
          · ftactic =>
              have h1 : c ≠ 1 := fun e => hc (by rw [e]; rfl)
              exact ⟨rfl, by simp [vkcbSelectOneFlag, hop0, h1]⟩
    ftactic =>
      have hne0 := hc
      apply vkcb_wp_passthru1 _hJf; intro _J1 _hJ1
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hop1 : opBv.toNat = 1 := by rw [hc]; rfl
            apply vkcb_wp_passthru1 _hJ1; intro _Jb _hJb
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h0 : c = 0 := by
                    have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
                  exact ⟨rfl, by simp [vkcbSelectOneFlag, hop1, h0]⟩
              · ftactic =>
                  have h0 : c ≠ 0 := fun e => hc (by rw [e]; rfl)
                  exact ⟨rfl, by simp [vkcbSelectOneFlag, hop1, h0]⟩
        ftactic =>
          have hop2 : opBv.toNat = 2 := by
            have hn0 : opBv.toNat ≠ 0 := fun e => hne0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
            have hn1 : opBv.toNat ≠ 1 := fun e => hc (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
            omega
          apply vkcb_wp_passthru1 _hJ1; intro _Jc _hJc
          sym =>
            fsteps_nogrp
            · ftactic =>
                have h0 : c = 0 := by
                  have := congrArg BitVec.toNat hc; rw [hclsN] at this; exact this
                exact ⟨rfl, by simp [vkcbSelectOneFlag, hop2, h0]⟩
            · ftactic =>
                have h0 : c ≠ 0 := fun e => hc (by rw [e]; rfl)
                exact ⟨rfl, by simp [vkcbSelectOneFlag, hop2, h0]⟩

/-- 13. `brep_vkcb_select_bool_faces`: exact Requicha Boolean face survival & flip flags. -/
public theorem vkcb_select_bool_faces_wp (Γ : Env) :
    ∀ xs m Q X, vkcbSelectBoolFacesSpec xs m Q X →
      Func.wp Γ brep_vkcb_select_bool_faces.body xs m Q X := by
  dsimp [brep_vkcb_select_bool_faces, vkcbSelectBoolFacesSpec]
  rintro ⟨opBv, saPtr, sbPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hSaNe, hSbNe, outAPtr, outBPtr, cellsA, cellsB, R, mR, hRmR, hSaRo, hSbRo,
      hMem0, hQ⟩)
  · unfold Func.wp brep_vkcb_select_bool_faces_body
    rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  have hHold : VkcbHold (∀ rc m',
      (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate) →
      (rc = 1#64 ↔ opBv.toNat ≤ 2 ∧ VkcbSelectSideValid cellsA ∧ VkcbSelectSideValid cellsB) →
      (if rc = 1#64 then
          (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags opBv.toNat 0 cellsA) ⋆
            VkcbWord64ArrayAt outBPtr (vkcbSelectSideFlags opBv.toNat 1 cellsB) ⋆ R) m'
        else m' = m) → Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hF3 : VkcbHold (¬ (opBv.toNat ≤ 2 ∧ VkcbSelectSideValid cellsA ∧
      VkcbSelectSideValid cellsB) → Q (3#64, ()) m) :=
    ⟨fun hN => hHold.val 3#64 m (Or.inr rfl)
      (vkcb_fail_iff (k := 3) (by decide) (by decide) hN) (by simp)⟩
  rcases hSaRo with ⟨cAPtr, hALen59, hANz, lCA, lNA, lOutA, hARo⟩
  rcases hSbRo with ⟨cBPtr, hBLen59, hBNz, lCB, lNB, lOutB, hBRo⟩
  have hEq0 : (Eq mR ⋆
      (VkcbWord64Slots outAPtr cellsA.length ⋆ VkcbWord64Slots outBPtr cellsB.length)) m := by
    fperm hMem0
  have lNA0 := loadVal_frame hEq0 lNA; have lNB0 := loadVal_frame hEq0 lNB
  have lCA0 := loadVal_frame hEq0 lCA; have lCB0 := loadVal_frame hEq0 lCB
  have lOutA0 := loadVal_frame hEq0 lOutA; have lOutB0 := loadVal_frame hEq0 lOutB
  have hna64 : cellsA.length < 2 ^ 64 := by omega
  have hnb64 : cellsB.length < 2 ^ 64 := by omega
  have h0n : (0 : BitVec 64).toNat = 0 := rfl; have h2n : (2 : BitVec 64).toNat = 2 := rfl
  have h3n : (3 : BitVec 64).toNat = 3 := rfl
  have h16384 : (16384 : BitVec 64).toNat = 16384 := rfl
  unfold Func.wp brep_vkcb_select_bool_faces_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hF3.val fun h => by have := h.1; rw [h2n] at hc; omega
    ftactic =>
      rename_i hopOk _
      have hopLe : opBv.toNat ≤ 2 := by rw [h2n] at hopOk; omega
      sym =>
        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lNA0
        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lNB0
        fsteps_nogrp
        · ftactic =>
            exact hF3.val fun h => by
              have := h.2.1.1; unfold vkabMaxCount at this
              rw [h16384, Nat.mod_eq_of_lt hna64] at hc; omega
        · ftactic =>
            exact hF3.val fun h => by
              have := h.2.2.1; unfold vkabMaxCount at this
              rw [h16384, Nat.mod_eq_of_lt hnb64] at hc; omega
        ftactic =>
          rename_i hnaOk
          have hnaMax : cellsA.length ≤ vkabMaxCount := by
            unfold vkabMaxCount; rw [h16384, Nat.mod_eq_of_lt hna64] at hnaOk; omega
          have hnbMax : cellsB.length ≤ vkabMaxCount := by
            unfold vkabMaxCount; rw [h16384, Nat.mod_eq_of_lt hnb64] at hc; omega
          sym =>
            fsteps_nogrp; ftactic =>
              apply wp_join_group (ts := []) (P := fun () ml => ml = m)
              rotate_left
              · intro _Ja _hJa
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hPos : 0 < cellsA.length := by
                        rw [h0n, Nat.mod_eq_of_lt hna64] at hc; omega
                      have ⟨_, _⟩ := hANz hPos
                      sym =>
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lCA0
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lOutA0
                        fsteps_nogrp; ftactic => exact rfl
                  · ftactic => exact rfl
              rintro _Ja ⟨⟩ m rfl
              sym =>
                fsteps_nogrp; ftactic =>
                  apply wp_join_group (ts := []) (P := fun () ml => ml = m)
                  rotate_left
                  · intro _Jb _hJb
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hPos : 0 < cellsB.length := by
                            rw [h0n, Nat.mod_eq_of_lt hnb64] at hc; omega
                          have ⟨_, _⟩ := hBNz hPos
                          sym =>
                            fsteps_nogrp; ftactic => apply vkcb_wp_load64 lCB0
                            fsteps_nogrp; ftactic => apply vkcb_wp_load64 lOutB0
                            fsteps_nogrp; ftactic => exact rfl
                      · ftactic => exact rfl
                  rintro _Jb ⟨⟩ m rfl
                  sym =>
                    fsteps_nogrp; ftactic =>
                      apply wp_while_nat (ts := [i64])
                        (I := fun (iBv, ()) ml => ml = m ∧ iBv.toNat ≤ cellsA.length ∧
                          ∀ (k : Nat) (hk : k < iBv.toNat) (hkL : k < cellsA.length),
                            (cellsA[k]'hkL).cls ≤ vkcbClsCoincOpp)
                        (V := fun (iBv, ()) _ => cellsA.length - iBv.toNat)
                      · exact ⟨rfl, Nat.zero_le _, fun _ hk _ => by simp [Arg.val] at hk⟩
                      rintro _Jl ⟨iBv, ⟨⟩⟩ m ⟨rfl, hiLe, hApre⟩ _hJl
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hiLt : iBv.toNat < cellsA.length := by
                              rw [Nat.mod_eq_of_lt hna64] at hc; omega
                            have hAddr := vkcb_bv64_mul_off cAPtr iBv 16
                            have ⟨_, hcls64, _, lcls⟩ := hARo iBv.toNat hiLt
                            rw [← hAddr] at lcls; have lclsM := loadVal_frame hEq0 lcls
                            sym =>
                              fsteps_nogrp; ftactic => apply vkcb_wp_load64 lCA0
                              fsteps_nogrp; ftactic => apply vkcb_wp_load64 lclsM
                              fsteps_nogrp
                              · ftactic =>
                                  exact hF3.val fun h => by
                                    have := h.2.1.2 _ (List.getElem_mem hiLt)
                                    unfold vkcbClsCoincOpp at this
                                    rw [h3n, Nat.mod_eq_of_lt hcls64] at hc; omega
                              · ftactic =>
                                  have hi1 := vkcb_bv64_add1_toNat (x := iBv) (by omega)
                                  refine ⟨⟨rfl, by omega, fun k hk hkL => ?_⟩, by omega⟩
                                  by_cases hkeq : k = iBv.toNat
                                  · subst hkeq; rw [h3n, Nat.mod_eq_of_lt hcls64] at hc; omega
                                  · exact hApre k (by omega) hkL
                        ftactic =>
                          have hiEq : iBv.toNat = cellsA.length := by
                            rw [Nat.mod_eq_of_lt hna64] at hc; omega
                          have hAValid : VkcbSelectSideValid cellsA :=
                            ⟨hnaMax, fun c hm => by
                              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
                              exact hApre k (by omega) hk⟩
                          sym =>
                            fsteps_nogrp; ftactic =>
                              apply wp_while_nat (ts := [i64])
                                (I := fun (jBv, ()) ml => ml = m ∧ jBv.toNat ≤ cellsB.length ∧
                                  ∀ (k : Nat) (hk : k < jBv.toNat) (hkL : k < cellsB.length),
                                    (cellsB[k]'hkL).cls ≤ vkcbClsCoincOpp)
                                (V := fun (jBv, ()) _ => cellsB.length - jBv.toNat)
                              · exact ⟨rfl, Nat.zero_le _, fun _ hk _ => by simp [Arg.val] at hk⟩
                              rintro _Jl ⟨jBv, ⟨⟩⟩ m ⟨rfl, hjLe, hBpre⟩ _hJl
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hjLt : jBv.toNat < cellsB.length := by
                                      rw [Nat.mod_eq_of_lt hnb64] at hc; omega
                                    have hAddr := vkcb_bv64_mul_off cBPtr jBv 16
                                    have ⟨_, hcls64, _, lcls⟩ := hBRo jBv.toNat hjLt
                                    rw [← hAddr] at lcls; have lclsM := loadVal_frame hEq0 lcls
                                    sym =>
                                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lCB0
                                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lclsM
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact hF3.val fun h => by
                                            have := h.2.2.2 _ (List.getElem_mem hjLt)
                                            unfold vkcbClsCoincOpp at this
                                            rw [h3n, Nat.mod_eq_of_lt hcls64] at hc; omega
                                      · ftactic =>
                                          have hj1 := vkcb_bv64_add1_toNat (x := jBv) (by omega)
                                          refine ⟨⟨rfl, by omega, fun k hk hkL => ?_⟩, by omega⟩
                                          by_cases hkeq : k = jBv.toNat
                                          · subst hkeq; rw [h3n, Nat.mod_eq_of_lt hcls64] at hc
                                            omega
                                          · exact hBpre k (by omega) hkL
                                ftactic =>
                                  have hjEq : jBv.toNat = cellsB.length := by
                                    rw [Nat.mod_eq_of_lt hnb64] at hc; omega
                                  have hBValid : VkcbSelectSideValid cellsB :=
                                    ⟨hnbMax, fun c hm => by
                                      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
                                      exact hBpre k (by omega) hk⟩
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                      apply wp_while_nat (ts := [i64])
                                        (I := fun (iBv, ()) ml => iBv.toNat ≤ cellsA.length ∧
                                          (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags
                                             opBv.toNat 0 (cellsA.take iBv.toNat)) ⋆
                                           VkcbWord64Slots
                                             (outAPtr + BitVec.ofNat 64 (8 * iBv.toNat))
                                             (cellsA.length - iBv.toNat) ⋆
                                           VkcbWord64Slots outBPtr cellsB.length ⋆ Eq mR) ml)
                                        (V := fun (iBv, ()) _ => cellsA.length - iBv.toNat)
                                      · refine ⟨Nat.zero_le _, ?_⟩
                                        simp only [Arg.val, show (0 : BitVec 64).toNat = 0 from rfl,
                                          List.take_zero, vkcbSelectSideFlags, List.map_nil,
                                          VkcbWord64ArrayAt, Nat.mul_zero, BitVec.add_zero,
                                          Nat.sub_zero]
                                        fperm hMem0
                                      rintro _Jl ⟨iBv, ⟨⟩⟩ ml ⟨hiLe, hMl⟩ _hJl
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hiLt : iBv.toNat < cellsA.length := by
                                              rw [Nat.mod_eq_of_lt hna64] at hc; omega
                                            have hEqMl : (Eq mR ⋆
                                                (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags
                                                   opBv.toNat 0 (cellsA.take iBv.toNat)) ⋆
                                                 VkcbWord64Slots
                                                   (outAPtr + BitVec.ofNat 64 (8 * iBv.toNat))
                                                   (cellsA.length - iBv.toNat) ⋆
                                                 VkcbWord64Slots outBPtr cellsB.length)) ml := by
                                              fperm hMl
                                            have hAddr := vkcb_bv64_mul_off cAPtr iBv 16
                                            have ⟨_, hcls64, _, lcls⟩ := hARo iBv.toNat hiLt
                                            rw [← hAddr] at lcls
                                            have lclsM := loadVal_frame hEqMl lcls
                                            have lCAM := loadVal_frame hEqMl lCA
                                            have lOutAM := loadVal_frame hEqMl lOutA
                                            let fl := vkcbSelectOneFlag opBv.toNat 0
                                              (cellsA[iBv.toNat]'hiLt).cls
                                            have hFlLt : fl < 2 ^ 64 := by
                                              dsimp [fl, vkcbSelectOneFlag]
                                              repeat (split <;> try decide)
                                            sym =>
                                              fsteps_nogrp; ftactic => apply vkcb_wp_load64 lCAM
                                              fsteps_nogrp; ftactic => apply vkcb_wp_load64 lclsM
                                              fsteps_nogrp; ftactic =>
                                                apply vkcb_select_flag_a_wp hopLe hcls64
                                                have hLenFl : (vkcbSelectSideFlags opBv.toNat 0
                                                    (cellsA.take iBv.toNat)).length = iBv.toNat :=
                                                  by simp [vkcbSelectSideFlags]; omega
                                                have hRem : cellsA.length - iBv.toNat =
                                                    (cellsA.length - (iBv.toNat + 1)) + 1 := by
                                                  omega
                                                have hMl' : (VkcbWord64ArrayAt outAPtr
                                                    (vkcbSelectSideFlags opBv.toNat 0
                                                      (cellsA.take iBv.toNat)) ⋆
                                                    VkcbWord64Slots (outAPtr + BitVec.ofNat 64
                                                      (8 * (vkcbSelectSideFlags opBv.toNat 0
                                                        (cellsA.take iBv.toNat)).length))
                                                      ((cellsA.length - (iBv.toNat + 1)) + 1) ⋆
                                                    (VkcbWord64Slots outBPtr cellsB.length ⋆
                                                      Eq mR)) ml := by
                                                  rw [hLenFl, ← hRem]; fperm hMl
                                                obtain ⟨hOkSt, hSt⟩ :=
                                                  vkcb_word64Slots_store_nat_at hFlLt hMl'
                                                have hAddrO := vkcb_bv64_mul_off outAPtr iBv 8
                                                rw [hLenFl] at hOkSt hSt; rw [← hAddrO] at hOkSt
                                                sym =>
                                                  fsteps_nogrp; ftactic =>
                                                    apply vkcb_wp_load64 lOutAM
                                                  fsteps_nogrp; ftactic =>
                                                    apply vkcb_wp_store64 hOkSt
                                                  fsteps_nogrp; ftactic =>
                                                    have hi1 := vkcb_bv64_add1_toNat (x := iBv)
                                                      (by omega)
                                                    refine ⟨⟨by omega, ?_⟩, by omega⟩
                                                    rw [hi1, List.take_succ_eq_append_getElem hiLt]
                                                    unfold vkcbSelectSideFlags at hSt ⊢
                                                    rw [List.map_append, List.map_singleton, hAddrO]
                                                    fperm hSt
                                        ftactic =>
                                          have hiEq : iBv.toNat = cellsA.length := by
                                            rw [Nat.mod_eq_of_lt hna64] at hc; omega
                                          rw [hiEq, List.take_length, Nat.sub_self] at hMl
                                          simp only [VkcbWord64Slots] at hMl
                                          sym =>
                                            fsteps_nogrp; ftactic =>
                                              apply wp_while_nat (ts := [i64])
                                                (I := fun (jBv, ()) ml2 =>
                                                  jBv.toNat ≤ cellsB.length ∧
                                                  (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags
                                                     opBv.toNat 0 cellsA) ⋆
                                                   VkcbWord64ArrayAt outBPtr (vkcbSelectSideFlags
                                                     opBv.toNat 1 (cellsB.take jBv.toNat)) ⋆
                                                   VkcbWord64Slots
                                                     (outBPtr + BitVec.ofNat 64 (8 * jBv.toNat))
                                                     (cellsB.length - jBv.toNat) ⋆ Eq mR) ml2)
                                                (V := fun (jBv, ()) _ => cellsB.length - jBv.toNat)
                                              · refine ⟨Nat.zero_le _, ?_⟩
                                                simp only [Arg.val,
                                                  show (0 : BitVec 64).toNat = 0 from rfl,
                                                  List.take_zero, vkcbSelectSideFlags, List.map_nil,
                                                  VkcbWord64ArrayAt, Nat.mul_zero, BitVec.add_zero,
                                                  Nat.sub_zero]
                                                fperm hMl
                                              rintro _Jl ⟨jBv, ⟨⟩⟩ ml2 ⟨hjLe, hMl2⟩ _hJl
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hjLt : jBv.toNat < cellsB.length := by
                                                      rw [Nat.mod_eq_of_lt hnb64] at hc; omega
                                                    have hEqMl2 : (Eq mR ⋆
                                                        (VkcbWord64ArrayAt outAPtr
                                                           (vkcbSelectSideFlags opBv.toNat 0
                                                             cellsA) ⋆
                                                         VkcbWord64ArrayAt outBPtr
                                                           (vkcbSelectSideFlags opBv.toNat 1
                                                             (cellsB.take jBv.toNat)) ⋆
                                                         VkcbWord64Slots (outBPtr + BitVec.ofNat 64
                                                           (8 * jBv.toNat))
                                                           (cellsB.length - jBv.toNat))) ml2 := by
                                                      fperm hMl2
                                                    have hAddr := vkcb_bv64_mul_off cBPtr jBv 16
                                                    have ⟨_, hcls64, _, lcls⟩ := hBRo jBv.toNat hjLt
                                                    rw [← hAddr] at lcls
                                                    have lclsM := loadVal_frame hEqMl2 lcls
                                                    have lCBM := loadVal_frame hEqMl2 lCB
                                                    have lOutBM := loadVal_frame hEqMl2 lOutB
                                                    let fl := vkcbSelectOneFlag opBv.toNat 1
                                                      (cellsB[jBv.toNat]'hjLt).cls
                                                    have hFlLt : fl < 2 ^ 64 := by
                                                      dsimp [fl, vkcbSelectOneFlag]
                                                      repeat (split <;> try decide)
                                                    sym =>
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkcb_wp_load64 lCBM
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkcb_wp_load64 lclsM
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkcb_select_flag_b_wp hopLe hcls64
                                                        have hLenFl : (vkcbSelectSideFlags
                                                            opBv.toNat 1
                                                            (cellsB.take jBv.toNat)).length =
                                                            jBv.toNat := by
                                                          simp [vkcbSelectSideFlags]; omega
                                                        have hRem : cellsB.length - jBv.toNat =
                                                            (cellsB.length - (jBv.toNat + 1)) +
                                                              1 := by omega
                                                        have hMl2' : (VkcbWord64ArrayAt outBPtr
                                                            (vkcbSelectSideFlags opBv.toNat 1
                                                              (cellsB.take jBv.toNat)) ⋆
                                                            VkcbWord64Slots (outBPtr +
                                                              BitVec.ofNat 64 (8 *
                                                                (vkcbSelectSideFlags opBv.toNat 1
                                                                  (cellsB.take jBv.toNat)).length))
                                                              ((cellsB.length - (jBv.toNat + 1)) +
                                                                1) ⋆
                                                            (VkcbWord64ArrayAt outAPtr
                                                              (vkcbSelectSideFlags opBv.toNat 0
                                                                cellsA) ⋆ Eq mR)) ml2 := by
                                                          rw [hLenFl, ← hRem]; fperm hMl2
                                                        obtain ⟨hOkSt, hSt⟩ :=
                                                          vkcb_word64Slots_store_nat_at hFlLt hMl2'
                                                        have hAddrO :=
                                                          vkcb_bv64_mul_off outBPtr jBv 8
                                                        rw [hLenFl] at hOkSt hSt
                                                        rw [← hAddrO] at hOkSt
                                                        sym =>
                                                          fsteps_nogrp; ftactic =>
                                                            apply vkcb_wp_load64 lOutBM
                                                          fsteps_nogrp; ftactic =>
                                                            apply vkcb_wp_store64 hOkSt
                                                          fsteps_nogrp; ftactic =>
                                                            have hj1 := vkcb_bv64_add1_toNat
                                                              (x := jBv) (by omega)
                                                            refine ⟨⟨by omega, ?_⟩, by omega⟩
                                                            rw [hj1,
                                                              List.take_succ_eq_append_getElem hjLt]
                                                            unfold vkcbSelectSideFlags at hSt ⊢
                                                            rw [List.map_append, List.map_singleton,
                                                              hAddrO]; fperm hSt
                                                ftactic =>
                                                  have hjEq : jBv.toNat = cellsB.length := by
                                                    rw [Nat.mod_eq_of_lt hnb64] at hc; omega
                                                  rw [hjEq, List.take_length, Nat.sub_self] at hMl2
                                                  simp only [VkcbWord64Slots] at hMl2
                                                  apply hHold.val 1#64 ml2 (Or.inl rfl)
                                                    ⟨fun _ => ⟨hopLe, hAValid, hBValid⟩,
                                                      fun _ => rfl⟩
                                                  simp only [↓reduceIte]
                                                  have hW := vkcb_sep_eq_weaken (fperm% hMl2 :
                                                    ((VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags
                                                        opBv.toNat 0 cellsA) ⋆
                                                      VkcbWord64ArrayAt outBPtr (vkcbSelectSideFlags
                                                        opBv.toNat 1 cellsB)) ⋆ Eq mR) ml2) hRmR
                                                  fperm hW

#assert_std3 vkcb_eval_csg_aux_range
#assert_std3 vkcb_classify_csg_q_range
#assert_std3 vkcb_i64Array_join_slots
#assert_std3 vkcb_csg_hdr_bounds
#assert_std3 vkcb_classify_csg_q_wp
#assert_std3 vkcb_select_bool_faces_wp

end LeanQbe.T.Examples.BRep.Proofs
