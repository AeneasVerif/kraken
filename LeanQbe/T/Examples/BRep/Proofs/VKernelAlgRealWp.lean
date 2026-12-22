/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-! Layer 2 `VkAlgReal` bisection, refinement, & comparison WPs (`<= std3`, complete proofs). -/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref LeanQbe.T.Examples.BRep.Src.VKernelAlg LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Stack-Slot, Positive-Denominator, & Call-Combinator Helpers -/

private def VkSlot8 (p : BitVec 64) : Mem 64 → Prop := fun m => ∃ v : BitVec 64, cell64 p v m

private theorem vk_slot8_of_cell {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (VkSlot8 p ⋆ R) m := sep_mono (fun _ h => ⟨v, h⟩) hm

private theorem vk_slot8_2 {p1 p2 v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ R) m) : (VkSlot8 p1 ⋆ VkSlot8 p2 ⋆ R) m :=
  fperm% (vk_slot8_of_cell (fperm% (vk_slot8_of_cell (fperm% hm : (cell64 p1 v1 ⋆ _) m)) :
    (cell64 p2 v2 ⋆ _) m))

private theorem vk_sep_split_eq {P R : Mem 64 → Prop} {mF : Mem 64} (hmF : (P ⋆ R) mF) :
    ∃ mR, R mR ∧ (P ⋆ Eq mR) mF := by
  obtain ⟨mL, mR, hu, hdj, hL, hR⟩ := sep_iff.mp hmF
  exact ⟨mR, hR, sep_iff.mpr ⟨mL, mR, hu, hdj, hL, rfl⟩⟩

private theorem vk_stack8_of_eq_bytes0 {p : BitVec 64} {P : Mem 64 → Prop} {m m' : Mem 64}
    (hm : P m) (hEq : (Eq m ⋆ bytes p (Int.toBytes 8 (0#64).toInt)) m') :
    (cell64 p 0#64 ⋆ P) m' := by
  obtain ⟨m1, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hEq
  have hc : cell64 p 0#64 m2 := by rw [cell64_eq_cell]; exact hbs
  exact fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hc⟩)

private theorem vk_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop} {m_out : Mem 64}
    (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp (fperm% hm : (P ⋆ cell64 p v) m_out)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl,
    array64_to_region (xs := [v]) (by simp) (by rw [array64_cons, array64_nil, sep_emp]; exact hc)⟩,
    hQ m1 hP⟩

private theorem vk_stack8_exit_slot {p : BitVec 64} {P Q : Mem 64 → Prop} {m_out : Mem 64}
    (hm : (VkSlot8 p ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, ⟨v, hv⟩, hP⟩ := sep_iff.mp hm
  exact vk_stack8_exit (sep_iff.mpr ⟨m1, m2, hu, hdj, hv, hP⟩) hQ

private theorem vk_prefix12_to_limbs {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) :
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt at hm; exact fperm% hm

private theorem vk_limbs_to_prefix12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 48 ⋆ R) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m := by
  unfold VkAlgArenaPrefixAt; exact fperm% hm

private theorem vk_pos_mul {limbs : List Nat} {a b c : VkAlgNumModel}
    (ha : VkAlgNumWf limbs a) (hb : VkAlgNumWf limbs b) (hc : VkAlgNumWf limbs c)
    (haP : 0 < a.len) (haN : a.neg = 0) (hbP : 0 < b.len) (hbN : b.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a * vkAlgNumVal limbs b) :
    0 < c.len ∧ c.neg = 0 :=
  (vkAlgNumVal_gt_zero_iff hc).mp (by
    rw [hVal]; exact Int.mul_pos ((vkAlgNumVal_gt_zero_iff ha).mpr ⟨haP, haN⟩)
      ((vkAlgNumVal_gt_zero_iff hb).mpr ⟨hbP, hbN⟩))

private theorem vk_pos_dbl {limbs : List Nat} {a c : VkAlgNumModel}
    (ha : VkAlgNumWf limbs a) (hc : VkAlgNumWf limbs c) (haP : 0 < a.len) (haN : a.neg = 0)
    (hVal : vkAlgNumVal limbs c = vkAlgNumVal limbs a + vkAlgNumVal limbs a) :
    0 < c.len ∧ c.neg = 0 := by
  have hva := (vkAlgNumVal_gt_zero_iff ha).mpr ⟨haP, haN⟩
  exact (vkAlgNumVal_gt_zero_iff hc).mp (by rw [hVal]; omega)

private theorem vk_intSign_cases (z : Int) :
    vkAlgIntSign z = -1 ∨ vkAlgIntSign z = 0 ∨ vkAlgIntSign z = 1 := by
  unfold vkAlgIntSign; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

private theorem vk_ratAt_open {p : BitVec 64} {q : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatAt p q ⋆ R) m) : (VkAlgNumAt p q.num ⋆ VkAlgNumAt (p + 32#64) q.den ⋆ R) m := by
  unfold VkAlgRatAt at hm; exact fperm% hm

private theorem vk_ratAt_close {p : BitVec 64} {n d : VkAlgNumModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt p n ⋆ VkAlgNumAt (p + 32#64) d ⋆ R) m) :
    (VkAlgRatAt p ⟨n, d⟩ ⋆ R) m := by unfold VkAlgRatAt; exact fperm% hm

private abbrev VkTmp4 (tp : BitVec 64) : Mem 64 → Prop :=
  VkAlgNumSlot (tp + 384#64) ⋆ VkAlgNumSlot (tp + 416#64) ⋆
  VkAlgNumSlot (tp + 448#64) ⋆ VkAlgNumSlot (tp + 480#64)

private theorem vk_p16_wf {ap lp tp : BitVec 64} {st : VkAlgArenaState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgArenaPrefixAt ap lp tp st 16 ⋆ R) m) : st.Wf :=
  (vkAlgArenaLimbsAt_open (fperm% (vk_prefix12_to_limbs (fperm% (vkAlg_prefix16_open12 hm) :
    (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)) : (VkAlgArenaLimbsAt _ _ _ _ ⋆ _) m)).1

private theorem vk_call_bi_mul_ret_chk {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hValRes, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hValRes hm'

private theorem vk_call_bi_add_chk {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {kErr kOk : Tup Val [i64] → Expr Val Cont rs}
    {hc : _} (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      wp Γ Q X (kErr (5#64, ())) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 0#64, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (kErr rc) (kOk rc)) m := by
  apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hValRes, hm'⟩ := h1Ok h1
      simp only [show (0#64).toNat % 2 = 1 ↔ False by decide, ↓reduceIte] at hValRes
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hValRes hm'

private theorem vk_call_copy_num {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dstPtr srcPtr : BitVec 64} {n : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (VkAlgNumSlot dstPtr ⋆ R) m) (hRoR : ∀ mR, R mR → VkAlgNumRoAt srcPtr n mR)
    (hk : ∀ m', (VkAlgNumAt dstPtr { n with pad := 0 } ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var dstPtr, Arg.var srcPtr, ()) k) m := by
  apply wp_call_of_spec; apply hCopy
  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]; exact ⟨n, R, hm, hRoR, hk⟩

private theorem vk_call_copy_rat {Γ : Env}
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    {dstPtr srcPtr : BitVec 64} {q : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (VkAlgRatSlot dstPtr ⋆ R) m) (hRoR : ∀ mR, R mR → VkAlgRatRoAt srcPtr q mR)
    (hk : ∀ m', (VkAlgRatAt dstPtr ⟨{ q.num with pad := 0 }, { q.den with pad := 0 }⟩ ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
      (Arg.var dstPtr, Arg.var srcPtr, ()) k) m := by
  apply wp_call_of_spec; apply hCopyRat
  dsimp only [vals, Arg.val, brepVkAlgCopyRatSpec]; exact ⟨q, R, hm, hRoR, hk⟩

private theorem vk_cmp_rat_cmp_p16 {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr oldV : BitVec 64}
    {st : VkAlgArenaState} {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 outPtr oldV ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hk : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ c : Int, (c = -1 ∨ c = 0 ∨ c = 1) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         cell64 outPtr (BitVec.ofInt 64 c) ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 outPtr oldV ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) k) m := by
  have hm12 := vkAlg_prefix16_open12 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  apply wp_call_of_spec; apply hRatCmp; dsimp only [vals, Arg.val, brepVkAlgRatCmpSpec]
  refine ⟨limbsPtr, tmpPtr, st, qa, qb, oldV, VkTmp4 tmpPtr ⋆ R,
    hInA.1, hInA.2.1, hInB.1, hInB.2.1, fperm% hm12, fun mF hmF => by
      obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF : (VkTmp4 tmpPtr ⋆ R) mF)
      have ⟨hA, hB⟩ := hRoR mR hR; exact ⟨vkAlgRatRoAt_lift hmEq hA, vkAlgRatRoAt_lift hmEq hB⟩,
    fun rc st' m' hRc hWf' hExt' hOk hErr => hk rc st' m' (vkAlg_statusOk_of_135 hRc) hWf' hExt'
      (fun h1 => let ⟨_, _, _, _, hm'⟩ := hOk h1
        ⟨vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs), vk_intSign_cases _,
          fperm% (vkAlg_prefix16_close12 (fperm% hm'))⟩)
      (fun hne => fperm% (vkAlg_prefix16_close12 (fperm% (hErr hne))))⟩

private theorem vk_call_rat_cmp_p16_chk {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr oldV : BitVec 64}
    {st : VkAlgArenaState} {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {kErr kOk : Tup Val [i64] → Expr Val Cont rs}
    {hc : _} (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 outPtr oldV ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 outPtr oldV ⋆ R) m' →
      wp Γ Q X (kErr (rc, ())) m')
    (hOk : ∀ (c : Int) (st' : VkAlgArenaState) (m' : Mem 64), (c = -1 ∨ c = 0 ∨ c = 1) →
      st'.Wf → st.Extends st' → (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 outPtr (BitVec.ofInt 64 c) ⋆ R) m' → wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (kErr rc) (kOk rc)) m := by
  apply vk_cmp_rat_cmp_p16 hRatCmp hInA hInB hm hRoR; intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic => have hNe : rc ≠ 1#64 := by assumption
                 exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic => have h1 : rc = 1#64 := by assumption
                 obtain ⟨c, hC, hm'⟩ := h1Ok h1; rw [h1]; exact hOk c st' m' hC hWf' hExt' hm'

private theorem vk_call_eval_p16_chk {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr pPtr xPtr outPtr limbsPtr tmpPtr oldV : BitVec 64}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {x : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {kErr kOk : Tup Val [i64] → Expr Val Cont rs} {hc : _}
    (hPolyIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n) (hInX : VkAlgRatInArena st x)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 outPtr oldV ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR ∧ VkAlgRatRoAt xPtr x mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 outPtr oldV ⋆ R) m' →
      wp Γ Q X (kErr (rc, ())) m')
    (hOk : ∀ (s : Int) (st' : VkAlgArenaState) (m' : Mem 64), (s = -1 ∨ s = 0 ∨ s = 1) →
      st'.Wf → st.Extends st' → (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 outPtr (BitVec.ofInt 64 s) ⋆ R) m' → wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_eval_rat_sgn"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var xPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (kErr rc) (kOk rc)) m := by
  have hm12 := vkAlg_prefix16_open12 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ xPtr = 0#64 ∨ outPtr = 0#64
  · left
    refine ⟨hN, ?_⟩; sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide)
      (vk_p16_wf (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m))
      (vkAlgArenaExtends_refl st) hm
  · right
    refine ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr (Or.inl h)),
      fun h => hN (Or.inr (Or.inr (Or.inl h))), fun h => hN (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, st, poly, x, oldV, _, hPolyIn, hInX.1, hInX.2.1, fperm% hm12,
      fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF : (VkTmp4 tmpPtr ⋆ R) mF)
        have ⟨hP, hX⟩ := hRoR mR hR; exact ⟨vkAlgPoly1RoAt_lift hmEq hP, vkAlgRatRoAt_lift hmEq hX⟩,
      fun rc st' m' hRc hWf' hExt' h1Ok h1Err => by
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hNe : rc ≠ 1#64 := by assumption
            exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt'
              (fperm% (vkAlg_prefix16_close12 (fperm% (h1Err hNe))))
          · ftactic =>
            have h1 : rc = 1#64 := by assumption
            obtain ⟨_, _, hm'⟩ := h1Ok h1; rw [h1]
            exact hOk _ st' m' (vk_intSign_cases _) hWf' hExt'
              (fperm% (vkAlg_prefix16_close12 (fperm% hm')))⟩

private theorem vk_call_bisect_chk {Γ : Env}
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec)
    {arenaPtr pPtr loPtr hiPtr sloBv midPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {lo hi : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {kErr kOk : Tup Val [i64] → Expr Val Cont rs} {hc : _}
    (hPolyIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hInLo : VkAlgRatInArena st lo) (hInHi : VkAlgRatInArena st hi)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgRatAt loPtr lo ⋆ VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatSlot loPtr ⋆
       VkAlgRatSlot hiPtr ⋆ VkAlgRatSlot midPtr ⋆ R) m' → wp Γ Q X (kErr (rc, ())) m')
    (hOk : ∀ (st' : VkAlgArenaState) (lo' hi' : VkAlgRatModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgRatInArena st' lo' → VkAlgRatInArena st' hi' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkAlgRatAt loPtr lo' ⋆
       VkAlgRatAt hiPtr hi' ⋆ VkAlgRatSlot midPtr ⋆ R) m' → wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_bisect_rat_step" (Arg.var arenaPtr, Arg.var pPtr, Arg.var loPtr, Arg.var hiPtr,
       Arg.var sloBv, Arg.var midPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (kErr rc) (kOk rc)) m := by
  apply wp_call_of_spec; apply hBisect; dsimp only [vals, Arg.val, brepVkAlgBisectRatStepSpec]
  refine ⟨limbsPtr, tmpPtr, st, poly, lo, hi, R, hPolyIn, hInLo, hInHi, hm, hRoR, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic => have hNe : rc ≠ 1#64 := by assumption
                 exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic => have h1 : rc = 1#64 := by assumption
                 obtain ⟨lo', hi', hLo', hHi', hm'⟩ := h1Ok h1
                 rw [h1]; exact hOk st' lo' hi' m' hWf' hExt' hLo' hHi' hm'

/-! ## 2. Function 15a: `brep_vkalg_bisect_rat_step_wp` -/

private theorem vk_bisect_close_err_rats {arenaPtr limbsPtr tmpPtr loPtr hiPtr midPtr : BitVec 64}
    {st' : VkAlgArenaState} {lo hi : VkAlgRatModel} {mR m' : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 48 ⋆
      VkTmp4 tmpPtr ⋆ VkAlgRatAt loPtr lo ⋆ VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) m') :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
     VkAlgRatSlot loPtr ⋆ VkAlgRatSlot hiPtr ⋆ VkAlgRatSlot midPtr ⋆ R) m' := by
  have hH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% hm : (VkAlgRatAt loPtr lo ⋆ _) m')) : (VkAlgRatAt hiPtr hi ⋆ _) m')
  have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hH)))
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h16 : (_ ⋆ Eq mR) m'))

public theorem brep_vkalg_bisect_rat_step_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hCmp : Γ.Has "brep_vkalg_bi_cmp" brepVkAlgBiCmpSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec) :
    ∀ xs m Q X, brepVkAlgBisectRatStepSpec xs m Q X →
      Func.wp Γ brep_vkalg_bisect_rat_step.body xs m Q X := by
  dsimp [brep_vkalg_bisect_rat_step]
  rintro ⟨arenaPtr, pPtr, loPtr, hiPtr, sloBv, midPtr, ⟨⟩⟩ m Q X
    ⟨limbsPtr, tmpPtr, st, poly, lo, hi, R, hPolyIn, hInLo, hInHi, hm0, hRoR, hQ⟩
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp (fperm% hm0 :
    ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatAt loPtr lo ⋆
      VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRatAt loPtr lo ⋆
      VkAlgRatAt hiPtr hi ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hPRoR := hRoR mR hRm
  have hLimbs0 := vk_prefix12_to_limbs (fperm% (vkAlg_prefix16_open12
    (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)) : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hLimbs0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨hLdLP0, _, _, hLdTmp0⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hCap0 := hWf.2.1; have hLLen0 := hWf.2.2.1
  have hArrRo0 := vkAlgU64ArrayAt_to_ro (by omega)
    (fperm% hmAr0 : (VkAlgU64ArrayAt limbsPtr st.limbs ⋆ _) m)
  have hLoRo0 := vkAlgRatAt_to_ro (fperm% hmEq0 : (VkAlgRatAt loPtr lo ⋆ _) m)
  have hHiRo0 := vkAlgRatAt_to_ro (fperm% hmEq0 : (VkAlgRatAt hiPtr hi ⋆ _) m)
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  have hI13 := vkAlg_bv64_idx32_k (k := 13#64) (c := 416#64)
  have hI14 := vkAlg_bv64_idx32_k (k := 14#64) (c := 448#64)
  have hLimbs0Hide : VkAlgHide _ := ⟨hLimbs0⟩; clear hm0 hmEq0 hLimbs0 hmAr0
  unfold Func.wp brep_vkalg_bisect_rat_step_body
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdTmp0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLP0; sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCmp
  dsimp only [vals, Arg.val, brepVkAlgBiCmpSpec]
  refine ⟨st.limbs, lo.den, hi.den, hArrRo0, hLoRo0.2, hHiRo0.2, hInLo.2.1.2, hInHi.2.1.2, ?_⟩
  apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
    ∃ (stJ : VkAlgArenaState) (loJ hiJ : VkAlgRatModel),
      stJ.Wf ∧ st.Extends stJ ∧ VkAlgRatInArena stJ loJ ∧ VkAlgRatInArena stJ hiJ ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stJ ⋆ VkAlgWordSlots tmpPtr 48 ⋆ VkTmp4 tmpPtr ⋆
       VkAlgRatAt loPtr loJ ⋆ VkAlgRatAt hiPtr hiJ ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) mJ)
  · rintro _Jd ⟨_rcJ, ⟨⟩⟩ mJ ⟨stJ, loJ, hiJ, hWfJ, hExtJ, hInLoJ, hInHiJ, hmJ⟩
    have hmJSp := vkAlgRatSlot_split (fperm% hmJ : (VkAlgRatSlot midPtr ⋆ _) mJ)
    have hmJHide : VkAlgHide _ := ⟨hmJSp⟩; clear hmJ hmJSp
    sym => fsteps_nogrp; ftactic =>
    apply vk_call_bi_add_chk (hAdd := hAdd) (hInA := hInLoJ.1) (hInB := hInHiJ.1)
    · exact fperm% hmJHide.val
    · exact fun mF hmF =>
        ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr loJ ⋆ _) mF)).1,
         (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt hiPtr hiJ ⋆ _) mF)).1⟩
    · intro st1 m1 hWf1 hExt1 hm1; sym => fsteps_nogrp; ftactic =>
      have hM := vkAlgRatSlot_join (fperm% hm1 :
        (VkAlgNumSlot midPtr ⋆ VkAlgNumSlot (midPtr + 32#64) ⋆ _) m1)
      exact hQ 5#64 st1 m1 vkAlg_statusOk_5 hWf1 (vkAlgArenaExtends_trans hExtJ hExt1)
        (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% hM))
    · intro st1 midN m1 hWf1 hExt1 hInMidN _ hm1
      have hExt01 := vkAlgArenaExtends_trans hExtJ hExt1
      have hInLo1 := (vkAlgRatInArena_extends hWfJ hWf1 hExt1 hInLoJ).1
      have hInHi1 := (vkAlgRatInArena_extends hWfJ hWf1 hExt1 hInHiJ).1
      sym => fsteps_nogrp; ftactic =>
      apply vk_call_bi_add_chk (hAdd := hAdd) (hInA := hInLo1.2.1) (hInB := hInLo1.2.1)
      · exact fperm% hm1
      · intro mF hmF
        let hLR := (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr loJ ⋆ _) mF)).2
        exact ⟨hLR, hLR⟩
      · intro st2 m2 hWf2 hExt2 hm2; sym => fsteps_nogrp; ftactic =>
        have sM := vkAlgNumAt_to_slot_sep (fperm% hm2 : (VkAlgNumAt midPtr midN ⋆ _) m2)
        have hM := vkAlgRatSlot_join (fperm% sM :
          (VkAlgNumSlot midPtr ⋆ VkAlgNumSlot (midPtr + 32#64) ⋆ _) m2)
        exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExt01 hExt2)
          (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% hM))
      · intro st2 midD m2 hWf2 hExt2 hInMidD hValMidD hm2
        have hExt02 := vkAlgArenaExtends_trans hExt01 hExt2
        have hInLo2 := (vkAlgRatInArena_extends hWf1 hWf2 hExt2 hInLo1).1
        have hInHi2 := (vkAlgRatInArena_extends hWf1 hWf2 hExt2 hInHi1).1
        have hMidDPos := vk_pos_dbl hInLo2.2.1.2 hInMidD.2 hInLo2.2.2.1 hInLo2.2.2.2
          (by rw [hValMidD, (vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInLo1.2.1).2])
        let midM : VkAlgRatModel := ⟨midN, midD⟩
        have hInMid2 : VkAlgRatInArena st2 midM :=
          ⟨(vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInMidN).1, hInMidD, hMidDPos.1, hMidDPos.2⟩
        have hm2Hide : VkAlgHide _ := ⟨vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm%
          (vk_ratAt_close (fperm% hm2 : (VkAlgNumAt midPtr midN ⋆
            VkAlgNumAt (midPtr + 32#64) midD ⋆ _) m2)))))⟩; clear hm2
        sym => fsteps_nogrp; ftactic =>
        rename_i smPtr bsSm _ _ _ _ done hDone mSm1 hmSm1Eq
        have hmSm1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm2Hide.val hmSm1Eq⟩
        have hRetErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
            vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
            (VkSlot8 smPtr ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
             VkAlgRatSlot loPtr ⋆ VkAlgRatSlot hiPtr ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) mE →
            ∃ m', (Eq m' ⋆ region smPtr 8) mE ∧ Q (rcE, ()) m' :=
          fun hRcE hNeE hWfE hExtE hmE => vk_stack8_exit_slot (fperm% hmE : (VkSlot8 smPtr ⋆ _) _)
            fun m' hm' => hQ _ _ m' hRcE hWfE hExtE (fun h => absurd h hNeE)
              (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m')))
        have hRetOk : ∀ {stE : VkAlgArenaState} {loE hiE : VkAlgRatModel} {mE : Mem 64},
            stE.Wf → st.Extends stE → VkAlgRatInArena stE loE → VkAlgRatInArena stE hiE →
            (VkSlot8 smPtr ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
             VkAlgRatAt loPtr loE ⋆ VkAlgRatAt hiPtr hiE ⋆ VkAlgRatSlot midPtr ⋆ Eq mR) mE →
            done (1#64, ()) mE := fun hWfE hExtE hLoE hHiE hmE => hDone (1#64, ()) _
          (vk_stack8_exit_slot (fperm% hmE : (VkSlot8 smPtr ⋆ _) _) fun m' hm' =>
            hQ 1#64 _ m' vkAlg_statusOk_1 hWfE hExtE (fun _ => ⟨_, _, hLoE, hHiE, fperm%
              (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m'))⟩) (fun h => absurd rfl h))
        (try dsimp only)
        apply vk_call_eval_p16_chk (hEval := hEval)
          (hPolyIn := (vkAlgListNumInArena_extends hWf hWf2 hExt02 hPolyIn).1) (hInX := hInMid2)
        · exact fperm% hmSm1Hide.val
        · exact fun mF hmF => ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPRoR,
            vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF)⟩
        · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hm3; sym => fsteps_nogrp; ftactic =>
          have sL := vkAlgRatAt_to_slot_sep (fperm% (vk_slot8_of_cell
            (fperm% hm3 : (cell64 smPtr 0#64 ⋆ _) m3)) : (VkAlgRatAt loPtr loJ ⋆ _) m3)
          have sM := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
            (fperm% sL : (VkAlgRatAt hiPtr hiJ ⋆ _) m3)) : (VkAlgRatAt midPtr midM ⋆ _) m3)
          exact hRetErr hRc3 hNe3 hWf3 (vkAlgArenaExtends_trans hExt02 hExt3) (fperm% sM)
        · intro sm st3 m3 _ hWf3 hExt3 hm3
          have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
          have hLdSm : loadVal m3 i64 smPtr = some (BitVec.ofInt 64 sm) :=
            loadVal_cell64 (fperm% hm3 : (cell64 smPtr _ ⋆ _) m3)
          have hInLo3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInLo2).1
          have hInHi3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInHi2).1
          have hInMid3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInMid2).1
          have hm3Hide : VkAlgHide _ :=
            ⟨vk_slot8_of_cell (fperm% hm3 : (cell64 smPtr _ ⋆ _) m3)⟩; clear hm3
          apply wp_join_group (ts := [i64]) (P := fun (_, ()) mF => done (1#64, ()) mF)
          · rintro _Jf ⟨_, ⟨⟩⟩ mF hFin; exact hFin
          intro Jf hJf; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSm; sym =>
            fsteps_nogrp
            · ftactic =>
              apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                (fperm% hm3Hide.val : (VkAlgRatAt loPtr loJ ⋆ _) m3)))
                (fun mF hmF => vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF))
              intro m4 hm4; sym => fsteps_nogrp; ftactic =>
              apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                (fperm% hm4 : (VkAlgRatAt hiPtr hiJ ⋆ _) m4)))
                (fun mF hmF => vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF))
              intro m5 hm5
              have sM := vkAlgRatAt_to_slot_sep (fperm% hm5 : (VkAlgRatAt midPtr midM ⋆ _) m5)
              have hInMid0 := vkAlgRatInArena_zeroPad hInMid3
              exact hJf (1#64, ()) m5 (hRetOk hWf3 hExt03 hInMid0 hInMid0 (fperm% sM))
            · ftactic =>
              apply wp_join_group (ts := [i64]) (P := fun (_, ()) mF => done (1#64, ()) mF)
              · rintro _Jf2 ⟨x, ⟨⟩⟩ mF hFin; exact hJf (x, ()) mF hFin
              intro Jf2 hJf2; sym => fsteps_nogrp; ftactic =>
              apply vkAlg_wp_load64 hLdSm; sym =>
                fsteps_nogrp
                · ftactic =>
                  apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                    (fperm% hm3Hide.val : (VkAlgRatAt loPtr loJ ⋆ _) m3)))
                    (fun mF hmF => vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF))
                  intro m4 hm4
                  have hm4L := vk_prefix12_to_limbs (fperm% (vkAlg_prefix16_open12
                    (fperm% hm4 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m4)) :
                    (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m4)
                  sym => fsteps_nogrp; ftactic =>
                  (try dsimp only); rw [hI12]
                  apply vk_call_bi_add_chk (hAdd := hAdd) (hInA := hInHi3.1) (hInB := hInHi3.1)
                  · exact fperm% hm4L
                  · exact fun mF hmF => let h := (vkAlgRatAt_to_ro
                      (fperm% hmF : (VkAlgRatAt hiPtr hiJ ⋆ _) mF)).1; ⟨h, h⟩
                  · intro st4 m5 hWf4 hExt4 hm5; sym => fsteps_nogrp; ftactic =>
                    have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hm5)))
                    have sL := vkAlgRatAt_to_slot_sep (fperm% h16 : (VkAlgRatAt loPtr _ ⋆ _) m5)
                    have sH := vkAlgRatAt_to_slot_sep (fperm% sL : (VkAlgRatAt hiPtr hiJ ⋆ _) m5)
                    have sM := vkAlgRatAt_to_slot_sep (fperm% sH : (VkAlgRatAt midPtr midM ⋆ _) m5)
                    obtain ⟨m', hSep, hD⟩ := hRetErr vkAlg_statusOk_5 (by decide) hWf4
                      (vkAlgArenaExtends_trans hExt03 hExt4) (fperm% sM)
                    exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                  · intro st4 hiN2 m5 hWf4 hExt4 hInHiN2 _ hm5
                    have hm5S := vkAlgNumAt_to_slot_sep (fperm% (vk_ratAt_open
                      (fperm% hm5 : (VkAlgRatAt hiPtr hiJ ⋆ _) m5)) :
                      (VkAlgNumAt hiPtr hiJ.num ⋆ _) m5)
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]
                    apply vk_call_copy_num hCopy hm5S (fun mF hmF =>
                      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) hiN2 ⋆ _) mF))
                    intro m6 hm6; sym => fsteps_nogrp; ftactic =>
                    apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
                      (fperm% hm6 : (VkAlgNumAt (hiPtr + 32#64) hiJ.den ⋆ _) m6)) (fun mF hmF =>
                      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF)).2)
                    intro m7 hm7
                    have hm7H := vk_ratAt_close (fperm% hm7 :
                      (VkAlgNumAt hiPtr { hiN2 with pad := 0 } ⋆
                       VkAlgNumAt (hiPtr + 32#64) { midM.den with pad := 0 } ⋆ _) m7)
                    have sM := vkAlgRatAt_to_slot_sep (fperm% (vkAlgNumAt_to_slot_sep
                      (fperm% hm7H : (VkAlgNumAt (tmpPtr + 384#64) hiN2 ⋆ _) m7)) :
                      (VkAlgRatAt midPtr midM ⋆ _) m7)
                    have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% sM)))
                    have hInMid4 := (vkAlgRatInArena_extends hWf3 hWf4 hExt4 hInMid3).1
                    exact hJf2 (1#64, ()) m7 (hRetOk (hiE := ⟨{ hiN2 with pad := 0 },
                        { midM.den with pad := 0 }⟩) hWf4 (vkAlgArenaExtends_trans hExt03 hExt4)
                      (vkAlgRatInArena_zeroPad hInMid4) ⟨vkAlgNumInArena_zeroPad hInHiN2,
                        vkAlgNumInArena_zeroPad hInMid4.2.1, hInMid4.2.2.1, hInMid4.2.2.2⟩
                      (fperm% h16))
                · ftactic =>
                  apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                    (fperm% hm3Hide.val : (VkAlgRatAt hiPtr hiJ ⋆ _) m3)))
                    (fun mF hmF => vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF))
                  intro m4 hm4
                  have hm4L := vk_prefix12_to_limbs (fperm% (vkAlg_prefix16_open12
                    (fperm% hm4 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m4)) :
                    (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m4)
                  sym => fsteps_nogrp; ftactic =>
                  (try dsimp only); rw [hI12]
                  apply vk_call_bi_add_chk (hAdd := hAdd) (hInA := hInLo3.1) (hInB := hInLo3.1)
                  · exact fperm% hm4L
                  · exact fun mF hmF => let h := (vkAlgRatAt_to_ro
                      (fperm% hmF : (VkAlgRatAt loPtr loJ ⋆ _) mF)).1; ⟨h, h⟩
                  · intro st4 m5 hWf4 hExt4 hm5; sym => fsteps_nogrp; ftactic =>
                    have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% hm5)))
                    have sL := vkAlgRatAt_to_slot_sep (fperm% h16 : (VkAlgRatAt loPtr loJ ⋆ _) m5)
                    have sH := vkAlgRatAt_to_slot_sep (fperm% sL : (VkAlgRatAt hiPtr _ ⋆ _) m5)
                    have sM := vkAlgRatAt_to_slot_sep (fperm% sH : (VkAlgRatAt midPtr midM ⋆ _) m5)
                    obtain ⟨m', hSep, hD⟩ := hRetErr vkAlg_statusOk_5 (by decide) hWf4
                      (vkAlgArenaExtends_trans hExt03 hExt4) (fperm% sM)
                    exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                  · intro st4 loN2 m5 hWf4 hExt4 hInLoN2 _ hm5
                    have hm5S := vkAlgNumAt_to_slot_sep (fperm% (vk_ratAt_open
                      (fperm% hm5 : (VkAlgRatAt loPtr loJ ⋆ _) m5)) :
                      (VkAlgNumAt loPtr loJ.num ⋆ _) m5)
                    sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12]
                    apply vk_call_copy_num hCopy hm5S (fun mF hmF =>
                      vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) loN2 ⋆ _) mF))
                    intro m6 hm6; sym => fsteps_nogrp; ftactic =>
                    apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
                      (fperm% hm6 : (VkAlgNumAt (loPtr + 32#64) loJ.den ⋆ _) m6)) (fun mF hmF =>
                      (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt midPtr midM ⋆ _) mF)).2)
                    intro m7 hm7
                    have hm7L := vk_ratAt_close (fperm% hm7 :
                      (VkAlgNumAt loPtr { loN2 with pad := 0 } ⋆
                       VkAlgNumAt (loPtr + 32#64) { midM.den with pad := 0 } ⋆ _) m7)
                    have sM := vkAlgRatAt_to_slot_sep (fperm% (vkAlgNumAt_to_slot_sep
                      (fperm% hm7L : (VkAlgNumAt (tmpPtr + 384#64) loN2 ⋆ _) m7)) :
                      (VkAlgRatAt midPtr midM ⋆ _) m7)
                    have h16 := vkAlg_prefix16_close12 (fperm% (vk_limbs_to_prefix12 (fperm% sM)))
                    have hInMid4 := (vkAlgRatInArena_extends hWf3 hWf4 hExt4 hInMid3).1
                    exact hJf2 (1#64, ()) m7 (hRetOk (loE := ⟨{ loN2 with pad := 0 },
                        { midM.den with pad := 0 }⟩) hWf4 (vkAlgArenaExtends_trans hExt03 hExt4)
                      ⟨vkAlgNumInArena_zeroPad hInLoN2, vkAlgNumInArena_zeroPad hInMid4.2.1,
                        hInMid4.2.2.1, hInMid4.2.2.2⟩ (vkAlgRatInArena_zeroPad hInMid4)
                      (fperm% h16))
  intro Jd hJd
  sym =>
    fsteps_nogrp
    · ftactic =>
      (try dsimp only); rw [hI12]
      apply vk_call_bi_mul_ret_chk (hMul := hMul) (hInA := hInLo.1) (hInB := hInHi.2.1)
      · exact fperm% hLimbs0Hide.val
      · intro mF hmF
        exact ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr lo ⋆ _) mF)).1,
          (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt hiPtr hi ⋆ _) mF)).2⟩
      · intro st1 m1 hWf1 hExt1 hm1
        exact hQ 5#64 st1 m1 vkAlg_statusOk_5 hWf1 hExt1
          (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% hm1))
      · intro st1 t12 m1 hWf1 hExt1 hInT12 _ hm1
        have hInLo1 := (vkAlgRatInArena_extends hWf hWf1 hExt1 hInLo).1
        have hInHi1 := (vkAlgRatInArena_extends hWf hWf1 hExt1 hInHi).1
        sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [hI13]
        apply vk_call_bi_mul_ret_chk (hMul := hMul) (hInA := hInHi1.1) (hInB := hInLo1.2.1)
        · exact fperm% hm1
        · intro mF hmF
          exact ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt hiPtr hi ⋆ _) mF)).1,
            (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr lo ⋆ _) mF)).2⟩
        · intro st2 m2 hWf2 hExt2 hm2
          have s12 := vkAlgNumAt_to_slot_sep
            (fperm% hm2 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m2)
          exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2)
            (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% s12))
        · intro st2 t13 m2 hWf2 hExt2 hInT13 _ hm2
          have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
          have hInLo2 := (vkAlgRatInArena_extends hWf1 hWf2 hExt2 hInLo1).1
          have hInHi2 := (vkAlgRatInArena_extends hWf1 hWf2 hExt2 hInHi1).1
          sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [hI14]
          apply vk_call_bi_mul_ret_chk (hMul := hMul) (hInA := hInLo2.2.1) (hInB := hInHi2.2.1)
          · exact fperm% hm2
          · intro mF hmF
            exact ⟨(vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt loPtr lo ⋆ _) mF)).2,
              (vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt hiPtr hi ⋆ _) mF)).2⟩
          · intro st3 m3 hWf3 hExt3 hm3
            have s12 := vkAlgNumAt_to_slot_sep
              (fperm% hm3 : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m3)
            have s13 := vkAlgNumAt_to_slot_sep
              (fperm% s12 : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m3)
            exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3 (vkAlgArenaExtends_trans hExt02 hExt3)
              (fun h => absurd h (by decide)) (fun _ => vk_bisect_close_err_rats hRm (fperm% s13))
          · intro st3 t14 m3 hWf3 hExt3 hInT14 hValT14 hm3
            have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
            have hInLo3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInLo2).1
            have hInHi3 := (vkAlgRatInArena_extends hWf2 hWf3 hExt3 hInHi2).1
            have hT14Pos := vk_pos_mul hInLo3.2.1.2 hInHi3.2.1.2 hInT14.2 hInLo3.2.2.1 hInLo3.2.2.2
              hInHi3.2.2.1 hInHi3.2.2.2 (by rw [hValT14,
                (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInLo2.2.1).2,
                (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInHi2.2.1).2])
            have hm3H := vk_ratAt_open (fperm% (vk_ratAt_open
              (fperm% hm3 : (VkAlgRatAt loPtr lo ⋆ _) m3)) : (VkAlgRatAt hiPtr hi ⋆ _) m3)
            sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI12]
            apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
              (fperm% hm3H : (VkAlgNumAt loPtr lo.num ⋆ _) m3)) (fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) mF))
            intro m4 hm4; sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI14]
            apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
              (fperm% hm4 : (VkAlgNumAt (loPtr + 32#64) lo.den ⋆ _) m4)) (fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF))
            intro m5 hm5; sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI13]
            apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
              (fperm% hm5 : (VkAlgNumAt hiPtr hi.num ⋆ _) m5)) (fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) mF))
            intro m6 hm6; sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI14]
            apply vk_call_copy_num hCopy (vkAlgNumAt_to_slot_sep
              (fperm% hm6 : (VkAlgNumAt (hiPtr + 32#64) hi.den ⋆ _) m6)) (fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) mF))
            intro m7 hm7
            have hm7H := vk_ratAt_close (fperm% (vk_ratAt_close (fperm% hm7 :
              (VkAlgNumAt loPtr { t12 with pad := 0 } ⋆
               VkAlgNumAt (loPtr + 32#64) { t14 with pad := 0 } ⋆ _) m7)) :
              (VkAlgNumAt hiPtr { t13 with pad := 0 } ⋆
               VkAlgNumAt (hiPtr + 32#64) { t14 with pad := 0 } ⋆ _) m7)
            have s13 := vkAlgNumAt_to_slot_sep (fperm% (vkAlgNumAt_to_slot_sep
              (fperm% hm7H : (VkAlgNumAt (tmpPtr + 384#64) t12 ⋆ _) m7)) :
              (VkAlgNumAt (tmpPtr + 416#64) t13 ⋆ _) m7)
            have s14 := vkAlgNumAt_to_slot_sep
              (fperm% s13 : (VkAlgNumAt (tmpPtr + 448#64) t14 ⋆ _) m7)
            exact hJd (1#64, ()) m7 ⟨st3, ⟨{ t12 with pad := 0 }, { t14 with pad := 0 }⟩,
              ⟨{ t13 with pad := 0 }, { t14 with pad := 0 }⟩, hWf3, hExt03,
              ⟨vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWf1 hWf3
                (vkAlgArenaExtends_trans hExt2 hExt3) hInT12).1,
                vkAlgNumInArena_zeroPad hInT14, hT14Pos.1, hT14Pos.2⟩,
              ⟨vkAlgNumInArena_zeroPad (vkAlgNumInArena_extends hWf2 hWf3 hExt3 hInT13).1,
                vkAlgNumInArena_zeroPad hInT14, hT14Pos.1, hT14Pos.2⟩, fperm% s14⟩
    · ftactic => exact ⟨st, lo, hi, hWf, vkAlgArenaExtends_refl st, hInLo, hInHi,
        fperm% hLimbs0Hide.val⟩

/-! ## 3. Function 15: `brep_vkalg_algreal_refine_wp` -/

private theorem vk_realHdr_to_poly1Ro {xPtr cPtr : BitVec 64} {poly : VkAlgPoly1Model}
    {F : Mem 64 → Prop} {mR m : Mem 64}
    (hLenLe : poly.coeffs.length ≤ poly.cap) (hCapLe : poly.cap ≤ vkAlgMaxPoly1Len)
    (hPadLt : poly.pad < 2 ^ 64) (hArrR : VkAlgNumRoArrayAt cPtr poly.coeffs mR)
    (hm : (array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
      BitVec.ofNat 64 poly.pad] ⋆ F ⋆ Eq mR) m) :
    VkAlgPoly1RoAt xPtr poly m := by
  have hHdr : (array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
      BitVec.ofNat 64 poly.pad] ⋆ _) m := fperm% hm
  refine ⟨cPtr, hLenLe, hCapLe, hPadLt,
    by simpa using loadVal_array64 (i := 0) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 1) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 2) (by simp) hHdr,
    by simpa using loadVal_array64 (i := 3) (by simp) hHdr,
    hArrR.1, fun i hi => vkAlgNumRoAt_lift (fperm% hm : (_ ⋆ Eq mR) m) (hArrR.2 i hi)⟩

private theorem vk_real_to_slots20 {xPtr cPtr : BitVec 64} {poly : VkAlgPoly1Model}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
      BitVec.ofNat 64 poly.pad] ⋆ VkAlgRatSlot (xPtr + 32#64) ⋆ VkAlgRatSlot (xPtr + 96#64) ⋆
      F) m) : (VkAlgWordSlots xPtr 20 ⋆ F) m := by
  have h4 : (VkAlgWordSlots xPtr 4 ⋆
      (VkAlgRatSlot (xPtr + 32#64) ⋆ VkAlgRatSlot (xPtr + 96#64) ⋆ F)) m := by
    obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp (fperm% hm : (array64 xPtr _ ⋆
      (VkAlgRatSlot (xPtr + 32#64) ⋆ VkAlgRatSlot (xPtr + 96#64) ⋆ F)) m)
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨_, rfl, hA⟩, hB⟩
  have h12 := vkAlgWordSlots_join_sep (base := xPtr) (n := 12) 4 (by decide) (by
    rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, show 12 - 4 = 8 by decide]
    unfold VkAlgRatSlot at h4; exact fperm% h4)
  exact vkAlgWordSlots_join_sep (base := xPtr) (n := 20) 12 (by decide) (by
    rw [show BitVec.ofNat 64 (8 * 12) = 96#64 from rfl, show 20 - 12 = 8 by decide]
    exact fperm% h12)

private theorem vk_realAt_close {xPtr cPtr : BitVec 64} {st : VkAlgArenaState}
    {poly : VkAlgPoly1Model} {lo hi : VkAlgRatModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hLo : VkAlgRatInArena st lo) (hHi : VkAlgRatInArena st hi)
    (hPIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hLenLe : poly.coeffs.length ≤ poly.cap) (hCapLe : poly.cap ≤ vkAlgMaxPoly1Len)
    (hPadLt : poly.pad < 2 ^ 64)
    (hm : (array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
      BitVec.ofNat 64 poly.pad] ⋆ VkAlgRatAt (xPtr + 32#64) lo ⋆ VkAlgRatAt (xPtr + 96#64) hi ⋆
      F) m) : (VkAlgRealAt xPtr cPtr st poly lo hi ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, hA, hB⟩ := sep_iff.mp (fperm% hm :
    ((array64 xPtr _ ⋆ VkAlgRatAt (xPtr + 32#64) lo ⋆ VkAlgRatAt (xPtr + 96#64) hi) ⋆ F) m)
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨hLo, hHi, hPIn, hLenLe, hCapLe, hPadLt, hA⟩, hB⟩

public theorem brep_vkalg_algreal_refine_wp (Γ : Env)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec) :
    ∀ xs m Q X, brepVkAlgAlgrealRefineSpec xs m Q X →
      Func.wp Γ brep_vkalg_algreal_refine.body xs m Q X := by
  dsimp [brep_vkalg_algreal_refine]
  rintro ⟨arenaPtr, xPtr, stepsBv, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_algreal_refine_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hXP, hSP, limbsPtr, tmpPtr, cPtr, numsPtr, polysPtr,
      bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, st, poly, lo, hi, R, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mR, hRm, hmEq0⟩ := vk_sep_split_eq (fperm% hm0 :
      ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ VkAlgRealAt xPtr cPtr st poly lo hi ⋆
        VkAlgWordSlots ratsPtr 8) ⋆ R) m)
    obtain ⟨hArrR, hScrRoR⟩ := hRoR mR hRm
    have hScrRo0 := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrRoR
    obtain ⟨mX, mRestX, huX, hdjX, ⟨hInLo, hInHi, hPolyIn, hPLenLe, hPCapLe, hPadLt, hXSep⟩,
      hRestX⟩ := sep_iff.mp (fperm% hmEq0 : (VkAlgRealAt xPtr cPtr st poly lo hi ⋆ _) m)
    have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length, BitVec.ofNat 64 poly.cap,
          BitVec.ofNat 64 poly.pad] ⋆
        VkAlgRatAt (xPtr + 32#64) lo ⋆ VkAlgRatAt (xPtr + 96#64) hi ⋆
        VkAlgWordSlots ratsPtr 8 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mX, mRestX, huX, hdjX, hXSep, hRestX⟩)
    have hWf : st.Wf := vk_p16_wf (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
    have hLdPLen : loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 poly.coeffs.length) := by
      simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmOpen0 : (array64 xPtr _ ⋆ _) m)
    have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hRGe16 := hScrRoR.2.2.2.2.2.2.1; have hRLeMax := hScrRoR.2.2.2.2.2.2.2.1
    have hR64 := vkAlg_bv64_ofNat_toNat (n := rCap) (by omega)
    have hPL64 := vkAlg_bv64_ofNat_toNat (n := poly.coeffs.length) (by omega)
    have hRetInit : ∀ rc : BitVec 64, vkAlgStatusOk rc → rc ≠ 1#64 → Q (rc, ()) m :=
      fun rc hRc hNe => hQ rc st m hRc hWf (vkAlgArenaExtends_refl st) (fun h => absurd h hNe)
        (fun _ => by
          have sH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm% hmOpen0 :
            (VkAlgRatAt (xPtr + 32#64) lo ⋆ _) m)) : (VkAlgRatAt (xPtr + 96#64) hi ⋆ _) m)
          exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_real_to_slots20 (fperm% sH)) :
            (_ ⋆ Eq mR) m)))
    have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; clear hm0 hmEq0 hmOpen0
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hScrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdPLen; sym =>
      fsteps_nogrp
      · ftactic => exact hRetInit 3#64 vkAlg_statusOk_3 (by decide)
      · ftactic =>
        apply vkAlg_wp_load64 hLdPLen; sym =>
          fsteps_nogrp
          · ftactic => exact hRetInit 5#64 vkAlg_statusOk_5 (by decide)
          · ftactic =>
            have hStepsLe : stepsBv.toNat ≤ 256 := by
              have : (256 : BitVec 64).toNat = 256 := rfl; omega
            rename_i sloPtr bs _ _ _ _ done hDone mS1 hmS1Eq
            have hmS1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hmOpenHide.val hmS1Eq⟩
            let hdr := array64 xPtr [cPtr, BitVec.ofNat 64 poly.coeffs.length,
              BitVec.ofNat 64 poly.cap, BitVec.ofNat 64 poly.pad]
            let pErr := fun (stE : VkAlgArenaState) =>
              VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆ hdr ⋆
              VkAlgRatSlot (xPtr + 32#64) ⋆ VkAlgRatSlot (xPtr + 96#64) ⋆
              VkAlgWordSlots ratsPtr 8 ⋆ Eq mR
            let pOk := fun (stE : VkAlgArenaState) (loE hiE : VkAlgRatModel) =>
              VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆ hdr ⋆
              VkAlgRatAt (xPtr + 32#64) loE ⋆ VkAlgRatAt (xPtr + 96#64) hiE ⋆
              VkAlgWordSlots ratsPtr 8 ⋆ Eq mR
            have hRetErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
                vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
                (VkSlot8 sloPtr ⋆ pErr stE) mE →
                ∃ m', (Eq m' ⋆ region sloPtr 8) mE ∧ Q (rcE, ()) m' :=
              fun hRcE hNeE hWfE hExtE hmE =>
                vk_stack8_exit_slot (fperm% hmE : (VkSlot8 sloPtr ⋆ _) _) fun m' hm' =>
                  hQ _ _ m' hRcE hWfE hExtE (fun h => absurd h hNeE) (fun _ => fperm%
                    (vkAlg_sep_eq_to_pred hRm (fperm% (vk_real_to_slots20 (fperm% hm')) :
                      (_ ⋆ Eq mR) m')))
            have hRetOk : ∀ {stE : VkAlgArenaState} {loE hiE : VkAlgRatModel} {mE : Mem 64},
                stE.Wf → st.Extends stE → VkAlgRatInArena stE loE → VkAlgRatInArena stE hiE →
                (VkSlot8 sloPtr ⋆ pOk stE loE hiE) mE →
                ∃ m', (Eq m' ⋆ region sloPtr 8) mE ∧ Q (1#64, ()) m' :=
              fun hWfE hExtE hLoE hHiE hmE =>
                vk_stack8_exit_slot (fperm% hmE : (VkSlot8 sloPtr ⋆ _) _) fun m' hm' =>
                  hQ 1#64 _ m' vkAlg_statusOk_1 hWfE hExtE (fun _ => ⟨_, _, fperm%
                    (vkAlg_sep_eq_to_pred hRm (fperm% (vk_realAt_close hLoE hHiE
                      (vkAlgListNumInArena_extends hWf hWfE hExtE hPolyIn).1
                      hPLenLe hPCapLe hPadLt (fperm% hm')) : (_ ⋆ Eq mR) m'))⟩)
                    (fun h => absurd rfl h)
            (try dsimp only)
            apply vk_call_eval_p16_chk (hEval := hEval) (hPolyIn := hPolyIn) (hInX := hInLo)
            · exact fperm% hmS1Hide.val
            · exact fun mF hmF => ⟨vk_realHdr_to_poly1Ro hPLenLe hPCapLe hPadLt hArrR (fperm% hmF),
                vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (xPtr + 32#64) lo ⋆ _) mF)⟩
            · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hm1; sym => fsteps_nogrp; ftactic =>
              have sH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm%
                (vk_slot8_of_cell (fperm% hm1 : (cell64 sloPtr 0#64 ⋆ _) m1)) :
                (VkAlgRatAt (xPtr + 32#64) lo ⋆ _) m1)) : (VkAlgRatAt (xPtr + 96#64) hi ⋆ _) m1)
              exact hRetErr hRc1 hNe1 hWf1 hExt1 (fperm% sH)
            · intro slo st1 m1 _ hWf1 hExt1 hm1
              have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) m1) hScrRoR
              have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
              apply vkAlg_wp_load64 hScr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              sym => fsteps_nogrp; ftactic =>
              floop_inv
                (inv := fun (_rcL, it, ()) ml => it.toNat ≤ stepsBv.toNat ∧
                  ∃ (stL : VkAlgArenaState) (loL hiL : VkAlgRatModel),
                    stL.Wf ∧ st.Extends stL ∧ VkAlgRatInArena stL loL ∧ VkAlgRatInArena stL hiL ∧
                    (cell64 sloPtr (BitVec.ofInt 64 slo) ⋆ pOk stL loL hiL) ml)
                (μ := fun (_, it, ()) => stepsBv.toNat - it.toNat)
              · fjump
                exact ⟨Nat.zero_le _, st1, lo, hi, hWf1, hExt1,
                  (vkAlgRatInArena_extends hWf hWf1 hExt1 hInLo).1,
                  (vkAlgRatInArena_extends hWf hWf1 hExt1 hInHi).1, fperm% hm1Hide.val⟩
              · rename_i ml ih hItLe stL loL hiL hWfL hExtL hInLoL hInHiL hmL
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hItLt : it.toNat < stepsBv.toNat := by omega
                    have hIt1 : (it + 1).toNat = it.toNat + 1 := by
                      change (it + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                    rename_i cPtrS bsC _ _ _ _ doneC hDoneC mC1 hmC1Eq
                    have hmC1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hmL hmC1Eq⟩; clear hmL
                    have hRetCErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
                        vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
                        (VkSlot8 cPtrS ⋆ VkSlot8 sloPtr ⋆ pErr stE) mE →
                        ∃ m', (Eq m' ⋆ region cPtrS 8) mE ∧
                          ∃ m1, (Eq m1 ⋆ region sloPtr 8) m' ∧ Q (rcE, ()) m1 :=
                      fun hRcE hNeE hWfE hExtE hmE => vk_stack8_exit_slot
                        (fperm% hmE : (VkSlot8 cPtrS ⋆ _) _) fun m' hm' =>
                          hRetErr hRcE hNeE hWfE hExtE (fperm% hm')
                    have hRetCOk : ∀ {stE : VkAlgArenaState} {loE hiE : VkAlgRatModel}
                        {mE : Mem 64}, stE.Wf → st.Extends stE →
                        VkAlgRatInArena stE loE → VkAlgRatInArena stE hiE →
                        (VkSlot8 cPtrS ⋆ VkSlot8 sloPtr ⋆ pOk stE loE hiE) mE →
                        ∃ m', (Eq m' ⋆ region cPtrS 8) mE ∧
                          ∃ m1, (Eq m1 ⋆ region sloPtr 8) m' ∧ Q (1#64, ()) m1 :=
                      fun hWfE hExtE hLoE hHiE hmE => vk_stack8_exit_slot
                        (fperm% hmE : (VkSlot8 cPtrS ⋆ _) _) fun m' hm' =>
                          hRetOk hWfE hExtE hLoE hHiE (fperm% hm')
                    (try dsimp only)
                    apply vk_call_rat_cmp_p16_chk (hRatCmp := hRatCmp) (hInA := hInLoL)
                      (hInB := hInHiL)
                    · exact fperm% hmC1Hide.val
                    · exact fun mF hmF =>
                        ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (xPtr + 32#64) loL ⋆ _) mF),
                         vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (xPtr + 96#64) hiL ⋆ _) mF)⟩
                    · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hm2; sym => fsteps_nogrp; ftactic =>
                      have sH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm%
                        (vk_slot8_2 (fperm% hm2 : (cell64 cPtrS _ ⋆ cell64 sloPtr _ ⋆ _) m2)) :
                        (VkAlgRatAt (xPtr + 32#64) loL ⋆ _) m2)) :
                        (VkAlgRatAt (xPtr + 96#64) hiL ⋆ _) m2)
                      obtain ⟨m', hSep, hD⟩ := hRetCErr hRc2 hNe2 hWf2
                        (vkAlgArenaExtends_trans hExtL hExt2) (fperm% sH)
                      exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                    · intro cv st2 m2 _ hWf2 hExt2 hm2
                      have hExt02 := vkAlgArenaExtends_trans hExtL hExt2
                      have hLdC : loadVal m2 i64 cPtrS = some (BitVec.ofInt 64 cv) :=
                        loadVal_cell64 (fperm% hm2 : (cell64 cPtrS _ ⋆ _) m2)
                      have hLdSlo : loadVal m2 i64 sloPtr = some (BitVec.ofInt 64 slo) :=
                        loadVal_cell64 (fperm% hm2 : (cell64 sloPtr _ ⋆ _) m2)
                      have hInLo2 := (vkAlgRatInArena_extends hWfL hWf2 hExt2 hInLoL).1
                      have hInHi2 := (vkAlgRatInArena_extends hWfL hWf2 hExt2 hInHiL).1
                      have hm2Hide : VkAlgHide _ :=
                        ⟨vk_slot8_of_cell (fperm% hm2 : (cell64 cPtrS _ ⋆ _) m2)⟩; clear hm2
                      apply vkAlg_wp_load64 hLdC; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have sH := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep (fperm%
                            (vk_slot8_of_cell (fperm% hm2Hide.val : (cell64 sloPtr _ ⋆ _) m2)) :
                            (VkAlgRatAt (xPtr + 32#64) loL ⋆ _) m2)) :
                            (VkAlgRatAt (xPtr + 96#64) hiL ⋆ _) m2)
                          obtain ⟨m', hSep, hD⟩ :=
                            hRetCErr vkAlg_statusOk_6 (by decide) hWf2 hExt02 (fperm% sH)
                          exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                        · ftactic =>
                          apply vkAlg_wp_load64 hLdC; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              obtain ⟨m', hSep, hD⟩ := hRetCOk hWf2 hExt02 hInLo2 hInHi2
                                (fperm% (vk_slot8_of_cell (fperm% hm2Hide.val :
                                  (cell64 sloPtr _ ⋆ _) m2)))
                              exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                            · ftactic =>
                              apply vkAlg_wp_load64 hLdSlo; sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  apply vk_call_copy_rat hCopyRat (fperm% (vkAlgRatAt_to_slot_sep
                                    (fperm% hm2Hide.val : (VkAlgRatAt (xPtr + 96#64) hiL ⋆ _) m2)))
                                    (fun mF hmF => vkAlgRatAt_to_ro
                                      (fperm% hmF : (VkAlgRatAt (xPtr + 32#64) loL ⋆ _) mF))
                                  intro m3 hm3
                                  obtain ⟨m', hSep, hD⟩ := hRetCOk hWf2 hExt02 hInLo2
                                    (vkAlgRatInArena_zeroPad hInLo2) (fperm% (vk_slot8_of_cell
                                      (fperm% hm3 : (cell64 sloPtr _ ⋆ _) m3)))
                                  exact hDoneC (1000#32, _, _, 1#64, ()) m3
                                    ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                                · ftactic =>
                                  apply vkAlg_wp_load64 hLdSlo; sym => fsteps_nogrp; ftactic =>
                                  (try dsimp only); rw [vkAlg_bv64_idx64_k (k := 0#64)
                                    (c := 0#64), BitVec.add_zero]
                                  apply vk_call_bisect_chk (hBisect := hBisect)
                                    (hPolyIn := (vkAlgListNumInArena_extends hWf hWf2
                                      hExt02 hPolyIn).1) (hInLo := hInLo2) (hInHi := hInHi2)
                                  · exact fperm% [VkAlgRatSlot] hm2Hide.val
                                  · exact fun mF hmF => vk_realHdr_to_poly1Ro hPLenLe hPCapLe
                                      hPadLt hArrR (fperm% hmF)
                                  · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hm3
                                    sym => fsteps_nogrp; ftactic =>
                                    have s0 := vk_slot8_of_cell
                                      (fperm% hm3 : (cell64 sloPtr _ ⋆ _) m3)
                                    obtain ⟨m', hSep, hD⟩ := hRetCErr hRc3 hNe3 hWf3
                                      (vkAlgArenaExtends_trans hExt02 hExt3)
                                      (by dsimp only [pErr]; exact fperm% [VkAlgRatSlot] s0)
                                    exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
                                  · intro st3 lo3 hi3 m3 hWf3 hExt3 hInLo3 hInHi3 hm3
                                    sym => fsteps_nogrp; ftactic =>
                                    exact vk_stack8_exit_slot
                                      (fperm% hm3 : (VkSlot8 cPtrS ⋆ _) m3) fun m' hm' => by
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => rw [hIt1]; omega
                                          · ftactic =>
                                            exact ⟨by rw [hIt1]; omega, st3, lo3, hi3, hWf3,
                                              vkAlgArenaExtends_trans hExt02 hExt3, hInLo3,
                                              hInHi3, fperm% [VkAlgRatSlot] hm'⟩
                  · ftactic =>
                    exact hRetOk hWfL hExtL hInLoL hInHiL
                      (fperm% (vk_slot8_of_cell (fperm% hmL : (cell64 sloPtr _ ⋆ _) ml)))

/-! ## 4. Private Scratch Partition, `VkCmpRet`, & Call-Chk Helpers for `algreal_cmp` -/

private def VkCmpScrG (numsPtr polysPtr ratsPtr : BitVec 64) : Mem 64 → Prop :=
  VkAlgWordSlots numsPtr (4 * 396) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgWordSlots (polysPtr + 384#64) 4 ⋆
  VkAlgRatSlot (ratsPtr + 256#64) ⋆ VkAlgRatSlot (ratsPtr + 320#64)

private def VkCmpScrLoop (ratsPtr : BitVec 64) : Mem 64 → Prop :=
  VkAlgRatSlot ratsPtr ⋆ VkAlgRatSlot (ratsPtr + 384#64) ⋆
  VkAlgRatSlot (ratsPtr + 448#64) ⋆ VkAlgRatSlot (ratsPtr + 512#64) ⋆
  VkAlgRatSlot (ratsPtr + 576#64)

private def VkCmpScrTail (scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
    (nCap pCap bCap rCap : Nat) : Mem 64 → Prop :=
  array64 scrPtr
    [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
    , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 429)) (4 * (nCap - 429)) ⋆
  VkAlgWordSlots (polysPtr + 416#64) (4 * (pCap - 13)) ⋆
  VkAlgWordSlots bivsPtr (4 * bCap) ⋆ VkAlgWordSlots (ratsPtr + 64#64) 24 ⋆
  VkAlgWordSlots (ratsPtr + 640#64) (8 * (rCap - 10))

private theorem vk_ws_split8_a (p k c : BitVec 64) {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : 8 ≤ n) (hc : k + 64#64 = c) (hm : (VkAlgWordSlots (p + k) n ⋆ F) m) :
    (VkAlgRatSlot (p + k) ⋆ VkAlgWordSlots (p + c) (n - 8) ⋆ F) m := by
  have h := vkAlgWordSlots_split_sep (n := n) 8 hn hm
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, BitVec.add_assoc, hc] at h
  unfold VkAlgRatSlot; exact fperm% h

private theorem vk_ws_join8_a (k c : BitVec 64) {p : BitVec 64} {n m' : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hn : m' + 8 = n) (hc : k + 64#64 = c)
    (hm : (VkAlgRatSlot (p + k) ⋆ VkAlgWordSlots (p + c) m' ⋆ F) m) :
    (VkAlgWordSlots (p + k) n ⋆ F) m := by
  unfold VkAlgRatSlot at hm
  exact vkAlgWordSlots_join_sep (base := p + k) (n := n) 8 (by omega)
    (by rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, BitVec.add_assoc, hc,
      show n - 8 = m' by omega]; exact fperm% hm)

private theorem vk_cmp_scr_open {scrPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgScratchAt scrPtr ⋆ R) m) :
    ∃ (numsPtr polysPtr bivsPtr ratsPtr : BitVec 64) (nCap pCap bCap rCap : Nat),
      3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧ 32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧ 16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
      (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆
       VkCmpScrTail scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆ R) m := by
  obtain ⟨np, pp, bp, rp, nc, pc, bc, rc, h1, h2, h3, h4, h5, h6, h7, h8, hA⟩ :=
    vkAlgScratchAt_open hm
  have hn1 := vkAlgWordSlots_split_sep (n := 4 * nc) (4 * 396) (by omega)
    (fperm% hA : (VkAlgWordSlots np (4 * nc) ⋆ _) m)
  rw [show 8 * (4 * 396) = 32 * 396 by decide,
    show 4 * nc - 4 * 396 = 4 * (nc - 396) by omega] at hn1
  have hn2 := vkAlgWordSlots_split_sep (n := 4 * (nc - 396)) (4 * 33) (by omega)
    (fperm% hn1 : (VkAlgWordSlots (np + BitVec.ofNat 64 (32 * 396)) (4 * (nc - 396)) ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 396 + 8 * (4 * 33) = 32 * 429 by decide,
    show 4 * (nc - 396) - 4 * 33 = 4 * (nc - 429) by omega] at hn2
  have hp1 := vkAlgWordSlots_split_sep (n := 4 * pc) (4 * 12) (by omega)
    (fperm% hn2 : (VkAlgWordSlots pp (4 * pc) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 12)) = 384#64 from rfl,
    show 4 * pc - 4 * 12 = 4 * (pc - 12) by omega] at hp1
  have hp2 := vkAlgWordSlots_split_sep (n := 4 * (pc - 12)) 4 (by omega)
    (fperm% hp1 : (VkAlgWordSlots (pp + 384#64) (4 * (pc - 12)) ⋆ _) m)
  rw [show pp + 384#64 + BitVec.ofNat 64 (8 * 4) = pp + 416#64 by rw [BitVec.add_assoc]; rfl,
    show 4 * (pc - 12) - 4 = 4 * (pc - 13) by omega] at hp2
  have hr0 := vkAlgWordSlots_split_sep (n := 8 * rc) 8 (by omega)
    (fperm% hp2 : (VkAlgWordSlots rp (8 * rc) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl] at hr0
  have hr13 := vkAlgWordSlots_split_sep (n := 8 * rc - 8) 24 (by omega)
    (fperm% hr0 : (VkAlgWordSlots (rp + 64#64) (8 * rc - 8) ⋆ _) m)
  rw [show rp + 64#64 + BitVec.ofNat 64 (8 * 24) = rp + 256#64 by
    rw [BitVec.add_assoc]; rfl] at hr13
  have hr4 := vk_ws_split8_a rp 256#64 320#64 (by omega) rfl (fperm% hr13)
  have hr5 := vk_ws_split8_a rp 320#64 384#64 (by omega) rfl (fperm% hr4)
  have hr6 := vk_ws_split8_a rp 384#64 448#64 (by omega) rfl (fperm% hr5)
  have hr7 := vk_ws_split8_a rp 448#64 512#64 (by omega) rfl (fperm% hr6)
  have hr8 := vk_ws_split8_a rp 512#64 576#64 (by omega) rfl (fperm% hr7)
  have hr9 := vk_ws_split8_a rp 576#64 640#64 (by omega) rfl (fperm% hr8)
  rw [show 8 * rc - 8 - 24 - 8 - 8 - 8 - 8 - 8 - 8 = 8 * (rc - 10) by omega] at hr9
  refine ⟨np, pp, bp, rp, nc, pc, bc, rc, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  unfold VkCmpScrG VkCmpScrLoop VkCmpScrTail; exact fperm% [VkAlgRatSlot] hr9

private theorem vk_cmp_scr_close {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : 3584 ≤ nCap) (h2 : nCap ≤ vkAlgMaxCount) (h3 : 32 ≤ pCap) (h4 : pCap ≤ vkAlgMaxCount)
    (h5 : 8 ≤ bCap) (h6 : bCap ≤ vkAlgMaxCount) (h7 : 16 ≤ rCap) (h8 : rCap ≤ vkAlgMaxCount)
    (hm : (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆
           VkCmpScrTail scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap ⋆ R) m) :
    (VkAlgScratchAt scrPtr ⋆ R) m := by
  unfold VkCmpScrG VkCmpScrLoop VkCmpScrTail at hm
  have jn2 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 396))
    (n := 4 * (nCap - 396)) (4 * 33) (by omega) (by
      rw [vkAlg_bv64_add_ofNat, show 32 * 396 + 8 * (4 * 33) = 32 * 429 by decide,
        show 4 * (nCap - 396) - 4 * 33 = 4 * (nCap - 429) by omega]; exact fperm% hm)
  have jn1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * nCap) (4 * 396) (by omega) (by
    rw [show 8 * (4 * 396) = 32 * 396 by decide,
      show 4 * nCap - 4 * 396 = 4 * (nCap - 396) by omega]; exact fperm% jn2)
  have jp2 := vkAlgWordSlots_join_sep (base := polysPtr + 384#64) (n := 4 * (pCap - 12)) 4
    (by omega) (by
      rw [show polysPtr + 384#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 416#64 by
        rw [BitVec.add_assoc]; rfl, show 4 * (pCap - 12) - 4 = 4 * (pCap - 13) by omega]
      exact fperm% jn1)
  have jp1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * pCap) (4 * 12) (by omega) (by
    rw [show BitVec.ofNat 64 (8 * (4 * 12)) = 384#64 from rfl,
      show 4 * pCap - 4 * 12 = 4 * (pCap - 12) by omega]; exact fperm% jp2)
  have jr9 := vk_ws_join8_a 576#64 640#64 (n := 8 * (rCap - 9)) (by omega) rfl (fperm% jp1)
  have jr8 := vk_ws_join8_a 512#64 576#64 (n := 8 * (rCap - 8)) (by omega) rfl (fperm% jr9)
  have jr7 := vk_ws_join8_a 448#64 512#64 (n := 8 * (rCap - 7)) (by omega) rfl (fperm% jr8)
  have jr6 := vk_ws_join8_a 384#64 448#64 (n := 8 * (rCap - 6)) (by omega) rfl (fperm% jr7)
  have jr5 := vk_ws_join8_a 320#64 384#64 (n := 8 * (rCap - 5)) (by omega) rfl (fperm% jr6)
  have jr4 := vk_ws_join8_a 256#64 320#64 (n := 8 * (rCap - 4)) (by omega) rfl (fperm% jr5)
  have jr13 := vkAlgWordSlots_join_sep (base := ratsPtr + 64#64) (n := 8 * (rCap - 1)) 24 (by omega)
    (by rw [show ratsPtr + 64#64 + BitVec.ofNat 64 (8 * 24) = ratsPtr + 256#64 by
          rw [BitVec.add_assoc]; rfl, show 8 * (rCap - 1) - 24 = 8 * (rCap - 4) by omega]
        exact fperm% jr4)
  have jr0 := vkAlgWordSlots_join_sep (base := ratsPtr) (n := 8 * rCap) 8 (by omega) (by
    rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, show 8 * rCap - 8 = 8 * (rCap - 1) by omega]
    unfold VkAlgRatSlot at jr13; exact fperm% jr13)
  exact vkAlgScratchAt_close h1 h2 h3 h4 h5 h6 h7 h8 (fperm% jr0)

private theorem vk_cmp_scrG_open {numsPtr polysPtr ratsPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 396) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgWordSlots (polysPtr + 384#64) 4 ⋆
     VkAlgRatSlot (ratsPtr + 256#64) ⋆ VkAlgRatSlot (ratsPtr + 320#64) ⋆ R) m := by
  unfold VkCmpScrG at hm; exact fperm% hm

private theorem vk_cmp_scrG_close {numsPtr polysPtr ratsPtr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgWordSlots (polysPtr + 384#64) 4 ⋆
      VkAlgRatSlot (ratsPtr + 256#64) ⋆ VkAlgRatSlot (ratsPtr + 320#64) ⋆ R) m) :
    (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ R) m := by unfold VkCmpScrG; exact fperm% hm

private theorem vk_cmp_scrG_close_at {numsPtr polysPtr ratsPtr : BitVec 64}
    {st : VkAlgArenaState} {gCs : List VkAlgNumModel} {ovLo ovHi : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgPoly1BufAt (polysPtr + 384#64) (numsPtr + BitVec.ofNat 64 (32 * 396)) 33 st gCs ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgRatAt (ratsPtr + 256#64) ovLo ⋆
      VkAlgRatAt (ratsPtr + 320#64) ovHi ⋆ R) m) : (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ R) m := by
  have h1 := vkAlgPoly1BufAt_to_words
    (fperm% hm : (VkAlgPoly1BufAt (polysPtr + 384#64) _ 33 st gCs ⋆ _) m)
  exact vk_cmp_scrG_close (fperm% (vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% h1 : (VkAlgRatAt (ratsPtr + 256#64) ovLo ⋆ _) m)) :
    (VkAlgRatAt (ratsPtr + 320#64) ovHi ⋆ _) m)))

private theorem vk_cmp_scrG_close_slot {numsPtr polysPtr ratsPtr : BitVec 64}
    {ovLo ovHi : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆
      VkAlgPoly1BufSlot (polysPtr + 384#64) (numsPtr + BitVec.ofNat 64 (32 * 396)) 33 ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgRatAt (ratsPtr + 256#64) ovLo ⋆
      VkAlgRatAt (ratsPtr + 320#64) ovHi ⋆ R) m) : (VkCmpScrG numsPtr polysPtr ratsPtr ⋆ R) m := by
  have h1 := vkAlgPoly1BufSlot_to_words
    (fperm% hm : (VkAlgPoly1BufSlot (polysPtr + 384#64) _ 33 ⋆ _) m)
  exact vk_cmp_scrG_close (fperm% (vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% h1 : (VkAlgRatAt (ratsPtr + 256#64) ovLo ⋆ _) m)) :
    (VkAlgRatAt (ratsPtr + 320#64) ovHi ⋆ _) m)))

private theorem vk_cmp_scrLoop_open {ratsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCmpScrLoop ratsPtr ⋆ R) m) :
    (VkAlgRatSlot ratsPtr ⋆ VkAlgRatSlot (ratsPtr + 384#64) ⋆ VkAlgRatSlot (ratsPtr + 448#64) ⋆
     VkAlgRatSlot (ratsPtr + 512#64) ⋆ VkAlgRatSlot (ratsPtr + 576#64) ⋆ R) m := by
  unfold VkCmpScrLoop at hm; exact fperm% hm

private theorem vk_cmp_scrLoop_close {ratsPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot ratsPtr ⋆ VkAlgRatSlot (ratsPtr + 384#64) ⋆
      VkAlgRatSlot (ratsPtr + 448#64) ⋆ VkAlgRatSlot (ratsPtr + 512#64) ⋆
      VkAlgRatSlot (ratsPtr + 576#64) ⋆ R) m) :
    (VkCmpScrLoop ratsPtr ⋆ R) m := by unfold VkCmpScrLoop; exact fperm% hm

private theorem vk_cmp_scrLoop_close_at {ratsPtr : BitVec 64} {alo ahi blo bhi : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgRatSlot ratsPtr ⋆
      VkAlgRatAt (ratsPtr + 384#64) alo ⋆ VkAlgRatAt (ratsPtr + 448#64) ahi ⋆
      VkAlgRatAt (ratsPtr + 512#64) blo ⋆ VkAlgRatAt (ratsPtr + 576#64) bhi ⋆ R) m) :
    (VkCmpScrLoop ratsPtr ⋆ R) m := by
  have s7 := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% hm : (VkAlgRatAt (ratsPtr + 384#64) alo ⋆ _) m)) :
    (VkAlgRatAt (ratsPtr + 448#64) ahi ⋆ _) m)
  exact vk_cmp_scrLoop_close (fperm% (vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
    (fperm% s7 : (VkAlgRatAt (ratsPtr + 512#64) blo ⋆ _) m)) :
    (VkAlgRatAt (ratsPtr + 576#64) bhi ⋆ _) m)))

private theorem vk_poly1BufAt_inArena {p cPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState}
    {cs : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ F) m) : ∀ n ∈ cs, VkAlgNumInArena st n := by
  obtain ⟨_, _, _, _, ⟨_, _, hIn, _⟩, _⟩ := sep_iff.mp hm; exact hIn

private theorem vk_cmp_gcd_p16 {Γ : Env}
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    {arenaPtr aPtr bPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
      ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat}
    {st : VkAlgArenaState} {pa pb : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hPaIn : ∀ n ∈ pa.coeffs, VkAlgNumInArena st n)
    (hPbIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hk : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ outCs : List VkAlgNumModel,
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_gcd_prs"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ()) k) m := by
  have hm12 := vkAlg_prefix16_open12 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  have hn := vkAlgWordSlots_split_sep (n := 4 * 396) (4 * 165) (by decide)
    (fperm% hm12 : (VkAlgWordSlots numsPtr (4 * 396) ⋆ _) m)
  rw [show 8 * (4 * 165) = 32 * 165 by decide, show 4 * 396 - 4 * 165 = 4 * 231 by decide] at hn
  have hp := vkAlgWordSlots_split_sep (n := 4 * 12) (4 * 5) (by decide)
    (fperm% hn : (VkAlgWordSlots polysPtr (4 * 12) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 5)) = 160#64 from rfl,
    show 4 * 12 - 4 * 5 = 4 * 7 by decide] at hp
  apply wp_call_of_spec; apply hGcd; dsimp only [vals, Arg.val, brepVkAlgPoly1GcdPrsSpec]
  by_cases hN : arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · left
    exact ⟨hN, hk 3#64 st m vkAlg_statusOk_3
      (vk_p16_wf (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)) (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm)⟩
  · right
    refine ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr (Or.inl h)),
      fun h => hN (Or.inr (Or.inr (Or.inl h))), fun h => hN (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      fun h => hN (Or.inr (Or.inr (Or.inr (Or.inr h)))), limbsPtr, tmpPtr, outCPtr, numsPtr,
      polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, st, pa, pb, _, hPaIn, hPbIn,
      fperm% hp, fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF :
          ((VkTmp4 tmpPtr ⋆ VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 231) ⋆
            VkAlgWordSlots (polysPtr + 160#64) (4 * 7)) ⋆ R) mF)
        have ⟨hA, hB, hS⟩ := hRoR mR hR
        exact ⟨vkAlgPoly1RoAt_lift hmEq hA, vkAlgPoly1RoAt_lift hmEq hB,
          vkAlgScratchHdrRoAt_lift hmEq hS⟩,
      fun rc st' m' hRc hWf' hExt' hOk hErr => by
        have hJoinB : ∀ {F : Mem 64 → Prop}, (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
            VkTmp4 tmpPtr ⋆ VkAlgWordSlots numsPtr (4 * 165) ⋆
            VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 231) ⋆
            VkAlgWordSlots polysPtr (4 * 5) ⋆ VkAlgWordSlots (polysPtr + 160#64) (4 * 7) ⋆ F) m' →
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
             VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ F) m' :=
          fun hmB => by
            have jn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 396) (4 * 165)
              (by decide) (by rw [show 8 * (4 * 165) = 32 * 165 by decide,
                show 4 * 396 - 4 * 165 = 4 * 231 by decide]; exact fperm% hmB)
            have jp := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * 12) (4 * 5)
              (by decide) (by rw [show BitVec.ofNat 64 (8 * (4 * 5)) = 160#64 from rfl,
                show 4 * 12 - 4 * 5 = 4 * 7 by decide]; exact fperm% jn)
            exact fperm% (vkAlg_prefix16_close12 (fperm% jp))
        exact hk rc st' m' hRc hWf' hExt'
          (fun h1 => let ⟨cs, hm'⟩ := hOk h1; ⟨cs, fperm% (hJoinB (fperm% hm'))⟩)
          (fun hne => fperm% (hJoinB (fperm% (hErr hne))))⟩

private theorem vk_cmp_sturm_p16 {Γ : Env}
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    {arenaPtr pPtr aPtr bPtr cntOutPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr
      ratsPtr oldCnt : BitVec 64} {nCap pCap bCap rCap : Nat}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {qa qb : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hPolyIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR ∧
      VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hk : ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → cnt < 2 ^ 64 ∧ (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
        cell64 cntOutPtr (BitVec.ofNat 64 cnt) ⋆
        VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      (rc ≠ 1#64 → (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 cntOutPtr oldCnt ⋆
        VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_sturm_count" (Arg.var arenaPtr, Arg.var pPtr, Arg.var aPtr, Arg.var bPtr,
       Arg.var cntOutPtr, Arg.var scrPtr, ()) k) m := by
  have hm12 := vkAlg_prefix16_open12 (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  apply wp_call_of_spec; apply hSturm; dsimp only [vals, Arg.val, brepVkAlgPoly1SturmCountSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ cntOutPtr = 0#64 ∨ scrPtr = 0#64
  · left
    exact ⟨hN, hk 3#64 0 st m vkAlg_statusOk_3
      (vk_p16_wf (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)) (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm)⟩
  · right
    refine ⟨fun h => hN (Or.inl h), fun h => hN (Or.inr (Or.inl h)),
      fun h => hN (Or.inr (Or.inr (Or.inl h))), fun h => hN (Or.inr (Or.inr (Or.inr h))),
      limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, st, poly,
      oldCnt, _, hPolyIn, fperm% hm12, fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF : (VkTmp4 tmpPtr ⋆ R) mF)
        have ⟨hP, hS, hA, hB⟩ := hRoR mR hR
        exact ⟨vkAlgPoly1RoAt_lift hmEq hP, vkAlgScratchHdrRoAt_lift hmEq hS, fun _ _ =>
          ⟨qa, qb, hInA.1, hInA.2.1, hInB.1, hInB.2.1,
            vkAlgRatRoAt_lift hmEq hA, vkAlgRatRoAt_lift hmEq hB⟩⟩,
      fun rc cnt st' m' hRc hWf' hExt' hOk hErr => hk rc cnt st' m' hRc hWf' hExt'
        (fun h1 => let ⟨hLt, hm'⟩ := hOk h1; ⟨hLt, fperm% (vkAlg_prefix16_close12 (fperm% hm'))⟩)
        (fun hne => fperm% (vkAlg_prefix16_close12 (fperm% (hErr hne))))⟩

private def VkCmpRet (arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr : BitVec 64) (st : VkAlgArenaState) (mS : Mem 64) (S : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (rc : BitVec 64) (c : Int) (st' : VkAlgArenaState) (m' : Mem 64),
    vkAlgStatusOk rc → st'.Wf → st.Extends st' →
    (rc = 1#64 → (c = -1 ∨ c = 0 ∨ c = 1) ∧
      (S ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆
       VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆ Eq mS) m') →
    (rc ≠ 1#64 →
      (S ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 cmpOutPtr oldCmp ⋆
       VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆ Eq mS) m') →
    Q (rc, ()) m'

private theorem vk_cmpRet_push {arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr p : BitVec 64} {st : VkAlgArenaState} {mS : Mem 64} {S : Mem 64 → Prop}
    {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st mS S Q) :
    VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st mS
      (VkSlot8 p ⋆ S) (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q r m') := by
  intro rc c st' m' hRc hWf' hExt' hOk hErr
  by_cases h1 : rc = 1#64
  · subst h1; obtain ⟨hC, hm'⟩ := hOk rfl
    exact vk_stack8_exit_slot (fperm% hm' : (VkSlot8 p ⋆ _) m') fun m1 hm1 =>
      hRet 1#64 c st' m1 hRc hWf' hExt' (fun _ => ⟨hC, fperm% hm1⟩) (fun h => absurd rfl h)
  · exact vk_stack8_exit_slot (fperm% (hErr h1) : (VkSlot8 p ⋆ _) m') fun m1 hm1 =>
      hRet rc c st' m1 hRc hWf' hExt' (fun h => absurd h h1) (fun _ => fperm% hm1)

private theorem vk_cmpRet_err {arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr rc : BitVec 64} {st st' : VkAlgArenaState} {mS m' : Mem 64} {S : Mem 64 → Prop}
    {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st mS S Q)
    (hRc : vkAlgStatusOk rc) (hNe : rc ≠ 1#64) (hWf' : st'.Wf) (hExt' : st.Extends st')
    (hm' : (S ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆ Eq mS) m') : Q (rc, ()) m' :=
  hRet rc 0 st' m' hRc hWf' hExt' (fun h => absurd h hNe) (fun _ => hm')

private theorem vk_cmpRet_ok {arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr : BitVec 64} {c : Int} {st st' : VkAlgArenaState} {mS m' : Mem 64} {S : Mem 64 → Prop}
    {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st mS S Q)
    (hC : c = -1 ∨ c = 0 ∨ c = 1) (hWf' : st'.Wf) (hExt' : st.Extends st')
    (hm' : (S ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
      cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆ VkCmpScrG numsPtr polysPtr ratsPtr ⋆
      VkCmpScrLoop ratsPtr ⋆ Eq mS) m') : Q (1#64, ()) m' :=
  hRet 1#64 c st' m' vkAlg_statusOk_1 hWf' hExt' (fun _ => ⟨hC, hm'⟩) (fun h => absurd rfl h)

private theorem vk_cmp_open0 {arenaPtr aPtr bPtr cmpOutPtr scrPtr oldCmp : BitVec 64}
    {st : VkAlgArenaState} {ra rb : VkAlgRealModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hm0 : (VkAlgArenaAt arenaPtr st ⋆ cell64 cmpOutPtr oldCmp ⋆ VkAlgScratchAt scrPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRealRoAt aPtr ra mR ∧ VkAlgRealRoAt bPtr rb mR)
    (hQ : ∀ (rc : BitVec 64) (c : Int) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → (c = -1 ∨ c = 0 ∨ c = 1) ∧
        (VkAlgArenaAt arenaPtr st' ⋆ cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆
         VkAlgScratchAt scrPtr ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaAt arenaPtr st' ⋆ cell64 cmpOutPtr oldCmp ⋆
         VkAlgScratchAt scrPtr ⋆ R) m') → Q (rc, ()) m') :
    ∃ (limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64)
      (nCap pCap bCap rCap : Nat) (mS : Mem 64),
      st.Wf ∧ 3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧ 32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧ 16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mS ∧
      VkAlgRealRoAt aPtr ra mS ∧ VkAlgRealRoAt bPtr rb mS ∧
      (emp ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
       VkCmpScrG numsPtr polysPtr ratsPtr ⋆ VkCmpScrLoop ratsPtr ⋆ Eq mS) m ∧
      VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st mS emp Q := by
  obtain ⟨lp, tp, hmA0⟩ := vkAlgArenaAt_open (fperm% hm0 : (VkAlgArenaAt arenaPtr st ⋆ _) m)
  obtain ⟨np, pp, bp, rp, nc, pc, bc, rc, hN1, hN2, hP1, hP2, hB1, hB2, hR1, hR2, hmS0⟩ :=
    vk_cmp_scr_open (fperm% hmA0 : (VkAlgScratchAt scrPtr ⋆ _) m)
  obtain ⟨mL0, mS, hu0, hdj0, hOwn0, hSm⟩ := sep_iff.mp (fperm% hmS0 :
    ((VkAlgArenaPrefixAt arenaPtr lp tp st 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp) ⋆
     (VkCmpScrTail scrPtr np pp bp rp nc pc bc rc ⋆ R)) m)
  have hmEq0 : (emp ⋆ VkAlgArenaPrefixAt arenaPtr lp tp st 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) m := by
    rw [emp_sep]; exact fperm% (sep_iff.mpr ⟨mL0, mS, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨mT, mR, huS, hdjS, hTail, hRm⟩ := sep_iff.mp hSm
  have hScrRoS : VkAlgScratchHdrRoAt scrPtr np pp bp rp nc pc bc rc mS := by
    unfold VkCmpScrTail at hSm
    exact vkAlgScratchHdr_to_ro hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2 (fperm% hSm)
  obtain ⟨hARoR, hBRoR⟩ := hRoR mR hRm
  have hEqR : (VkCmpScrTail scrPtr np pp bp rp nc pc bc rc ⋆ Eq mR) mS :=
    sep_iff.mpr ⟨mT, mR, huS, hdjS, hTail, rfl⟩
  have hWf : st.Wf := vk_p16_wf (fperm% hmEq0 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  refine ⟨lp, tp, np, pp, bp, rp, nc, pc, bc, rc, mS, hWf, hN1, hN2, hP1, hP2, hB1, hB2, hR1, hR2,
    hScrRoS, vkAlgRealRoAt_lift hEqR hARoR, vkAlgRealRoAt_lift hEqR hBRoR, hmEq0, ?_⟩
  intro rc' c st' m' hRc hWf' hExt' hOk hErr
  have hPack : ∀ {cv : BitVec 64} {m1 : Mem 64},
      (emp ⋆ VkAlgArenaPrefixAt arenaPtr lp tp st' 16 ⋆ cell64 cmpOutPtr cv ⋆
       VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) m1 →
      (VkAlgArenaAt arenaPtr st' ⋆ cell64 cmpOutPtr cv ⋆ VkAlgScratchAt scrPtr ⋆ R) m1 :=
    fun hm1 => by
      rw [emp_sep] at hm1
      have h2 := vk_cmp_scr_close hN1 hN2 hP1 hP2 hB1 hB2 hR1 hR2
        (fperm% (vkAlg_sep_eq_to_pred hSm (fperm% hm1 : (_ ⋆ Eq mS) _)))
      exact fperm% (vkAlgArenaAt_close (fperm% h2 : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) _))
  exact hQ rc' c st' m' hRc hWf' hExt'
    (fun h1 => let ⟨hC, hm1⟩ := hOk h1; ⟨hC, hPack hm1⟩) (fun hne => hPack (hErr hne))

private theorem vk_scr_loads {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 scrPtr = some numsPtr ∧
    loadVal m i64 (scrPtr + 8#64) = some (BitVec.ofNat 64 nCap) ∧
    loadVal m i64 (scrPtr + 16#64) = some polysPtr ∧
    loadVal m i64 (scrPtr + 24#64) = some (BitVec.ofNat 64 pCap) ∧
    loadVal m i64 (scrPtr + 48#64) = some ratsPtr ∧
    loadVal m i64 (scrPtr + 56#64) = some (BitVec.ofNat 64 rCap) :=
  ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem vk_cmpRet_done {arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr
    ratsPtr p : BitVec 64} {st : VkAlgArenaState} {mS : Mem 64} {S : Mem 64 → Prop}
    {Outer done : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st mS
      (VkSlot8 p ⋆ S) (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Outer r m'))
    (hDone : ∀ res m_out, (∃ m', (Eq m' ⋆ region p 8) m_out ∧ Outer res m') → done res m_out) :
    VkCmpRet arenaPtr cmpOutPtr oldCmp limbsPtr tmpPtr numsPtr polysPtr ratsPtr st mS
      (VkSlot8 p ⋆ S) done := fun rc c st' m' hRc hWf' hExt' hOk hErr =>
  hDone (rc, ()) m' (hRet rc c st' m' hRc hWf' hExt' hOk hErr)

private theorem vk_cmp_early_rat_chk {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr p1 p2 cPtr limbsPtr tmpPtr oldV : BitVec 64}
    {st : VkAlgArenaState} {q1 q2 : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {kErr kNeg kCont : Tup Val [i64] → Expr Val Cont rs}
    {hc1 hc2 : _} (hIn1 : VkAlgRatInArena st q1) (hIn2 : VkAlgRatInArena st q2)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 cPtr oldV ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRatRoAt p1 q1 mR ∧ VkAlgRatRoAt p2 q2 mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ cell64 cPtr oldV ⋆ R) m' →
      wp Γ Q X (kErr (rc, ())) m')
    (hNeg : ∀ (c : Int) (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 cPtr (BitVec.ofInt 64 c) ⋆ R) m' → wp Γ Q X (kNeg (1#64, ())) m')
    (hCont : ∀ (c : Int) (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       cell64 cPtr (BitVec.ofInt 64 c) ⋆ R) m' → wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var p1, Arg.var p2, Arg.var cPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1#64))
        fun b1 => Expr.jnz (Arg.var b1.fst) (kErr rc) (Expr.load i64 (Arg.var cPtr) fun ld =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.slt i64 Ty.bool hc2) (Arg.var ld) (Arg.imm 0#64))
          fun b2 => Expr.jnz (Arg.var b2.fst) (kNeg rc) (kCont rc))) m := by
  apply vk_call_rat_cmp_p16_chk hRatCmp hIn1 hIn2 hm hRoR hErr
  intro c st' m' _ hWf' hExt' hm'
  apply vkAlg_wp_load64 (loadVal_cell64 (fperm% hm' : (cell64 cPtr _ ⋆ _) m')); sym =>
    fsteps_nogrp
    · ftactic => exact hNeg c st' m' hWf' hExt' hm'
    · ftactic => exact hCont c st' m' hWf' hExt' hm'

private theorem vk_cmp_ov_minmax {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    {arenaPtr aBase bBase off dstPtr cPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {done : Cont [i64]} {kCont : Expr Val Cont rs}
    {cmpOp : CmpOp} {hc1 hc2 : _} (hInA : VkAlgRatInArena st qa) (hInB : VkAlgRatInArena st qb)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ cell64 cPtr 0#64 ⋆
      VkAlgRatSlot dstPtr ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgRatRoAt (aBase + off) qa mR ∧ VkAlgRatRoAt (bBase + off) qb mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkSlot8 cPtr ⋆
       VkAlgRatSlot dstPtr ⋆ R) m' → done (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (ov : VkAlgRatModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgRatInArena st' ov →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkSlot8 cPtr ⋆
       VkAlgRatAt dstPtr ov ⋆ R) m' → wp Γ Q X kCont m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var (aBase + off), Arg.var (bBase + off), Arg.var cPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc.fst) (Arg.imm 1#64))
        fun b1 => Expr.jnz (Arg.var b1.fst) (Expr.jump done (Arg.var rc.fst, ()))
        (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kCont) Blocks.nil) fun Js =>
         Expr.load i64 (Arg.var cPtr) fun ld =>
         Expr.let_ (op2 (OpCode.cmp cmpOp i64 Ty.bool hc2) (Arg.var ld) (Arg.imm 0#64)) fun b2 =>
         Expr.jnz (Arg.var b2.fst)
           (Expr.let_ (op2 (OpCode.add i64) (Arg.var aBase) (Arg.imm off)) fun pa =>
            Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
              (Arg.var dstPtr, Arg.var pa.fst, ()) fun _ => Expr.jump Js.fst ())
           (Expr.let_ (op2 (OpCode.add i64) (Arg.var bBase) (Arg.imm off)) fun pb =>
            Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_rat"
              (Arg.var dstPtr, Arg.var pb.fst, ()) fun _ => Expr.jump Js.fst ()))) m := by
  have hWf := vk_p16_wf (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 16 ⋆ _) m)
  apply vk_call_rat_cmp_p16_chk hRatCmp hInA hInB (fperm% hm)
  · intro mF hmF
    obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF : (VkAlgRatSlot dstPtr ⋆ R) mF)
    have ⟨hA, hB⟩ := hRoR mR hR; exact ⟨vkAlgRatRoAt_lift hmEq hA, vkAlgRatRoAt_lift hmEq hB⟩
  · intro rc st' m' hRc hNe hWf' hExt' hm'
    exact hErr rc st' m' hRc hNe hWf' hExt'
      (fperm% (vk_slot8_of_cell (fperm% hm' : (cell64 cPtr 0#64 ⋆ _) m')))
  · intro cv st' m' _ hWf' hExt' hm'
    have hLd : loadVal m' i64 cPtr = some (BitVec.ofInt 64 cv) :=
      loadVal_cell64 (fperm% hm' : (cell64 cPtr _ ⋆ _) m')
    have hInA' := (vkAlgRatInArena_extends hWf hWf' hExt' hInA).1
    have hInB' := (vkAlgRatInArena_extends hWf hWf' hExt' hInB).1
    have hmHide : VkAlgHide _ := ⟨vk_slot8_of_cell (fperm% hm' : (cell64 cPtr _ ⋆ _) m')⟩; clear hm'
    apply wp_join_group (ts := []) (P := fun () mOv => ∃ ov : VkAlgRatModel,
      VkAlgRatInArena st' ov ∧ (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
        VkSlot8 cPtr ⋆ VkAlgRatAt dstPtr ov ⋆ R) mOv)
    · rintro _J ⟨⟩ mOv ⟨ov, hOv, hmOv⟩; exact hOk st' ov mOv hWf' hExt' hOv hmOv
    intro J hJ; apply vkAlg_wp_load64 hLd; rw [wp_let_op2]; dsimp only [OpCode.wp, Arg.val]
    constructor
    · intro _; sym => fsteps_nogrp; ftactic =>
      apply vk_call_copy_rat hCopyRat (fperm% hmHide.val) (fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF :
          ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkSlot8 cPtr) ⋆ R) mF)
        exact vkAlgRatRoAt_lift hmEq (hRoR mR hR).1)
      exact fun mC hmC => hJ () mC ⟨_, vkAlgRatInArena_zeroPad hInA', fperm% hmC⟩
    · intro _; sym => fsteps_nogrp; ftactic =>
      apply vk_call_copy_rat hCopyRat (fperm% hmHide.val) (fun mF hmF => by
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF :
          ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ VkSlot8 cPtr) ⋆ R) mF)
        exact vkAlgRatRoAt_lift hmEq (hRoR mR hR).2)
      exact fun mC hmC => hJ () mC ⟨_, vkAlgRatInArena_zeroPad hInB', fperm% hmC⟩

private theorem vk_store_cmp_imm (v : BitVec 64) {p oldV : BitVec 64} {c : Int}
    {R : Mem 64 → Prop} {m : Mem 64} (hv : v = BitVec.ofInt 64 c)
    (hm : (cell64 p oldV ⋆ R) m) :
    storeOk m i64 p ∧ (cell64 p (BitVec.ofInt 64 c) ⋆ R) (storeMem m i64 p v) := by
  obtain ⟨ok, hm'⟩ := store_cell64 v hm
  exact ⟨ok, sep_mono (P' := cell64 p (BitVec.ofInt 64 c)) (fun _ h => by rwa [← hv]) hm'⟩

private theorem vk_cmp_close_s4_slots (rp c1Ptr c2Ptr saloPtr sbloPtr : BitVec 64)
    {v1 v2 v3 v4 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot rp ⋆ VkAlgRatSlot (rp + 384#64) ⋆ VkAlgRatSlot (rp + 448#64) ⋆
      VkAlgRatSlot (rp + 512#64) ⋆ VkAlgRatSlot (rp + 576#64) ⋆ cell64 c1Ptr v1 ⋆
      cell64 c2Ptr v2 ⋆ cell64 saloPtr v3 ⋆ cell64 sbloPtr v4 ⋆ F) m) :
    (VkCmpScrLoop rp ⋆ VkSlot8 c1Ptr ⋆ VkSlot8 c2Ptr ⋆ VkSlot8 saloPtr ⋆ VkSlot8 sbloPtr ⋆ F) m :=
  fperm% (vk_slot8_2 (fperm% (vk_slot8_2 (fperm% (vk_cmp_scrLoop_close (fperm% hm)) :
    (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m)) : (cell64 saloPtr _ ⋆ cell64 sbloPtr _ ⋆ _) m))

private theorem vk_cmp_close_s4 (rp c1Ptr c2Ptr saloPtr sbloPtr : BitVec 64)
    {v1 v2 v3 v4 : BitVec 64} {alo ahi blo bhi : VkAlgRatModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) alo ⋆ VkAlgRatAt (rp + 448#64) ahi ⋆
      VkAlgRatAt (rp + 512#64) blo ⋆ VkAlgRatAt (rp + 576#64) bhi ⋆ cell64 c1Ptr v1 ⋆
      cell64 c2Ptr v2 ⋆ cell64 saloPtr v3 ⋆ cell64 sbloPtr v4 ⋆ F) m) :
    (VkCmpScrLoop rp ⋆ VkSlot8 c1Ptr ⋆ VkSlot8 c2Ptr ⋆ VkSlot8 saloPtr ⋆ VkSlot8 sbloPtr ⋆ F) m :=
  fperm% (vk_slot8_2 (fperm% (vk_slot8_2 (fperm% (vk_cmp_scrLoop_close_at (fperm% hm)) :
    (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m)) : (cell64 saloPtr _ ⋆ cell64 sbloPtr _ ⋆ _) m))

private theorem vk_cmpRet_err_s4 {arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr
    saloPtr sbloPtr rcE v1 v2 v3 v4 : BitVec 64} {st stE : VkAlgArenaState}
    {alo ahi blo bhi : VkAlgRatModel} {mS mE : Mem 64} {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st mS
      (VkSlot8 sbloPtr ⋆ (VkSlot8 saloPtr ⋆ (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆
        (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))))) Q)
    (hRc : vkAlgStatusOk rcE) (hNe : rcE ≠ 1#64) (hWf : stE.Wf) (hExt : st.Extends stE)
    (hm : (VkAlgArenaPrefixAt arenaPtr lp tp stE 16 ⋆ cell64 cmpOutPtr oldCmp ⋆ VkCmpScrG np pp rp ⋆
      VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) alo ⋆ VkAlgRatAt (rp + 448#64) ahi ⋆
      VkAlgRatAt (rp + 512#64) blo ⋆ VkAlgRatAt (rp + 576#64) bhi ⋆ cell64 c1Ptr v1 ⋆
      cell64 c2Ptr v2 ⋆ cell64 saloPtr v3 ⋆ cell64 sbloPtr v4 ⋆ VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆
      Eq mS) mE) : Q (rcE, ()) mE :=
  vk_cmpRet_err hRet hRc hNe hWf hExt
    (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr (fperm% hm)))

private theorem vk_cmpRet_ok_s4 {arenaPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr
    saloPtr sbloPtr v1 v2 v3 v4 : BitVec 64} {c : Int} {st stE : VkAlgArenaState}
    {alo ahi blo bhi : VkAlgRatModel} {mS mE : Mem 64} {Q : Post [i64]}
    (hRet : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st mS
      (VkSlot8 sbloPtr ⋆ (VkSlot8 saloPtr ⋆ (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆
        (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))))) Q)
    (hC : c = -1 ∨ c = 0 ∨ c = 1) (hWf : stE.Wf) (hExt : st.Extends stE)
    (hm : (VkAlgArenaPrefixAt arenaPtr lp tp stE 16 ⋆ cell64 cmpOutPtr (BitVec.ofInt 64 c) ⋆
      VkCmpScrG np pp rp ⋆ VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) alo ⋆
      VkAlgRatAt (rp + 448#64) ahi ⋆ VkAlgRatAt (rp + 512#64) blo ⋆ VkAlgRatAt (rp + 576#64) bhi ⋆
      cell64 c1Ptr v1 ⋆ cell64 c2Ptr v2 ⋆ cell64 saloPtr v3 ⋆ cell64 sbloPtr v4 ⋆ VkSlot8 chPtr ⋆
      VkSlot8 clPtr ⋆ Eq mS) mE) : Q (1#64, ()) mE :=
  vk_cmpRet_ok hRet hC hWf hExt
    (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr (fperm% hm)))

private theorem vk_poly1BufAt_eq_ro {p cPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState}
    {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ R) m) :
    ∃ (mG : Mem 64) (pad : Nat),
      VkAlgPoly1BufAt p cPtr cap st cs mG ∧ VkAlgPoly1RoAt p ⟨cs, cap, pad⟩ mG ∧
      (Eq mG ⋆ R) m := by
  obtain ⟨mG, mR, hu, hdj, hG, hR⟩ := sep_iff.mp hm
  obtain ⟨pad, hRo⟩ := vkAlgPoly1BufAt_to_ro (R := emp) (by rw [sep_emp]; exact hG)
  exact ⟨mG, pad, hG, hRo, sep_iff.mpr ⟨mG, mR, hu, hdj, rfl, hR⟩⟩

private theorem vk_cmp_g_branch_wp {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    {arenaPtr cmpOutPtr oldCmp scrPtr lp tp np pp bp rp c1Ptr c2Ptr clPtr chPtr
      c1v c2v rc5 : BitVec 64} {nc pc bc rcC : Nat}
    {st st5 : VkAlgArenaState} {gCs : List VkAlgNumModel} {ovLo ovHi : VkAlgRatModel}
    {mS m5 : Mem 64} {Q_H : Post [i64]} {X_H : XPost} {doneH : Cont [i64]} {Jg : Cont [i64]}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 : _}
    (hWf5 : st5.Wf) (hExt05 : st.Extends st5)
    (hInOvLo5 : VkAlgRatInArena st5 ovLo) (hInOvHi5 : VkAlgRatInArena st5 ovHi)
    (hScrS : VkAlgScratchHdrRoAt scrPtr np pp bp rp nc pc bc rcC mS)
    (hDoneRetH : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st mS
      (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))) doneH)
    (hJg : ∀ (rc' : BitVec 64) (stJ : VkAlgArenaState) (mJ : Mem 64),
      stJ.Wf → st.Extends stJ →
      (VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr c2v ⋆ cell64 c1Ptr c1v ⋆ emp ⋆
       VkAlgArenaPrefixAt arenaPtr lp tp stJ 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
       VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) mJ → Jg (rc', ()) mJ)
    (hm5 : (VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr c2v ⋆ cell64 c1Ptr c1v ⋆ emp ⋆
      VkAlgArenaPrefixAt arenaPtr lp tp st5 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
      VkAlgWordSlots np (4 * 396) ⋆
      VkAlgPoly1BufAt (pp + 384#64) (np + BitVec.ofNat 64 (32 * 396)) 33 st5 gCs ⋆
      VkAlgWordSlots pp (4 * 12) ⋆ VkAlgRatAt (rp + 256#64) ovLo ⋆
      VkAlgRatAt (rp + 320#64) ovHi ⋆ VkCmpScrLoop rp ⋆ Eq mS) m5) :
    wp Γ Q_H X_H (Expr.let_ (op2 (OpCode.add i64) (Arg.var (pp + 384#64)) (Arg.imm 8#64)) fun p2 =>
      Expr.load i64 (Arg.var p2.fst) fun glen =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.uge i64 Ty.bool hc1) (Arg.var glen) (Arg.imm 2#64)) fun b =>
      Expr.jnz (Arg.var b.fst) (Expr.stackalloc 8 8 (ts := [i32, i64, i64]) (fun gloPtr doneG =>
        Expr.store (t := i64) (Arg.imm 0#64) (Arg.var gloPtr) (Expr.call
          (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_eval_rat_sgn"
          (Arg.var arenaPtr, Arg.var (pp + 384#64), Arg.var (rp + 256#64), Arg.var gloPtr, ())
          fun rc6 => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc6.fst)
            (Arg.imm 1#64)) fun b2 => Expr.jnz (Arg.var b2.fst)
            (Expr.jump doneG (Arg.imm 1000#32, Arg.var rc5, Arg.var rc6.fst, ()))
            (Expr.load i64 (Arg.var gloPtr) fun gloV => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64
              Ty.bool hc3) (Arg.var gloV) (Arg.imm 0#64)) fun b3 => Expr.jnz (Arg.var b3.fst)
              (Expr.store (t := i64) (Arg.imm 0#64) (Arg.var cmpOutPtr)
                (Expr.jump doneG (Arg.imm 1000#32, Arg.var rc5, Arg.imm 1#64, ())))
              (Expr.stackalloc 8 8 (ts := [i32, i64, i64]) (fun ovCPtr doneO =>
                Expr.store (t := i64) (Arg.imm 0#64) (Arg.var ovCPtr) (Expr.call
                  (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
                  (Arg.var arenaPtr, Arg.var (rp + 256#64), Arg.var (rp + 320#64),
                   Arg.var ovCPtr, ())
                  fun rc7 => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc4) (Arg.var rc7.fst)
                    (Arg.imm 1#64)) fun b4 => Expr.jnz (Arg.var b4.fst)
                    (Expr.jump doneO (Arg.imm 1000#32, Arg.var rc6.fst, Arg.var rc7.fst, ()))
                    (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p =>
                        Expr.jump doneO (Arg.imm 0#32, Arg.var p.fst, Arg.imm 0#64, ()))
                      Blocks.nil) fun Jo => Expr.load i64 (Arg.var ovCPtr) fun ovV =>
                      Expr.let_ (op2 (OpCode.cmp CmpOp.slt i64 Ty.bool hc5) (Arg.var ovV)
                        (Arg.imm 0#64)) fun b5 => Expr.jnz (Arg.var b5.fst)
                        (Expr.stackalloc 8 8 (ts := [i32, i64, i64]) (fun cntPtr doneN =>
                          Expr.store (t := i64) (Arg.imm 0#64) (Arg.var cntPtr) (Expr.call
                            (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                            "brep_vkalg_poly1_sturm_count" (Arg.var arenaPtr, Arg.var (pp + 384#64),
                             Arg.var (rp + 256#64), Arg.var (rp + 320#64), Arg.var cntPtr,
                             Arg.var scrPtr, ()) fun rc8 => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64
                              Ty.bool hc6) (Arg.var rc8.fst) (Arg.imm 1#64)) fun b6 =>
                            Expr.jnz (Arg.var b6.fst) (Expr.jump doneN (Arg.imm 1000#32,
                              Arg.var rc7.fst, Arg.var rc8.fst, ()))
                              (Expr.load i64 (Arg.var cntPtr) fun cntV => Expr.let_ (op2
                                (OpCode.cmp CmpOp.ugt i64 Ty.bool hc7) (Arg.var cntV)
                                (Arg.imm 0#64))
                                fun b7 => Expr.jnz (Arg.var b7.fst) (Expr.store (t := i64)
                                  (Arg.imm 0#64) (Arg.var cmpOutPtr) (Expr.jump doneN
                                    (Arg.imm 1000#32, Arg.var rc7.fst, Arg.imm 1#64, ())))
                                  (Expr.jump doneN (Arg.imm 0#32, Arg.var rc8.fst,
                                    Arg.imm 0#64, ())))))
                          (fun p => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i32 Ty.bool hc8)
                            (Arg.var p.fst) (Arg.imm 0#32)) fun eq0 => Expr.jnz (Arg.var eq0.fst)
                            (Expr.jump Jo.fst (Arg.var p.snd.fst, ()))
                            (Expr.jump doneO (Arg.imm 1000#32, Arg.var rc6.fst,
                              Arg.var p.snd.snd.fst, ()))))
                        (Expr.jump Jo.fst (Arg.var rc7.fst, ())))))
                (fun p => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i32 Ty.bool hc9) (Arg.var p.fst)
                  (Arg.imm 0#32)) fun eq0 => Expr.jnz (Arg.var eq0.fst)
                  (Expr.jump doneG (Arg.imm 0#32, Arg.var p.snd.fst, Arg.imm 0#64, ()))
                  (Expr.jump doneG (Arg.imm 1000#32, Arg.var rc5, Arg.var p.snd.snd.fst, ())))))))
        (fun p => Expr.let_ (op2 (OpCode.cmp CmpOp.eq i32 Ty.bool hc10) (Arg.var p.fst)
          (Arg.imm 0#32)) fun eq0 => Expr.jnz (Arg.var eq0.fst)
          (Expr.jump Jg (Arg.var p.snd.fst, ())) (Expr.jump doneH (Arg.var p.snd.snd.fst, ()))))
        (Expr.jump Jg (Arg.var rc5, ()))) m5 := by
  have hGIn5 := vk_poly1BufAt_inArena
    (fperm% hm5 : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st5 gCs ⋆ _) m5)
  obtain ⟨mG, gPad, hG5, hGRoG, hm5Eq⟩ := vk_poly1BufAt_eq_ro
    (fperm% hm5 : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st5 gCs ⋆ _) m5)
  obtain ⟨_, _, _, _, _, hLdGLen, _, _, _, _⟩ :=
    vkAlgPoly1RoAt_lift (fperm% hm5Eq : (_ ⋆ Eq mG) m5) hGRoG
  have hm5Hide : VkAlgHide _ := ⟨hm5Eq⟩; clear hm5 hm5Eq
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdGLen; sym =>
    fsteps_nogrp
    · ftactic =>
      rename_i gloPtr bsG _ _ _ _ doneG hDoneG mG1 hmG1Eq
      have hRetG := vk_cmpRet_push (p := gloPtr) hDoneRetH
      have hDoneRetG : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st mS
          (VkSlot8 gloPtr ⋆ (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆
            (VkSlot8 c1Ptr ⋆ emp))))) (fun r mOut => doneG (1000#32, rc5, r.fst, ()) mOut) :=
        fun rc c st' m0 hRc hWf' hExt' hOk hErr => by
          obtain ⟨m', hSep, hD⟩ := hRetG rc c st' m0 hRc hWf' hExt' hOk hErr
          exact hDoneG (1000#32, rc5, rc, ()) m0
            ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
      have hmG1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm5Hide.val hmG1Eq⟩
      (try dsimp only)
      apply vk_call_eval_p16_chk (hEval := hEval) (poly := ⟨gCs, 33, gPad⟩)
        (hPolyIn := hGIn5) (hInX := hInOvLo5)
      · exact fperm% hmG1Hide.val
      · exact fun mF hmF => ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mG) mF) hGRoG,
          vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 256#64) ovLo ⋆ _) mF)⟩
      · intro rcE stE mE hRcE hNeE hWfE hExtE hmE; sym => fsteps_nogrp; ftactic =>
        have hmE' := vkAlgPoly1BufAt_extends hWf5 hWfE hExtE
          (fperm% (vkAlg_sep_eq_to_pred hG5 (fperm% hmE : (_ ⋆ Eq mG) mE)) :
            (VkAlgPoly1BufAt (pp + 384#64) _ 33 st5 gCs ⋆ _) mE)
        have sG := vk_slot8_of_cell (fperm% (vk_slot8_2 (fperm%
          (vk_cmp_scrG_close_at (fperm% hmE')) : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) mE)) :
          (cell64 gloPtr _ ⋆ _) mE)
        obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetG hRcE hNeE hWfE
          (vkAlgArenaExtends_trans hExt05 hExtE) (fperm% sG)
        exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
      · intro gloV st6 m6 _ hWf6 hExt6 hm6
        have hExt06 := vkAlgArenaExtends_trans hExt05 hExt6
        have hLdGlo : loadVal m6 i64 gloPtr = some (BitVec.ofInt 64 gloV) :=
          loadVal_cell64 (fperm% hm6 : (cell64 gloPtr _ ⋆ _) m6)
        have hm6Hide : VkAlgHide _ := ⟨vkAlgPoly1BufAt_extends hWf5 hWf6 hExt6
          (fperm% (vkAlg_sep_eq_to_pred hG5 (fperm% (vk_slot8_of_cell
            (fperm% hm6 : (cell64 gloPtr _ ⋆ _) m6)) : (_ ⋆ Eq mG) m6)) :
            (VkAlgPoly1BufAt (pp + 384#64) _ 33 st5 gCs ⋆ _) m6)⟩; clear hm6
        apply vkAlg_wp_load64 hLdGlo; sym =>
          fsteps_nogrp
          · ftactic =>
            obtain ⟨okW, hmW⟩ := vk_store_cmp_imm 0#64 (c := 0) (by decide)
              (fperm% hm6Hide.val : (cell64 cmpOutPtr oldCmp ⋆ _) m6)
            have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hmW
            apply vkAlg_wp_store64_imm okW; sym => fsteps_nogrp; ftactic =>
            have s12 := vk_slot8_2 (fperm% (vk_cmp_scrG_close_at (fperm% hmWHide.val)) :
              (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) _)
            obtain ⟨m', hSep, hD⟩ :=
              vk_cmpRet_ok hRetG (Or.inr (Or.inl rfl)) hWf6 hExt06 (fperm% s12)
            exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
          · ftactic =>
            rename_i ovCPtr bsO _ _ _ _ doneO hDoneO mO1 hmO1Eq
            have hRetO := vk_cmpRet_push (p := ovCPtr) hDoneRetG
            have hDoneRetO : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st mS
                (VkSlot8 ovCPtr ⋆ (VkSlot8 gloPtr ⋆ (VkSlot8 chPtr ⋆ (VkSlot8 clPtr ⋆
                  (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp))))))
                (fun r mOut => doneO (1000#32, 1#64, r.fst, ()) mOut) :=
              fun rc c st' m0 hRc hWf' hExt' hOk hErr => by
                obtain ⟨m', hSep, hD⟩ := hRetO rc c st' m0 hRc hWf' hExt' hOk hErr
                exact hDoneO (1000#32, 1#64, rc, ()) m0
                  ⟨m', hSep, by clear hDoneG; sym => fsteps_nogrp⟩
            have hmO1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm6Hide.val hmO1Eq⟩
            have hInOvLo6 := (vkAlgRatInArena_extends hWf5 hWf6 hExt6 hInOvLo5).1
            have hInOvHi6 := (vkAlgRatInArena_extends hWf5 hWf6 hExt6 hInOvHi5).1
            (try dsimp only)
            apply vk_call_rat_cmp_p16_chk (hRatCmp := hRatCmp) (hInA := hInOvLo6) (hInB := hInOvHi6)
            · exact fperm% hmO1Hide.val
            · exact fun mF hmF =>
                ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 256#64) ovLo ⋆ _) mF),
                 vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 320#64) ovHi ⋆ _) mF)⟩
            · intro rcE stE mE hRcE hNeE hWfE hExtE hmE; sym => fsteps_nogrp; ftactic =>
              have sO := vk_slot8_of_cell (fperm% (vk_slot8_2 (fperm% (vk_cmp_scrG_close_at
                (fperm% (vkAlgPoly1BufAt_extends hWf6 hWfE hExtE
                  (fperm% hmE : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st6 gCs ⋆ _) mE)))) :
                (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) mE)) : (cell64 ovCPtr _ ⋆ _) mE)
              obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetO hRcE hNeE hWfE
                (vkAlgArenaExtends_trans hExt06 hExtE) (fperm% sO)
              exact ⟨m', hSep, by clear hDoneG; sym => fsteps_nogrp⟩
            · intro ovCv st7 m7 _ hWf7 hExt7 hm7
              have hExt07 := vkAlgArenaExtends_trans hExt06 hExt7
              have hLdOvC : loadVal m7 i64 ovCPtr = some (BitVec.ofInt 64 ovCv) :=
                loadVal_cell64 (fperm% hm7 : (cell64 ovCPtr _ ⋆ _) m7)
              have hm7E := vkAlgPoly1BufAt_extends hWf6 hWf7 hExt7 (fperm% (vk_slot8_of_cell
                (fperm% hm7 : (cell64 ovCPtr _ ⋆ _) m7)) :
                (VkAlgPoly1BufAt (pp + 384#64) _ 33 st6 gCs ⋆ _) m7)
              have hGIn7 := vk_poly1BufAt_inArena
                (fperm% hm7E : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st7 gCs ⋆ _) m7)
              obtain ⟨mG7, gPad7, hG7, hGRoG7, hm7Eq⟩ := vk_poly1BufAt_eq_ro
                (fperm% hm7E : (VkAlgPoly1BufAt (pp + 384#64) _ 33 st7 gCs ⋆ _) m7)
              have hm7Hide : VkAlgHide _ := ⟨hm7Eq⟩; clear hm7 hm7E hm7Eq
              apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJo =>
                ∃ stJo : VkAlgArenaState, stJo.Wf ∧ st.Extends stJo ∧
                  (VkSlot8 ovCPtr ⋆ VkSlot8 gloPtr ⋆ VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆
                   cell64 c2Ptr c2v ⋆ cell64 c1Ptr c1v ⋆ emp ⋆
                   VkAlgArenaPrefixAt arenaPtr lp tp stJo 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
                   VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) mJo)
              · rintro _Jo ⟨_, ⟨⟩⟩ mJo ⟨stJo, hWfJo, hExtJo, hmJo⟩
                sym => fsteps_nogrp; ftactic =>
                exact vk_stack8_exit_slot (fperm% hmJo : (VkSlot8 ovCPtr ⋆ _) mJo) fun m1 hm1 => by
                  sym => fsteps_nogrp; ftactic =>
                  exact vk_stack8_exit_slot (fperm% hm1 : (VkSlot8 gloPtr ⋆ _) m1) fun m2 hm2 => by
                    sym => fsteps_nogrp; ftactic => exact hJg _ stJo m2 hWfJo hExtJo (fperm% hm2)
              intro Jo hJo; apply vkAlg_wp_load64 hLdOvC; sym =>
                fsteps_nogrp
                · ftactic =>
                  rename_i cntPtr bsN _ _ _ _ doneN hDoneN mN1 hmN1Eq
                  have hRetN := vk_cmpRet_push (p := cntPtr) hDoneRetO
                  have hmN1Hide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm7Hide.val hmN1Eq⟩
                  (try dsimp only)
                  apply vk_cmp_sturm_p16 (hSturm := hSturm) (poly := ⟨gCs, 33, gPad7⟩)
                    (hPolyIn := hGIn7)
                    (hInA := (vkAlgRatInArena_extends hWf6 hWf7 hExt7 hInOvLo6).1)
                    (hInB := (vkAlgRatInArena_extends hWf6 hWf7 hExt7 hInOvHi6).1)
                  · exact fperm% hmN1Hide.val
                  · exact fun mF hmF =>
                      ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mG7) mF) hGRoG7,
                       vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hScrS,
                       vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 256#64) ovLo ⋆ _) mF),
                       vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 320#64) ovHi ⋆ _) mF)⟩
                  intro rc8 cnt8 st8 m8 hRc8 hWf8 hExt8 h8Ok h8Err
                  have hExt08 := vkAlgArenaExtends_trans hExt07 hExt8
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hNe8 : rc8 ≠ 1#64 := by assumption
                      have sN := vk_slot8_of_cell (fperm% (vk_slot8_2 (fperm% (vk_cmp_scrG_close_at
                        (fperm% (vkAlgPoly1BufAt_extends hWf7 hWf8 hExt8 (fperm%
                          (vkAlg_sep_eq_to_pred hG7 (fperm% (h8Err hNe8) : (_ ⋆ Eq mG7) m8)) :
                          (VkAlgPoly1BufAt (pp + 384#64) _ 33 st7 gCs ⋆ _) m8)))) :
                        (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m8)) : (cell64 cntPtr _ ⋆ _) m8)
                      obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetN hRc8 hNe8 hWf8 hExt08 (fperm% sN)
                      exact ⟨m', hSep, by clear hDoneO hDoneG; sym => fsteps_nogrp⟩
                    · ftactic =>
                      obtain ⟨_, hm8⟩ := h8Ok (by assumption)
                      have hLdCnt : loadVal m8 i64 cntPtr = some (BitVec.ofNat 64 cnt8) :=
                        loadVal_cell64 (fperm% hm8 : (cell64 cntPtr _ ⋆ _) m8)
                      have hm8Hide : VkAlgHide _ := ⟨vk_cmp_scrG_close_at (fperm%
                        (vkAlgPoly1BufAt_extends hWf7 hWf8 hExt8 (fperm% (vkAlg_sep_eq_to_pred hG7
                          (fperm% (vk_slot8_of_cell (fperm% hm8 : (cell64 cntPtr _ ⋆ _) m8)) :
                            (_ ⋆ Eq mG7) m8)) :
                          (VkAlgPoly1BufAt (pp + 384#64) _ 33 st7 gCs ⋆ _) m8)))⟩; clear hm8
                      apply vkAlg_wp_load64 hLdCnt; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          obtain ⟨okW, hmW⟩ := vk_store_cmp_imm 0#64 (c := 0) (by decide)
                            (fperm% hm8Hide.val : (cell64 cmpOutPtr oldCmp ⋆ _) m8)
                          have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hmW
                          apply vkAlg_wp_store64_imm okW; sym => fsteps_nogrp; ftactic =>
                          obtain ⟨m', hSep, hD⟩ := vk_cmpRet_ok hRetN (Or.inr (Or.inl rfl)) hWf8
                            hExt08 (fperm% (vk_slot8_2 (fperm% hmWHide.val :
                              (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) _)))
                          exact ⟨m', hSep,
                            by clear hDoneO hDoneG; sym => fsteps_nogrp⟩
                        · ftactic =>
                          exact vk_stack8_exit_slot (fperm% hm8Hide.val : (VkSlot8 cntPtr ⋆ _) m8)
                            fun m1 hm1 => by
                              sym => fsteps_nogrp; ftactic => exact ⟨st8, hWf8, hExt08, fperm% hm1⟩
                · ftactic =>
                  exact ⟨st7, hWf7, hExt07, fperm% (vk_cmp_scrG_close_at
                    (fperm% (vkAlg_sep_eq_to_pred hG7 (fperm% hm7Hide.val : (_ ⋆ Eq mG7) m7))))⟩
    · ftactic =>
      exact hJg _ st5 m5 hWf5 hExt05 (fperm% (vk_cmp_scrG_close_at
        (fperm% (vkAlg_sep_eq_to_pred hG5 (fperm% hm5Hide.val : (_ ⋆ Eq mG) m5)))))

private theorem vk_cmp_bisect_if_wp {Γ : Env}
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec)
    {arenaPtr polyPtr loPtr hiPtr sloPtr midPtr cPtr lp tp : BitVec 64}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {lo hi : VkAlgRatModel}
    {cVal sloVal : Int} {rcPrev : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {kErr kCont : Tup Val [i64] → Expr Val Cont rs}
    {hc1 hc2 : _} (hWf : st.Wf) (hPolyIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hInLo : VkAlgRatInArena st lo) (hInHi : VkAlgRatInArena st hi)
    (hm : (VkAlgArenaPrefixAt arenaPtr lp tp st 16 ⋆ cell64 cPtr (BitVec.ofInt 64 cVal) ⋆
      cell64 sloPtr (BitVec.ofInt 64 sloVal) ⋆ VkAlgRatAt loPtr lo ⋆ VkAlgRatAt hiPtr hi ⋆
      VkAlgRatSlot midPtr ⋆ R) m) (hRoR : ∀ mR, R mR → VkAlgPoly1RoAt polyPtr poly mR)
    (hErr : ∀ (rcE : BitVec 64) (stE : VkAlgArenaState) (mE : Mem 64),
      vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
      (VkAlgArenaPrefixAt arenaPtr lp tp stE 16 ⋆ cell64 cPtr (BitVec.ofInt 64 cVal) ⋆
       cell64 sloPtr (BitVec.ofInt 64 sloVal) ⋆ VkAlgRatSlot loPtr ⋆ VkAlgRatSlot hiPtr ⋆
       VkAlgRatSlot midPtr ⋆ R) mE → wp Γ Q X (kErr (rcE, ())) mE)
    (hCont : ∀ (rc' : BitVec 64) (st' : VkAlgArenaState) (lo' hi' : VkAlgRatModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgRatInArena st' lo' → VkAlgRatInArena st' hi' →
      (VkAlgArenaPrefixAt arenaPtr lp tp st' 16 ⋆ cell64 cPtr (BitVec.ofInt 64 cVal) ⋆
       cell64 sloPtr (BitVec.ofInt 64 sloVal) ⋆ VkAlgRatAt loPtr lo' ⋆ VkAlgRatAt hiPtr hi' ⋆
       VkAlgRatSlot midPtr ⋆ R) m' → wp Γ Q X (kCont (rc', ())) m') :
    wp Γ Q X (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons kCont Blocks.nil) fun Js =>
      Expr.load i64 (Arg.var cPtr) fun ld =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.slt i64 Ty.bool hc1) (Arg.var ld) (Arg.imm 0#64)) fun b1 =>
      Expr.jnz (Arg.var b1.fst) (Expr.load i64 (Arg.var sloPtr) fun sv =>
        Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
          "brep_vkalg_bisect_rat_step" (Arg.var arenaPtr, Arg.var polyPtr, Arg.var loPtr,
           Arg.var hiPtr, Arg.var sv, Arg.var midPtr, ()) fun rc =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc.fst) (Arg.imm 1#64))
          fun b2 => Expr.jnz (Arg.var b2.fst) (kErr rc) (Expr.jump Js.fst (Arg.var rc.fst, ())))
        (Expr.jump Js.fst (Arg.var rcPrev, ()))) m := by
  have hLdC : loadVal m i64 cPtr = some (BitVec.ofInt 64 cVal) :=
    loadVal_cell64 (fperm% hm : (cell64 cPtr _ ⋆ _) m)
  have hLdSlo : loadVal m i64 sloPtr = some (BitVec.ofInt 64 sloVal) :=
    loadVal_cell64 (fperm% hm : (cell64 sloPtr _ ⋆ _) m)
  have hmHide : VkAlgHide _ := ⟨hm⟩; clear hm
  apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
    ∃ (stJ : VkAlgArenaState) (loJ hiJ : VkAlgRatModel), stJ.Wf ∧ st.Extends stJ ∧
      VkAlgRatInArena stJ loJ ∧ VkAlgRatInArena stJ hiJ ∧
      (VkAlgArenaPrefixAt arenaPtr lp tp stJ 16 ⋆ cell64 cPtr (BitVec.ofInt 64 cVal) ⋆
       cell64 sloPtr (BitVec.ofInt 64 sloVal) ⋆ VkAlgRatAt loPtr loJ ⋆ VkAlgRatAt hiPtr hiJ ⋆
       VkAlgRatSlot midPtr ⋆ R) mJ)
  · rintro _J ⟨rc', ⟨⟩⟩ mJ ⟨stJ, loJ, hiJ, hWfJ, hExtJ, hLoJ, hHiJ, hmJ⟩
    exact hCont rc' stJ loJ hiJ mJ hWfJ hExtJ hLoJ hHiJ hmJ
  intro J hJ; apply vkAlg_wp_load64 hLdC; sym =>
    fsteps_nogrp
    · ftactic =>
      apply vkAlg_wp_load64 hLdSlo
      apply vk_call_bisect_chk hBisect hPolyIn hInLo hInHi (fperm% hmHide.val)
      · intro mF hmF
        obtain ⟨mR, hR, hmEq⟩ := vk_sep_split_eq (fperm% hmF :
          ((cell64 cPtr (BitVec.ofInt 64 cVal) ⋆ cell64 sloPtr (BitVec.ofInt 64 sloVal)) ⋆ R) mF)
        exact vkAlgPoly1RoAt_lift hmEq (hRoR mR hR)
      · exact fun rcE stE mE hRcE hNeE hWfE hExtE hmE =>
          hErr rcE stE mE hRcE hNeE hWfE hExtE (fperm% hmE)
      · exact fun st' lo' hi' m' hWf' hExt' hLo' hHi' hm' =>
          hJ (1#64, ()) m' ⟨st', lo', hi', hWf', hExt', hLo', hHi', fperm% hm'⟩
    · ftactic => exact ⟨st, lo, hi, hWf, vkAlgArenaExtends_refl st, hInLo, hInHi, hmHide.val⟩

private theorem vk_cmp_cb_eq_wp {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec)
    {arenaPtr bPtr cmpOutPtr oldCmp lp tp np pp rp c1Ptr c2Ptr clPtr chPtr saloPtr sbloPtr
      caPtr : BitVec 64} {c1N c2N saloV sbloV caV : Int} {rcJA it : BitVec 64}
    {st stJA : VkAlgArenaState} {rb : VkAlgRealModel} {aloJA ahiJA bloL bhiL : VkAlgRatModel}
    {mS mJA : Mem 64} {Q_Ca : Post [i64]} {X_Ca : XPost} {doneCa : Cont [i32, i64, i64, i64]}
    {hc1 hc2 hc3 hc4 hc5 hc6 : _} (hWf : st.Wf) (hWfJA : stJA.Wf) (hExt0JA : st.Extends stJA)
    (hRbPIn : ∀ n ∈ rb.poly.coeffs, VkAlgNumInArena st n)
    (hInALoJ : VkAlgRatInArena stJA aloJA) (hInAHiJ : VkAlgRatInArena stJA ahiJA)
    (hInBLoJ : VkAlgRatInArena stJA bloL) (hInBHiJ : VkAlgRatInArena stJA bhiL)
    (hBS : VkAlgRealRoAt bPtr rb mS)
    (hDoneRetCa : VkCmpRet arenaPtr cmpOutPtr oldCmp lp tp np pp rp st mS
      (VkSlot8 caPtr ⋆ (VkSlot8 sbloPtr ⋆ (VkSlot8 saloPtr ⋆ (VkSlot8 chPtr ⋆
        (VkSlot8 clPtr ⋆ (VkSlot8 c2Ptr ⋆ (VkSlot8 c1Ptr ⋆ emp)))))))
      (fun r mOut => doneCa (1000#32, 1#64, it, r.fst, ()) mOut))
    (hmJA : (VkAlgArenaPrefixAt arenaPtr lp tp stJA 16 ⋆ cell64 caPtr (BitVec.ofInt 64 caV) ⋆
      cell64 saloPtr (BitVec.ofInt 64 saloV) ⋆ cell64 sbloPtr (BitVec.ofInt 64 sbloV) ⋆
      VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr (BitVec.ofInt 64 c2N) ⋆
      cell64 c1Ptr (BitVec.ofInt 64 c1N) ⋆ emp ⋆ cell64 cmpOutPtr oldCmp ⋆ VkCmpScrG np pp rp ⋆
      VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) aloJA ⋆ VkAlgRatAt (rp + 448#64) ahiJA ⋆
      VkAlgRatAt (rp + 512#64) bloL ⋆ VkAlgRatAt (rp + 576#64) bhiL ⋆ Eq mS) mJA)
    (hNextIt : ∀ (rcN : BitVec 64) (stN : VkAlgArenaState)
      (aloN ahiN bloN bhiN : VkAlgRatModel) (mN : Mem 64), stN.Wf → st.Extends stN →
      VkAlgRatInArena stN aloN → VkAlgRatInArena stN ahiN →
      VkAlgRatInArena stN bloN → VkAlgRatInArena stN bhiN →
      (cell64 caPtr (BitVec.ofInt 64 caV) ⋆ (cell64 sbloPtr (BitVec.ofInt 64 sbloV) ⋆
        cell64 saloPtr (BitVec.ofInt 64 saloV) ⋆ VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆
        cell64 c2Ptr (BitVec.ofInt 64 c2N) ⋆ cell64 c1Ptr (BitVec.ofInt 64 c1N) ⋆ emp ⋆
        VkAlgArenaPrefixAt arenaPtr lp tp stN 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
        VkCmpScrG np pp rp ⋆ VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) aloN ⋆
        VkAlgRatAt (rp + 448#64) ahiN ⋆ VkAlgRatAt (rp + 512#64) bloN ⋆
        VkAlgRatAt (rp + 576#64) bhiN ⋆ Eq mS)) mN →
      doneCa (0#32, rcN, it + 1#64, 0#64, ()) mN) :
    wp Γ Q_Ca X_Ca (Expr.stackalloc 8 8 (ts := [i32, i64, i64, i64]) (fun cbPtr doneCb =>
      Expr.store (t := i64) (Arg.imm 0#64) (Arg.var cbPtr)
        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
          (Arg.var arenaPtr, Arg.var (rp + 512#64), Arg.var (rp + 576#64), Arg.var cbPtr, ())
          fun rcD =>
         Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rcD.fst) (Arg.imm 1#64))
           fun b1 => Expr.jnz (Arg.var b1.fst)
           (Expr.jump doneCb (Arg.imm 1000#32, Arg.var rcJA, Arg.var it, Arg.var rcD.fst, ()))
           (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun rcB =>
             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               Expr.let_ (op2 (OpCode.add i64) (Arg.var it) (Arg.imm 1#64)) fun it1 =>
               Expr.jump doneCb (Arg.imm 0#32, Arg.var rcB.fst, Arg.var it1.fst,
                 Arg.imm 0#64, ())) Blocks.nil) fun Jskip =>
             Expr.load i64 (Arg.var caPtr) fun cav =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc4) (Arg.var cav) (Arg.imm 0#64))
               fun bca => Expr.jnz (Arg.var bca.fst)
               (Expr.load i64 (Arg.var cbPtr) fun cbv =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc5) (Arg.var cbv) (Arg.imm 0#64))
                  fun bcb => Expr.jnz (Arg.var bcb.fst)
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
                    (Arg.var arenaPtr, Arg.var (rp + 384#64), Arg.var (rp + 512#64),
                     Arg.var cmpOutPtr, ()) fun rcF =>
                   Expr.jump doneCb (Arg.imm 1000#32, Arg.var rcJA, Arg.var it,
                     Arg.var rcF.fst, ()))
                  (Expr.jump Jskip.fst ())) (Expr.jump Jskip.fst ())) Blocks.nil) fun Jcb =>
             Expr.load i64 (Arg.var cbPtr) fun ld =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.slt i64 Ty.bool hc2) (Arg.var ld) (Arg.imm 0#64))
               fun b2 => Expr.jnz (Arg.var b2.fst)
               (Expr.load i64 (Arg.var sbloPtr) fun sv =>
                Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                  "brep_vkalg_bisect_rat_step" (Arg.var arenaPtr, Arg.var bPtr,
                   Arg.var (rp + 512#64), Arg.var (rp + 576#64), Arg.var sv, Arg.var rp, ())
                  fun rcE =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3) (Arg.var rcE.fst)
                  (Arg.imm 1#64)) fun b3 => Expr.jnz (Arg.var b3.fst)
                  (Expr.jump doneCb (Arg.imm 1000#32, Arg.var rcJA, Arg.var it,
                    Arg.var rcE.fst, ()))
                  (Expr.jump Jcb.fst (Arg.var rcE.fst, ())))
               (Expr.jump Jcb.fst (Arg.var rcD.fst, ()))))) (fun p =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.eq i32 Ty.bool hc6) (Arg.var p.fst) (Arg.imm 0#32))
        fun eq0 => Expr.jnz (Arg.var eq0.fst)
        (Expr.jump doneCa (Arg.imm 0#32, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
          Arg.imm 0#64, ()))
        (Expr.jump doneCa (Arg.imm 1000#32, Arg.var 1#64, Arg.var it,
          Arg.var p.snd.snd.snd.fst, ())))) mJA := by
  have hmJAHide : VkAlgHide _ := ⟨hmJA⟩; clear hmJA
  sym => fsteps_nogrp; ftactic =>
  rename_i cbPtr bsCb _ _ _ _ doneCb hDoneCb mCb hmCbEq
  have hRetCb := vk_cmpRet_push (p := cbPtr) hDoneRetCa
  have hmCbHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hmJAHide.val hmCbEq⟩
  (try dsimp only)
  apply vk_call_rat_cmp_p16_chk (hRatCmp := hRatCmp) (hInA := hInBLoJ) (hInB := hInBHiJ)
  · exact fperm% hmCbHide.val
  · exact fun mF hmF =>
      ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 512#64) bloL ⋆ _) mF),
       vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 576#64) bhiL ⋆ _) mF)⟩
  · intro rcE stE mE hRcE hNeE hWfE hExtE hmE; sym => fsteps_nogrp; ftactic =>
    have sCab := vk_slot8_2 (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr (fperm% hmE)) :
      (cell64 caPtr _ ⋆ cell64 cbPtr _ ⋆ _) mE)
    obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetCb hRcE hNeE hWfE
      (vkAlgArenaExtends_trans hExt0JA hExtE) (fperm% sCab)
    exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
  · intro cbV stD mD _ hWfD hExtD hmD
    have hExt0D := vkAlgArenaExtends_trans hExt0JA hExtD
    apply vk_cmp_bisect_if_wp (hBisect := hBisect) (hWf := hWfD)
      (hPolyIn := (vkAlgListNumInArena_extends hWf hWfD hExt0D hRbPIn).1)
      (hInLo := (vkAlgRatInArena_extends hWfJA hWfD hExtD hInBLoJ).1)
      (hInHi := (vkAlgRatInArena_extends hWfJA hWfD hExtD hInBHiJ).1)
    · exact fperm% hmD
    · exact fun mF hmF => (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).1
    · intro rcE stE mE hRcE hNeE hWfE hExtE hmE; sym => fsteps_nogrp; ftactic =>
      have s7 := vkAlgRatAt_to_slot_sep (fperm% (vkAlgRatAt_to_slot_sep
        (fperm% hmE : (VkAlgRatAt (rp + 384#64) aloJA ⋆ _) mE)) :
        (VkAlgRatAt (rp + 448#64) ahiJA ⋆ _) mE)
      have sCab := vk_slot8_2 (fperm% (vk_cmp_close_s4_slots rp c1Ptr c2Ptr saloPtr sbloPtr
        (fperm% s7)) : (cell64 caPtr _ ⋆ cell64 cbPtr _ ⋆ _) mE)
      obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetCb hRcE hNeE hWfE
        (vkAlgArenaExtends_trans hExt0D hExtE) (fperm% sCab)
      exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
    · intro rcB stJB bloJB bhiJB mJB hWfJB hExtJB hInBLoJB hInBHiJB hmJB
      have hExt0JB := vkAlgArenaExtends_trans hExt0D hExtJB
      have hExtJAJB := vkAlgArenaExtends_trans hExtD hExtJB
      have hInALoJB := (vkAlgRatInArena_extends hWfJA hWfJB hExtJAJB hInALoJ).1
      have hLdCaJB : loadVal mJB i64 caPtr = some (BitVec.ofInt 64 caV) :=
        loadVal_cell64 (fperm% hmJB : (cell64 caPtr _ ⋆ _) mJB)
      have hLdCbJB : loadVal mJB i64 cbPtr = some (BitVec.ofInt 64 cbV) :=
        loadVal_cell64 (fperm% hmJB : (cell64 cbPtr _ ⋆ _) mJB)
      have hmJBHide : VkAlgHide _ := ⟨hmJB⟩; clear hmJB
      apply wp_join_group (ts := []) (P := fun () mS0 => mJB = mS0)
      · rintro _Js ⟨⟩ mS0 rfl; sym => fsteps_nogrp; ftactic =>
        exact vk_stack8_exit (fperm% hmJBHide.val : (cell64 cbPtr _ ⋆ _) mJB) fun m1 hm1 => by
          sym => fsteps_nogrp; ftactic =>
          exact hNextIt rcB stJB aloJA ahiJA bloJB bhiJB m1 hWfJB hExt0JB hInALoJB
            (vkAlgRatInArena_extends hWfJA hWfJB hExtJAJB hInAHiJ).1
            hInBLoJB hInBHiJB (fperm% hm1)
      intro Js hJs
      apply vkAlg_wp_load64 hLdCaJB; sym =>
        fsteps_nogrp
        · ftactic =>
          apply vkAlg_wp_load64 hLdCbJB; sym =>
            fsteps_nogrp
            · ftactic =>
              (try dsimp only)
              apply vk_cmp_rat_cmp_p16 (hRatCmp := hRatCmp) (hInA := hInALoJB) (hInB := hInBLoJB)
              · exact fperm% hmJBHide.val
              · exact fun mF hmF =>
                  ⟨vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 384#64) aloJA ⋆ _) mF),
                   vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 512#64) bloJB ⋆ _) mF)⟩
              intro rcF stF mF hRcF hWfF hExtF hFOk hFErr
              have hExt0F := vkAlgArenaExtends_trans hExt0JB hExtF
              sym => fsteps_nogrp; ftactic =>
              by_cases h1 : rcF = 1#64
              · subst h1; obtain ⟨cF, hCF, hmF⟩ := hFOk rfl
                have sCab := vk_slot8_2 (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr
                  (fperm% hmF)) : (cell64 caPtr _ ⋆ cell64 cbPtr _ ⋆ _) mF)
                obtain ⟨m', hSep, hD⟩ := vk_cmpRet_ok hRetCb hCF hWfF hExt0F (fperm% sCab)
                exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
              · have sCab := vk_slot8_2 (fperm% (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr
                  (fperm% (hFErr h1))) : (cell64 caPtr _ ⋆ cell64 cbPtr _ ⋆ _) mF)
                obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetCb hRcF h1 hWfF hExt0F (fperm% sCab)
                exact ⟨m', hSep, by sym => fsteps_nogrp; ftactic => exact hD⟩
            · ftactic => exact rfl
        · ftactic => exact rfl

/-! ## 5. Function 16: `brep_vkalg_algreal_cmp_wp` -/

public theorem brep_vkalg_algreal_cmp_wp (Γ : Env)
    (hCopyRat : Γ.Has "brep_vkalg_copy_rat" brepVkAlgCopyRatSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    (hSturm : Γ.Has "brep_vkalg_poly1_sturm_count" brepVkAlgPoly1SturmCountSpec)
    (hBisect : Γ.Has "brep_vkalg_bisect_rat_step" brepVkAlgBisectRatStepSpec) :
    ∀ xs m Q X, brepVkAlgAlgrealCmpSpec xs m Q X →
      Func.wp Γ brep_vkalg_algreal_cmp.body xs m Q X := by
  dsimp [brep_vkalg_algreal_cmp]
  rintro ⟨arenaPtr, aPtr, bPtr, cmpOutPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_algreal_cmp_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hAaP, hAbP, hCP, hSP, st, ra, rb, oldCmp, R,
      hRaPIn, hRaLoIn, hRaHiIn, hRbPIn, hRbLoIn, hRbHiIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨lp, tp, np, pp, bp, rp, nc, pc, bc, rcC, mS, hWf, hN1, hN2, hP1, hP2, hB1, hB2,
      hR1, hR2, hScrS, hAS, hBS, hmEq0, hRet0⟩ := vk_cmp_open0 hm0 hRoR hQ
    obtain ⟨_, hLdNC0, _, hLdPC0, _, hLdRC0⟩ :=
      vk_scr_loads (vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mS) m) hScrS)
    have hA0 := vkAlgRealRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mS) m) hAS
    have hB0 := vkAlgRealRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mS) m) hBS
    have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl; have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hN64 := vkAlg_bv64_ofNat_toNat (n := nc) (by omega)
    have hP64 := vkAlg_bv64_ofNat_toNat (n := pc) (by omega)
    have hR64 := vkAlg_bv64_ofNat_toNat (n := rcC) (by omega)
    have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
    have hI396 := vkAlg_bv64_idx32_k (k := 396#64) (c := BitVec.ofNat 64 (32 * 396))
    let idx64 (k c : BitVec 64) (h : k * 64#64 = c) := vkAlg_bv64_idx64_k (k := k) (c := c) (h := h)
    have hR0 := idx64 0#64 0#64 rfl; have hR4 := idx64 4#64 256#64 rfl
    have hR5 := idx64 5#64 320#64 rfl; have hR6 := idx64 6#64 384#64 rfl
    have hR7 := idx64 7#64 448#64 rfl; have hR8 := idx64 8#64 512#64 rfl
    have hR9 := idx64 9#64 576#64 rfl
    have hmEqHide : VkAlgHide _ := ⟨hmEq0⟩; clear hm0 hmEq0
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdNC0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdPC0; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdRC0; sym => fsteps_nogrp; ftactic =>
    rcases hA0.1 with ⟨_, _, _, _, _, hLdALen, _, _, _, _⟩
    rcases hB0.1 with ⟨_, _, _, _, _, hLdBLen, _, _, _, _⟩
    apply vkAlg_wp_load64 hLdALen; sym =>
      fsteps_nogrp
      · ftactic =>
        exact vk_cmpRet_err hRet0 vkAlg_statusOk_3 (by decide) hWf
          (vkAlgArenaExtends_refl st) hmEqHide.val
      · ftactic =>
        apply vkAlg_wp_load64 hLdBLen; sym =>
          fsteps_nogrp
          · ftactic =>
            exact vk_cmpRet_err hRet0 vkAlg_statusOk_3 (by decide) hWf
              (vkAlgArenaExtends_refl st) hmEqHide.val
          · ftactic =>
            rename_i c1Ptr bs1 _ _ _ _ done1 hDone1 m1a hm1Eq
            have hRet1 := vk_cmpRet_push (p := c1Ptr) hRet0
            have hDoneRet1 := vk_cmpRet_done hRet1 hDone1
            have hm1aHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hmEqHide.val hm1Eq⟩
            (try dsimp only)
            apply vk_cmp_early_rat_chk (hRatCmp := hRatCmp) (hIn1 := hRaHiIn) (hIn2 := hRbLoIn)
            · exact fperm% hm1aHide.val
            · exact fun mF hmF => ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.2,
                (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.1⟩
            · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hm1; sym => fsteps_nogrp; ftactic =>
              exact vk_cmpRet_err hRet1 hRc1 hNe1 hWf1 hExt1
                (fperm% (vk_slot8_of_cell (fperm% hm1 : (cell64 c1Ptr _ ⋆ _) m1)))
            · intro _ st1 m1 hWf1 hExt1 hm1
              obtain ⟨okW, hmW⟩ := store_cell64 (BitVec.ofInt 64 (-1))
                (fperm% hm1 : (cell64 cmpOutPtr oldCmp ⋆ _) m1)
              have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hm1 hmW; sym => fsteps_nogrp; ftactic =>
              rw [vkAlg_bv64_neg1_eq]; apply vkAlg_wp_store64 okW; sym => fsteps_nogrp; ftactic =>
              exact vk_cmpRet_ok hRet1 (Or.inl rfl) hWf1 hExt1
                (fperm% (vk_slot8_of_cell (fperm% hmWHide.val : (cell64 c1Ptr _ ⋆ _) _)))
            · intro c1v st1 m1 hWf1 hExt1 hm1
              have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1; sym => fsteps_nogrp; ftactic =>
              rename_i c2Ptr bs2 _ _ _ _ done2 hDone2 m2a hm2Eq
              have hRet2 := vk_cmpRet_push (p := c2Ptr) hDoneRet1
              have hDoneRet2 := vk_cmpRet_done hRet2 hDone2
              have hm2aHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm1Hide.val hm2Eq⟩
              (try dsimp only)
              apply vk_cmp_early_rat_chk (hRatCmp := hRatCmp)
                (hIn1 := (vkAlgRatInArena_extends hWf hWf1 hExt1 hRbHiIn).1)
                (hIn2 := (vkAlgRatInArena_extends hWf hWf1 hExt1 hRaLoIn).1)
              · exact fperm% hm2aHide.val
              · exact fun mF hmF => ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.2,
                  (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.1⟩
              · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hm2; sym => fsteps_nogrp; ftactic =>
                exact vk_cmpRet_err hRet2 hRc2 hNe2 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2)
                  (fperm% (vk_slot8_2 (fperm% hm2 : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m2)))
              · intro _ st2 m2 hWf2 hExt2 hm2
                obtain ⟨okW, hmW⟩ := vk_store_cmp_imm 1#64 (c := 1) (by decide)
                  (fperm% hm2 : (cell64 cmpOutPtr oldCmp ⋆ _) m2)
                have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hm2 hmW
                apply vkAlg_wp_store64_imm okW; sym => fsteps_nogrp; ftactic =>
                exact vk_cmpRet_ok hRet2 (Or.inr (Or.inr rfl)) hWf2
                  (vkAlgArenaExtends_trans hExt1 hExt2) (fperm% (vk_slot8_2
                    (fperm% hmWHide.val : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) _)))
              · intro c2v st2 m2 hWf2 hExt2 hm2
                have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
                have hScr2 := vk_scr_loads
                  (vkAlgScratchHdrRoAt_lift (fperm% hm2 : (_ ⋆ Eq mS) m2) hScrS)
                have hm2Hide : VkAlgHide _ := ⟨hm2⟩; clear hm2; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hScr2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hScr2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                rename_i clPtr bsL _ _ _ _ doneL hDoneL mLa hmLEq
                have hRetL := vk_cmpRet_push (p := clPtr) hDoneRet2
                have hDoneRetL := vk_cmpRet_done hRetL hDoneL
                have hmLaHide : VkAlgHide _ := ⟨vk_cmp_scrG_open (fperm%
                  (vk_stack8_of_eq_bytes0 hm2Hide.val hmLEq) : (VkCmpScrG np pp rp ⋆ _) mLa)⟩
                (try dsimp only); rw [hR4]
                apply vk_cmp_ov_minmax (hRatCmp := hRatCmp) (hCopyRat := hCopyRat) (aBase := aPtr)
                  (bBase := bPtr) (off := 32#64)
                  (hInA := (vkAlgRatInArena_extends hWf hWf2 hExt02 hRaLoIn).1)
                  (hInB := (vkAlgRatInArena_extends hWf hWf2 hExt02 hRbLoIn).1)
                · exact fperm% hmLaHide.val
                · exact fun mF hmF => ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.1,
                    (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.1⟩
                · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hm3
                  exact vk_cmpRet_err hDoneRetL hRc3 hNe3 hWf3
                    (vkAlgArenaExtends_trans hExt02 hExt3) (fperm% (vk_slot8_2 (fperm%
                      (vk_cmp_scrG_close (fperm% hm3)) : (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m3)))
                · intro st3 ovLo m3 hWf3 hExt3 hInOvLo hm3
                  have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
                  have hm3Hide : VkAlgHide _ := ⟨hm3⟩; clear hm3; sym => fsteps_nogrp; ftactic =>
                  rename_i chPtr bsH _ _ _ _ doneH hDoneH mHa hmHEq
                  have hRetH := vk_cmpRet_push (p := chPtr) hDoneRetL
                  have hDoneRetH := vk_cmpRet_done hRetH hDoneH
                  have hmHaHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0 hm3Hide.val hmHEq⟩
                  (try dsimp only); rw [hR5]
                  apply vk_cmp_ov_minmax (hRatCmp := hRatCmp) (hCopyRat := hCopyRat) (aBase := aPtr)
                    (bBase := bPtr) (off := 96#64)
                    (hInA := (vkAlgRatInArena_extends hWf hWf3 hExt03 hRaHiIn).1)
                    (hInB := (vkAlgRatInArena_extends hWf hWf3 hExt03 hRbHiIn).1)
                  · exact fperm% hmHaHide.val
                  · exact fun mF hmF => ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.2,
                      (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.2⟩
                  · intro rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hm4
                    have sLo := vkAlgRatAt_to_slot_sep
                      (fperm% hm4 : (VkAlgRatAt (rp + 256#64) ovLo ⋆ _) m4)
                    exact vk_cmpRet_err hDoneRetH hRc4 hNe4 hWf4
                      (vkAlgArenaExtends_trans hExt03 hExt4) (fperm% (vk_slot8_2 (fperm%
                        (vk_cmp_scrG_close (fperm% sLo)) :
                        (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m4)))
                  · intro st4 ovHi m4 hWf4 hExt4 hInOvHi hm4
                    have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
                    have hInOvLo4 := (vkAlgRatInArena_extends hWf3 hWf4 hExt4 hInOvLo).1
                    have hScr4 := vk_scr_loads
                      (vkAlgScratchHdrRoAt_lift (fperm% hm4 : (_ ⋆ Eq mS) m4) hScrS)
                    obtain ⟨og0, og2, og1, og3, hmGInit⟩ := vkAlgPoly1BufSlot_init4_steps
                      (cap := 33) (by decide) (fperm% hm4 : (VkAlgWordSlots (pp + 384#64) 4 ⋆
                        VkAlgWordSlots (np + BitVec.ofNat 64 (32 * 396)) (4 * 33) ⋆ _) m4)
                    have hmGInitHide : VkAlgHide _ := ⟨hmGInit⟩; clear hm4 hmGInit
                    sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hScr4.2.2.1; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hScr4.1; sym => fsteps_nogrp; ftactic =>
                    (try dsimp only); rw [hI12, hI396]
                    apply vkAlg_wp_store64 og0; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_store64_imm og2; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_store64_imm og1; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_store64_imm og3; sym => fsteps_nogrp; ftactic =>
                    apply vk_cmp_gcd_p16 (hGcd := hGcd)
                      (hPaIn := (vkAlgListNumInArena_extends hWf hWf4 hExt04 hRaPIn).1)
                      (hPbIn := (vkAlgListNumInArena_extends hWf hWf4 hExt04 hRbPIn).1)
                    · exact fperm% hmGInitHide.val
                    · exact fun mF hmF =>
                        ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).1,
                         (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).1,
                         vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hScrS⟩
                    intro rc5 st5 m5 hRc5 hWf5 hExt5 h5Ok h5Err
                    have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hNe5 : rc5 ≠ 1#64 := by assumption
                        exact vk_cmpRet_err hRetH hRc5 hNe5 hWf5 hExt05 (fperm% (vk_slot8_2 (fperm%
                          (vk_cmp_scrG_close_slot (fperm% (h5Err hNe5))) :
                          (cell64 c1Ptr _ ⋆ cell64 c2Ptr _ ⋆ _) m5)))
                      · ftactic =>
                        obtain ⟨gCs, hm5⟩ := h5Ok (by assumption)
                        apply wp_join_group (ts := [i64]) (P := fun (_, ()) mJ =>
                          ∃ stJ : VkAlgArenaState, stJ.Wf ∧ st.Extends stJ ∧
                            (VkSlot8 chPtr ⋆ VkSlot8 clPtr ⋆ cell64 c2Ptr (BitVec.ofInt 64 c2v) ⋆
                             cell64 c1Ptr (BitVec.ofInt 64 c1v) ⋆ emp ⋆
                             VkAlgArenaPrefixAt arenaPtr lp tp stJ 16 ⋆ cell64 cmpOutPtr oldCmp ⋆
                             VkCmpScrG np pp rp ⋆ VkCmpScrLoop rp ⋆ Eq mS) mJ)
                        · rintro _Jg ⟨_, ⟨⟩⟩ mJ ⟨stJ, hWfJ, hExtJ, hmJ⟩
                          have hScrJ := vk_scr_loads
                            (vkAlgScratchHdrRoAt_lift (fperm% hmJ : (_ ⋆ Eq mS) mJ) hScrS)
                          have hmJHide : VkAlgHide _ :=
                            ⟨vk_cmp_scrLoop_open (fperm% hmJ : (VkCmpScrLoop rp ⋆ _) mJ)⟩; clear hmJ
                          sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hScrJ.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hScrJ.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hScrJ.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hScrJ.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hR6]
                          apply vk_call_copy_rat (hCopyRat := hCopyRat)
                            (hm := (fperm% hmJHide.val : (VkAlgRatSlot (rp + 384#64) ⋆ _) mJ))
                            (hRoR := fun mF hmF =>
                              (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.1)
                          intro mC1 hmC1; sym => fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hR7]
                          apply vk_call_copy_rat (hCopyRat := hCopyRat)
                            (hm := (fperm% hmC1 : (VkAlgRatSlot (rp + 448#64) ⋆ _) mC1))
                            (hRoR := fun mF hmF =>
                              (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).2.2)
                          intro mC2 hmC2; sym => fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hR8]
                          apply vk_call_copy_rat (hCopyRat := hCopyRat)
                            (hm := (fperm% hmC2 : (VkAlgRatSlot (rp + 512#64) ⋆ _) mC2))
                            (hRoR := fun mF hmF =>
                              (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.1)
                          intro mC3 hmC3; sym => fsteps_nogrp; ftactic =>
                          (try dsimp only); rw [hR9]
                          apply vk_call_copy_rat (hCopyRat := hCopyRat)
                            (hm := (fperm% hmC3 : (VkAlgRatSlot (rp + 576#64) ⋆ _) mC3))
                            (hRoR := fun mF hmF =>
                              (vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).2.2)
                          intro mC4 hmC4; have hmC4Hide : VkAlgHide _ := ⟨hmC4⟩; clear hmC4
                          sym => fsteps_nogrp; ftactic =>
                          rename_i saloPtr bsSa _ _ _ _ doneSa hDoneSa mSa hmSaEq
                            sbloPtr bsSb _ _ _ _ doneSb hDoneSb mSb hmSbEq
                          have hRetSa := vk_cmpRet_push (p := saloPtr) hDoneRetH
                          have hRetSb := vk_cmpRet_push (p := sbloPtr)
                            (vk_cmpRet_done hRetSa hDoneSa)
                          have hmSbHide : VkAlgHide _ := ⟨vk_stack8_of_eq_bytes0
                            (vk_stack8_of_eq_bytes0 hmC4Hide.val hmSaEq) hmSbEq⟩
                          let extZ := fun {q} (h : VkAlgRatInArena st q) =>
                            vkAlgRatInArena_zeroPad (vkAlgRatInArena_extends hWf hWfJ hExtJ h).1
                          have hRaLoJ := extZ hRaLoIn; have hRaHiJ := extZ hRaHiIn
                          have hRbLoJ := extZ hRbLoIn; have hRbHiJ := extZ hRbHiIn
                          (try dsimp only)
                          apply vk_call_eval_p16_chk (hEval := hEval)
                            (hPolyIn := (vkAlgListNumInArena_extends hWf hWfJ hExtJ hRaPIn).1)
                            (hInX := hRaLoJ)
                          · exact fperm% hmSbHide.val
                          · exact fun mF hmF =>
                              ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).1,
                               vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (rp + 384#64) _ ⋆ _) mF)⟩
                          · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                            sym => fsteps_nogrp; ftactic =>
                            exact vk_cmpRet_err_s4 hRetSb hRcE hNeE hWfE
                              (vkAlgArenaExtends_trans hExtJ hExtE) (fperm% hmE)
                          · intro saloV st6 m6 _ hWf6 hExt6 hm6
                            have hExt06 := vkAlgArenaExtends_trans hExtJ hExt6
                            have hm6Hide : VkAlgHide _ := ⟨hm6⟩; clear hm6
                            sym => fsteps_nogrp; ftactic =>
                            apply vk_call_eval_p16_chk (hEval := hEval)
                              (hPolyIn := (vkAlgListNumInArena_extends hWf hWf6 hExt06 hRbPIn).1)
                              (hInX := (vkAlgRatInArena_extends hWfJ hWf6 hExt6 hRbLoJ).1)
                            · exact fperm% hm6Hide.val
                            · exact fun mF hmF =>
                                ⟨(vkAlgRealRoAt_lift (fperm% hmF : (_ ⋆ Eq mS) mF) hBS).1,
                                 vkAlgRatAt_to_ro (fperm% hmF :
                                   (VkAlgRatAt (rp + 512#64) _ ⋆ _) mF)⟩
                            · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                              sym => fsteps_nogrp; ftactic =>
                              exact vk_cmpRet_err_s4 hRetSb hRcE hNeE hWfE
                                (vkAlgArenaExtends_trans hExt06 hExtE) (fperm% hmE)
                            · intro sbloV st7 m7 _ hWf7 hExt7 hm7
                              have hExt07 := vkAlgArenaExtends_trans hExt06 hExt7
                              have hExtJ7 := vkAlgArenaExtends_trans hExt6 hExt7
                              have hScr7 := vk_scr_loads
                                (vkAlgScratchHdrRoAt_lift (fperm% hm7 : (_ ⋆ Eq mS) m7) hScrS)
                              have hm7Hide : VkAlgHide _ := ⟨hm7⟩; clear hm7
                              sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hScr7.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
                              floop_inv
                                (inv := fun (_rcL, it, ()) ml => it.toNat ≤ 256 ∧
                                  ∃ (stL : VkAlgArenaState) (aloL ahiL bloL bhiL : VkAlgRatModel)
                                    (c1L c2L : BitVec 64), stL.Wf ∧ st.Extends stL ∧
                                    VkAlgRatInArena stL aloL ∧ VkAlgRatInArena stL ahiL ∧
                                    VkAlgRatInArena stL bloL ∧ VkAlgRatInArena stL bhiL ∧
                                    (cell64 sbloPtr (BitVec.ofInt 64 sbloV) ⋆
                                     cell64 saloPtr (BitVec.ofInt 64 saloV) ⋆ VkSlot8 chPtr ⋆
                                     VkSlot8 clPtr ⋆ cell64 c2Ptr c2L ⋆ cell64 c1Ptr c1L ⋆ emp ⋆
                                     VkAlgArenaPrefixAt arenaPtr lp tp stL 16 ⋆
                                     cell64 cmpOutPtr oldCmp ⋆ VkCmpScrG np pp rp ⋆
                                     VkAlgRatSlot rp ⋆ VkAlgRatAt (rp + 384#64) aloL ⋆
                                     VkAlgRatAt (rp + 448#64) ahiL ⋆
                                     VkAlgRatAt (rp + 512#64) bloL ⋆
                                     VkAlgRatAt (rp + 576#64) bhiL ⋆ Eq mS) ml)
                                (μ := fun (_, it, ()) => 256 - it.toNat)
                              · fjump
                                exact ⟨Nat.zero_le _, st7, _, _, _, _, _, _, hWf7, hExt07,
                                  (vkAlgRatInArena_extends hWfJ hWf7 hExtJ7 hRaLoJ).1,
                                  (vkAlgRatInArena_extends hWfJ hWf7 hExtJ7 hRaHiJ).1,
                                  (vkAlgRatInArena_extends hWfJ hWf7 hExtJ7 hRbLoJ).1,
                                  (vkAlgRatInArena_extends hWfJ hWf7 hExtJ7 hRbHiJ).1,
                                  fperm% hm7Hide.val⟩
                              · rename_i ml ih hItLe stL aloL ahiL bloL bhiL c1L c2L hWfL hExtL
                                  hInALo hInAHi hInBLo hInBHi hmL
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hItLt : it.toNat < 256 := by
                                      have : (256 : BitVec 64).toNat = 256 := rfl; omega
                                    have hIt1 : (it + 1#64).toNat = it.toNat + 1 :=
                                      vkAlg_bv64_add1_toNat (by omega)
                                    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                                    (try dsimp only)
                                    apply vk_cmp_early_rat_chk (hRatCmp := hRatCmp)
                                      (hIn1 := hInAHi) (hIn2 := hInBLo)
                                    · exact fperm% hmLHide.val
                                    · exact fun mF hmF =>
                                        ⟨vkAlgRatAt_to_ro (fperm% hmF :
                                           (VkAlgRatAt (rp + 448#64) ahiL ⋆ _) mF),
                                         vkAlgRatAt_to_ro (fperm% hmF :
                                           (VkAlgRatAt (rp + 512#64) bloL ⋆ _) mF)⟩
                                    · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                                      sym => fsteps_nogrp; ftactic =>
                                      exact vk_cmpRet_err_s4 hRetSb hRcE hNeE hWfE
                                        (vkAlgArenaExtends_trans hExtL hExtE) (fperm% hmE)
                                    · intro _ stE mE hWfE hExtE hmE
                                      obtain ⟨okW, hmW⟩ := store_cell64 (BitVec.ofInt 64 (-1))
                                        (fperm% hmE : (cell64 cmpOutPtr oldCmp ⋆ _) mE)
                                      have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hmE hmW
                                      sym => fsteps_nogrp; ftactic =>
                                      rw [vkAlg_bv64_neg1_eq]; apply vkAlg_wp_store64 okW
                                      sym => fsteps_nogrp; ftactic =>
                                      exact vk_cmpRet_ok_s4 hRetSb (Or.inl rfl) hWfE
                                        (vkAlgArenaExtends_trans hExtL hExtE) (fperm% hmWHide.val)
                                    · intro c1N stA mA hWfA hExtA hmA
                                      have hExt0A := vkAlgArenaExtends_trans hExtL hExtA
                                      have hmAHide : VkAlgHide _ := ⟨hmA⟩; clear hmA
                                      (try dsimp only)
                                      apply vk_cmp_early_rat_chk (hRatCmp := hRatCmp)
                                        (hIn1 := (vkAlgRatInArena_extends hWfL hWfA hExtA hInBHi).1)
                                        (hIn2 := (vkAlgRatInArena_extends hWfL hWfA hExtA hInALo).1)
                                      · exact fperm% hmAHide.val
                                      · exact fun mF hmF =>
                                          ⟨vkAlgRatAt_to_ro (fperm% hmF :
                                             (VkAlgRatAt (rp + 576#64) bhiL ⋆ _) mF),
                                           vkAlgRatAt_to_ro (fperm% hmF :
                                             (VkAlgRatAt (rp + 384#64) aloL ⋆ _) mF)⟩
                                      · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                                        sym => fsteps_nogrp; ftactic =>
                                        exact vk_cmpRet_err_s4 hRetSb hRcE hNeE hWfE
                                          (vkAlgArenaExtends_trans hExt0A hExtE) (fperm% hmE)
                                      · intro _ stE mE hWfE hExtE hmE
                                        obtain ⟨okW, hmW⟩ := vk_store_cmp_imm 1#64 (c := 1)
                                          (by decide)
                                          (fperm% hmE : (cell64 cmpOutPtr oldCmp ⋆ _) mE)
                                        have hmWHide : VkAlgHide _ := ⟨hmW⟩; clear hmE hmW
                                        apply vkAlg_wp_store64_imm okW
                                        sym => fsteps_nogrp; ftactic =>
                                        exact vk_cmpRet_ok_s4 hRetSb (Or.inr (Or.inr rfl)) hWfE
                                          (vkAlgArenaExtends_trans hExt0A hExtE)
                                          (fperm% hmWHide.val)
                                      · intro c2N stB mB hWfB hExtB hmB
                                        have hExt0B := vkAlgArenaExtends_trans hExt0A hExtB
                                        have hExtLB := vkAlgArenaExtends_trans hExtA hExtB
                                        let extB := fun {q} (h : VkAlgRatInArena stL q) =>
                                          (vkAlgRatInArena_extends hWfL hWfB hExtLB h).1
                                        have hInALoB := extB hInALo; have hInAHiB := extB hInAHi
                                        have hInBLoB := extB hInBLo; have hInBHiB := extB hInBHi
                                        have hmBHide : VkAlgHide _ := ⟨hmB⟩; clear hmB
                                        sym => fsteps_nogrp; ftactic =>
                                        rename_i caPtr bsCa _ _ _ _ doneCa hDoneCa mCa hmCaEq
                                        have hRetCa := vk_cmpRet_push (p := caPtr) hRetSb
                                        have hmCaHide : VkAlgHide _ :=
                                          ⟨vk_stack8_of_eq_bytes0 hmBHide.val hmCaEq⟩
                                        (try dsimp only)
                                        apply vk_call_rat_cmp_p16_chk (hRatCmp := hRatCmp)
                                          (hInA := hInALoB) (hInB := hInAHiB)
                                        · exact fperm% hmCaHide.val
                                        · exact fun mF hmF =>
                                            ⟨vkAlgRatAt_to_ro (fperm% hmF :
                                               (VkAlgRatAt (rp + 384#64) aloL ⋆ _) mF),
                                             vkAlgRatAt_to_ro (fperm% hmF :
                                               (VkAlgRatAt (rp + 448#64) ahiL ⋆ _) mF)⟩
                                        · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                                          sym => fsteps_nogrp; ftactic =>
                                          have sCa := vk_slot8_of_cell (fperm%
                                            (vk_cmp_close_s4 rp c1Ptr c2Ptr saloPtr sbloPtr
                                              (fperm% hmE)) : (cell64 caPtr _ ⋆ _) mE)
                                          obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetCa hRcE hNeE
                                            hWfE (vkAlgArenaExtends_trans hExt0B hExtE) (fperm% sCa)
                                          exact ⟨m', hSep,
                                            by sym => fsteps_nogrp; ftactic => exact hD⟩
                                        · intro caV stC mC _ hWfC hExtC hmC
                                          have hExt0C := vkAlgArenaExtends_trans hExt0B hExtC
                                          (try dsimp only); rw [hR0, BitVec.add_zero]
                                          apply vk_cmp_bisect_if_wp (hBisect := hBisect)
                                            (hWf := hWfC)
                                            (hPolyIn := (vkAlgListNumInArena_extends hWf hWfC
                                              hExt0C hRaPIn).1)
                                            (hInLo :=
                                              (vkAlgRatInArena_extends hWfB hWfC hExtC hInALoB).1)
                                            (hInHi :=
                                              (vkAlgRatInArena_extends hWfB hWfC hExtC hInAHiB).1)
                                          · exact fperm% hmC
                                          · exact fun mF hmF => (vkAlgRealRoAt_lift
                                              (fperm% hmF : (_ ⋆ Eq mS) mF) hAS).1
                                          · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
                                            sym => fsteps_nogrp; ftactic =>
                                            have s9 := vkAlgRatAt_to_slot_sep (fperm%
                                              (vkAlgRatAt_to_slot_sep (fperm% hmE :
                                                (VkAlgRatAt (rp + 512#64) bloL ⋆ _) mE)) :
                                              (VkAlgRatAt (rp + 576#64) bhiL ⋆ _) mE)
                                            have sCa := vk_slot8_of_cell (fperm%
                                              (vk_cmp_close_s4_slots rp c1Ptr c2Ptr saloPtr sbloPtr
                                                (fperm% s9)) : (cell64 caPtr _ ⋆ _) mE)
                                            obtain ⟨m', hSep, hD⟩ := vk_cmpRet_err hRetCa hRcE hNeE
                                              hWfE (vkAlgArenaExtends_trans hExt0C hExtE)
                                              (fperm% sCa)
                                            exact ⟨m', hSep,
                                              by sym => fsteps_nogrp; ftactic => exact hD⟩
                                          · intro rcJA stJA aloJA ahiJA mJA hWfJA hExtJA hInALoJ
                                              hInAHiJ hmJA
                                            have hExt0JA := vkAlgArenaExtends_trans hExt0C hExtJA
                                            have hExtBJA := vkAlgArenaExtends_trans hExtC hExtJA
                                            (try dsimp only)
                                            apply vk_cmp_cb_eq_wp hRatCmp hBisect hWf hWfJA
                                              hExt0JA hRbPIn hInALoJ hInAHiJ
                                              (vkAlgRatInArena_extends hWfB hWfJA hExtBJA hInBLoB).1
                                              (vkAlgRatInArena_extends hWfB hWfJA hExtBJA hInBHiB).1
                                              hBS (fun rc c st' m0 hRc hWf' hExt' hOk hErr => by
                                                obtain ⟨m', hSep, hD⟩ :=
                                                  hRetCa rc c st' m0 hRc hWf' hExt' hOk hErr
                                                exact hDoneCa (1000#32, 1#64, it, rc, ()) m0
                                                  ⟨m', hSep,
                                                   by sym => fsteps_nogrp; ftactic => exact hD⟩)
                                            · exact fperm% hmJA
                                            · intro rcN stN aloN ahiN bloN bhiN mN hWfN hExtN hAL
                                                hAH hBL hBH hmN
                                              refine hDoneCa (0#32, rcN, it + 1#64, 0#64, ()) mN ?_
                                              exact vk_stack8_exit hmN fun m2 hm2 => by
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic => rw [hIt1]; omega
                                                  · ftactic =>
                                                    exact ⟨by rw [hIt1]; omega, stN, aloN, ahiN,
                                                      bloN, bhiN, _, _, hWfN, hExtN, hAL, hAH,
                                                      hBL, hBH, fperm% hm2⟩
                                  · ftactic =>
                                    exact vk_cmpRet_err_s4 hRetSb vkAlg_statusOk_2 (by decide)
                                      hWfL hExtL (fperm% hmL)
                        intro Jg hJg
                        exact vk_cmp_g_branch_wp hRatCmp hEval hSturm hWf5 hExt05
                          (vkAlgRatInArena_extends hWf4 hWf5 hExt5 hInOvLo4).1
                          (vkAlgRatInArena_extends hWf4 hWf5 hExt5 hInOvHi).1 hScrS hDoneRetH
                          (fun rc' stJ mJ hWfJ hExtJ hmJ =>
                            hJg (rc', ()) mJ ⟨stJ, hWfJ, hExtJ, hmJ⟩) (fperm% hm5)

#assert_std3 brep_vkalg_bisect_rat_step_wp
#assert_std3 brep_vkalg_algreal_refine_wp
#assert_std3 brep_vkalg_algreal_cmp_wp

end LeanQbe.T.Examples.BRep.Proofs
