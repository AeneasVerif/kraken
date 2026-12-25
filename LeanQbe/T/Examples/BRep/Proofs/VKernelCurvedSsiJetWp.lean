/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiDecompWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedSsiPoly2Wp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

/-!
# Stage V3 Layer 2 Curvature-Jet WP Proof (`VKernelCurvedSsiJetWp`, `1` Fn)

Proves the Tier-1 full functional WP specification for the Layer 2 exact 2nd-order curvature-jet
evaluator:
- `brep_vkssi_eval_poly2_jet_wp` (fn 14, EXPORT: exact `vkSsiEvalPoly2JetRef` + tangent orthog)
-/

namespace LeanQbe.T.Examples.BRep.Proofs

open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. Temporary Slot Algebra & O(1) Call Helpers -/

private theorem vkSsi_jet_sext_mul32 (k : Nat) (hk : k < 16) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) * (32 : BitVec 64) = BitVec.ofNat 64 (32 * k) := by
  have hk16 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hk16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem vkSsi_jet_split_step {tmpPtr : BitVec 64} {k n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k)) (4 + n) ⋆ F) m) :
    (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * k)) ⋆
     VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * (k + 1))) n ⋆ F) m := by
  have h1 := vkSsiWordSlots_split_sep (a := 4) (b := n) hm
  rw [vkSsi_bv64_add_ofNat, show 32 * k + 8 * 4 = 32 * (k + 1) by omega] at h1
  exact fperm% [VkSsiNumSlot] h1

private theorem vkSsi_jet_join_step {tmpPtr : BitVec 64} {k n : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k)) 4 ⋆
           VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * (k + 1))) n ⋆ F) m) :
    (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k)) (4 + n) ⋆ F) m := by
  have h0 : (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * k)) 4 ⋆
      VkSsiWordSlots ((tmpPtr + BitVec.ofNat 64 (32 * k)) + BitVec.ofNat 64 (8 * 4)) n ⋆ F) m := by
    rw [vkSsi_bv64_add_ofNat, show 32 * k + 8 * 4 = 32 * (k + 1) by omega]; exact hm
  exact vkSsiWordSlots_join_sep h0

private theorem vkSsi_jet_split6 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiWordSlots tmpPtr 64 ⋆ F) m) :
    (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 0)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 1)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 2)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 3)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 4)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 5)) ⋆
     VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m := by
  have hm0 : (VkSsiWordSlots (tmpPtr + BitVec.ofNat 64 (32 * 0)) (4 + 60) ⋆ F) m := by
    simpa using hm
  have h1 := vkSsi_jet_split_step (k := 0) (n := 60) hm0
  have h2 := vkSsi_jet_split_step (k := 1) (n := 56) (fperm% h1)
  have h3 := vkSsi_jet_split_step (k := 2) (n := 52) (fperm% h2)
  have h4 := vkSsi_jet_split_step (k := 3) (n := 48) (fperm% h3)
  have h5 := vkSsi_jet_split_step (k := 4) (n := 44) (fperm% h4)
  have h6 := vkSsi_jet_split_step (k := 5) (n := 40) (fperm% h5)
  exact fperm% h6

private theorem vkSsi_jet_join6 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 0)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 1)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 2)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 3)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 4)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 5)) ⋆
     VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m) :
    (VkSsiWordSlots tmpPtr 64 ⋆ F) m := by
  have h6 := vkSsi_jet_join_step (k := 5) (n := 40) (fperm% [VkSsiNumSlot] hm)
  have h5 := vkSsi_jet_join_step (k := 4) (n := 44) (fperm% h6)
  have h4 := vkSsi_jet_join_step (k := 3) (n := 48) (fperm% h5)
  have h3 := vkSsi_jet_join_step (k := 2) (n := 52) (fperm% h4)
  have h2 := vkSsi_jet_join_step (k := 1) (n := 56) (fperm% h3)
  have h1 := vkSsi_jet_join_step (k := 0) (n := 60) (fperm% h2)
  simpa using h1

private theorem vkSsi_jet_split_t678 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m) :
    (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 6)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 7)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 8)) ⋆
     VkSsiWordSlots (tmpPtr + 288#64) 28 ⋆ F) m := by
  have h1 := vkSsi_jet_split_step (k := 6) (n := 36) hm
  have h2 := vkSsi_jet_split_step (k := 7) (n := 32) (fperm% h1)
  have h3 := vkSsi_jet_split_step (k := 8) (n := 28) (fperm% h2)
  exact fperm% h3

private theorem vkSsi_jet_join_t678 {tmpPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 6)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 7)) ⋆
     VkSsiNumSlot (tmpPtr + BitVec.ofNat 64 (32 * 8)) ⋆
     VkSsiWordSlots (tmpPtr + 288#64) 28 ⋆ F) m) :
    (VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ F) m := by
  have h3 := vkSsi_jet_join_step (k := 8) (n := 28) (fperm% [VkSsiNumSlot] hm)
  have h2 := vkSsi_jet_join_step (k := 7) (n := 32) (fperm% h3)
  have h1 := vkSsi_jet_join_step (k := 6) (n := 36) (fperm% h2)
  exact fperm% h1

private theorem vkSsi_jet_slot (p : BitVec 64) (n : VkAlgNumModel) {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkSsiNumAt p n ⋆ F) m) : (VkSsiNumSlot p ⋆ F) m :=
  vkSsiNumAt_to_slot_sep hm

private theorem vkSsi_wp_tmp_addr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {tmpPtr : BitVec 64} {idx : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hidx : idx < 16)
    (hk : wp Γ Q X (k (tmpPtr + BitVec.ofNat 64 (32 * idx), ())) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                   args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var p1.fst, Arg.imm 32, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var tmpPtr, Arg.var p2.fst, ()) } k) m := by
  apply vkSsi_wp_sext32; apply vkSsi_wp_mul64; apply vkSsi_wp_add64
  dsimp only [Arg.val]; rw [vkSsi_jet_sext_mul32 idx hidx]; exact hk

private theorem vkSsi_jet_ofInt_toInt {z : Int} (h : vkSsiInI64 z) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold vkSsiInI64 at h
  rw [BitVec.toInt_ofInt]
  have h1 : (2 ^ (64 - 1) : Int) = 2 ^ 63 := by decide
  have h2 : (2 ^ 64 : Int) = 2 * 2 ^ 63 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem vkSsi_wp_bi_mul_to {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr outPtr : BitVec 64}
    {na nb : VkAlgNumModel} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆ F) m)
    (hInA : VkSsiNumInArena st na) (hRoA : VkSsiNumRoAt aPtr na m)
    (hInB : VkSsiNumInArena st nb) (hRoB : VkSsiNumRoAt bPtr nb m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs na * vkAlgNumVal st.limbs nb →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_bi_mul"
        (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkSsiBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, na, nb, F, hInA, hInB, hRoA, hRoB, hm,
    fun rc st' m' hrc hwf' hext' hOk hC => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · obtain ⟨_, rfl⟩ := hC rfl; apply vkSsi_wp_ret1; exact hCap
  intro heq
  simp only [CmpOp.evalBits, Arg.val] at heq
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq)
  subst hrc1
  obtain ⟨res, hIn, hVal, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hVal hm'

private theorem vkSsi_wp_bi_add_inplace {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr aPtr bPtr : BitVec 64} {subArg : Arg Val i64}
    {na nb : VkAlgNumModel} {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hAdd : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumAt aPtr na ⋆ F) m)
    (hInA : VkSsiNumInArena st na) (hInB : VkSsiNumInArena st nb) (hRoB : VkSsiNumRoAt bPtr nb m)
    (hCap : Q (5#64, ()) m)
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      vkAlgNumVal st'.limbs res =
        (if subArg.val = 0#64 then vkAlgNumVal st.limbs na + vkAlgNumVal st.limbs nb
         else vkAlgNumVal st.limbs na - vkAlgNumVal st.limbs nb) →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt aPtr res ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkssi_bi_add_sub"
        (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, subArg, Arg.var aPtr, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  have hRoA := vkSsiNumAt_to_ro (fperm% hm)
  have hSl : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot aPtr ⋆ F) m :=
    fperm% (vkSsiNumAt_to_slot_sep (fperm% hm))
  apply wp_call_of_spec; apply hAdd
  dsimp only [vals, Arg.val, brepVkSsiBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, na, nb, F, hInA, hInB, hRoA, hRoB, hSl,
    fun rc st' m' hrc hwf' hext' hOk hC => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · obtain ⟨_, rfl⟩ := hC rfl; apply vkSsi_wp_ret1; exact hCap
  intro heq
  simp only [CmpOp.evalBits, Arg.val] at heq
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq)
  subst hrc1
  obtain ⟨res, hIn, hVal, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hVal hm'

private theorem vkSsi_jet_pt2Ro_lift {p : BitVec 64} {pt : VkSsiPt2RatModel}
    {mR m : Mem 64} {F : Mem 64 → Prop}
    (hm : (Eq mR ⋆ F) m) (hRo : VkSsiPt2RatRoAt p pt mR) : VkSsiPt2RatRoAt p pt m := by
  obtain ⟨c1, c2, c3, c4, l0, l1, l2, l3⟩ := hRo
  exact ⟨c1, c2, c3, c4, loadVal_frame hm l0, loadVal_frame hm l1,
    loadVal_frame hm l2, loadVal_frame hm l3⟩

private theorem vkSsi_wp_eval_deriv_call {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {arenaPtr fPtr ptPtr limbsPtr tmpPtr outPtr : BitVec 64}
    {lenU lenV : Nat} {poly : VkAlgPoly2} {pt : VkSsiPt2RatModel}
    {ouArg ovArg : Arg Val i64} {st : VkAlgArenaState} {mR m : Mem 64} {F : Mem 64 → Prop}
    {kCont : Tup Val [i64] → Expr Val Cont [i64]}
    (hEval : Γ.Has "brep_vkssi_eval_deriv_hom" brepVkSsiEvalDerivHomSpec)
    (hou : ouArg.val.toNat ≤ 2) (hov : ovArg.val.toNat ≤ 2)
    (hudPos : 0 < pt.uDen) (hudB : pt.uDen < 2 ^ 63)
    (hvdPos : 0 < pt.vDen) (hvdB : pt.vDen < 2 ^ 63)
    (hPolyR : VkSsiPoly2RoAt fPtr st lenU lenV poly mR) (hPtR : VkSsiPt2RatRoAt ptPtr pt mR)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiNumSlot outPtr ⋆
      VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR ⋆ F) m)
    (hCap : ∀ st' m', st'.Wf → st.Extends st' →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumSlot outPtr ⋆
       VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR ⋆ F) m' → Q (5#64, ()) m')
    (hNext : ∀ st' m' {res}, st'.Wf → st.Extends st' → VkSsiNumInArena st' res →
      vkAlgNumVal st'.limbs res =
        vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int)
          ouArg.val.toNat ovArg.val.toNat →
      (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkSsiNumAt outPtr res ⋆
       VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR ⋆ F) m' →
      wp Γ Q X (kCont (1#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
        "brep_vkssi_eval_deriv_hom"
        (Arg.var arenaPtr, Arg.var fPtr, Arg.var ptPtr, ouArg, ovArg, Arg.var outPtr, ())
        fun p => Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.imm 1, ()) } fun b =>
          Expr.jnz (Arg.var b.fst) (Expr.ret (Arg.var p.fst, ())) (kCont p)) m := by
  apply wp_call_of_spec; apply hEval
  dsimp only [vals, Arg.val, brepVkSsiEvalDerivHomSpec]
  refine ⟨limbsPtr, tmpPtr, lenU, lenV, poly, pt, st, Eq mR ⋆ F,
    hou, hov, hudPos, hudB, hvdPos, hvdB, fperm% hm,
    fun _ hmR => ⟨vkSsiPoly2RoAt_lift (fperm% hmR) hPolyR,
      vkSsi_jet_pt2Ro_lift (fperm% hmR) hPtR⟩,
    fun rc st' m' hrc hwf' hext' hOk hC => ?_⟩
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hne
    rcases hrc with rfl | rfl
    · simp [CmpOp.evalBits] at hne
    · apply vkSsi_wp_ret1; exact hCap st' m' hwf' hext' (fperm% (hC rfl))
  intro heq
  simp only [CmpOp.evalBits, Arg.val] at heq
  have hrc1 : rc = 1#64 := Classical.byContradiction (of_decide_eq_false heq)
  subst hrc1
  obtain ⟨res, hIn, hVal, _, hm'⟩ := hOk rfl
  exact hNext st' m' hwf' hext' hIn hVal (fperm% hm')

/-! ## 3. `brep_vkssi_eval_poly2_jet` Helpers & WP Proof (fn 14, EXPORT) -/

private theorem vkSsi_jet_sgn_of_num {limbs : List Nat} {n : VkAlgNumModel}
    (hwf : VkAlgNumWf limbs n) :
    (n.len = 0 → vkAlgIntSign (vkAlgNumVal limbs n) = 0) ∧
    (n.len ≠ 0 → n.neg = 1 → vkAlgIntSign (vkAlgNumVal limbs n) = -1) ∧
    (n.len ≠ 0 → n.neg ≠ 1 → vkAlgIntSign (vkAlgNumVal limbs n) = 1) := by
  have hne := (vkSsiNumVal_ne_zero_iff hwf).mpr
  have hneg := hwf.2.2.1
  refine ⟨fun h0 => by rw [vkSsiNumVal_zero_of_len_zero limbs n h0]; rfl,
    fun hnz h1 => ?_, fun hnz h0 => ?_⟩
  · have hv := hne hnz
    unfold vkAlgNumVal at hv ⊢; simp only [h1, ↓reduceIte] at hv ⊢
    unfold vkAlgIntSign; split <;> (try split) <;> omega
  · have hv := hne hnz
    have hneg0 : n.neg = 0 := by omega
    unfold vkAlgNumVal at hv ⊢
    simp only [hneg0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hv ⊢
    unfold vkAlgIntSign; split <;> (try split) <;> omega

private theorem vkSsi_wp_num_sgn {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {tmpPtr : BitVec 64} {idx : Nat} {st : VkAlgArenaState} {n : VkAlgNumModel}
    {F : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hidx : idx < 16) (hIn : VkSsiNumInArena st n)
    (hm : (VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * idx)) n ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal st.limbs n)), ())) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var a.fst, Arg.imm 32, ()) } fun b =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmpPtr, Arg.var b.fst, ()) } fun c =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var c.fst, Arg.imm 8, ()) } fun d =>
        Expr.load i64 (Arg.var d.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 0, ()) } fun cmp =>
        Expr.jnz (Arg.var cmp.fst) (Expr.jump Js.fst (Arg.imm (0 : BitVec 64), ()))
          (Expr.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => Expr.jump Js.fst (Arg.var p.fst, ()))
                Blocks.nil) fun Js2 =>
            Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm (BitVec.ofNat 32 idx), ()) } fun a2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var a2.fst, Arg.imm 32, ()) } fun b2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var tmpPtr, Arg.var b2.fst, ()) } fun c2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c2.fst, Arg.imm 16, ()) } fun d2 =>
            Expr.load i64 (Arg.var d2.fst) fun ld2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var ld2, Arg.imm 1, ()) } fun cmp2 =>
            Expr.jnz (Arg.var cmp2.fst)
              (Expr.jump Js2.fst (Arg.imm (-1 : BitVec 64), ()))
              (Expr.jump Js2.fst (Arg.imm (1 : BitVec 64), ())))) m := by
  have hRo := vkSsiNumAt_to_ro hm
  have hSgn := vkSsi_jet_sgn_of_num hIn.2
  apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
    ml = m ∧ v = BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal st.limbs n)))
  · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; apply vkSsi_wp_blk; exact hk
  · intro Js hJs
    apply vkSsi_wp_tmp_addr hidx; apply vkSsi_wp_add64
    apply vkSsi_wp_load64 hRo.2.2.2.2.2.1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro heq
      simp only [CmpOp.evalBits, Arg.val] at heq
      have h0 : n.len = 0 := by
        have h := congrArg BitVec.toNat (of_decide_eq_true heq)
        rwa [vkSsi_bv64_ofNat_toNat hRo.2.1] at h
      apply vkSsi_wp_jump; exact hJs (0#64, ()) m ⟨rfl, by rw [hSgn.1 h0]; rfl⟩
    intro hne
    simp only [CmpOp.evalBits, Arg.val] at hne
    have hpos : n.len ≠ 0 := fun h0 => by rw [h0] at hne; exact of_decide_eq_false hne rfl
    apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
      ml = m ∧ v = BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal st.limbs n)))
    · rintro _ ⟨v, ⟨⟩⟩ ml ⟨rfl, hv⟩
      apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJs (v, ()) ml ⟨rfl, hv⟩
    · intro Js2 hJs2
      apply vkSsi_wp_tmp_addr hidx; apply vkSsi_wp_add64
      apply vkSsi_wp_load64 hRo.2.2.2.2.2.2.1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro h1
        have hn1 : n.neg = 1 := by
          simp only [CmpOp.evalBits, Arg.val] at h1
          have h := congrArg BitVec.toNat (of_decide_eq_true h1)
          rwa [vkSsi_bv64_ofNat_toNat hRo.2.2.1] at h
        apply vkSsi_wp_jump; exact hJs2 (-1#64, ()) m ⟨rfl, by rw [hSgn.2.1 hpos hn1]; decide⟩
      · intro hne1
        have hnNe1 : n.neg ≠ 1 := fun h1 => by
          simp only [CmpOp.evalBits, Arg.val] at hne1
          rw [h1] at hne1; exact of_decide_eq_false hne1 rfl
        apply vkSsi_wp_jump; exact hJs2 (1#64, ()) m ⟨rfl, by rw [hSgn.2.2 hpos hnNe1]; rfl⟩

private theorem vkSsi_jet_load_limb {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {idx : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hidx : idx < st.len)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m) :
    loadVal m i64 (limbsPtr + BitVec.ofNat 64 (8 * idx)) =
      some (BitVec.ofNat 64 (st.limbs.getD idx 0)) := by
  obtain ⟨hwf, hAr⟩ := vkSsiArenaLimbsAt_open hm
  obtain ⟨mL, mR, hu, hdj, ⟨_, hArr⟩, hF⟩ :=
    sep_iff.mp (fperm% hAr : (VkSsiU64ArrayAt limbsPtr st.limbs ⋆ _) m)
  have h1 : (array64 limbsPtr (st.limbs.map (BitVec.ofNat 64)) ⋆ _) m :=
    sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hF⟩
  have hlt0 : idx < st.limbs.length := by rw [hwf.2.2.1]; have := hwf.1; omega
  have hlt : idx < (st.limbs.map (BitVec.ofNat 64)).length := by rwa [List.length_map]
  have hLd := loadVal_array64 hlt h1
  rw [List.getElem_map] at hLd
  have hGd : st.limbs.getD idx 0 = st.limbs[idx]'hlt0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0, Option.getD_some]
  rwa [hGd]

private theorem vkSsi_wp_jet_store8 {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {jetPtr : BitVec 64} {v0 v1 v2 v3 v4 v5 v6 v7 : Arg Val i64}
    {F : Mem 64 → Prop} (hm : (VkSsiWordSlots jetPtr 8 ⋆ F) m)
    (hDone : ∀ m', (array64 jetPtr
      [v0.val, v1.val, v2.val, v3.val, v4.val, v5.val, v6.val, v7.val] ⋆ F) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.store v0 (Arg.var jetPtr)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var jetPtr, Arg.imm 8, ()) } fun p1 =>
         Expr.store v1 (Arg.var p1.fst)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var jetPtr, Arg.imm 16, ()) } fun p2 =>
            Expr.store v2 (Arg.var p2.fst)
              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var jetPtr, Arg.imm 24, ()) } fun p3 =>
               Expr.store v3 (Arg.var p3.fst)
                 (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var jetPtr, Arg.imm 32, ()) } fun p4 =>
                  Expr.store v4 (Arg.var p4.fst)
                    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                 args := (Arg.var jetPtr, Arg.imm 40, ()) } fun p5 =>
                     Expr.store v5 (Arg.var p5.fst)
                       (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var jetPtr, Arg.imm 48, ()) } fun p6 =>
                        Expr.store v6 (Arg.var p6.fst)
                          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                       args := (Arg.var jetPtr, Arg.imm 56, ()) } fun p7 =>
                           Expr.store v7 (Arg.var p7.fst) (Expr.ret (Arg.imm 1, ())))))))))) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hlen, ha⟩, hF⟩ := sep_iff.mp hm
  match ws, hlen, ha with
  | [_, _, _, _, _, _, _, _], _, ha =>
    have hA : (array64 jetPtr _ ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hdj, ha, hF⟩
    obtain ⟨ok0, m1⟩ := store_array64 v0.val (i := 0) (by simp) hA
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok0 m1; refine ⟨ok0, ?_⟩
    apply vkSsi_wp_add64
    obtain ⟨ok1, m2⟩ := store_array64 v1.val (i := 1) (by simp) m1
    simp only [List.set_cons_succ, List.set_cons_zero] at ok1 m2; refine ⟨ok1, ?_⟩
    apply vkSsi_wp_add64
    obtain ⟨ok2, m3⟩ := store_array64 v2.val (i := 2) (by simp) m2
    simp only [List.set_cons_succ, List.set_cons_zero] at ok2 m3; refine ⟨ok2, ?_⟩
    apply vkSsi_wp_add64
    obtain ⟨ok3, m4⟩ := store_array64 v3.val (i := 3) (by simp) m3
    simp only [List.set_cons_succ, List.set_cons_zero] at ok3 m4; refine ⟨ok3, ?_⟩
    apply vkSsi_wp_add64
    obtain ⟨ok4, m5⟩ := store_array64 v4.val (i := 4) (by simp) m4
    simp only [List.set_cons_succ, List.set_cons_zero] at ok4 m5; refine ⟨ok4, ?_⟩
    apply vkSsi_wp_add64
    obtain ⟨ok5, m6⟩ := store_array64 v5.val (i := 5) (by simp) m5
    simp only [List.set_cons_succ, List.set_cons_zero] at ok5 m6; refine ⟨ok5, ?_⟩
    apply vkSsi_wp_add64
    obtain ⟨ok6, m7⟩ := store_array64 v6.val (i := 6) (by simp) m6
    simp only [List.set_cons_succ, List.set_cons_zero] at ok6 m7; refine ⟨ok6, ?_⟩
    apply vkSsi_wp_add64
    obtain ⟨ok7, m8⟩ := store_array64 v7.val (i := 7) (by simp) m7
    simp only [List.set_cons_succ, List.set_cons_zero] at ok7 m8; refine ⟨ok7, ?_⟩
    apply vkSsi_wp_ret1; exact hDone _ m8

private theorem vkSsi_wp_udiv64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (hk : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64,
                          args := (Arg.var a, Arg.var b, ()) } k) m := ⟨hb, hk⟩

private theorem vkSsi_gcd_rem_eq {a b : BitVec 64} (hb : b ≠ 0#64) :
    (a - (a / b) * b).toNat = a.toNat % b.toNat ∧
    (a - (a / b) * b).toNat < b.toNat := by
  have hbPos : 0 < b.toNat := by
    cases Nat.eq_zero_or_pos b.toNat with
    | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hb
    | inr hp => exact hp
  have hq : (a / b).toNat = a.toNat / b.toNat := BitVec.toNat_udiv
  have hqb : (a.toNat / b.toNat) * b.toNat ≤ a.toNat := Nat.div_mul_le_self _ _
  have hmul : ((a / b) * b).toNat = (a.toNat / b.toNat) * b.toNat := by
    rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hqb a.isLt)]
  have hsub : (a - (a / b) * b).toNat = a.toNat - (a.toNat / b.toNat) * b.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hmul ▸ hqb)), hmul]
  have hdm := Nat.div_add_mod a.toNat b.toNat
  have hlt := Nat.mod_lt a.toNat hbPos
  rw [Nat.mul_comm] at hdm
  exact ⟨by omega, by omega⟩

private theorem vkSsi_wp_jet_load_lim_idx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {arenaPtr limbsPtr tmpPtr idxBv : BitVec 64} {st : VkAlgArenaState}
    {F : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hLt : idxBv.toNat < st.len) (hwf : st.Wf)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (st.limbs.getD idxBv.toNat 0))) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var idxBv, Arg.imm 8, ()) } fun byOff =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var limbsPtr, Arg.var byOff.fst, ()) } fun addr =>
       Expr.load i64 (Arg.var addr.fst) k) m := by
  have hCapB : st.len ≤ vkAlgMaxCount := by have := hwf.1; have := hwf.2.1; omega
  have hLd := vkSsi_jet_load_limb (idx := idxBv.toNat) hLt hm
  have hAddr : limbsPtr + idxBv * (8 : BitVec 64) =
      limbsPtr + BitVec.ofNat 64 (8 * idxBv.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; unfold vkAlgMaxCount at *
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  apply vkSsi_wp_mul64; apply vkSsi_wp_add64; dsimp only [Arg.val]; rw [hAddr]
  exact vkSsi_wp_load64 hLd hk

private theorem vkSsi_jet_off_add_toNat {off : Nat} {kBv : BitVec 64} {lim : Nat}
    (hSum : off + kBv.toNat < lim) (hLim : lim ≤ vkAlgMaxCount) :
    (BitVec.ofNat 64 off + kBv).toNat = off + kBv.toNat := by
  unfold vkAlgMaxCount at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem vkSsi_jet_r_bounds {r : Nat} (hR64 : r < 2 ^ 64)
    (hOk : CmpOp.evalBits CmpOp.ugt (BitVec.ofNat 64 r - (1 : BitVec 64)) (1 : BitVec 64) =
      false) :
    1 ≤ r ∧ r ≤ 2 := by
  have h := vkSsi_ugt_false hOk
  rw [show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hR64] at h
  omega

private theorem vkSsi_jet_len_sub_eq {n : Nat} {kBv : BitVec 64}
    (hn64 : n < 2 ^ 64) (hkLe : kBv.toNat ≤ n) :
    BitVec.ofNat 64 n - kBv = BitVec.ofNat 64 (n - kBv.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [vkSsi_bv64_ofNat_toNat hn64]; exact hkLe)),
    vkSsi_bv64_ofNat_toNat hn64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem vkSsi_jet_r_eq2 {r : Nat} (hr64 : r < 2 ^ 64) {v : BitVec 64}
    (hv : v = BitVec.ofNat 64 r) (hEq : CmpOp.evalBits CmpOp.eq v (2 : BitVec 64) = true) :
    r = 2 := by
  have h := congrArg BitVec.toNat (of_decide_eq_true hEq)
  rwa [hv, vkSsi_bv64_ofNat_toNat hr64] at h

private theorem vkSsi_jet_off_add1_toNat {off : Nat} {kBv : BitVec 64} {lim : Nat}
    (hSum : off + kBv.toNat + 1 < lim) (hLim : lim ≤ vkAlgMaxCount) :
    (BitVec.ofNat 64 off + kBv + (1 : BitVec 64)).toNat = off + kBv.toNat + 1 := by
  have h0 := vkSsi_jet_off_add_toNat (off := off) (kBv := kBv) (lim := lim) (by omega) hLim
  rw [show (1 : BitVec 64) = 1#64 from rfl,
    vkSsi_bv64_add1_toNat (by rw [h0]; unfold vkAlgMaxCount at *; omega), h0]

private theorem vkSsi_jet_coord_ok {z : Int} (hz : vkSsiInI64 z)
    (hOk : CmpOp.evalBits CmpOp.ugt (BitVec.ofInt 64 z + (65536 : BitVec 64))
      (131072 : BitVec 64) = false) : vkSsiCoordOk z := by
  have hle := vkSsi_ugt_false hOk
  rw [show (131072 : BitVec 64).toNat = 131072 from rfl] at hle
  unfold vkSsiInI64 at hz; unfold vkSsiCoordOk vkSsiMaxCoord
  have hAdd : (BitVec.ofInt 64 z + (65536 : BitVec 64)).toNat =
      ((z + 65536) % (2 ^ 64 : Int)).toNat := by
    have h64 : (65536 : BitVec 64) = BitVec.ofInt 64 65536 := by decide
    rw [h64, ← BitVec.ofInt_add, BitVec.toNat_ofInt]; rfl
  rw [hAdd] at hle; omega

private theorem vkSsi_jet_shl32_or {hi lo : Nat}
    (hhi : hi < vkAlgLimbBase) (hlo : lo < vkAlgLimbBase) :
    ((BitVec.ofNat 64 hi <<< (32 : Nat)) ||| BitVec.ofNat 64 lo).toNat =
      hi * vkAlgLimbBase + lo := by
  unfold vkAlgLimbBase at *
  have h2_32 : (2 ^ 32 : Nat) = 4294967296 := by omega
  have h2_32_pos : 0 < (2 ^ 32 : Nat) := Nat.pow_pos (by decide : 0 < 2)
  have h2_64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]
  have hProdLt : hi * 2 ^ 32 < 2 ^ 64 := by
    rw [h2_64]; exact Nat.mul_lt_mul_of_pos_right (by omega) h2_32_pos
  have hSumLt : hi * 2 ^ 32 + lo < 2 ^ 64 := by
    have h1 : hi * 2 ^ 32 + lo < hi * 2 ^ 32 + 2 ^ 32 := Nat.add_lt_add_left (by omega) _
    have h2 : hi * 2 ^ 32 + 2 ^ 32 ≤ 2 ^ 64 := by
      rw [← Nat.succ_mul, h2_64]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  have hshl : (BitVec.ofNat 64 hi <<< (32 : Nat)) = BitVec.ofNat 64 (hi * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : hi < 2 ^ 64), Nat.mod_eq_of_lt hProdLt]
  have hEq : (BitVec.ofNat 64 (hi * 2 ^ 32) ||| BitVec.ofNat 64 lo) =
      BitVec.ofNat 64 (hi * 2 ^ 32 + lo) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hiLt, decide_true, Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq]
    by_cases hlt : i < 32
    · have hPow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by rw [← Nat.pow_add]; congr 1; omega
      have hPow2 : 2 ^ (32 - i) = 2 * 2 ^ (31 - i) := by
        rw [show 32 - i = (31 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hPos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hRe : hi * (2 ^ i * (2 * 2 ^ (31 - i))) = 2 ^ i * (2 * (hi * 2 ^ (31 - i))) := by
        rw [Nat.mul_left_comm hi (2 ^ i), Nat.mul_left_comm hi 2]
      have hDiv1 : hi * 2 ^ 32 / 2 ^ i = 2 * (hi * 2 ^ (31 - i)) := by
        rw [hPow, hPow2, hRe]; exact Nat.mul_div_right _ hPos
      have hDiv2 : (hi * 2 ^ 32 + lo) / 2 ^ i = 2 * (hi * 2 ^ (31 - i)) + lo / 2 ^ i := by
        rw [hPow, hPow2, hRe, Nat.mul_add_div hPos]
      rw [hDiv1, hDiv2, Nat.mul_mod_right, Nat.mul_add_mod]; simp
    · have hPow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by rw [← Nat.pow_add]; congr 1; omega
      have hLo0 : lo / 2 ^ i = 0 := Nat.div_eq_of_lt
        (Nat.lt_of_lt_of_le (by omega : lo < 2 ^ 32)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hDiv2 : (hi * 2 ^ 32 + lo) / 2 ^ i = hi / 2 ^ (i - 32) := by
        rw [hPow, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi (2 ^ 32),
          Nat.mul_add_div h2_32_pos, Nat.div_eq_of_lt (by omega : lo < 2 ^ 32), Nat.add_zero]
      have hDiv1 : hi * 2 ^ 32 / 2 ^ i = hi / 2 ^ (i - 32) := by
        rw [hPow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ h2_32_pos]
      rw [hLo0, hDiv1, hDiv2]; simp
  rw [hshl, hEq, vkSsi_bv64_ofNat_toNat hSumLt, h2_32]

private theorem vkSsi_jet_strip_natAbs {limbs : List Nat} {n : VkAlgNumModel} {k0 : Nat}
    (hwf : VkAlgNumWf limbs n) (hk0 : k0 ≤ n.len)
    (hz : ∀ j, j < k0 → limbs.getD (n.off + j) 0 = 0)
    (hr : 1 ≤ n.len - k0 ∧ n.len - k0 ≤ 2) :
    let lo := limbs.getD (n.off + k0) 0
    let hi := if n.len - k0 = 2 then limbs.getD (n.off + k0 + 1) 0 else 0
    lo < vkAlgLimbBase ∧ hi < vkAlgLimbBase ∧
    (vkAlgNumVal limbs n).natAbs = vkAlgLimbBase ^ k0 * (hi * vkAlgLimbBase + lo) := by
  have hloB : limbs.getD (n.off + k0) 0 < vkAlgLimbBase := hwf.2.2.2.2.1 k0 (by omega)
  have hhiB : (if n.len - k0 = 2 then limbs.getD (n.off + k0 + 1) 0 else 0) < vkAlgLimbBase := by
    split
    · rename_i h2
      have h := hwf.2.2.2.2.1 (k0 + 1) (by omega)
      rwa [show n.off + (k0 + 1) = n.off + k0 + 1 by omega] at h
    · unfold vkAlgLimbBase; decide
  refine ⟨hloB, hhiB, ?_⟩
  have hAbs : (vkAlgNumVal limbs n).natAbs = vkAlgLimbsVal (vkAlgNumSlice limbs n) := by
    unfold vkAlgNumVal; split <;> simp
  rw [hAbs]
  have hSliceLen := vkAlgNumSlice_length hwf.1 hwf.2.1
  let tail := (vkAlgNumSlice limbs n).drop k0
  have hSplit : vkAlgNumSlice limbs n = List.replicate k0 0 ++ tail := by
    apply List.ext_getElem (by simp [tail, hSliceLen]; omega)
    intro j hj1 hj2
    by_cases hjk : j < k0
    · rw [List.getElem_append_left (by simp [hjk]), List.getElem_replicate]
      have hgd := vkAlgNumSlice_getD hwf.1 hwf.2.1 (by omega : j < n.len)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some] at hgd
      rw [hgd, hz j hjk]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [tail, List.getElem_drop, Nat.add_sub_cancel' (by omega : k0 ≤ j)]
  have hRepPow : ∀ (k : Nat) (xs : List Nat),
      vkAlgLimbsVal (List.replicate k 0 ++ xs) = vkAlgLimbBase ^ k * vkAlgLimbsVal xs := by
    intro k; induction k with
    | zero => intro xs; simp [Nat.one_mul]
    | succ k' ih =>
      intro xs
      rw [List.replicate_succ, List.cons_append, vkAlgLimbsVal, ih, Nat.zero_add,
        Nat.pow_succ, Nat.mul_comm (vkAlgLimbBase ^ k') vkAlgLimbBase, Nat.mul_assoc]
  rw [hSplit, hRepPow]
  congr 1
  have hTailLen : tail.length = n.len - k0 := by simp [tail, hSliceLen]
  have hTailGet : ∀ t (ht : t < tail.length), tail[t]'ht = limbs.getD (n.off + k0 + t) 0 := by
    intro t ht
    have hkt : k0 + t < (vkAlgNumSlice limbs n).length := by rw [hSliceLen]; omega
    have hgd := vkAlgNumSlice_getD hwf.1 hwf.2.1 (by omega : k0 + t < n.len)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkt, Option.getD_some] at hgd
    simp only [tail, List.getElem_drop, hgd, Nat.add_assoc]
  by_cases h2 : n.len - k0 = 2
  · simp only [h2, ↓reduceIte]
    have hEq2 : tail = [limbs.getD (n.off + k0) 0, limbs.getD (n.off + k0 + 1) 0] := by
      apply List.ext_getElem (by simp [hTailLen, h2])
      intro t ht1 _
      cases t with
      | zero => simpa using hTailGet 0 ht1
      | succ t' => cases t' with
        | zero => simpa using hTailGet 1 ht1
        | succ _ => simp [hTailLen, h2] at ht1; omega
    rw [hEq2]; simp [vkAlgLimbsVal, Nat.mul_comm, Nat.add_comm]
  · have h1 : n.len - k0 = 1 := by omega
    simp only [h2, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    have hEq1 : tail = [limbs.getD (n.off + k0) 0] := by
      apply List.ext_getElem (by simp [hTailLen, h1])
      intro t ht1 _
      cases t with
      | zero => simpa using hTailGet 0 ht1
      | succ _ => simp [hTailLen, h1] at ht1
    rw [hEq1]; simp [vkAlgLimbsVal]

private theorem vkSsi_jet_gcd_cancel (k0 vx vy : Nat) :
    (vkAlgLimbBase ^ k0 * vx) / Nat.gcd (vkAlgLimbBase ^ k0 * vx) (vkAlgLimbBase ^ k0 * vy) =
      vx / Nat.gcd vx vy ∧
    (vkAlgLimbBase ^ k0 * vy) / Nat.gcd (vkAlgLimbBase ^ k0 * vx) (vkAlgLimbBase ^ k0 * vy) =
      vy / Nat.gcd vx vy := by
  have hPowPos : 0 < vkAlgLimbBase ^ k0 := Nat.pow_pos (by unfold vkAlgLimbBase; decide)
  rw [Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hPowPos, Nat.mul_div_mul_left _ _ hPowPos]
  exact ⟨rfl, rfl⟩

private theorem vkSsi_jet_tan_mul_ok {n : Nat} {s : Int}
    (hn : n ≤ 1048576) (hs : -1 ≤ s ∧ s ≤ 1) :
    -1048576 ≤ s * (n : Int) ∧ s * (n : Int) ≤ 1048576 := by
  have h : s = -1 ∨ s = 0 ∨ s = 1 := by omega
  rcases h with rfl | rfl | rfl <;> omega

private theorem vkSsi_jet_ofInt_nat_eq {x : BitVec 64} {n : Nat}
    (hx : x.toNat = n) (hB : n ≤ 1048576) :
    x = BitVec.ofInt 64 (n : Int) := by
  apply BitVec.eq_of_toNat_eq; rw [hx, BitVec.toNat_ofInt]
  have hlt : (n : Int) < ((2 ^ 64 : Nat) : Int) := by omega
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]; rfl

private theorem vkSsi_wp_jet_nks_sgn {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {tmpPtr : BitVec 64} {st : VkAlgArenaState} {n : VkAlgNumModel}
    {val : Int} {F : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hIn : VkSsiNumInArena st n) (hVal : vkAlgNumVal st.limbs n = val)
    (hm : (VkSsiNumAt (tmpPtr + BitVec.ofNat 64 (32 * 7)) n ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (vkAlgIntSign (-val)), ())) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm (7#32), ()) } fun a =>
        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var a.fst, Arg.imm 32, ()) } fun b =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmpPtr, Arg.var b.fst, ()) } fun c =>
        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var c.fst, Arg.imm 8, ()) } fun d =>
        Expr.load i64 (Arg.var d.fst) fun ld =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 0, ()) } fun cmp =>
        Expr.jnz (Arg.var cmp.fst) (Expr.jump Js.fst (Arg.imm (0 : BitVec 64), ()))
          (Expr.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => Expr.jump Js.fst (Arg.var p.fst, ()))
                Blocks.nil) fun Js2 =>
            Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                        args := (Arg.imm (7#32), ()) } fun a2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var a2.fst, Arg.imm 32, ()) } fun b2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var tmpPtr, Arg.var b2.fst, ()) } fun c2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var c2.fst, Arg.imm 16, ()) } fun d2 =>
            Expr.load i64 (Arg.var d2.fst) fun ld2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var ld2, Arg.imm 1, ()) } fun cmp2 =>
            Expr.jnz (Arg.var cmp2.fst)
              (Expr.jump Js2.fst (Arg.imm (1 : BitVec 64), ()))
              (Expr.let_ { sig := [i64], code := OpCode.neg i64,
                           args := (Arg.imm (1 : BitVec 64), ()) } fun neg1 =>
                Expr.jump Js2.fst (Arg.var neg1.fst, ())))) m := by
  have hRo := vkSsiNumAt_to_ro hm
  have hSgn := vkSsi_jet_sgn_of_num hIn.2
  have hNegSign : vkAlgIntSign (-val) = -vkAlgIntSign val := by
    unfold vkAlgIntSign; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
    ml = m ∧ v = BitVec.ofInt 64 (vkAlgIntSign (-val)))
  · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; apply vkSsi_wp_blk; exact hk
  · intro Js hJs
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide); apply vkSsi_wp_add64
    apply vkSsi_wp_load64 hRo.2.2.2.2.2.1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro h7z
      have hl0 : n.len = 0 := by
        simp only [CmpOp.evalBits, Arg.val] at h7z
        have h := congrArg BitVec.toNat (of_decide_eq_true h7z)
        rwa [vkSsi_bv64_ofNat_toNat hRo.2.1, show (0 : BitVec 64).toNat = 0 from rfl] at h
      apply vkSsi_wp_jump
      exact hJs _ m ⟨rfl, by rw [hNegSign, ← hVal, hSgn.1 hl0]; rfl⟩
    intro h7nz
    have hlnz : n.len ≠ 0 := fun h0 => by
      simp only [CmpOp.evalBits, Arg.val, h0] at h7nz; exact of_decide_eq_false h7nz rfl
    apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
      ml = m ∧ v = BitVec.ofInt 64 (vkAlgIntSign (-val)))
    · rintro _ ⟨v, ⟨⟩⟩ ml ⟨rfl, hv⟩
      apply vkSsi_wp_blk; apply vkSsi_wp_jump; exact hJs _ ml ⟨rfl, hv⟩
    · intro Js2 hJs2
      apply vkSsi_wp_tmp_addr (idx := 7) (by decide); apply vkSsi_wp_add64
      apply vkSsi_wp_load64 hRo.2.2.2.2.2.2.1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro h7neg
        have hn1 : n.neg = 1 := by
          simp only [CmpOp.evalBits, Arg.val] at h7neg
          have h := congrArg BitVec.toNat (of_decide_eq_true h7neg)
          rwa [vkSsi_bv64_ofNat_toNat hRo.2.2.1, show (1 : BitVec 64).toNat = 1 from rfl] at h
        apply vkSsi_wp_jump
        exact hJs2 _ m ⟨rfl, by rw [hNegSign, ← hVal, hSgn.2.1 hlnz hn1]; rfl⟩
      · intro h7pos
        have hne1 : n.neg ≠ 1 := fun h1 => by
          simp only [CmpOp.evalBits, Arg.val, h1] at h7pos; exact of_decide_eq_false h7pos rfl
        apply vkSsi_wp_neg64; apply vkSsi_wp_jump
        exact hJs2 _ m ⟨rfl, by rw [hNegSign, ← hVal, hSgn.2.2 hlnz hne1]; decide⟩

private theorem vkSsi_wp_jet_fl0 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {f0 : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (if vkAlgIntSign f0 = 0 then 1 else 0), ())) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Jfl0 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var (BitVec.ofInt 64 (vkAlgIntSign f0)), Arg.imm 0, ()) } fun b =>
        Expr.jnz (Arg.var b.fst) (Expr.jump Jfl0.fst (Arg.imm 1, ()))
          (Expr.jump Jfl0.fst (Arg.imm 0, ()))) m := by
  apply wp_join_group (ts := [i64]) (P := fun (fl0Bv, ()) ml =>
    ml = m ∧ fl0Bv = BitVec.ofNat 64 (if vkAlgIntSign f0 = 0 then 1 else 0))
  · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; apply vkSsi_wp_blk; exact hk
  · intro Jfl0 hJfl0; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hFs0
      have h0 : vkAlgIntSign f0 = 0 := by
        simp only [CmpOp.evalBits, Arg.val] at hFs0
        have h := congrArg BitVec.toInt (of_decide_eq_true hFs0)
        have hsb : -1 ≤ vkAlgIntSign f0 ∧ vkAlgIntSign f0 ≤ 1 := by
          unfold vkAlgIntSign; split <;> (try split) <;> omega
        rw [vkSsi_jet_ofInt_toInt ⟨by omega, by omega⟩,
          show (0 : BitVec 64).toInt = 0 by decide] at h; exact h
      apply vkSsi_wp_jump; exact hJfl0 _ m ⟨rfl, by simp [h0]⟩
    · intro hFsNe
      have hne : vkAlgIntSign f0 ≠ 0 := fun h0 => by
        simp only [CmpOp.evalBits, Arg.val, h0] at hFsNe; exact of_decide_eq_false hFsNe rfl
      apply vkSsi_wp_jump; exact hJfl0 _ m ⟨rfl, by simp [hne]⟩

private theorem vkSsi_wp_jet_ty_sign {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {monoBv vyBv : BitVec 64} {mono : Int} {vyNat : Nat}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hMonoBv : monoBv = BitVec.ofInt 64 mono) (hMonoBnd : -1 ≤ mono ∧ mono ≤ 1)
    (hVyBv : vyBv = BitVec.ofInt 64 (vyNat : Int))
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (mono * (vyNat : Int)), ())) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Jty =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var monoBv, Arg.imm 0, ()) } fun b1 =>
        Expr.jnz (Arg.var b1.fst)
          (Expr.let_ { sig := [i64], code := OpCode.neg i64, args := (Arg.var vyBv, ()) } fun ny =>
            Expr.jump Jty.fst (Arg.var ny.fst, ()))
          (Expr.group (fun _ =>
              Blocks.cons (fun (p : Tup Val [i64]) => Expr.jump Jty.fst (Arg.var p.fst, ()))
                Blocks.nil) fun Jty2 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
                        args := (Arg.var monoBv, Arg.imm 0, ()) } fun b2 =>
            Expr.jnz (Arg.var b2.fst) (Expr.jump Jty2.fst (Arg.var vyBv, ()))
              (Expr.jump Jty2.fst (Arg.imm 0, ())))) m := by
  apply wp_join_group (ts := [i64]) (P := fun (ty1, ()) ml =>
    ml = m ∧ ty1 = BitVec.ofInt 64 (mono * (vyNat : Int)))
  · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; apply vkSsi_wp_blk; exact hk
  · intro Jty hJty; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hMLt
      have hMNeg : mono = -1 := by
        simp only [CmpOp.evalBits, Arg.val, hMonoBv] at hMLt
        have h := of_decide_eq_true hMLt
        rw [vkSsi_jet_ofInt_toInt ⟨by omega, by omega⟩,
          show (0 : BitVec 64).toInt = 0 by decide] at h; omega
      apply vkSsi_wp_neg64; apply vkSsi_wp_jump
      exact hJty _ m ⟨rfl, by dsimp only [Arg.val]; rw [hMNeg, hVyBv, ← BitVec.ofInt_neg]; simp⟩
    intro hMGe
    have hMNonNeg : 0 ≤ mono := by
      simp only [CmpOp.evalBits, Arg.val, hMonoBv] at hMGe
      have h : ¬ (BitVec.ofInt 64 mono).toInt < (0 : BitVec 64).toInt := of_decide_eq_false hMGe
      rw [vkSsi_jet_ofInt_toInt ⟨by omega, by omega⟩,
        show (0 : BitVec 64).toInt = 0 by decide] at h; omega
    apply wp_join_group (ts := [i64]) (P := fun (ty2, ()) ml =>
      ml = m ∧ ty2 = BitVec.ofInt 64 (mono * (vyNat : Int)))
    · rintro _ ⟨v, ⟨⟩⟩ ml ⟨rfl, hv⟩; apply vkSsi_wp_blk; apply vkSsi_wp_jump
      exact hJty _ ml ⟨rfl, hv⟩
    · intro Jty2 hJty2; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hMGt
        have hMPos : mono = 1 := by
          simp only [CmpOp.evalBits, Arg.val, hMonoBv] at hMGt
          have h := of_decide_eq_true hMGt
          rw [vkSsi_jet_ofInt_toInt ⟨by omega, by omega⟩,
            show (0 : BitVec 64).toInt = 0 by decide] at h; omega
        apply vkSsi_wp_jump; exact hJty2 _ m ⟨rfl, by rw [hMPos, Int.one_mul]; exact hVyBv⟩
      · intro hMLe
        have hMZero : mono = 0 := by
          simp only [CmpOp.evalBits, Arg.val, hMonoBv] at hMLe
          have h : ¬ (0 : BitVec 64).toInt < (BitVec.ofInt 64 mono).toInt := of_decide_eq_false hMLe
          rw [vkSsi_jet_ofInt_toInt ⟨by omega, by omega⟩,
            show (0 : BitVec 64).toInt = 0 by decide] at h; omega
        apply vkSsi_wp_jump; exact hJty2 _ m ⟨rfl, by rw [hMZero, Int.zero_mul]; rfl⟩

private theorem vkSsi_wp_jet_lim_hi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {arenaPtr limbsPtr tmpPtr rBv bBv k0Bv : BitVec 64}
    {st : VkAlgArenaState} {n : VkAlgNumModel} {F : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hLen : st.len ≤ vkAlgMaxCount) (hIn : VkSsiNumInArena st n)
    (hN64 : n.len < 2 ^ 64) (hR : rBv = BitVec.ofNat 64 (n.len - k0Bv.toNat))
    (hB : bBv = BitVec.ofNat 64 n.off + k0Bv)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (if n.len - k0Bv.toNat = 2 then
      st.limbs.getD (n.off + k0Bv.toNat + 1) 0 else 0), ())) m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Jh =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var rBv, Arg.imm 2, ()) } fun cmp =>
        Expr.jnz (Arg.var cmp.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var bBv, Arg.imm 1, ()) } fun b1 =>
            Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var b1.fst, Arg.imm 8, ()) } fun o =>
            Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var limbsPtr, Arg.var o.fst, ()) } fun a =>
            Expr.load i64 (Arg.var a.fst) fun ld => Expr.jump Jh.fst (Arg.var ld, ()))
          (Expr.jump Jh.fst (Arg.imm 0, ()))) m := by
  apply wp_join_group (ts := [i64]) (P := fun (hBv, ()) ml =>
    ml = m ∧ hBv = BitVec.ofNat 64 (if n.len - k0Bv.toNat = 2 then
      st.limbs.getD (n.off + k0Bv.toNat + 1) 0 else 0))
  · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; apply vkSsi_wp_blk; exact hk
  · intro Jh hJh; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hR2
      have hr2 := vkSsi_jet_r_eq2 (by omega) hR hR2
      have hB1 := vkSsi_jet_off_add1_toNat (off := n.off) (kBv := k0Bv)
        (by have := hIn.1; omega) hLen
      apply vkSsi_wp_add64; rw [hB]
      apply vkSsi_wp_jet_load_lim_idx (by dsimp only [Arg.val]; rw [hB1]; have := hIn.1; omega)
        hwf hm
      apply vkSsi_wp_jump; exact hJh _ m ⟨rfl, by dsimp only [Arg.val]; rw [hB1, hr2]; rfl⟩
    · intro hRNe2
      have hrNe2 : n.len - k0Bv.toNat ≠ 2 := fun h2 => by
        simp only [CmpOp.evalBits, Arg.val] at hRNe2
        have hNe := of_decide_eq_false hRNe2; rw [hR, h2] at hNe; exact hNe rfl
      apply vkSsi_wp_jump; exact hJh _ m ⟨rfl, by simp [hrNe2]⟩

private theorem vkSsi_wp_jet_gcd_core {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {vxInit vyInit : BitVec 64} {k0 : Nat} {fv fu : Int}
    {k : Val i64 → Val i64 → Expr Val Cont [i64]}
    (hvxNe : vxInit ≠ 0#64)
    (hStripX : fv.natAbs = vkAlgLimbBase ^ k0 * vxInit.toNat)
    (hStripY : fu.natAbs = vkAlgLimbBase ^ k0 * vyInit.toNat)
    (hFail6 : Q (6#64, ()) m)
    (hk : ∀ vx1 vy1 : BitVec 64,
      vx1.toNat = fv.natAbs / Nat.gcd fv.natAbs fu.natAbs →
      vy1.toNat = fu.natAbs / Nat.gcd fv.natAbs fu.natAbs →
      vx1.toNat ≤ vkSsiMaxTan.toNat → vy1.toNat ≤ vkSsiMaxTan.toNat →
      wp Γ Q X (k vx1 vy1) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                      args := (Arg.var p.2.1, Arg.imm 0, ()) } fun b =>
          Expr.jnz (Arg.var b.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64,
                         args := (Arg.var p.fst, Arg.var p.2.1, ()) } fun gq =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var gq.fst, Arg.var p.2.1, ()) } fun pr =>
              Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                          args := (Arg.var p.fst, Arg.var pr.fst, ()) } fun gr =>
              Expr.jump Js.1 (Arg.var p.2.1, Arg.var gr.fst, ()))
            (Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64,
                         args := (Arg.var vxInit, Arg.var p.fst, ()) } fun vx1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.udiv 64,
                          args := (Arg.var vyInit, Arg.var p.fst, ()) } fun vy1 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                          args := (Arg.var vx1.fst, Arg.imm 1048576, ()) } fun bx =>
              Expr.jnz (Arg.var bx.fst) (Expr.ret (Arg.imm 6, ()))
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                             args := (Arg.var vy1.fst, Arg.imm 1048576, ()) } fun by_ =>
                  Expr.jnz (Arg.var by_.fst) (Expr.ret (Arg.imm 6, ()))
                    (k vx1.fst vy1.fst)))) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.var vxInit, Arg.var vyInit, ()))) m := by
  floop_inv (inv := fun (gaBv, gbBv, ()) ml =>
      ml = m ∧ gaBv ≠ 0#64 ∧
      Nat.gcd gaBv.toNat gbBv.toNat = Nat.gcd vxInit.toNat vyInit.toNat)
    (μ := fun (_, gbBv, ()) => gbBv.toNat)
  · fjump; exact ⟨rfl, hvxNe, rfl⟩
  rename_i ihG hgaNe hGcdInv
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
  · intro hGbNe
    simp only [CmpOp.evalBits, Arg.val] at hGbNe
    have hgbNe : gbBv ≠ 0#64 := of_decide_eq_true hGbNe
    have hRem := vkSsi_gcd_rem_eq (a := gaBv) hgbNe
    apply vkSsi_wp_udiv64 hgbNe; apply vkSsi_wp_mul64; apply vkSsi_wp_sub64; apply vkSsi_wp_jump
    exact ihG (gbBv, gaBv - (gaBv / gbBv) * gbBv, ()) m (by dsimp only; exact hRem.2)
      ⟨rfl, hgbNe, by dsimp only; rw [hRem.1, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, hGcdInv]⟩
  intro hGb0
  have hgb0 : gbBv.toNat = 0 := by
    simp only [CmpOp.evalBits, Arg.val] at hGb0
    have h := congrArg BitVec.toNat (Classical.byContradiction (of_decide_eq_false hGb0))
    rwa [show (0 : BitVec 64).toNat = 0 from rfl] at h
  rw [hgb0, Nat.gcd_zero_right] at hGcdInv
  apply vkSsi_wp_udiv64 hgaNe; apply vkSsi_wp_udiv64 hgaNe
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail6
  intro hVxLe
  apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail6
  intro hVyLe
  have hVxB : (vxInit / gaBv).toNat ≤ vkSsiMaxTan.toNat :=
    vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hVxLe)
  have hVyB : (vyInit / gaBv).toNat ≤ vkSsiMaxTan.toNat :=
    vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hVyLe)
  have hCancel := vkSsi_jet_gcd_cancel k0 vxInit.toNat vyInit.toNat
  rw [← hStripX, ← hStripY] at hCancel
  exact hk (vxInit / gaBv) (vyInit / gaBv)
    (by rw [BitVec.toNat_udiv, hGcdInv]; exact hCancel.1.symm)
    (by rw [BitVec.toNat_udiv, hGcdInv]; exact hCancel.2.symm) hVxB hVyB

private theorem vkSsi_wp_jet_k0_loop {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {n2 n1 : VkAlgNumModel} {F : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hLen : st.len ≤ vkAlgMaxCount)
    (hIn2 : VkSsiNumInArena st n2) (hIn1 : VkSsiNumInArena st n1)
    (hL2_64 : n2.len < 2 ^ 64) (hL1_64 : n1.len < 2 ^ 64)
    (hm : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ F) m)
    (hk : ∀ k0Bv : BitVec 64, k0Bv.toNat ≤ n2.len → k0Bv.toNat ≤ n1.len →
      (∀ j, j < k0Bv.toNat →
        st.limbs.getD (n2.off + j) 0 = 0 ∧ st.limbs.getD (n1.off + j) 0 = 0) →
      wp Γ Q X (k (k0Bv, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => k p) Blocks.nil)
            (fun Jex =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                          args := (Arg.var p.fst, Arg.var (BitVec.ofNat 64 n2.len), ()) } fun b1 =>
              Expr.jnz (Arg.var b1.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                             args := (Arg.var p.fst, Arg.var (BitVec.ofNat 64 n1.len), ()) }
                   fun b2 =>
                 Expr.jnz (Arg.var b2.fst)
                   (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var (BitVec.ofNat 64 n2.off), Arg.var p.fst, ()) }
                      fun ox =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var ox.fst, Arg.imm 8, ()) } fun mo =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var limbsPtr, Arg.var mo.fst, ()) } fun ax =>
                    Expr.load i64 (Arg.var ax.fst) fun lx =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                args := (Arg.var lx, Arg.imm 0, ()) } fun b3 =>
                    Expr.jnz (Arg.var b3.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var (BitVec.ofNat 64 n1.off), Arg.var p.fst, ()) }
                         fun oy =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                   args := (Arg.var oy.fst, Arg.imm 8, ()) } fun my =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var limbsPtr, Arg.var my.fst, ()) } fun ay =>
                       Expr.load i64 (Arg.var ay.fst) fun ly =>
                       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                   args := (Arg.var ly, Arg.imm 0, ()) } fun b4 =>
                       Expr.jnz (Arg.var b4.fst)
                         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun kn =>
                          Expr.jump Js.1 (Arg.var kn.fst, ()))
                         (Expr.jump Jex.1 ()))
                      (Expr.jump Jex.1 ()))
                   (Expr.jump Jex.1 ()))
                (Expr.jump Jex.1 ()))) Blocks.nil)
        (fun Js => Expr.jump Js.1 (Arg.imm 0, ()))) m := by
  floop_inv
    (inv := fun (k0Bv, ()) ml =>
      ml = m ∧ k0Bv.toNat ≤ n2.len ∧ k0Bv.toNat ≤ n1.len ∧
      ∀ j, j < k0Bv.toNat →
        st.limbs.getD (n2.off + j) 0 = 0 ∧ st.limbs.getD (n1.off + j) 0 = 0)
    (μ := fun (k0Bv, ()) => n2.len - k0Bv.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => by cases h⟩
  rename_i ihT hk2Le hk1Le hk0Z
  apply wp_join_group (ts := []) (P := fun () ml => ml = m)
  · rintro _ ⟨⟩ m rfl; apply vkSsi_wp_blk; exact hk k0Bv hk2Le hk1Le hk0Z
  · intro Jex hJex
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
    · intro hK2Lt
      have hk2Lt : k0Bv.toNat < n2.len := by
        simp only [CmpOp.evalBits, Arg.val] at hK2Lt
        have h := vkSsi_ult_true hK2Lt; rwa [vkSsi_bv64_ofNat_toNat hL2_64] at h
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hK1Lt
        have hk1Lt : k0Bv.toNat < n1.len := by
          simp only [CmpOp.evalBits, Arg.val] at hK1Lt
          have h := vkSsi_ult_true hK1Lt; rwa [vkSsi_bv64_ofNat_toNat hL1_64] at h
        have hBxN := vkSsi_jet_off_add_toNat (off := n2.off) (kBv := k0Bv)
          (by have := hIn2.1; omega) hLen
        have hByN := vkSsi_jet_off_add_toNat (off := n1.off) (kBv := k0Bv)
          (by have := hIn1.1; omega) hLen
        apply vkSsi_wp_add64
        apply vkSsi_wp_jet_load_lim_idx
          (by dsimp only [Arg.val]; rw [hBxN]; have := hIn2.1; omega) hwf hm
        apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
        · intro hLx0
          have hlx0 : st.limbs.getD (n2.off + k0Bv.toNat) 0 = 0 := by
            simp only [CmpOp.evalBits, Arg.val] at hLx0
            have h := congrArg BitVec.toNat (of_decide_eq_true hLx0)
            have hlt : st.limbs.getD (n2.off + k0Bv.toNat) 0 < vkAlgLimbBase :=
              hIn2.2.2.2.2.2.1 k0Bv.toNat hk2Lt
            rw [hBxN, vkSsi_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hlt; omega),
              show (0 : BitVec 64).toNat = 0 from rfl] at h; exact h
          apply vkSsi_wp_add64
          apply vkSsi_wp_jet_load_lim_idx
            (by dsimp only [Arg.val]; rw [hByN]; have := hIn1.1; omega) hwf hm
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro hLy0
            have hly0 : st.limbs.getD (n1.off + k0Bv.toNat) 0 = 0 := by
              simp only [CmpOp.evalBits, Arg.val] at hLy0
              have h := congrArg BitVec.toNat (of_decide_eq_true hLy0)
              have hlt : st.limbs.getD (n1.off + k0Bv.toNat) 0 < vkAlgLimbBase :=
                hIn1.2.2.2.2.2.1 k0Bv.toNat hk1Lt
              rw [hByN, vkSsi_bv64_ofNat_toNat (by unfold vkAlgLimbBase at hlt; omega),
                show (0 : BitVec 64).toNat = 0 from rfl] at h; exact h
            have hkAdd1 : (k0Bv + 1#64).toNat = k0Bv.toNat + 1 :=
              vkSsi_bv64_add1_toNat (x := k0Bv) (by omega)
            apply vkSsi_wp_add64; apply vkSsi_wp_jump
            exact ihT (k0Bv + 1#64, ()) m (by dsimp only [Arg.val]; rw [hkAdd1]; omega)
              ⟨rfl, by dsimp only [Arg.val]; rw [hkAdd1]; omega,
               by dsimp only [Arg.val]; rw [hkAdd1]; omega,
               fun j hj => by
                 dsimp only [Arg.val] at hj; rw [hkAdd1] at hj
                 by_cases hjeq : j = k0Bv.toNat
                 · subst hjeq; exact ⟨hlx0, hly0⟩
                 · exact hk0Z j (by omega)⟩
          · intro _; apply vkSsi_wp_jump; exact hJex () m rfl
        · intro _; apply vkSsi_wp_jump; exact hJex () m rfl
      · intro _; apply vkSsi_wp_jump; exact hJex () m rfl
    · intro _; apply vkSsi_wp_jump; exact hJex () m rfl

/-- 14. [Tier 1, EXPORT] `brep_vkssi_eval_poly2_jet` exact 2nd-order curvature-jet eval WP. -/
public theorem brep_vkssi_eval_poly2_jet_wp (Γ : Env)
    (hEval : Γ.Has "brep_vkssi_eval_deriv_hom" brepVkSsiEvalDerivHomSpec)
    (hAddSub : Γ.Has "brep_vkssi_bi_add_sub" brepVkSsiBiAddSubSpec)
    (hMul : Γ.Has "brep_vkssi_bi_mul" brepVkSsiBiMulSpec) :
    ∀ xs m Q X, brepVkSsiEvalPoly2JetSpec xs m Q X →
      Func.wp Γ brep_vkssi_eval_poly2_jet.body xs m Q X := by
  dsimp [brep_vkssi_eval_poly2_jet]
  rintro ⟨arenaPtr, fPtr, ptPtr, jetPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ | ⟨_, _, _, _, limbsPtr, tmpPtr, lenU, lenV, poly, pt, st, R,
      _, _, hm0, hRoR, hQ⟩)
  · change wp Γ Q X (brep_vkssi_eval_poly2_jet_body Val Cont (arenaPtr, fPtr, ptPtr, jetPtr, ())) m
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h1; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h2; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h3; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hQ3
    intro h4; exfalso; simp only [CmpOp.evalBits, Arg.val] at h1 h2 h3 h4
    rcases hNull with rfl | rfl | rfl | rfl <;>
      first | exact of_decide_eq_false h1 rfl | exact of_decide_eq_false h2 rfl
            | exact of_decide_eq_false h3 rfl | exact of_decide_eq_false h4 rfl
  · obtain ⟨mA, mR, hu, hdj, hA, hRm⟩ := sep_iff.mp hm0
    have hmEq : (VkSsiArenaAt arenaPtr limbsPtr tmpPtr st ⋆ VkSsiWordSlots jetPtr 8 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hA, rfl⟩ : ((_ ⋆ _) ⋆ Eq mR) m)
    obtain ⟨hwf0, hArOpen⟩ := vkSsiArenaLimbsAt_open
      (fperm% [VkSsiArenaAt] hmEq : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    obtain ⟨hLdLim, _, _, hLdTmp⟩ :=
      vkSsiArenaHdr_loads (fperm% hArOpen : (array64 arenaPtr _ ⋆ _) m)
    obtain ⟨hPolyR, hPtR⟩ := hRoR mR hRm
    have ⟨cPtr, strideU, grid, _, _, _, _, _, _, hLdC, hLdLu, hLdLv, hLdSu, _⟩ := hPolyR
    have ⟨hunI, hud64, hvnI, hvd64, hLdUn, hLdUd, hLdVn, hLdVd⟩ := hPtR
    have hFail3 := hQ 3#64 st m (Or.inr (Or.inl rfl)) hwf0 (vkSsiArenaExtends_refl st)
      (fun hc => by cases hc) (fun _ => hm0)
    have hFail6 := hQ 6#64 st m (Or.inr (Or.inr (Or.inr rfl))) hwf0 (vkSsiArenaExtends_refl st)
      (fun hc => by cases hc) (fun _ => hm0)
    have hEqM : (Eq mR ⋆ _) m := fperm% hmEq
    change wp Γ Q X (brep_vkssi_eval_poly2_jet_body Val Cont (arenaPtr, fPtr, ptPtr, jetPtr, ())) m
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · (intro _; exact hFail3)
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · (intro _; exact hFail3)
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · (intro _; exact hFail3)
    intro _; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · (intro _; exact hFail3)
    intro _; apply vkSsi_wp_load64 hLdLim
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdC)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdLu)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · (intro _; exact hFail6)
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdLv)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · (intro _; exact hFail6)
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdSu)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · (intro _; exact hFail6)
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdLu)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdSu)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · (intro _; exact hFail6)
    intro _; apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdUd)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro hUdNe0
    have hudPos : 1 ≤ pt.uDen := Nat.pos_of_ne_zero fun h0 => by
      simp only [CmpOp.evalBits, Arg.val] at hUdNe0
      exact of_decide_eq_false hUdNe0 (by rw [h0]; rfl)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdVd)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro hVdNe0
    have hvdPos : 1 ≤ pt.vDen := Nat.pos_of_ne_zero fun h0 => by
      simp only [CmpOp.evalBits, Arg.val] at hVdNe0
      exact of_decide_eq_false hVdNe0 (by rw [h0]; rfl)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdUd)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro hUdLe
    have hudLeMax : pt.uDen ≤ vkSsiMaxCoordNat := by
      have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hUdLe)
      rwa [vkSsi_bv64_ofNat_toNat hud64] at h
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdVd)
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro hVdLe
    have hvdLeMax : pt.vDen ≤ vkSsiMaxCoordNat := by
      have h := vkSsi_ugt_false (by simpa [CmpOp.evalBits] using hVdLe)
      rwa [vkSsi_bv64_ofNat_toNat hvd64] at h
    apply vkSsi_wp_load64 (loadVal_frame hEqM hLdUn); apply vkSsi_wp_add64
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro hUnOk; have hunCoord := vkSsi_jet_coord_ok hunI (by simpa [CmpOp.evalBits] using hUnOk)
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 (loadVal_frame hEqM hLdVn); apply vkSsi_wp_add64
    apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail3
    intro hVnOk; have hvnCoord := vkSsi_jet_coord_ok hvnI (by simpa [CmpOp.evalBits] using hVnOk)
    have hSp6 := vkSsi_jet_split6 (fperm% [VkSsiArenaAt] hmEq)
    let t0 := tmpPtr + BitVec.ofNat 64 (32 * 0); let t1 := tmpPtr + BitVec.ofNat 64 (32 * 1)
    let t2 := tmpPtr + BitVec.ofNat 64 (32 * 2); let t3 := tmpPtr + BitVec.ofNat 64 (32 * 3)
    let t4 := tmpPtr + BitVec.ofNat 64 (32 * 4); let t5 := tmpPtr + BitVec.ofNat 64 (32 * 5)
    let t6 := tmpPtr + BitVec.ofNat 64 (32 * 6); let t7 := tmpPtr + BitVec.ofNat 64 (32 * 7)
    let t8 := tmpPtr + BitVec.ofNat 64 (32 * 8)
    have hTr := @vkSsiArenaExtends_trans; have hExtN := @vkSsiNumInArena_extends
    have hExtP := @vkSsiPoly2RoAt_extends
    let eDeriv := @vkSsi_wp_eval_deriv_call Γ Q X arenaPtr fPtr ptPtr limbsPtr tmpPtr
    let bMul := @vkSsi_wp_bi_mul_to Γ Q X arenaPtr limbsPtr tmpPtr
    let bAddI := @vkSsi_wp_bi_add_inplace Γ Q X arenaPtr limbsPtr tmpPtr
    have hCap6 : ∀ (stX : VkAlgArenaState) (mX : Mem 64), stX.Wf → st.Extends stX →
        (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr stX ⋆ VkSsiWordSlots jetPtr 8 ⋆
         VkSsiNumSlot t0 ⋆ VkSsiNumSlot t1 ⋆ VkSsiNumSlot t2 ⋆
         VkSsiNumSlot t3 ⋆ VkSsiNumSlot t4 ⋆ VkSsiNumSlot t5 ⋆
         VkSsiWordSlots (tmpPtr + 192#64) 40 ⋆ Eq mR) mX → Q (5#64, ()) mX :=
      fun stX mX hwfX hextX hmX =>
      hQ 5#64 stX mX (Or.inr (Or.inr (Or.inl rfl))) hwfX hextX (fun hc => by cases hc)
        (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% [VkSsiArenaAt] (vkSsi_jet_join6 (fperm% hmX))))
    have hud63 : pt.uDen < 2 ^ 63 := by unfold vkSsiMaxCoordNat at hudLeMax; omega
    have hvd63 : pt.vDen < 2 ^ 63 := by unfold vkSsiMaxCoordNat at hvdLeMax; omega
    apply vkSsi_wp_add64; apply vkSsi_wp_load64 hLdTmp
    apply vkSsi_wp_tmp_addr (idx := 0) (by decide)
    apply eDeriv (outPtr := t0) (st := st) (mR := mR) hEval (by decide) (by decide)
      hudPos hud63 hvdPos hvd63 hPolyR hPtR (fperm% hSp6)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' he' (fperm% h'))
    intro s1 m1 n0 hw1 he1 hIn0 hV0 h1
    apply vkSsi_wp_tmp_addr (idx := 1) (by decide)
    apply eDeriv (outPtr := t1) (st := s1) (mR := mR) hEval (by decide) (by decide)
      hudPos hud63 hvdPos hvd63 (hExtP hwf0 hw1 he1 hPolyR) hPtR (fperm% h1)
      (fun s' m' hw' he' h' =>
        hCap6 s' m' hw' (hTr he1 he') (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))
    intro s2 m2 n1 hw2 he2 hIn1 hV1 h2; have he02 := hTr he1 he2
    apply vkSsi_wp_tmp_addr (idx := 2) (by decide)
    apply eDeriv (outPtr := t2) (st := s2) (mR := mR) hEval (by decide) (by decide)
      hudPos hud63 hvdPos hvd63 (hExtP hwf0 hw2 he02 hPolyR) hPtR (fperm% h2)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' (hTr he02 he')
        (fperm% (vkSsi_jet_slot t1 n1 (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))))
    intro s3 m3 n2 hw3 he3 hIn2 hV2 h3; have he03 := hTr he02 he3
    apply vkSsi_wp_tmp_addr (idx := 3) (by decide)
    apply eDeriv (outPtr := t3) (st := s3) (mR := mR) hEval (by decide) (by decide)
      hudPos hud63 hvdPos hvd63 (hExtP hwf0 hw3 he03 hPolyR) hPtR (fperm% h3)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' (hTr he03 he')
        (fperm% (vkSsi_jet_slot t2 n2 (fperm% (vkSsi_jet_slot t1 n1
          (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))))))
    intro s4 m4 n3 hw4 he4 hIn3 hV3 h4; have he04 := hTr he03 he4
    apply vkSsi_wp_tmp_addr (idx := 4) (by decide)
    apply eDeriv (outPtr := t4) (st := s4) (mR := mR) hEval (by decide) (by decide)
      hudPos hud63 hvdPos hvd63 (hExtP hwf0 hw4 he04 hPolyR) hPtR (fperm% h4)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' (hTr he04 he')
        (fperm% (vkSsi_jet_slot t3 n3 (fperm% (vkSsi_jet_slot t2 n2
          (fperm% (vkSsi_jet_slot t1 n1 (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))))))))
    intro s5 m5 n4 hw5 he5 hIn4 hV4 h5; have he05 := hTr he04 he5
    apply vkSsi_wp_tmp_addr (idx := 5) (by decide)
    apply eDeriv (outPtr := t5) (st := s5) (mR := mR) hEval (by decide) (by decide)
      hudPos hud63 hvdPos hvd63 (hExtP hwf0 hw5 he05 hPolyR) hPtR (fperm% h5)
      (fun s' m' hw' he' h' => hCap6 s' m' hw' (hTr he05 he')
        (fperm% (vkSsi_jet_slot t4 n4 (fperm% (vkSsi_jet_slot t3 n3 (fperm% (vkSsi_jet_slot t2 n2
          (fperm% (vkSsi_jet_slot t1 n1 (fperm% (vkSsi_jet_slot t0 n0 (fperm% h'))))))))))))
    intro s6 m6 n5 hw6 he6 hIn5 hV5 h6; have he06 := hTr he05 he6
    have he16 := hTr he2 (hTr he3 (hTr he4 (hTr he5 he6)))
    have he26 := hTr he3 (hTr he4 (hTr he5 he6)); have he36 := hTr he4 (hTr he5 he6)
    have hIn0_6 := hExtN hw1 hw6 he16 hIn0; have hIn1_6 := hExtN hw2 hw6 he26 hIn1
    have hIn2_6 := hExtN hw3 hw6 he36 hIn2; have hIn3_6 := hExtN hw4 hw6 (hTr he5 he6) hIn3
    have hIn4_6 := hExtN hw5 hw6 he6 hIn4
    let ev := vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int) pt.vNum (pt.vDen : Int)
    let f0 := ev 0 0; let fu := ev 1 0; let fv := ev 0 1
    let fuu := ev 2 0; let fuv := ev 1 1; let fvv := ev 0 2
    have hV0_6 : vkAlgNumVal s6.limbs n0 = f0 := (vkSsiNumVal_extends hw1 hw6 he16 hIn0).trans hV0
    have hV1_6 : vkAlgNumVal s6.limbs n1 = fu := (vkSsiNumVal_extends hw2 hw6 he26 hIn1).trans hV1
    have hV2_6 : vkAlgNumVal s6.limbs n2 = fv := (vkSsiNumVal_extends hw3 hw6 he36 hIn2).trans hV2
    have hV3_6 : vkAlgNumVal s6.limbs n3 = fuu :=
      (vkSsiNumVal_extends hw4 hw6 (hTr he5 he6) hIn3).trans hV3
    have hV4_6 : vkAlgNumVal s6.limbs n4 = fuv := (vkSsiNumVal_extends hw5 hw6 he6 hIn4).trans hV4
    apply vkSsi_wp_num_sgn (idx := 0) (by decide) hIn0_6 (fperm% h6)
    apply vkSsi_wp_num_sgn (idx := 1) (by decide) hIn1_6 (fperm% h6)
    apply vkSsi_wp_num_sgn (idx := 2) (by decide) hIn2_6 (fperm% h6)
    apply vkSsi_wp_mul64; apply vkSsi_wp_neg64
    have hSp7 := vkSsi_jet_split_t678 (fperm% h6)
    have hCap9 : ∀ (sX : VkAlgArenaState) (mX : Mem 64), sX.Wf → s6.Extends sX →
        (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr sX ⋆ VkSsiWordSlots jetPtr 8 ⋆
         VkSsiNumAt t0 n0 ⋆ VkSsiNumAt t1 n1 ⋆ VkSsiNumAt t2 n2 ⋆
         VkSsiNumAt t3 n3 ⋆ VkSsiNumAt t4 n4 ⋆ VkSsiNumAt t5 n5 ⋆
         VkSsiNumSlot t6 ⋆ VkSsiNumSlot t7 ⋆ VkSsiNumSlot t8 ⋆
         VkSsiWordSlots (tmpPtr + 288#64) 28 ⋆ Eq mR) mX → Q (5#64, ()) mX :=
      fun sX mX hwX heX hmX =>
        hCap6 sX mX hwX (hTr he06 heX) (fperm% (vkSsi_jet_slot t5 n5 (fperm% (vkSsi_jet_slot t4 n4
          (fperm% (vkSsi_jet_slot t3 n3 (fperm% (vkSsi_jet_slot t2 n2 (fperm% (vkSsi_jet_slot t1 n1
            (fperm% (vkSsi_jet_slot t0 n0 (fperm% (vkSsi_jet_join_t678 (fperm% hmX)))))))))))))))
    apply vkSsi_wp_tmp_addr (idx := 2) (by decide); apply vkSsi_wp_tmp_addr (idx := 2) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply bMul (outPtr := t6) (st := s6) hMul (fperm% hSp7) hIn2_6 (vkSsiNumAt_to_ro (fperm% hSp7))
      hIn2_6 (vkSsiNumAt_to_ro (fperm% hSp7))
      (hCap9 s6 m6 hw6 (vkSsiArenaExtends_refl s6) (fperm% hSp7))
    intro s7 m7 n6_7 hw7 he7 hIn6_7 hV6_7 h7
    apply vkSsi_wp_tmp_addr (idx := 3) (by decide); apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
    apply bMul (outPtr := t7) (st := s7) hMul (fperm% h7) (hExtN hw6 hw7 he7 hIn3_6)
      (vkSsiNumAt_to_ro (fperm% h7)) hIn6_7 (vkSsiNumAt_to_ro (fperm% h7))
      (hCap9 s7 m7 hw7 he7 (fperm% (vkSsi_jet_slot t6 n6_7 (fperm% h7))))
    intro s8 m8 n7_8 hw8 he8 hIn7_8 hV7_8 h8; have he68 := hTr he7 he8
    have h8s := vkSsi_jet_slot t6 n6_7 (fperm% h8)
    apply vkSsi_wp_tmp_addr (idx := 1) (by decide); apply vkSsi_wp_tmp_addr (idx := 2) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply bMul (outPtr := t6) (st := s8) hMul (fperm% h8s) (hExtN hw6 hw8 he68 hIn1_6)
      (vkSsiNumAt_to_ro (fperm% h8s)) (hExtN hw6 hw8 he68 hIn2_6) (vkSsiNumAt_to_ro (fperm% h8s))
      (hCap9 s8 m8 hw8 he68 (fperm% (vkSsi_jet_slot t7 n7_8 (fperm% h8s))))
    intro s9 m9 n6_9 hw9 he9 hIn6_9 hV6_9 h9; have he69 := hTr he68 he9
    apply vkSsi_wp_tmp_addr (idx := 4) (by decide); apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply bMul (outPtr := t8) (st := s9) hMul (fperm% h9) (hExtN hw6 hw9 he69 hIn4_6)
      (vkSsiNumAt_to_ro (fperm% h9)) hIn6_9 (vkSsiNumAt_to_ro (fperm% h9))
      (hCap9 s9 m9 hw9 he69
        (fperm% (vkSsi_jet_slot t7 n7_8 (fperm% (vkSsi_jet_slot t6 n6_9 (fperm% h9))))))
    intro s10 m10 n8_10 hw10 he10 hIn8_10 hV8_10 h10; have he610 := hTr he69 he10
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide); apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply bAddI (aPtr := t8) (bPtr := t8) (st := s10) hAddSub (fperm% h10) hIn8_10 hIn8_10
      (vkSsiNumAt_to_ro (fperm% h10))
      (hCap9 s10 m10 hw10 he610 (fperm% (vkSsi_jet_slot t8 n8_10 (fperm%
        (vkSsi_jet_slot t7 n7_8 (fperm% (vkSsi_jet_slot t6 n6_9 (fperm% h10))))))))
    intro s11 m11 n8_11 hw11 he11 hIn8_11 hV8_11 h11; have he611 := hTr he610 he11
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide); apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
    apply bAddI (aPtr := t7) (bPtr := t8) (st := s11) hAddSub (fperm% h11)
      (hExtN hw8 hw11 (hTr he9 (hTr he10 he11)) hIn7_8) hIn8_11 (vkSsiNumAt_to_ro (fperm% h11))
      (hCap9 s11 m11 hw11 he611 (fperm% (vkSsi_jet_slot t8 n8_11 (fperm%
        (vkSsi_jet_slot t7 n7_8 (fperm% (vkSsi_jet_slot t6 n6_9 (fperm% h11))))))))
    intro s12 m12 n7_12 hw12 he12 hIn7_12 hV7_12 h12; have he612 := hTr he611 he12
    have h12s := vkSsi_jet_slot t6 n6_9 (fperm% h12)
    apply vkSsi_wp_tmp_addr (idx := 1) (by decide); apply vkSsi_wp_tmp_addr (idx := 1) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply bMul (outPtr := t6) (st := s12) hMul (fperm% h12s) (hExtN hw6 hw12 he612 hIn1_6)
      (vkSsiNumAt_to_ro (fperm% h12s)) (hExtN hw6 hw12 he612 hIn1_6)
      (vkSsiNumAt_to_ro (fperm% h12s))
      (hCap9 s12 m12 hw12 he612
        (fperm% (vkSsi_jet_slot t8 n8_11 (fperm% (vkSsi_jet_slot t7 n7_12 (fperm% h12s))))))
    intro s13 m13 n6_13 hw13 he13 hIn6_13 hV6_13 h13; have he613 := hTr he612 he13
    have h13s := vkSsi_jet_slot t8 n8_11 (fperm% h13)
    apply vkSsi_wp_tmp_addr (idx := 5) (by decide); apply vkSsi_wp_tmp_addr (idx := 6) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply bMul (outPtr := t8) (st := s13) hMul (fperm% h13s) (hExtN hw6 hw13 he613 hIn5)
      (vkSsiNumAt_to_ro (fperm% h13s)) hIn6_13 (vkSsiNumAt_to_ro (fperm% h13s))
      (hCap9 s13 m13 hw13 he613
        (fperm% (vkSsi_jet_slot t7 n7_12 (fperm% (vkSsi_jet_slot t6 n6_13 (fperm% h13s))))))
    intro s14 m14 n8_14 hw14 he14 hIn8_14 hV8_14 h14; have he614 := hTr he613 he14
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide); apply vkSsi_wp_tmp_addr (idx := 8) (by decide)
    apply vkSsi_wp_tmp_addr (idx := 7) (by decide)
    apply bAddI (aPtr := t7) (bPtr := t8) (st := s14) hAddSub (fperm% h14)
      (hExtN hw12 hw14 (hTr he13 he14) hIn7_12) hIn8_14 (vkSsiNumAt_to_ro (fperm% h14))
      (hCap9 s14 m14 hw14 he614 (fperm% (vkSsi_jet_slot t8 n8_14 (fperm%
        (vkSsi_jet_slot t7 n7_12 (fperm% (vkSsi_jet_slot t6 n6_13 (fperm% h14))))))))
    intro s15 m15 n7_15 hw15 he15 hIn7_15 hV7_15 h15; have he615 := hTr he614 he15
    have hIn1_15 := hExtN hw6 hw15 he615 hIn1_6; have hIn2_15 := hExtN hw6 hw15 he615 hIn2_6
    have hV1_15 : vkAlgNumVal s15.limbs n1 = fu :=
      (vkSsiNumVal_extends hw6 hw15 he615 hIn1_6).trans hV1_6
    have hV2_15 : vkAlgNumVal s15.limbs n2 = fv :=
      (vkSsiNumVal_extends hw6 hw15 he615 hIn2_6).trans hV2_6
    have hCurvVal :
        vkAlgNumVal s15.limbs n7_15 = fuu * fv * fv - 2 * fuv * fu * fv + fvv * fu * fu := by
      dsimp only [Arg.val] at hV8_11 hV7_12 hV7_15
      simp only [show (0 : BitVec 64) = 0#64 from rfl, show (1 : BitVec 64) ≠ 0#64 by decide,
        ↓reduceIte] at hV8_11 hV7_12 hV7_15
      rw [hV7_15, vkSsiNumVal_extends hw12 hw14 (hTr he13 he14) hIn7_12, hV7_12,
        vkSsiNumVal_extends hw8 hw11 (hTr he9 (hTr he10 he11)) hIn7_8, hV7_8,
        vkSsiNumVal_extends hw6 hw7 he7 hIn3_6, hV3_6, hV6_7, hV2_6, hV8_11, hV8_10,
        vkSsiNumVal_extends hw6 hw9 he69 hIn4_6, hV4_6, hV6_9,
        vkSsiNumVal_extends hw6 hw8 he68 hIn1_6, hV1_6,
        vkSsiNumVal_extends hw6 hw8 he68 hIn2_6, hV2_6,
        hV8_14, vkSsiNumVal_extends hw6 hw13 he613 hIn5, hV5, hV6_13,
        vkSsiNumVal_extends hw6 hw12 he612 hIn1_6, hV1_6]
      grind
    have hRo1 := vkSsiNumAt_to_ro (fperm% h15 : (VkSsiNumAt t1 n1 ⋆ _) m15)
    have hRo2 := vkSsiNumAt_to_ro (fperm% h15 : (VkSsiNumAt t2 n2 ⋆ _) m15)
    let jet := vkSsiEvalPoly2JetRef poly lenU lenV pt
    have hMonoBv : -(BitVec.ofInt 64 (vkAlgIntSign fu) * BitVec.ofInt 64 (vkAlgIntSign fv)) =
        BitVec.ofInt 64 (vkSsiMonoSign fu fv) := by
      unfold vkSsiMonoSign; rw [← BitVec.ofInt_mul, ← BitVec.ofInt_neg]
    have hMonoBnd : -1 ≤ vkSsiMonoSign fu fv ∧ vkSsiMonoSign fu fv ≤ 1 := by
      unfold vkSsiMonoSign vkAlgIntSign
      split <;> (try split) <;> (try split) <;> (try split) <;> omega
    apply vkSsi_wp_jet_nks_sgn hIn7_15 hCurvVal (fperm% h15)
    apply vkSsi_wp_mul64
    rw [hV0_6]
    apply vkSsi_wp_jet_fl0 (f0 := f0)
    have hDoneM15 : (VkSsiWordSlots jetPtr 8 ⋆ (VkSsiArenaAt arenaPtr limbsPtr tmpPtr s15 ⋆
        Eq mR)) m15 := by
      have hJ7 := vkSsi_jet_join_t678 (fperm% (vkSsi_jet_slot t8 n8_14 (fperm%
        (vkSsi_jet_slot t7 n7_15 (fperm% (vkSsi_jet_slot t6 n6_13 (fperm% h15)))))))
      exact fperm% [VkSsiArenaAt] (vkSsi_jet_join6 (fperm% (vkSsi_jet_slot t5 n5 (fperm%
        (vkSsi_jet_slot t4 n4 (fperm% (vkSsi_jet_slot t3 n3 (fperm% (vkSsi_jet_slot t2 n2
          (fperm% (vkSsi_jet_slot t1 n1 (fperm% (vkSsi_jet_slot t0 n0 (fperm% hJ7))))))))))))))
    apply wp_join_group (ts := [i64, i64, i64]) (P := fun (txBv, tyBv, flBv, ()) ml =>
      ml = m15 ∧ txBv = BitVec.ofInt 64 jet.tanX ∧ tyBv = BitVec.ofInt 64 jet.tanY ∧
      flBv = BitVec.ofNat 64 jet.flags ∧
      (fv ≠ 0 → jet.tanX ≤ vkSsiMaxTan ∧ vkSsiTanOk jet.tanY))
    · rintro _ ⟨txBv, tyBv, flBv, ⟨⟩⟩ m15 ⟨rfl, hTxEq, hTyEq, hFlEq, hTanBnd⟩; apply vkSsi_wp_blk
      apply vkSsi_wp_jet_store8 hDoneM15
      intro mFin hmFin
      have hOrth := vkSsi_jetRef_tangent_orthog poly lenU lenV pt
      have hWords : [BitVec.ofInt 64 (vkAlgIntSign f0),
          BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal s6.limbs n1)),
          BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal s6.limbs n2)),
          -(BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal s6.limbs n1)) *
            BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal s6.limbs n2))),
          txBv, tyBv,
          BitVec.ofInt 64 (vkAlgIntSign (-(fuu * fv * fv - 2 * fuv * fu * fv + fvv * fu * fu))) *
            BitVec.ofInt 64 (vkAlgIntSign (vkAlgNumVal s6.limbs n2)),
          flBv] = vkSsiJetOutWords jet := by
        rw [hV1_6, hV2_6, hMonoBv, hTxEq, hTyEq, hFlEq, ← BitVec.ofInt_mul]
        rfl
      dsimp only [Arg.val] at hmFin; rw [hWords] at hmFin
      exact hQ 1#64 s15 mFin (Or.inl rfl) hw15 (hTr he06 he615)
        (fun _ => ⟨hudPos, hudLeMax, hvdPos, hvdLeMax, hunCoord, hvnCoord, hOrth.1,
          fun hfv => ⟨(hOrth.2 hfv).1, (hTanBnd hfv).1, (hTanBnd hfv).2, (hOrth.2 hfv).2⟩,
          vkSsi_sep_eq_to_pred hRm (fperm% [VkSsiJetOutAt] hmFin)⟩) (fun hc => absurd rfl hc)
    · intro Jreg hJreg
      apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
      · intro hFvsNe
        have hfvNe : fv ≠ 0 := by
          intro h0; simp only [CmpOp.evalBits, Arg.val, hV2_6, h0, vkAlgIntSign] at hFvsNe
          exact absurd hFvsNe (by decide)
        have hfvsNe0 : vkAlgIntSign fv ≠ 0 := by
          unfold vkAlgIntSign; split <;> (try split) <;> omega
        have hL2Pos : 1 ≤ n2.len := Nat.pos_of_ne_zero
          ((vkSsiNumVal_ne_zero_iff hIn2_15.2).mp (by rwa [hV2_15]))
        have hFail6 : Q (6#64, ()) m15 :=
          hQ 6#64 s15 m15 (Or.inr (Or.inr (Or.inr rfl))) hw15 (hTr he06 he615)
            (fun hc => by cases hc) (fun _ => vkSsi_sep_eq_to_pred hRm (fperm% hDoneM15))
        apply vkSsi_wp_or64; apply vkSsi_wp_tmp_addr (idx := 2) (by decide)
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hRo2.2.2.2.2.2.1
        apply vkSsi_wp_tmp_addr (idx := 1) (by decide)
        apply vkSsi_wp_add64; apply vkSsi_wp_load64 hRo1.2.2.2.2.2.1
        let g := Nat.gcd fv.natAbs fu.natAbs
        apply wp_join_group (ts := [i64, i64]) (P := fun (vxBv, vyBv, ()) ml =>
          ml = m15 ∧ vxBv.toNat = fv.natAbs / g ∧ vyBv.toNat = fu.natAbs / g ∧
          vxBv.toNat ≤ vkSsiMaxTan.toNat ∧ vyBv.toNat ≤ vkSsiMaxTan.toNat)
        · rintro _ ⟨vx0, vy0, ⟨⟩⟩ m15 ⟨rfl, hVxEq, hVyEq, hVxB, hVyB⟩; apply vkSsi_wp_blk
          have hMaxTanN : vkSsiMaxTan.toNat = 1048576 := by decide
          rw [hVxEq, hMaxTanN] at hVxB; rw [hVyEq, hMaxTanN] at hVyB
          have hVxBv := vkSsi_jet_ofInt_nat_eq hVxEq hVxB
          have hVyBv := vkSsi_jet_ofInt_nat_eq hVyEq hVyB
          apply vkSsi_wp_jet_ty_sign (mono := vkSsiMonoSign fu fv)
            (by rw [hV1_6, hV2_6]; exact hMonoBv) hMonoBnd hVyBv
          have hfvNe' : ev 0 1 ≠ 0 := hfvNe
          have hfvsNe' : vkAlgIntSign (ev 0 1) ≠ 0 := hfvsNe0
          apply vkSsi_wp_jump; refine hJreg _ m15 ⟨rfl, ?_, ?_, ?_, ?_⟩
          · dsimp only [Arg.val, jet, vkSsiEvalPoly2JetRef, ev] at hfvNe' ⊢
            simp only [hfvNe', ↓reduceIte]; exact hVxBv
          · dsimp only [Arg.val, jet, vkSsiEvalPoly2JetRef, ev] at hfvNe' ⊢
            simp only [hfvNe', ↓reduceIte]; rfl
          · dsimp only [Arg.val, jet, vkSsiEvalPoly2JetRef, ev, f0] at hfvsNe' ⊢
            simp only [hfvsNe', ne_eq, not_false_eq_true, ↓reduceIte]
            by_cases hfs0 : vkAlgIntSign (ev 0 0) = 0 <;>
              simp only [ev, hfs0, ↓reduceIte] <;> decide
          · intro _
            dsimp only [jet, vkSsiEvalPoly2JetRef, ev] at hfvNe' ⊢
            simp only [hfvNe', ↓reduceIte]
            dsimp only [g, fv, fu, ev] at hVxB hVyB hMonoBnd
            unfold vkSsiTanOk vkSsiMaxTan
            exact ⟨by omega, vkSsi_jet_tan_mul_ok hVyB hMonoBnd⟩
        · intro Jvx0 hJvx0
          obtain ⟨_, hAr15⟩ := vkSsiArenaLimbsAt_open
            (fperm% h15 : (VkSsiArenaLimbsAt arenaPtr limbsPtr tmpPtr s15 ⋆ _) m15)
          obtain ⟨hLdLim15, _, _, _⟩ :=
            vkSsiArenaHdr_loads (fperm% hAr15 : (array64 arenaPtr _ ⋆ _) m15)
          apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz
          · intro _
            have hLen15 : s15.len ≤ vkAlgMaxCount := by have := hw15.1; have := hw15.2.1; omega
            apply vkSsi_wp_load64 hLdLim15
            apply vkSsi_wp_tmp_addr (idx := 2) (by decide); apply vkSsi_wp_load64 hRo2.2.2.2.2.1
            apply vkSsi_wp_tmp_addr (idx := 1) (by decide); apply vkSsi_wp_load64 hRo1.2.2.2.2.1
            apply vkSsi_wp_jet_k0_loop hw15 hLen15 hIn2_15 hIn1_15 hRo2.2.1 hRo1.2.1 (fperm% h15)
            intro k0Bv hk2Le hk1Le hk0Z
            have hRxEq := vkSsi_jet_len_sub_eq hRo2.2.1 hk2Le
            have hRyEq := vkSsi_jet_len_sub_eq hRo1.2.1 hk1Le
            apply vkSsi_wp_sub64; apply vkSsi_wp_sub64; apply vkSsi_wp_sub64
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail6
            intro hRxOk
            have hRxBnd : 1 ≤ n2.len - k0Bv.toNat ∧ n2.len - k0Bv.toNat ≤ 2 := by
              simp only [CmpOp.evalBits, Arg.val] at hRxOk; rw [hRxEq] at hRxOk
              exact vkSsi_jet_r_bounds (by have := hRo2.2.1; omega) hRxOk
            apply vkSsi_wp_sub64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail6
            intro hRyOk
            have hRyBnd : 1 ≤ n1.len - k0Bv.toNat ∧ n1.len - k0Bv.toNat ≤ 2 := by
              simp only [CmpOp.evalBits, Arg.val] at hRyOk; rw [hRyEq] at hRyOk
              exact vkSsi_jet_r_bounds (by have := hRo1.2.1; omega) hRyOk
            have hBxN := vkSsi_jet_off_add_toNat (off := n2.off) (kBv := k0Bv)
              (by have := hIn2_15.1; omega) hLen15
            have hByN := vkSsi_jet_off_add_toNat (off := n1.off) (kBv := k0Bv)
              (by have := hIn1_15.1; omega) hLen15
            have hStripX := vkSsi_jet_strip_natAbs hIn2_15.2 hk2Le
              (fun j hj => (hk0Z j hj).1) hRxBnd
            have hStripY := vkSsi_jet_strip_natAbs hIn1_15.2 hk1Le
              (fun j hj => (hk0Z j hj).2) hRyBnd
            rw [hV2_15] at hStripX; rw [hV1_15] at hStripY
            apply vkSsi_wp_add64; apply vkSsi_wp_add64
            apply vkSsi_wp_jet_lim_hi hw15 hLen15 hIn2_15 hRo2.2.1 hRxEq rfl (fperm% h15)
            apply vkSsi_wp_jet_lim_hi hw15 hLen15 hIn1_15 hRo1.2.1 hRyEq rfl (fperm% h15)
            apply vkSsi_wp_shl64
            apply vkSsi_wp_jet_load_lim_idx
              (by dsimp only [Arg.val]; rw [hBxN]; have := hIn2_15.1; omega) hw15 (fperm% h15)
            apply vkSsi_wp_or64; apply vkSsi_wp_shl64
            apply vkSsi_wp_jet_load_lim_idx
              (by dsimp only [Arg.val]; rw [hByN]; have := hIn1_15.1; omega) hw15 (fperm% h15)
            apply vkSsi_wp_or64; apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail6
            intro hVxNe0
            simp only [CmpOp.evalBits, Arg.val] at hVxNe0
            have hvxNe := of_decide_eq_false hVxNe0
            apply vkSsi_wp_cmp64; apply vkSsi_wp_jnz; · intro _; exact hFail6
            intro _
            dsimp only [Arg.val] at hvxNe ⊢; rw [hBxN] at hvxNe; rw [hBxN, hByN]
            have hVxNat := vkSsi_jet_shl32_or hStripX.2.1 hStripX.1
            have hVyNat := vkSsi_jet_shl32_or hStripY.2.1 hStripY.1
            dsimp only at hStripX hStripY
            rw [← hVxNat] at hStripX; rw [← hVyNat] at hStripY
            have hSh32 : (32 : BitVec 64).toNat % 64 = 32 := by decide
            rw [hSh32] at hvxNe ⊢
            exact vkSsi_wp_jet_gcd_core (k := fun a b => Expr.jump Jvx0 (Arg.var a, Arg.var b, ()))
              hvxNe hStripX.2.2 hStripY.2.2 hFail6 fun vx1 vy1 hv1 hv2 hb1 hb2 =>
                hJvx0 _ m15 ⟨rfl, hv1, hv2, hb1, hb2⟩
          · intro hLy0
            have hly0 : n1.len = 0 := by
              simp only [CmpOp.evalBits, Arg.val] at hLy0
              have h := congrArg BitVec.toNat (Classical.byContradiction (of_decide_eq_false hLy0))
              rwa [vkSsi_bv64_ofNat_toNat hRo1.2.1, show (0 : BitVec 64).toNat = 0 from rfl] at h
            have hfu0 : fu = 0 := by
              rw [← hV1_15, vkSsiNumVal_zero_of_len_zero _ _ hly0]
            have hfvPos : 0 < fv.natAbs := Int.natAbs_pos.mpr hfvNe
            apply vkSsi_wp_jump
            exact hJvx0 _ m15 ⟨rfl,
              by dsimp only [g]; rw [hfu0, Int.natAbs_zero, Nat.gcd_zero_right,
                   Nat.div_self hfvPos]; rfl,
              by dsimp only [g]; rw [hfu0, Int.natAbs_zero, Nat.zero_div]; rfl,
              by unfold vkSsiMaxTan; decide, by unfold vkSsiMaxTan; decide⟩
      · intro hFvsEq0
        have hfv0 : fv = 0 := by
          simp only [CmpOp.evalBits, Arg.val, hV2_6] at hFvsEq0
          have h := Classical.byContradiction (of_decide_eq_false hFvsEq0)
          have hs0 : vkAlgIntSign fv = 0 := by
            have h' := congrArg BitVec.toInt h
            have hsb : -1 ≤ vkAlgIntSign fv ∧ vkAlgIntSign fv ≤ 1 := by
              unfold vkAlgIntSign; split <;> (try split) <;> omega
            rw [vkSsi_jet_ofInt_toInt ⟨by omega, by omega⟩,
              show (0 : BitVec 64).toInt = 0 by decide] at h'; exact h'
          unfold vkAlgIntSign at hs0
          split at hs0
          · omega
          · split at hs0 <;> omega
        have hfv0' : vkSsiEvalDerivHomInt poly lenU lenV pt.uNum (pt.uDen : Int)
            pt.vNum (pt.vDen : Int) 0 1 = 0 := hfv0
        apply vkSsi_wp_jump
        refine hJreg _ m15 ⟨rfl, ?_, ?_, ?_, fun h => absurd hfv0 h⟩
        · dsimp only [jet, vkSsiEvalPoly2JetRef]; simp only [hfv0', ↓reduceIte]; rfl
        · dsimp only [jet, vkSsiEvalPoly2JetRef]; simp only [hfv0', ↓reduceIte]; rfl
        · dsimp only [jet, vkSsiEvalPoly2JetRef]
          have hSgn0 : vkAlgIntSign (vkSsiEvalDerivHomInt poly lenU lenV pt.uNum
              (pt.uDen : Int) pt.vNum (pt.vDen : Int) 0 1) = 0 := by
            rw [hfv0']; rfl
          simp only [hSgn0, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
          rfl

#assert_std3 brep_vkssi_eval_poly2_jet_wp

end LeanQbe.T.Examples.BRep.Proofs
