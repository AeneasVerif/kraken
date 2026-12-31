/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBufHelpers
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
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

/-!
# Helper Combinators & Derivative Axis WPs for Layer-3 Bivariate Base
  (`BRep/Proofs/VKernelAlgBivBaseHelpers.lean`)

Split from `VKernelAlgBivBaseWp.lean` to keep every module well below the 2,500 LOC ceiling.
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
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Bivariate Read-Only, Arithmetic, & Call-Combinator Helpers -/

public theorem vk_poly2Ro_elem_at {fPtr cPtr : BitVec 64} {lenU lenV strideU idx : Nat}
    {grid : List VkAlgNumModel} {mR m mF : Mem 64} {P1 P2 : Mem 64 → Prop}
    (hIdx : idx < grid.length) (hFRoR : VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR)
    (hm1 : (P1 ⋆ Eq mR) m) (hLdC : loadVal m i64 fPtr = some cPtr)
    (hmF : (P2 ⋆ Eq mR) mF) :
    VkAlgNumRoAt (cPtr + BitVec.ofNat 64 (32 * idx)) (grid[idx]'hIdx) mF := by
  have hFF := vkAlgPoly2RoAt_lift hmF hFRoR
  rcases hFF with ⟨cPtrF, _, _, _, _, hLdCF, _, _, _, _, hArrF⟩
  have hEqC : cPtrF = cPtr := by
    rcases hFRoR with ⟨c0, _, _, _, _, l0, _⟩
    have h1 := loadVal_frame (fperm% hm1 : (Eq mR ⋆ _) m) l0
    have h2 := loadVal_frame (fperm% hmF : (Eq mR ⋆ _) mF) l0
    rw [hLdC] at h1; cases h1; rw [hLdCF] at h2; cases h2; rfl
  rw [← hEqC]; exact hArrF idx hIdx

public theorem vk_bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem vk_bv64_mul_toNat {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

public theorem vk_biv_idx_toNat {j i : BitVec 64} {su : Nat}
    (hj : j.toNat ≤ 13) (hsu : su ≤ 13) (hi : i.toNat ≤ 13) :
    (j * BitVec.ofNat 64 su + i).toNat = j.toNat * su + i.toNat := by
  have hSu64 := vkAlg_bv64_ofNat_toNat (n := su) (by omega)
  have hJLe : j.toNat * su ≤ 169 := by
    have := Nat.mul_le_mul hj hsu; omega
  have hM : (j * BitVec.ofNat 64 su).toNat = j.toNat * su := by
    rw [vk_bv64_mul_toNat (by rw [hSu64]; omega), hSu64]
  rw [vk_bv64_add_toNat (by rw [hM]; omega), hM]

public theorem vk_poly1_nil_pack {outPtr outCPtr oldOutLen outPad : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ F) m) :
    storeOk m i64 (outPtr + 8#64) ∧
    (VkAlgPoly1BufAt outPtr outCPtr outCap st [] ⋆ F) (storeMem m i64 (outPtr + 8#64) 0#64) := by
  obtain ⟨okL0, hmL0⟩ := store_array64 0#64 (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at okL0 hmL0
  have hNilM : (VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * 0)) (4 * (outCap - 0)) ⋆
      array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 outCap, outPad] ⋆ F)
      (storeMem m i64 (outPtr + 8#64) 0#64) := by
    rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
    exact fperm% hmL0
  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0)
    hOutCapLe (Nat.le_refl 0) (Nat.zero_le _) (fun _ h => by simp at h)
    (fun h => by omega) (fperm% hNilM)
  exact ⟨okL0, hPack⟩

public theorem vk_call_bi_mul_chk {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : _}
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
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) kOk) m := by
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok h1
      exact hOk st' res m' hWf' hExt' hInRes hVal hm'

public theorem vk_bb_call_bi_add_chk {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : _}
    (hInA : VkAlgNumInArena st a) (hInB : VkAlgNumInArena st b)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a + vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 0#64, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) kOk) m := by
  apply wp_call_of_spec; apply hAdd
  dsimp only [vals, Arg.val, brepVkAlgBiAddSubSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have h5 := vkAlg_bv64_rc5_of_15 hRc (by assumption : rc ≠ 1#64)
      rw [h5]; exact hErr st' m' hWf' hExt' (h1Err h5)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨res, hInRes, hVal, hm'⟩ := h1Ok h1
      simp only [show ((0#64 : BitVec 64).toNat % 2 = 1) = False by decide, ↓reduceIte] at hVal
      exact hOk st' res m' hWf' hExt' hInRes hVal hm'

/-! ## 2. Function 17: `brep_vkalg_poly2_lc_v_wp` -/

public theorem vk_bb_grid_getLastD (limbs : List Nat) (lu lv su : Nat)
    (grid : List VkAlgNumModel) (hlv : 0 < lv) :
    (vkAlgGridToPoly2 limbs lu lv su grid).getLastD [] =
      (List.range lu).map fun i => vkAlgNumVal limbs (grid.getD ((lv - 1) * su + i) default) := by
  unfold vkAlgGridToPoly2
  have hne : ((List.range lv).map fun j => (List.range lu).map fun i =>
      vkAlgNumVal limbs (grid.getD (j * su + i) default)) ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem]
  simp

public theorem vk_bb_lc_v_zero (limbs : List Nat) (lu lv su : Nat) (grid : List VkAlgNumModel)
    (h : lv = 0 ∨ lu = 0) :
    vkAlgPoly2LcV (vkAlgGridToPoly2 limbs lu lv su grid) = [] := by
  unfold vkAlgPoly2LcV
  rcases h with rfl | rfl
  · rfl
  · by_cases hlv : lv = 0
    · subst hlv; rfl
    · rw [vk_bb_grid_getLastD _ _ _ _ _ (Nat.pos_of_ne_zero hlv)]; rfl

public theorem vk_bb_norm_take_of_len {st : VkAlgArenaState} {done : List VkAlgNumModel}
    {l : Nat} (hLLe : l ≤ done.length) (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n)
    (hTop : (hl : 0 < l) → 0 < (done[l - 1]'(by omega)).len)
    (hTail : ∀ k, l ≤ k → (hk : k < done.length) → (done[k]'hk).len = 0) :
    (done.take l).map (vkAlgNumVal st.limbs) =
      vkAlgPoly1Norm (done.map (vkAlgNumVal st.limbs)) := by
  rw [List.map_take]
  apply vkAlgPoly1Norm_take_trailing (by simp [hLLe])
  · by_cases hl0 : l = 0
    · exact Or.inl hl0
    · right
      have hlt : l - 1 < done.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
        List.getElem_map]
      intro hz
      have h0 := (vkAlgNumVal_eq_zero_iff (hDoneIn _ (List.getElem_mem hlt)).2).mp hz
      have hp := hTop (by omega); omega
  · intro k hk1 hk2
    have hk : k < done.length := by simpa using hk2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk]), Option.getD_some,
      List.getElem_map]
    exact (vkAlgNumVal_eq_zero_iff (hDoneIn _ (List.getElem_mem hk)).2).mpr (hTail k hk1 hk)

public theorem vk_bb_trim_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outPtr outCPtr : BitVec 64} {n0 : Nat} {done : List VkAlgNumModel}
    {F : Mem 64 → Prop} {ml : Mem 64} {hc1 hc2 : Ty.bool = Ty.bool}
    (hN0Le : n0 ≤ 13) (hDoneFull : done.length = n0)
    (hLdOCL : loadVal ml i64 outPtr = some outCPtr)
    (hmArr : (VkAlgNumArrayAt outCPtr done ⋆ F) ml)
    (hCont : ∀ (l : Nat) (hLLe : l ≤ done.length),
      ((hl : 0 < l) → 0 < (done[l - 1]'(by omega)).len) →
      (∀ k, l ≤ k → (hk : k < done.length) → (done[k]'hk).len = 0) →
      wp Γ Q X (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 8#64)) fun p8 =>
        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 l)) (Arg.var p8.fst)
          (Expr.ret (Arg.imm 1#64, ()))) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pl =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 8#64)) fun p8 =>
              Expr.store (t := i64) (Arg.var pl.fst) (Arg.var p8.fst)
                (Expr.ret (Arg.imm 1#64, ()))) Blocks.nil)
            (fun Jt =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc1) (Arg.var pl.fst) (Arg.imm 0#64))
                fun c1 => Expr.jnz (Arg.var c1.fst)
                (Expr.load i64 (Arg.var outPtr) fun c =>
                 Expr.let_ (op2 (OpCode.sub i64) (Arg.var pl.fst) (Arg.imm 1#64)) fun lm1 =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var lm1.fst) (Arg.imm 32#64)) fun off =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var c) (Arg.var off.fst)) fun ptr =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var ptr.fst) (Arg.imm 8#64)) fun p8 =>
                 Expr.load i64 (Arg.var p8.fst) fun elen =>
                 Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var elen) (Arg.imm 0#64))
                   fun c2 => Expr.jnz (Arg.var c2.fst)
                   (Expr.let_ (op2 (OpCode.sub i64) (Arg.var pl.fst) (Arg.imm 1#64)) fun lm2 =>
                    Expr.jump Js.fst (Arg.var lm2.fst, ()))
                   (Expr.jump Jt.fst ()))
                (Expr.jump Jt.fst ()))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 n0), ()))) ml := by
  have hN064 := vkAlg_bv64_ofNat_toNat (n := n0) (by omega)
  have hmArrH : VkAlgHide _ := ⟨hmArr⟩; clear hmArr
  floop_inv
    (inv := fun (l, ()) mlT =>
      ml = mlT ∧ l.toNat ≤ done.length ∧
      VkAlgHide (∀ k, l.toNat ≤ k → (hk : k < done.length) → (done[k]'hk).len = 0))
    (μ := fun (l, ()) => l.toNat)
  · fjump; exact ⟨rfl, by rw [hN064]; omega, ⟨fun _ hk1 hk2 => by rw [hN064] at hk1; omega⟩⟩
  · rename_i ihT hLLe hTail
    apply wp_join_group (ts := []) (P := fun () mF =>
      ml = mF ∧ ((hl : 0 < l.toNat) → 0 < (done[l.toNat - 1]'(by omega)).len))
    · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩
      have hLBv : l = BitVec.ofNat 64 l.toNat :=
        BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
      rw [hLBv]; exact hCont l.toNat hLLe hTop hTail.val
    intro Jt hJt
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hLPos : 0 < l.toNat := by have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
        have hLm1 : (l - 1#64).toNat = l.toNat - 1 := vkAlg_bv64_sub1_toNat hLPos
        have hDoneRo := vkAlgNumArrayAt_to_ro (by omega) hmArrH.val
        have hElRo := hDoneRo.2 (l.toNat - 1) (by omega)
        have hLdElLen : loadVal ml i64 (outCPtr + (l - 1#64) * 32#64 + 8#64) =
            some (BitVec.ofNat 64 (done[l.toNat - 1]'(by omega)).len) := by
          rw [show (32#64 : BitVec 64) = 32 from rfl, vkAlg_bv64_mul32, hLm1]
          exact hElRo.2.2.2.2.2.1
        apply vkAlg_wp_load64 hLdOCL; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdElLen; sym =>
          fsteps_nogrp
          · ftactic => rw [hLm1]; omega
          · ftactic =>
            have hEl0 : (done[l.toNat - 1]'(by omega)).len = 0 :=
              vkAlg_bv64_eq0_nat hElRo.2.1 (by assumption)
            refine ⟨rfl, by rw [hLm1]; omega, ⟨fun k hk1 hk2 => ?_⟩⟩
            rw [hLm1] at hk1
            by_cases hke : k = l.toNat - 1
            · subst hke; exact hEl0
            · exact hTail.val k (by omega) hk2
          · ftactic => exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos
              (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
      · ftactic =>
        have hL0 : l.toNat = 0 := by have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
        exact ⟨rfl, fun hp => by omega⟩


/-! ## 3. Function 18: `brep_vkalg_poly2_deriv_uv_wp` -/

public theorem vk_poly2_zero_pack {outPtr outCPtr oldLu oldLv : BitVec 64} {outSu : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hSuLe : outSu ≤ vkAlgMaxBivLen)
    (hm : (array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ F) m) :
    let m1 := storeMem m i64 (outPtr + 8#64) 0#64
    let m2 := storeMem m1 i64 (outPtr + 16#64) 0#64
    storeOk m i64 (outPtr + 8#64) ∧ storeOk m1 i64 (outPtr + 16#64) ∧
    (VkAlgPoly2BufGridAt outPtr outCPtr outSu st 0 0 [] ⋆ F) m2 := by
  obtain ⟨o1, hm1⟩ := store_array64 0#64 (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm1
  obtain ⟨o2, hm2⟩ := store_array64 0#64 (i := 2) (by simp) hm1
  simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
  have hB : ((array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 0,
      BitVec.ofNat 64 outSu] ⋆ VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (0 * outSu)))
        (4 * ((vkAlgMaxBivLen - 0) * outSu))) ⋆ F)
      (storeMem (storeMem m i64 (outPtr + 8#64) 0#64) i64 (outPtr + 16#64) 0#64) := by
    simp only [Nat.zero_mul, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, vkAlgNumArrayAt_nil,
      sep_emp]
    exact fperm% hm2
  obtain ⟨mL, mRest, hu, hdj, hL, hRest⟩ := sep_iff.mp hB
  exact ⟨o1, o2, sep_iff.mpr ⟨mL, mRest, hu, hdj,
    ⟨Nat.zero_le _, hSuLe, Nat.zero_le _, by simp, fun _ _ h => by omega, hL⟩, hRest⟩⟩

public theorem vk_poly2_buf_pack {outPtr outCPtr oldLu oldLv : BitVec 64}
    {outSu maxU maxV : Nat} {st : VkAlgArenaState} {grid : List VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hMuLe : maxU ≤ outSu) (hSuLe : outSu ≤ vkAlgMaxBivLen) (hMvLe : maxV ≤ vkAlgMaxBivLen)
    (hGLen : grid.length = vkAlgMaxBivLen * outSu)
    (hIn : VkAlgPoly2GridInArena st maxU maxV outSu grid)
    (hm : (array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgNumArrayAt outCPtr grid ⋆ F) m) :
    let m1 := storeMem m i64 (outPtr + 8#64) (BitVec.ofNat 64 maxU)
    let m2 := storeMem m1 i64 (outPtr + 16#64) (BitVec.ofNat 64 maxV)
    storeOk m i64 (outPtr + 8#64) ∧ storeOk m1 i64 (outPtr + 16#64) ∧
    (VkAlgPoly2BufGridAt outPtr outCPtr outSu st maxU maxV (grid.take (maxV * outSu)) ⋆ F) m2 := by
  obtain ⟨o1, hm1⟩ := store_array64 (BitVec.ofNat 64 maxU) (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm1
  obtain ⟨o2, hm2⟩ := store_array64 (BitVec.ofNat 64 maxV) (i := 2) (by simp) hm1
  simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
  have hMulLe : maxV * outSu ≤ grid.length := by
    rw [hGLen]; exact Nat.mul_le_mul_right outSu hMvLe
  have hSp := vkAlgNumArrayAt_split_take (k := maxV * outSu) hMulLe
    (fperm% hm2 : (VkAlgNumArrayAt outCPtr grid ⋆ _) _)
  rw [hGLen, ← Nat.sub_mul] at hSp
  have hB : ((array64 outPtr [outCPtr, BitVec.ofNat 64 maxU, BitVec.ofNat 64 maxV,
      BitVec.ofNat 64 outSu] ⋆ VkAlgNumArrayAt outCPtr (grid.take (maxV * outSu)) ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (maxV * outSu)))
        (4 * ((vkAlgMaxBivLen - maxV) * outSu))) ⋆ F)
      (storeMem (storeMem m i64 (outPtr + 8#64) (BitVec.ofNat 64 maxU))
        i64 (outPtr + 16#64) (BitVec.ofNat 64 maxV)) := fperm% hSp
  obtain ⟨mL, mRest, hu, hdj, hL, hRest⟩ := sep_iff.mp hB
  refine ⟨o1, o2, sep_iff.mpr ⟨mL, mRest, hu, hdj,
    ⟨hMuLe, hSuLe, hMvLe, by simp [hMulLe], ?_, hL⟩, hRest⟩⟩
  intro j i hj hi hIdx
  have hIdxG : j * outSu + i < grid.length := by
    have h1 : (j + 1) * outSu ≤ maxV * outSu := Nat.mul_le_mul_right outSu (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simpa [List.getElem_take] using hIn j i hj hi hIdxG

public theorem vk_poly2_err_from_grid {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldLu oldLv :
    BitVec 64} {outSu : Nat} {stE : VkAlgArenaState} {grid : List VkAlgNumModel}
    {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR) (hSuLe : outSu ≤ vkAlgMaxBivLen)
    (hGLen : grid.length = vkAlgMaxBivLen * outSu)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgNumArrayAt outCPtr grid ⋆ Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) mE := by
  have h12 := vkAlg_prefix12_close_limbs (fperm% hm)
  have hW := vkAlgNumArrayAt_to_wordSlots_sep
    (fperm% h12 : (VkAlgNumArrayAt outCPtr grid ⋆ _) mE)
  rw [hGLen] at hW
  have hB : ((array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu))) ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆ Eq mR)) mE := fperm% hW
  obtain ⟨mL, mRest, hu, hdj, hL, hRest⟩ := sep_iff.mp hB
  have hS : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆ Eq mR)) mE :=
    sep_iff.mpr ⟨mL, mRest, hu, hdj, ⟨hSuLe, oldLu, oldLv, hL⟩, hRest⟩
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hS : (_ ⋆ Eq mR) mE))

public theorem vk_poly2_err_from_split {arenaPtr limbsPtr tmpPtr outPtr outCPtr oldLu oldLv :
    BitVec 64} {outSu idx : Nat} {stE : VkAlgArenaState} {grid : List VkAlgNumModel}
    {R : Mem 64 → Prop} {mR mE : Mem 64} (hRm : R mR) (hSuLe : outSu ≤ vkAlgMaxBivLen)
    (hGLen : grid.length = vkAlgMaxBivLen * outSu) (hIdx : idx < grid.length)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * idx)) ⋆
      VkAlgNumArrayAt outCPtr (grid.take idx) ⋆
      VkAlgNumArrayAt (outCPtr + BitVec.ofNat 64 (32 * (idx + 1))) (grid.drop (idx + 1)) ⋆
      Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
     VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) mE := by
  have hmW : (VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * idx)) (4 * 1) ⋆
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stE ⋆ VkAlgWordSlots tmpPtr 16 ⋆
       VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
       VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
       VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
       array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
       VkAlgNumArrayAt outCPtr (grid.take idx) ⋆
       VkAlgNumArrayAt (outCPtr + BitVec.ofNat 64 (32 * (idx + 1))) (grid.drop (idx + 1)) ⋆
       Eq mR)) mE := by
    change (VkAlgNumSlot (outCPtr + BitVec.ofNat 64 (32 * idx)) ⋆ _) mE
    exact fperm% hm
  obtain ⟨xs, hXsLen, hmXs⟩ := vkAlgWordSlots_to_numArray (n := 1) hmW
  match xs, hXsLen with
  | [x0], _ =>
    have hAt := sep_mono (P' := VkAlgNumAt (outCPtr + BitVec.ofNat 64 (32 * idx)) x0)
      (fun _ ⟨hbd, hArr⟩ => by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hArr
        have h0 := hbd x0 (by simp)
        exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, hArr⟩) hmXs
    have hJ := vkAlgNumArrayAt_join_elem hIdx x0 (fperm% hAt)
    exact vk_poly2_err_from_grid hRm hSuLe (by rw [List.length_set, hGLen]) (fperm% hJ)

public theorem vk_deriv_store_val_t4 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {v : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hvPos : 0 < v) (hvLt : v < 2 ^ 32)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      VkAlgNumSlot (tmpPtr + 128#64) ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len v, st.len + 1, st.cap⟩
    let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64))
      (BitVec.ofNat 64 v)
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let m3 := storeMem m2 i64 (tmpPtr + 128#64) (BitVec.ofNat 64 st.len)
    let m4 := storeMem m3 i64 (tmpPtr + 128#64 + 8#64) 1#64
    let m5 := storeMem m4 i64 (tmpPtr + 128#64 + 16#64) 0#64
    let m6 := storeMem m5 i64 (tmpPtr + 128#64 + 24#64) 0#64
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rv ∧ vkAlgNumVal st1.limbs rv = (v : Int) ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 (tmpPtr + 128#64) ∧
    storeOk m3 i64 (tmpPtr + 128#64 + 8#64) ∧ storeOk m4 i64 (tmpPtr + 128#64 + 16#64) ∧
    storeOk m5 i64 (tmpPtr + 128#64 + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
     VkAlgNumAt (tmpPtr + 128#64) rv ⋆ F) m6 := by
  have hLen := hWf.1; have hCap := hWf.2.1; have hM : vkAlgMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨hWf1, hExt1, hInV, hAdd1, okL, okLen, hm2⟩ :=
    vkAlg_arena_store1_steps hWf hFit hvPos hvLt
      (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨ot0, ot1, ot2, ot3, hm6⟩ := vkAlgNumSlot_store ⟨st.len, 1, 0, 0⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    (fperm% hm2 : (VkAlgNumSlot (tmpPtr + 128#64) ⋆ _) _)
  exact ⟨hWf1, hExt1, hInV, vkAlg_arena_store1_val hWf hFit hvPos hvLt,
    hAdd1, okL, okLen, ot0, ot1, ot2, ot3, fperm% hm6⟩

@[expose] public def VkBbScanInv (outSu maxU maxV js is_ mu mv : Nat)
    (g : List VkAlgNumModel) : Prop :=
  (mu = 0 ↔ mv = 0) ∧
  (∀ j i, j < maxV → i < maxU → (j < js ∨ (j = js ∧ i < is_)) →
    (hIdx : j * outSu + i < g.length) → (g[j * outSu + i]'hIdx).len ≠ 0 →
    i < mu ∧ j < mv) ∧
  (mv = 0 ∨ (0 < mv ∧ ∃ i, i < maxU ∧ ∃ hIdx : (mv - 1) * outSu + i < g.length,
    (g[(mv - 1) * outSu + i]'hIdx).len ≠ 0))

public theorem vk_bb_scan_init (outSu maxU maxV : Nat) (g : List VkAlgNumModel) :
    VkBbScanInv outSu maxU maxV 0 0 0 0 g :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ h => by omega, Or.inl rfl⟩

public theorem vk_bb_scan_next_row {outSu maxU maxV js mu mv : Nat} {g : List VkAlgNumModel}
    (h : VkBbScanInv outSu maxU maxV js maxU mu mv g) :
    VkBbScanInv outSu maxU maxV (js + 1) 0 mu mv g :=
  ⟨h.1, fun j i hj hi hlt => h.2.1 j i hj hi (by omega), h.2.2⟩

public theorem vk_bb_deriv_zero_eq {tgt : VkAlgPoly2}
    (h0 : ∀ j i, (tgt.getD j []).getD i 0 = 0) :
    vkAlgPoly2Eq (vkAlgGridToPoly2 [] 0 0 0 []) tgt ∧ (vkAlgPoly2TrimV tgt).length = 0 :=
  ⟨fun j i => by rw [vkAlgGridToPoly2_getD, h0]; simp,
   vkAlgPoly2TrimV_length_eq (fun j i _ => h0 j i) (Or.inl rfl)⟩

public theorem vk_bb_deriv_finish {st' : VkAlgArenaState} {outSu maxU maxV mu mv : Nat}
    {g : List VkAlgNumModel} {tgt : VkAlgPoly2}
    (hMuLim : maxU ≤ outSu) (hMvLim : maxV ≤ vkAlgMaxBivLen)
    (hMuLe : mu ≤ maxU) (hMvLe : mv ≤ maxV) (hGLen : g.length = vkAlgMaxBivLen * outSu)
    (hGIn : VkAlgPoly2GridInArena st' maxU maxV outSu g)
    (hScan : VkBbScanInv outSu maxU maxV maxV 0 mu mv g)
    (hVal : ∀ j i, j < maxV → i < maxU →
      (tgt.getD j []).getD i 0 = vkAlgNumVal st'.limbs (g.getD (j * outSu + i) default))
    (hOut : ∀ j i, ¬ (j < maxV ∧ i < maxU) → (tgt.getD j []).getD i 0 = 0) :
    (mu = 0 ↔ mv = 0) ∧
    vkAlgPoly2Eq (vkAlgGridToPoly2 st'.limbs mu mv outSu (g.take (mv * outSu))) tgt ∧
    mv = (vkAlgPoly2TrimV tgt).length := by
  have hIdxG : ∀ j i, j < maxV → i < maxU → j * outSu + i < g.length := fun j i hj hi => by
    have h1 : (j + 1) * outSu ≤ vkAlgMaxBivLen * outSu := Nat.mul_le_mul_right outSu (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hEq : vkAlgPoly2Eq (vkAlgGridToPoly2 st'.limbs mu mv outSu (g.take (mv * outSu))) tgt := by
    intro j i; rw [vkAlgGridToPoly2_getD]
    by_cases hji : j < mv ∧ i < mu
    · simp only [hji.1, hji.2, and_self, ↓reduceIte]
      have htk : j * outSu + i < mv * outSu := by
        have h1 : (j + 1) * outSu ≤ mv * outSu := Nat.mul_le_mul_right outSu (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [hVal j i (by omega) (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt htk, ← List.getD_eq_getElem?_getD]
    · simp only [hji, ↓reduceIte]
      by_cases hlim : j < maxV ∧ i < maxU
      · rw [hVal j i hlim.1 hlim.2]
        have hIdx := hIdxG j i hlim.1 hlim.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some]
        have hlen0 : (g[j * outSu + i]'hIdx).len = 0 := by
          by_cases h0 : (g[j * outSu + i]'hIdx).len = 0
          · exact h0
          · exact absurd ⟨(hScan.2.1 j i hlim.1 hlim.2 (Or.inl hlim.1) hIdx h0).2,
              (hScan.2.1 j i hlim.1 hlim.2 (Or.inl hlim.1) hIdx h0).1⟩ hji
        exact ((vkAlgNumVal_eq_zero_iff (hGIn j i hlim.1 hlim.2 hIdx).2).mpr hlen0).symm
      · exact (hOut j i hlim).symm
  refine ⟨hScan.1, hEq, (vkAlgPoly2TrimV_length_eq ?_ ?_).symm⟩
  · intro j i hj; rw [← hEq j i, vkAlgGridToPoly2_getD]; simp [show ¬ (j < mv) by omega]
  · rcases hScan.2.2 with rfl | ⟨hmvPos, i, hi, hIdx, hne⟩
    · exact Or.inl rfl
    · right; refine ⟨i, ?_⟩
      rw [hVal (mv - 1) i (by omega) hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hIdx, Option.getD_some]
      intro hz
      exact hne ((vkAlgNumVal_eq_zero_iff (hGIn (mv - 1) i (by omega) hi hIdx).2).mp hz)

public theorem vk_deriv_scan_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {outPtr outCPtr : BitVec 64} {outSu maxULim maxVLim : Nat}
    {grid : List VkAlgNumModel} {jBv iBv mu mv : BitVec 64} {ml : Mem 64}
    {F : Mem 64 → Prop} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    {hc1 hc2 hc3 : _}
    (hGLen : grid.length = vkAlgMaxBivLen * outSu)
    (hSuLe : outSu ≤ vkAlgMaxBivLen) (hMuLim : maxULim ≤ outSu) (hMvLim : maxVLim ≤ vkAlgMaxBivLen)
    (hJLt : jBv.toNat < maxVLim) (hILt : iBv.toNat < maxULim)
    (hMuLe : mu.toNat ≤ maxULim) (hMvLe : mv.toNat ≤ maxVLim)
    (hScan : VkBbScanInv outSu maxULim maxVLim jBv.toNat iBv.toNat mu.toNat mv.toNat grid)
    (hLdOC : loadVal ml i64 outPtr = some outCPtr)
    (hLdSu : loadVal ml i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu))
    (hmG : (VkAlgNumArrayAt outCPtr grid ⋆ F) ml)
    (hCont : ∀ mu' mv' : BitVec 64, mu'.toNat ≤ maxULim → mv'.toNat ≤ maxVLim →
      VkBbScanInv outSu maxULim maxVLim jBv.toNat (iBv.toNat + 1) mu'.toNat mv'.toNat grid →
      wp Γ Q X (k (mu', mv', ())) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun _ => Blocks.cons (fun p => k p) Blocks.nil)
        (fun Js =>
          Expr.load i64 (Arg.var outPtr) fun c =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 24#64)) fun p24 =>
          Expr.load i64 (Arg.var p24.fst) fun su =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su)) fun js =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var js.fst) (Arg.var iBv)) fun idx =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var idx.fst) (Arg.imm 32#64)) fun off =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var c) (Arg.var off.fst)) fun ptr =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ptr.fst) (Arg.imm 8#64)) fun p8 =>
          Expr.load i64 (Arg.var p8.fst) fun elen =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc1) (Arg.var elen) (Arg.imm 0#64))
            fun cond =>
          Expr.jnz (Arg.var cond.fst)
            (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p1 =>
                Expr.group (sig := [[i64]])
                  (fun _ => Blocks.cons (fun p2 =>
                    Expr.jump Js.fst (Arg.var p1.fst, Arg.var p2.fst, ())) Blocks.nil)
                  (fun Js2 =>
                    Expr.let_ (op2 (OpCode.add i64) (Arg.var jBv) (Arg.imm 1#64)) fun j1 =>
                    Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc3) (Arg.var j1.fst)
                      (Arg.var mv)) fun c2 =>
                    Expr.jnz (Arg.var c2.fst)
                      (Expr.let_ (op2 (OpCode.add i64) (Arg.var jBv) (Arg.imm 1#64)) fun j1b =>
                        Expr.jump Js2.fst (Arg.var j1b.fst, ()))
                      (Expr.jump Js2.fst (Arg.var mv, ())))) Blocks.nil)
              (fun Js1 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var iBv) (Arg.imm 1#64)) fun i1 =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc2) (Arg.var i1.fst)
                  (Arg.var mu)) fun c1 =>
                Expr.jnz (Arg.var c1.fst)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var iBv) (Arg.imm 1#64)) fun i1b =>
                    Expr.jump Js1.fst (Arg.var i1b.fst, ()))
                  (Expr.jump Js1.fst (Arg.var mu, ()))))
            (Expr.jump Js.fst (Arg.var mu, Arg.var mv, ())))) ml := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hMulLe : vkAlgMaxBivLen * outSu ≤ 169 := by
    have := Nat.mul_le_mul (Nat.le_refl 13) (by omega : outSu ≤ 13); rw [hMaxB]; omega
  have hIdxLt : jBv.toNat * outSu + iBv.toNat < grid.length := by
    have h1 : (jBv.toNat + 1) * outSu ≤ vkAlgMaxBivLen * outSu :=
      Nat.mul_le_mul_right outSu (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hIdxNat := vk_biv_idx_toNat (j := jBv) (i := iBv) (su := outSu)
    (by omega) (by omega) (by omega)
  have hGRo := vkAlgNumArrayAt_to_ro (by omega) hmG
  have hElRo := hGRo.2 (jBv.toNat * outSu + iBv.toNat) hIdxLt
  have hLdEl : loadVal ml i64
      (outCPtr + (jBv * BitVec.ofNat 64 outSu + iBv) * (32 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 64 (grid[jBv.toNat * outSu + iBv.toNat]'hIdxLt).len) := by
    rw [vkAlg_bv64_mul32, hIdxNat]; exact hElRo.2.2.2.2.2.1
  have hI1 : (iBv + 1#64).toNat = iBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
  have hJ1 : (jBv + 1#64).toNat = jBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
  apply wp_join_group (ts := [i64, i64])
    (P := fun (mu', mv', ()) mF => ml = mF ∧ mu'.toNat ≤ maxULim ∧ mv'.toNat ≤ maxVLim ∧
      VkBbScanInv outSu maxULim maxVLim jBv.toNat (iBv.toNat + 1) mu'.toNat mv'.toNat grid)
  · rintro _J ⟨mu', mv', ⟨⟩⟩ mF ⟨rfl, h1, h2, h3⟩; exact hCont mu' mv' h1 h2 h3
  intro J hJ
  apply vkAlg_wp_load64 hLdOC; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdEl; sym =>
    fsteps_nogrp
    · ftactic =>
      have hElNe : (grid[jBv.toNat * outSu + iBv.toNat]'hIdxLt).len ≠ 0 := by
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        have hL64 := vkAlg_bv64_ofNat_toNat hElRo.2.1; omega
      apply wp_join_group (ts := [i64]) (P := fun (mu', ()) mF =>
        ml = mF ∧ mu'.toNat ≤ maxULim ∧ mu.toNat ≤ mu'.toNat ∧ iBv.toNat + 1 ≤ mu'.toNat)
      · rintro _J1 ⟨mu', ⟨⟩⟩ mF ⟨rfl, h1, h1Ge, h1I⟩
        apply wp_join_group (ts := [i64]) (P := fun (mv', ()) mF =>
          ml = mF ∧ mv'.toNat ≤ maxVLim ∧ mv.toNat ≤ mv'.toNat ∧ jBv.toNat + 1 ≤ mv'.toNat ∧
          (mv'.toNat = jBv.toNat + 1 ∨ mv'.toNat = mv.toNat))
        · rintro _J2 ⟨mv', ⟨⟩⟩ mF ⟨rfl, h2, h2Ge, h2J, h2Case⟩
          apply hJ (mu', mv', ()) ml
          refine ⟨rfl, h1, h2, ⟨by omega, fun j i hj hi hlt hIdx hne => ?_, ?_⟩⟩
          · rcases hlt with hlt | ⟨rfl, hilt⟩
            · have hp := hScan.2.1 j i hj hi (Or.inl hlt) hIdx hne; omega
            · by_cases hiEq : i = iBv.toNat
              · subst hiEq; omega
              · have hp := hScan.2.1 jBv.toNat i hj hi (Or.inr ⟨rfl, by omega⟩) hIdx hne; omega
          · rcases h2Case with hmvEq | hmvEq
            · right; refine ⟨by omega, iBv.toNat, hILt, ?_⟩
              rw [hmvEq, Nat.add_sub_cancel]; exact ⟨hIdxLt, hElNe⟩
            · rw [hmvEq]
              rcases hScan.2.2 with h0 | hw
              · omega
              · exact Or.inr hw
        intro J2 hJ2
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by rw [hJ1]; omega, by rw [hJ1]; omega, by rw [hJ1]; omega,
              Or.inl hJ1⟩
          · ftactic => exact ⟨rfl, hMvLe, Nat.le_refl _, by rw [← hJ1]; omega, Or.inr rfl⟩
      intro J1 hJ1
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, by rw [hI1]; omega, by rw [hI1]; omega, by rw [hI1]; omega⟩
        · ftactic => exact ⟨rfl, hMuLe, Nat.le_refl _, by rw [← hI1]; omega⟩
    · ftactic =>
      have hEl0 : (grid[jBv.toNat * outSu + iBv.toNat]'hIdxLt).len = 0 := by
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        have hL64 := vkAlg_bv64_ofNat_toNat hElRo.2.1; omega
      refine ⟨rfl, hMuLe, hMvLe, hScan.1, fun j i hj hi hlt hIdx hne => ?_, hScan.2.2⟩
      rcases hlt with hlt | ⟨rfl, hilt⟩
      · exact hScan.2.1 j i hj hi (Or.inl hlt) hIdx hne
      · by_cases hiEq : i = iBv.toNat
        · subst hiEq; exact absurd hEl0 hne
        · exact hScan.2.1 jBv.toNat i hj hi (Or.inr ⟨rfl, by omega⟩) hIdx hne

public theorem vk_bb_getD_set_ne {st1 st2 : VkAlgArenaState} {g : List VkAlgNumModel}
    {idx p : Nat} {v : VkAlgNumModel} (hWf1 : st1.Wf) (hWf2 : st2.Wf) (hExt : st1.Extends st2)
    (hp : p < g.length) (hne : p ≠ idx) (hIn : VkAlgNumInArena st1 (g[p]'hp)) :
    vkAlgNumVal st2.limbs ((g.set idx v).getD p default) =
      vkAlgNumVal st1.limbs (g.getD p default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hp),
    Option.getD_some, List.getElem_set_ne (Ne.symm hne),
    (vkAlgNumInArena_extends hWf1 hWf2 hExt hIn).2, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hp, Option.getD_some]

public theorem vk_bb_getD_set_self {limbs : List Nat} {g : List VkAlgNumModel}
    {idx : Nat} {v : VkAlgNumModel} (hi : idx < g.length) :
    vkAlgNumVal limbs ((g.set idx v).getD idx default) = vkAlgNumVal limbs v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hi),
    Option.getD_some, List.getElem_set_self]

public theorem vk_bb_deriv_open0 {arenaPtr fPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64}
    {st : VkAlgArenaState} {lenU lenV strideU outSu : Nat} {grid : List VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR) :
    ∃ (mR : Mem 64) (oldLu oldLv : BitVec 64),
      R mR ∧ st.Wf ∧ outSu ≤ vkAlgMaxBivLen ∧
      VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR ∧ VkAlgPoly2RoAt fPtr lenU lenV strideU grid m ∧
      loadVal m i64 (arenaPtr + 24#64) = some tmpPtr ∧
      loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
       VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ Eq mR) m ∧
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
       VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
       VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
       VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
       array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
       VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ Eq mR) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hFRoR := hRoR mR hRm
  have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
  obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutSuLe, oldLu, oldLv, hOutSep⟩, hRestB⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
  have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
  have hP40 := vkAlg_prefix12_open_limbs (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% hP40 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  obtain ⟨_, _, _, hLdTmp⟩ := vkAlg_arena_hdr_loads (fperm% hmAr0 : (array64 arenaPtr _ ⋆ _) m)
  have hLdOutSu : loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m)
  exact ⟨mR, oldLu, oldLv, hRm, hWf, hOutSuLe, hFRoR, hFRo, hLdTmp, hLdOutSu, hmOpen0, fperm% hP40⟩

public theorem vk_deriv_axis0_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr fPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64}
    {st : VkAlgArenaState} {lenU lenV strideU outSu : Nat}
    {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAP : arenaPtr ≠ 0#64) (hFP : fPtr ≠ 0#64) (hOP : outPtr ≠ 0#64)
    (hGridIn : VkAlgPoly2GridInArena st lenU lenV strideU grid)
    (hm0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ (lu' lv' : Nat) (grid' : List VkAlgNumModel),
        (0#64 = 0#64 ∨ 0#64 = 1#64) ∧ (lu' = 0 ↔ lv' = 0) ∧
        let fP := vkAlgGridToPoly2 st.limbs lenU lenV strideU grid
        let dfP := vkAlgGridToPoly2 st'.limbs lu' lv' outSu grid'
        (0#64 = 0#64 → vkAlgPoly2Eq dfP (vkAlgPoly2DerivU fP) ∧
          lv' = (vkAlgPoly2TrimV (vkAlgPoly2DerivU fP)).length) ∧
        (0#64 = 1#64 → vkAlgPoly2Eq dfP (vkAlgPoly2DerivV fP) ∧
          lv' = (vkAlgPoly2TrimV (vkAlgPoly2DerivV fP)).length) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly2BufGridAt outPtr outCPtr outSu st' lu' lv' grid' ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m') → Q (rc, ()) m') :
    Func.wp Γ brep_vkalg_poly2_deriv_uv.body (arenaPtr, fPtr, 0#64, outPtr, ()) m Q X := by
  dsimp [brep_vkalg_poly2_deriv_uv]; unfold Func.wp brep_vkalg_poly2_deriv_uv_body
  obtain ⟨mR, oldLu, oldLv, hRm, hWf, hOutSuLe, hFRoR, hFRo, hLdTmp, hLdOutSu, hmOpen0, hP40⟩ :=
    vk_bb_deriv_open0 hm0 hRoR
  rcases hFRo with ⟨cPtr, hLuLeSu, hSuLeBiv, hLvLeBiv, hGLen, hLdFC, hLdLu, hLdLv, hLdSu, _⟩
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
  have hLv64 := vkAlg_bv64_ofNat_toNat (n := lenV) (by omega)
  have hSu64 := vkAlg_bv64_ofNat_toNat (n := strideU) (by omega)
  have hOSu64 := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; have hP40Hide : VkAlgHide _ := ⟨hP40⟩
  clear hm0 hmOpen0 hP40
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOutSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdTmp; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := []) (P := fun () mF => mF = m ∧ (lenU ≤ 1 ∨ lenV = 0))
  · rintro _Jz ⟨⟩ mF ⟨rfl, hZero⟩
    sym => fsteps_nogrp; ftactic =>
    obtain ⟨o1, o2, hmZ⟩ := vk_poly2_zero_pack (st := st) hOutSuLe (fperm% hmOpenHide.val)
    apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o2
    have hZ0 := vk_bb_deriv_zero_eq (tgt := vkAlgPoly2DerivU
      (vkAlgGridToPoly2 st.limbs lenU lenV strideU grid)) (fun j i => by
        rw [vkAlgPoly2DerivU_getD, vkAlgGridToPoly2_getD]
        have hF : ¬ (j < lenV ∧ i + 1 < lenU) := by omega
        simp [hF])
    exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
      (fun _ => ⟨0, 0, [], Or.inl rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
        fun _ => ⟨hZ0.1, hZ0.2.symm⟩, fun h => absurd h (by decide),
        fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmZ : (_ ⋆ Eq mR) _))⟩)
      (fun h => absurd rfl h)
  intro Jz hJz
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym =>
    fsteps_nogrp
    · ftactic => exact ⟨rfl, Or.inl (by have : (1 : BitVec 64).toNat = 1 := rfl; omega)⟩
    · ftactic =>
      apply vkAlg_wp_load64 hLdLv; sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, Or.inr (vkAlg_bv64_eq0_nat (by omega) (by assumption))⟩
        · ftactic =>
          have hLuGe2 : 2 ≤ lenU := by have : (1 : BitVec 64).toNat = 1 := rfl; omega
          have hLvPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenV ≠ 0)
          apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdOutSu; sym =>
            fsteps_nogrp
            · ftactic => exact hRet5
            · ftactic =>
              have hNuNat : (BitVec.ofNat 64 lenU - 1).toNat = lenU - 1 := by
                change (BitVec.ofNat 64 lenU - 1#64).toNat = _
                rw [vkAlg_bv64_sub1_toNat (by omega), hLu64]
              have hNuLeOSu : lenU - 1 ≤ outSu := by
                have hSubM : (2 ^ 64 - (1 : BitVec 64).toNat + lenU) % 2 ^ 64 = lenU - 1 := by
                  rw [show (1 : BitVec 64).toNat = 1 from rfl,
                    show 2 ^ 64 - 1 + lenU = (lenU - 1) + 2 ^ 64 by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              obtain ⟨g0, hG0Len, hmG0⟩ := vkAlgWordSlots_to_numArray
                (n := vkAlgMaxBivLen * outSu) (fperm% hP40Hide.val :
                  (VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ _) m)
              have hmG0Hide : VkAlgHide _ := ⟨hmG0⟩; clear hmG0
              floop_inv
                (inv := fun (j, ()) ml =>
                  j.toNat ≤ lenV ∧
                  ∃ (st' : VkAlgArenaState) (g : List VkAlgNumModel),
                    st'.Wf ∧ st.Extends st' ∧ g.length = vkAlgMaxBivLen * outSu ∧
                    VkAlgPoly2GridInArena st' (lenU - 1) j.toNat outSu g ∧
                    VkAlgHide (∀ jr ir, jr < j.toNat → ir < lenU - 1 →
                      vkAlgNumVal st'.limbs (g.getD (jr * outSu + ir) default) =
                        ((ir + 1 : Nat) : Int) *
                          vkAlgNumVal st.limbs (grid.getD (jr * strideU + (ir + 1)) default)) ∧
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
                     VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                     array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
                     VkAlgNumArrayAt outCPtr g ⋆ Eq mR) ml)
                (μ := fun (j, ()) => lenV - j.toNat)
              · fjump
                exact ⟨Nat.zero_le _, st, g0, hWf, vkAlgArenaExtends_refl st, hG0Len,
                  fun _ _ hj => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hj; omega,
                  ⟨fun _ _ hj => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hj; omega⟩,
                  fperm% hmG0Hide.val⟩
              · rename_i ml ihJ hJLe st' g hWf' hExt' hGLen' hGIn' hGVal' hmL
                have hFRoL := vkAlgPoly2RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hFRoR
                rcases hFRoL with ⟨_, _, _, _, _, _, _, hLdLvL, _, _⟩
                have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                apply vkAlg_wp_load64 hLdLvL; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hJLt : j.toNat < lenV := by omega
                    have hJ1Nat : (j + 1).toNat = j.toNat + 1 := by
                      change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                    floop_inv
                      (inv := fun (i, ()) mlI =>
                        1 ≤ i.toNat ∧ i.toNat ≤ lenU ∧
                        ∃ (stI : VkAlgArenaState) (gI : List VkAlgNumModel),
                          stI.Wf ∧ st'.Extends stI ∧ gI.length = vkAlgMaxBivLen * outSu ∧
                          VkAlgPoly2GridInArena stI (lenU - 1) j.toNat outSu gI ∧
                          (∀ k (hk : k < i.toNat - 1) (hIdx : j.toNat * outSu + k < gI.length),
                            VkAlgNumInArena stI (gI[j.toNat * outSu + k]'hIdx)) ∧
                          VkAlgHide ((∀ jr ir, jr < j.toNat → ir < lenU - 1 →
                            vkAlgNumVal stI.limbs (gI.getD (jr * outSu + ir) default) =
                              ((ir + 1 : Nat) : Int) * vkAlgNumVal st.limbs
                                (grid.getD (jr * strideU + (ir + 1)) default)) ∧
                            (∀ k, k < i.toNat - 1 →
                              vkAlgNumVal stI.limbs (gI.getD (j.toNat * outSu + k) default) =
                                ((k + 1 : Nat) : Int) * vkAlgNumVal st.limbs
                                  (grid.getD (j.toNat * strideU + (k + 1)) default))) ∧
                          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆
                           VkAlgWordSlots tmpPtr 16 ⋆ VkAlgNumSlot (tmpPtr + 128#64) ⋆
                           VkAlgNumSlot (tmpPtr + 160#64) ⋆ VkAlgNumSlot (tmpPtr + 192#64) ⋆
                           VkAlgNumSlot (tmpPtr + 224#64) ⋆ VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                           array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
                           VkAlgNumArrayAt outCPtr gI ⋆ Eq mR) mlI)
                      (μ := fun (i, ()) => lenU - i.toNat)
                    · fjump
                      exact ⟨by decide, (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega),
                        st', g, hWf', vkAlgArenaExtends_refl st', hGLen', hGIn',
                        fun _ hk => by rw [show (1 : BitVec 64).toNat = 1 from rfl] at hk; omega,
                        ⟨hGVal'.val, fun _ hk => by
                          rw [show (1 : BitVec 64).toNat = 1 from rfl] at hk; omega⟩,
                        fperm% hmLHide.val⟩
                    · rename_i mlI ihI hIGe1 hILe stI gI hWfI hExtI hGLenI hGInI hRowI hValI hmI
                      have hExt0I := vkAlgArenaExtends_trans hExt' hExtI
                      have hFRoI := vkAlgPoly2RoAt_lift (fperm% hmI : (_ ⋆ Eq mR) mlI) hFRoR
                      rcases hFRoI with ⟨cPtrI, _, _, _, _, hLdFCI, hLdLuI, _, hLdSuI, _⟩
                      have hmIHide : VkAlgHide _ := ⟨hmI⟩; clear hmI
                      apply vkAlg_wp_load64 hLdLuI; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hILt : i.toNat < lenU := by omega
                          obtain ⟨_, hmArI⟩ := vkAlgArenaLimbsAt_open
                            (fperm% hmIHide.val :
                              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆ _) mlI)
                          obtain ⟨hLdLPI, hLdLenI, hLdCapI, _⟩ :=
                            vkAlg_arena_hdr_loads (fperm% hmArI : (array64 arenaPtr _ ⋆ _) mlI)
                          clear hmArI
                          apply vkAlg_wp_load64 hLdLenI; sym => fsteps_nogrp; ftactic =>
                          apply vkAlg_wp_load64 hLdCapI; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              exact hQ 5#64 stI mlI vkAlg_statusOk_5 hWfI hExt0I
                                (fun h => absurd h (by decide))
                                (fun _ => vk_poly2_err_from_grid hRm hOutSuLe hGLenI
                                  (fperm% hmIHide.val))
                            · ftactic =>
                              have hFit1 := vkAlg_bv64_fit_of_not_ult hWfI (need := 1)
                                (by decide) (by assumption)
                              obtain ⟨hWf1, hExt1, hInV1, hValV1, hAdd1, okL, okLen, ot0, ot1, ot2,
                                ot3, hm1⟩ := vk_deriv_store_val_t4 (v := i.toNat) hWfI hFit1
                                  (by omega) (by omega) (fperm% hmIHide.val)
                              have hIBv : i = BitVec.ofNat 64 i.toNat :=
                                BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                              have hLdOCI := loadVal_array64 (i := 0) (by simp)
                                (fperm% hm1 : (array64 outPtr _ ⋆ _) _)
                              simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
                                List.getElem_cons_zero] at hLdOCI
                              have hLdOSuI := loadVal_array64 (i := 3) (by simp)
                                (fperm% hm1 : (array64 outPtr _ ⋆ _) _)
                              simp only [show 8 * 3 = 24 by decide, BitVec.ofNat_eq_ofNat,
                                List.getElem_cons_succ, List.getElem_cons_zero] at hLdOSuI
                              have hFRo1 := vkAlgPoly2RoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) _) hFRoR
                              rcases hFRo1 with ⟨cPtr1, _, _, _, _, hLdFC1, _, _, hLdSu1, _⟩
                              have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
                              apply vkAlg_wp_load64 hLdLPI; sym => fsteps_nogrp; ftactic =>
                              rw [hIBv]; apply vkAlg_wp_store64 okL; sym => fsteps_nogrp; ftactic =>
                              rw [hAdd1]; apply vkAlg_wp_store64 okLen
                              sym => fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_store64 ot0
                              sym => fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot1
                              sym => fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot2
                              sym => fsteps_nogrp; ftactic =>
                              (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot3
                              sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdFC1; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdSu1; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdOCI; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdOSuI; sym => fsteps_nogrp; ftactic =>
                              have hSrcIdx : j.toNat * strideU + i.toNat < grid.length := by
                                have h1 : (j.toNat + 1) * strideU ≤ lenV * strideU :=
                                  Nat.mul_le_mul_right strideU (by omega)
                                rw [Nat.add_mul, Nat.one_mul] at h1; omega
                              have hDstIdx : j.toNat * outSu + (i.toNat - 1) < gI.length := by
                                have h1 : (j.toNat + 1) * outSu ≤ vkAlgMaxBivLen * outSu :=
                                  Nat.mul_le_mul_right outSu (by omega)
                                rw [Nat.add_mul, Nat.one_mul] at h1; omega
                              have hSrcNat : (j * BitVec.ofNat 64 strideU +
                                  BitVec.ofNat 64 i.toNat).toNat = j.toNat * strideU + i.toNat := by
                                rw [← hIBv]; exact vk_biv_idx_toNat (by omega) (by omega) (by omega)
                              have hIm1Nat : (BitVec.ofNat 64 i.toNat - 1).toNat = i.toNat - 1 := by
                                rw [← hIBv]; change (i - 1#64).toNat = _
                                exact vkAlg_bv64_sub1_toNat (by omega)
                              have hDstNat : (j * BitVec.ofNat 64 outSu +
                                  (BitVec.ofNat 64 i.toNat - 1)).toNat =
                                  j.toNat * outSu + (i.toNat - 1) := by
                                have h1 := vk_biv_idx_toNat (j := j)
                                  (i := BitVec.ofNat 64 i.toNat - 1) (su := outSu)
                                  (by omega) (by omega) (by rw [hIm1Nat]; omega)
                                rwa [hIm1Nat] at h1
                              have hI1Nat : (BitVec.ofNat 64 i.toNat + 1).toNat = i.toNat + 1 := by
                                rw [← hIBv]; change (i + 1#64).toNat = _
                                exact vkAlg_bv64_add1_toNat (by omega)
                              have hSp := vkAlgNumArrayAt_split_elem hDstIdx
                                (fperm% hm1Hide.val : (VkAlgNumArrayAt outCPtr gI ⋆ _) _)
                              have hSl := vkAlgNumAt_to_slot_sep (fperm% hSp :
                                (VkAlgNumAt (outCPtr + BitVec.ofNat 64
                                  (32 * (j.toNat * outSu + (i.toNat - 1)))) _ ⋆ _) _)
                              have hExt01 := vkAlgArenaExtends_trans hExt0I hExt1
                              obtain ⟨hInSrc1, hSrcVal1⟩ := vkAlgNumInArena_extends hWf hWf1 hExt01
                                (hGridIn j.toNat i.toNat hJLt hILt hSrcIdx)
                              (try dsimp only)
                              rw [hI4, vkAlg_bv64_mul32 (base := outCPtr), hDstNat]
                              apply vk_call_bi_mul_chk (hMul := hMul) (hInA := hInSrc1)
                                (hInB := hInV1)
                              · exact fperm% hSl
                              · intro mF hmF
                                exact ⟨by rw [vkAlg_bv64_mul32, hSrcNat]
                                          exact vk_poly2Ro_elem_at hSrcIdx hFRoR
                                            (fperm% hm1Hide.val) hLdFC1 (fperm% hmF),
                                       vkAlgNumAt_to_ro (fperm% hmF :
                                         (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) mF)⟩
                              · intro st2 m2 hWf2 hExt2 hm2
                                have s4 := vkAlgNumAt_to_slot_sep
                                  (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) m2)
                                exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2
                                  (vkAlgArenaExtends_trans hExt01 hExt2)
                                  (fun h => absurd h (by decide))
                                  (fun _ => vk_poly2_err_from_split hRm hOutSuLe hGLenI hDstIdx
                                    (fperm% s4))
                              · intro st2 res m2 hWf2 hExt2 hInRes hResVal hm2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hI1Nat]; omega
                                  · ftactic =>
                                    have s4 := vkAlgNumAt_to_slot_sep
                                      (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) m2)
                                    have hJ := vkAlgNumArrayAt_join_elem hDstIdx res (fperm% s4)
                                    have hExtI2 := vkAlgArenaExtends_trans hExt1 hExt2
                                    have hGIn2 := vkAlgPoly2GridInArena_extends hWfI hWf2 hExtI2
                                      hGInI
                                    refine ⟨by rw [hI1Nat]; omega, by rw [hI1Nat]; omega, st2,
                                      gI.set (j.toNat * outSu + (i.toNat - 1)) res, hWf2,
                                      vkAlgArenaExtends_trans hExtI hExtI2,
                                      by rw [List.length_set, hGLenI], ?_, ?_,
                                      ⟨⟨?_, ?_⟩⟩, fperm% hJ⟩
                                    · intro jr ir hjr hir hIdx
                                      have hNe : jr * outSu + ir ≠
                                          j.toNat * outSu + (i.toNat - 1) := by
                                        have h1 : (jr + 1) * outSu ≤ j.toNat * outSu :=
                                          Nat.mul_le_mul_right outSu (by omega)
                                        rw [Nat.add_mul, Nat.one_mul] at h1; omega
                                      rw [List.getElem_set_ne (Ne.symm hNe)]
                                      exact hGIn2 jr ir hjr hir
                                        (by rw [List.length_set] at hIdx; exact hIdx)
                                    · intro k hk hIdx
                                      rw [hI1Nat] at hk
                                      by_cases hke : k = i.toNat - 1
                                      · subst hke; rw [List.getElem_set_self]; exact hInRes
                                      · rw [List.getElem_set_ne (by omega)]
                                        exact (vkAlgNumInArena_extends hWfI hWf2 hExtI2
                                          (hRowI k (by omega)
                                            (by rw [List.length_set] at hIdx; exact hIdx))).1
                                    · intro jr ir hjr hir
                                      have h1 : (jr + 1) * outSu ≤ j.toNat * outSu :=
                                        Nat.mul_le_mul_right outSu (by omega)
                                      rw [Nat.add_mul, Nat.one_mul] at h1
                                      have hIdx : jr * outSu + ir < gI.length := by omega
                                      rw [vk_bb_getD_set_ne hWfI hWf2 hExtI2 hIdx (by omega)
                                        (hGInI jr ir hjr hir hIdx)]
                                      exact hValI.val.1 jr ir hjr hir
                                    · intro k hk; rw [hI1Nat] at hk
                                      have h1 : (j.toNat + 1) * outSu ≤ vkAlgMaxBivLen * outSu :=
                                        Nat.mul_le_mul_right outSu (by omega)
                                      rw [Nat.add_mul, Nat.one_mul] at h1
                                      have hIdx : j.toNat * outSu + k < gI.length := by omega
                                      by_cases hke : k = i.toNat - 1
                                      · subst hke
                                        rw [vk_bb_getD_set_self hIdx, hResVal, hSrcVal1, hValV1,
                                          Int.mul_comm, show i.toNat - 1 + 1 = i.toNat by omega,
                                          List.getD_eq_getElem?_getD,
                                          List.getElem?_eq_getElem hSrcIdx, Option.getD_some]
                                      · rw [vk_bb_getD_set_ne hWfI hWf2 hExtI2 hIdx (by omega)
                                          (hRowI k (by omega) hIdx)]
                                        exact hValI.val.2 k (by omega)
                        · ftactic => rw [hJ1Nat]; omega
                        · ftactic =>
                          have hIEq : i.toNat = lenU := by omega
                          refine ⟨by rw [hJ1Nat]; omega, stI, gI, hWfI, hExt0I, hGLenI, ?_, ⟨?_⟩,
                            fperm% hmIHide.val⟩
                          · intro jr ir hjr hir hIdx
                            rw [hJ1Nat] at hjr
                            by_cases hjEq : jr = j.toNat
                            · subst hjEq; exact hRowI ir (by omega) hIdx
                            · exact hGInI jr ir (by omega) hir hIdx
                          · intro jr ir hjr hir
                            rw [hJ1Nat] at hjr
                            by_cases hjEq : jr = j.toNat
                            · subst hjEq; exact hValI.val.2 ir (by omega)
                            · exact hValI.val.1 jr ir (by omega) hir
                  · ftactic =>
                    have hJEq : j.toNat = lenV := by omega
                    have hGInFull : VkAlgPoly2GridInArena st' (lenU - 1) lenV outSu g := by
                      rwa [← hJEq]
                    have hGValFull : ∀ jr ir, jr < lenV → ir < lenU - 1 →
                        vkAlgNumVal st'.limbs (g.getD (jr * outSu + ir) default) =
                          ((ir + 1 : Nat) : Int) * vkAlgNumVal st.limbs
                            (grid.getD (jr * strideU + (ir + 1)) default) := by
                      rw [← hJEq]; exact hGVal'.val
                    have hLdOC' : loadVal ml i64 outPtr = some outCPtr := by
                      simpa using loadVal_array64 (i := 0) (by simp)
                        (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                    have hLdOSu' : loadVal ml i64 (outPtr + 24#64) =
                        some (BitVec.ofNat 64 outSu) := by
                      simpa using loadVal_array64 (i := 3) (by simp)
                        (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                    floop_inv
                      (inv := fun (js, mu, mv, ()) mlS =>
                        ml = mlS ∧ js.toNat ≤ lenV ∧ mu.toNat ≤ lenU - 1 ∧ mv.toNat ≤ lenV ∧
                        VkAlgHide
                          (VkBbScanInv outSu (lenU - 1) lenV js.toNat 0 mu.toNat mv.toNat g))
                      (μ := fun (js, _, _, ()) => lenV - js.toNat)
                    · fjump
                      exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
                        ⟨vk_bb_scan_init outSu (lenU - 1) lenV g⟩⟩
                    · rename_i ihS hJsLe hMuLe hMvLe hScanS
                      apply vkAlg_wp_load64 hLdLvL; sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hJsLt : js.toNat < lenV := by omega
                          have hJs1 : (js + 1).toNat = js.toNat + 1 := by
                            change (js + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
                          floop_inv
                            (inv := fun (muI, mvI, is_, ()) mlSI =>
                              ml = mlSI ∧ is_.toNat ≤ lenU - 1 ∧
                              muI.toNat ≤ lenU - 1 ∧ mvI.toNat ≤ lenV ∧
                              VkAlgHide (VkBbScanInv outSu (lenU - 1) lenV js.toNat is_.toNat
                                muI.toNat mvI.toNat g))
                            (μ := fun (_, _, is_, ()) => (lenU - 1) - is_.toNat)
                          · fjump; exact ⟨rfl, Nat.zero_le _, hMuLe, hMvLe, hScanS⟩
                          · rename_i ihSI hIsLe hMuILe hMvILe hScanSI
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hIsLt : is_.toNat < lenU - 1 := by
                                  have hSubM : (2 ^ 64 - (1 : BitVec 64).toNat + lenU) % 2 ^ 64 =
                                      lenU - 1 := by
                                    rw [show (1 : BitVec 64).toNat = 1 from rfl,
                                      show 2 ^ 64 - 1 + lenU = (lenU - 1) + 2 ^ 64 by omega,
                                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                                  omega
                                have hIs1 : (is_ + 1).toNat = is_.toNat + 1 := by
                                  change (is_ + 1#64).toNat = _
                                  exact vkAlg_bv64_add1_toNat (by omega)
                                apply vk_deriv_scan_step hGLen' hOutSuLe hNuLeOSu hLvLeBiv
                                  hJsLt hIsLt hMuILe hMvILe hScanSI.val hLdOC' hLdOSu'
                                  (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr g ⋆ _) ml)
                                intro mu' mv' h1 h2 hSc'
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hIs1]; omega
                                  · ftactic => exact ⟨rfl, by rw [hIs1]; omega, h1, h2,
                                      ⟨by rw [hIs1]; exact hSc'⟩⟩
                              · ftactic => rw [hJs1]; omega
                              · ftactic =>
                                have hIsEq : is_.toNat = lenU - 1 := by
                                  have hSubM : (2 ^ 64 - (1 : BitVec 64).toNat + lenU) % 2 ^ 64 =
                                      lenU - 1 := by
                                    rw [show (1 : BitVec 64).toNat = 1 from rfl,
                                      show 2 ^ 64 - 1 + lenU = (lenU - 1) + 2 ^ 64 by omega,
                                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                                  omega
                                exact ⟨rfl, by rw [hJs1]; omega, hMuILe, hMvILe,
                                  ⟨hJs1.symm ▸ vk_bb_scan_next_row (hIsEq ▸ hScanSI.val)⟩⟩
                        · ftactic =>
                          have hJsEq : js.toNat = lenV := by omega
                          have hMuBv : mu = BitVec.ofNat 64 mu.toNat :=
                            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                          have hMvBv : mv = BitVec.ofNat 64 mv.toNat :=
                            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                          obtain ⟨o1, o2, hmP⟩ := vk_poly2_buf_pack (st := st')
                            (maxU := mu.toNat) (maxV := mv.toNat) (by omega) hOutSuLe (by omega)
                            hGLen' (fun jr ir hjr hir hIdx =>
                              hGInFull jr ir (by omega) (by omega) hIdx) (fperm% hmLHide.val)
                          rw [hMuBv]; apply vkAlg_wp_store64 o1; sym => fsteps_nogrp; ftactic =>
                          rw [hMvBv]; apply vkAlg_wp_store64 o2
                          have h12 := vkAlg_prefix12_close_limbs (fperm% hmP)
                          have hFin := vk_bb_deriv_finish hNuLeOSu hLvLeBiv hMuLe hMvLe hGLen'
                            hGInFull (hJsEq ▸ hScanS.val) (tgt := vkAlgPoly2DerivU
                              (vkAlgGridToPoly2 st.limbs lenU lenV strideU grid))
                            (fun jr ir hjr hir => by
                              rw [vkAlgPoly2DerivU_getD, vkAlgGridToPoly2_getD]
                              simp only [hjr, show ir + 1 < lenU by omega, and_self, ↓reduceIte]
                              exact (hGValFull jr ir hjr hir).symm)
                            (fun jr ir hnot => by
                              rw [vkAlgPoly2DerivU_getD, vkAlgGridToPoly2_getD]
                              have hF : ¬ (jr < lenV ∧ ir + 1 < lenU) := by omega
                              simp [hF])
                          exact hQ 1#64 st' _ vkAlg_statusOk_1 hWf' hExt'
                            (fun _ => ⟨mu.toNat, mv.toNat, g.take (mv.toNat * outSu), Or.inl rfl,
                              hFin.1, fun _ => hFin.2, fun h => absurd h (by decide),
                              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h12 : (_ ⋆ Eq mR) _))⟩)
                            (fun h => absurd rfl h)

public theorem vk_deriv_axis1_wp (Γ : Env)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr fPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64}
    {st : VkAlgArenaState} {lenU lenV strideU outSu : Nat}
    {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hAP : arenaPtr ≠ 0#64) (hFP : fPtr ≠ 0#64) (hOP : outPtr ≠ 0#64)
    (hGridIn : VkAlgPoly2GridInArena st lenU lenV strideU grid)
    (hm0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lenU lenV strideU grid mR)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ (lu' lv' : Nat) (grid' : List VkAlgNumModel),
        (1#64 = 0#64 ∨ 1#64 = 1#64) ∧ (lu' = 0 ↔ lv' = 0) ∧
        let fP := vkAlgGridToPoly2 st.limbs lenU lenV strideU grid
        let dfP := vkAlgGridToPoly2 st'.limbs lu' lv' outSu grid'
        (1#64 = 0#64 → vkAlgPoly2Eq dfP (vkAlgPoly2DerivU fP) ∧
          lv' = (vkAlgPoly2TrimV (vkAlgPoly2DerivU fP)).length) ∧
        (1#64 = 1#64 → vkAlgPoly2Eq dfP (vkAlgPoly2DerivV fP) ∧
          lv' = (vkAlgPoly2TrimV (vkAlgPoly2DerivV fP)).length) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly2BufGridAt outPtr outCPtr outSu st' lu' lv' grid' ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m') → Q (rc, ()) m') :
    Func.wp Γ brep_vkalg_poly2_deriv_uv.body (arenaPtr, fPtr, 1#64, outPtr, ()) m Q X := by
  dsimp [brep_vkalg_poly2_deriv_uv]; unfold Func.wp brep_vkalg_poly2_deriv_uv_body
  obtain ⟨mR, oldLu, oldLv, hRm, hWf, hOutSuLe, hFRoR, hFRo, hLdTmp, hLdOutSu, hmOpen0, hP40⟩ :=
    vk_bb_deriv_open0 hm0 hRoR
  rcases hFRo with ⟨cPtr, hLuLeSu, hSuLeBiv, hLvLeBiv, hGLen, hLdFC, hLdLu, hLdLv, hLdSu, _⟩
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hLu64 := vkAlg_bv64_ofNat_toNat (n := lenU) (by omega)
  have hLv64 := vkAlg_bv64_ofNat_toNat (n := lenV) (by omega)
  have hSu64 := vkAlg_bv64_ofNat_toNat (n := strideU) (by omega)
  have hOSu64 := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; have hP40Hide : VkAlgHide _ := ⟨hP40⟩
  clear hm0 hmOpen0 hP40
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOutSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdTmp; sym => fsteps_nogrp; ftactic =>
  apply wp_join_group (ts := []) (P := fun () mF => mF = m ∧ (lenV ≤ 1 ∨ lenU = 0))
  · rintro _Jz ⟨⟩ mF ⟨rfl, hZero⟩
    sym => fsteps_nogrp; ftactic =>
    obtain ⟨o1, o2, hmZ⟩ := vk_poly2_zero_pack (st := st) hOutSuLe (fperm% hmOpenHide.val)
    apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64_imm o2
    have hZ0 := vk_bb_deriv_zero_eq (tgt := vkAlgPoly2DerivV
      (vkAlgGridToPoly2 st.limbs lenU lenV strideU grid)) (fun j i => by
        rw [vkAlgPoly2DerivV_getD, vkAlgGridToPoly2_getD]
        have hF : ¬ (j + 1 < lenV ∧ i < lenU) := by omega
        simp [hF])
    exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
      (fun _ => ⟨0, 0, [], Or.inr rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
        fun h => absurd h (by decide), fun _ => ⟨hZ0.1, hZ0.2.symm⟩,
        fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hmZ : (_ ⋆ Eq mR) _))⟩)
      (fun h => absurd rfl h)
  intro Jz hJz
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLv; sym =>
    fsteps_nogrp
    · ftactic => exact ⟨rfl, Or.inl (by have : (1 : BitVec 64).toNat = 1 := rfl; omega)⟩
    · ftactic =>
      apply vkAlg_wp_load64 hLdLu; sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, Or.inr (vkAlg_bv64_eq0_nat (by omega) (by assumption))⟩
        · ftactic =>
          have hLvGe2 : 2 ≤ lenV := by have : (1 : BitVec 64).toNat = 1 := rfl; omega
          have hLuPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lenU ≠ 0)
          apply vkAlg_wp_load64 hLdLu; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdOutSu; sym =>
            fsteps_nogrp
            · ftactic => exact hRet5
            · ftactic =>
              have hLuLeOSu : lenU ≤ outSu := by omega
              have hNvNat : (BitVec.ofNat 64 lenV - 1).toNat = lenV - 1 := by
                change (BitVec.ofNat 64 lenV - 1#64).toNat = _
                rw [vkAlg_bv64_sub1_toNat (by omega), hLv64]
              apply vkAlg_wp_load64 hLdLv; sym => fsteps_nogrp; ftactic =>
              obtain ⟨g0, hG0Len, hmG0⟩ := vkAlgWordSlots_to_numArray
                (n := vkAlgMaxBivLen * outSu) (fperm% hP40Hide.val :
                  (VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ _) m)
              have hmG0Hide : VkAlgHide _ := ⟨hmG0⟩; clear hmG0
              floop_inv
                (inv := fun (j, ()) ml =>
                  1 ≤ j.toNat ∧ j.toNat ≤ lenV ∧
                  ∃ (st' : VkAlgArenaState) (g : List VkAlgNumModel),
                    st'.Wf ∧ st.Extends st' ∧ g.length = vkAlgMaxBivLen * outSu ∧
                    VkAlgPoly2GridInArena st' lenU (j.toNat - 1) outSu g ∧
                    VkAlgHide (∀ jr ir, jr < j.toNat - 1 → ir < lenU →
                      vkAlgNumVal st'.limbs (g.getD (jr * outSu + ir) default) =
                        ((jr + 1 : Nat) : Int) *
                          vkAlgNumVal st.limbs (grid.getD ((jr + 1) * strideU + ir) default)) ∧
                    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgWordSlots tmpPtr 16 ⋆
                     VkAlgNumSlot (tmpPtr + 128#64) ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
                     VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
                     VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
                     array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64 outSu] ⋆
                     VkAlgNumArrayAt outCPtr g ⋆ Eq mR) ml)
                (μ := fun (j, ()) => lenV - j.toNat)
              · fjump
                exact ⟨by decide, (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega),
                  st, g0, hWf, vkAlgArenaExtends_refl st, hG0Len,
                  fun _ _ hj => by rw [show (1 : BitVec 64).toNat = 1 from rfl] at hj; omega,
                  ⟨fun _ _ hj => by rw [show (1 : BitVec 64).toNat = 1 from rfl] at hj; omega⟩,
                  fperm% hmG0Hide.val⟩
              · rename_i ml ihJ hJGe1 hJLe st' g hWf' hExt' hGLen' hGIn' hGVal' hmL
                have hFRoL := vkAlgPoly2RoAt_lift (fperm% hmL : (_ ⋆ Eq mR) ml) hFRoR
                rcases hFRoL with ⟨_, _, _, _, _, _, hLdLuL, hLdLvL, _, _⟩
                have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
                apply vkAlg_wp_load64 hLdLvL; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hJLt : j.toNat < lenV := by omega
                    obtain ⟨_, hmAr'⟩ := vkAlgArenaLimbsAt_open (fperm% hmLHide.val :
                      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ _) ml)
                    obtain ⟨hLdLP', hLdLen', hLdCap', _⟩ :=
                      vkAlg_arena_hdr_loads (fperm% hmAr' : (array64 arenaPtr _ ⋆ _) ml)
                    clear hmAr'
                    apply vkAlg_wp_load64 hLdLen'; sym => fsteps_nogrp; ftactic =>
                    apply vkAlg_wp_load64 hLdCap'; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        exact hQ 5#64 st' ml vkAlg_statusOk_5 hWf' hExt'
                          (fun h => absurd h (by decide))
                          (fun _ => vk_poly2_err_from_grid hRm hOutSuLe hGLen' (fperm% hmLHide.val))
                      · ftactic =>
                        have hFit1 := vkAlg_bv64_fit_of_not_ult hWf' (need := 1)
                          (by decide) (by assumption)
                        obtain ⟨hWf1, hExt1, hInV1, hValV1, hAdd1, okL, okLen, ot0, ot1, ot2, ot3,
                          hm1⟩ := vk_deriv_store_val_t4 (v := j.toNat) hWf' hFit1 (by omega)
                            (by omega) (fperm% hmLHide.val)
                        have hJBv : j = BitVec.ofNat 64 j.toNat :=
                          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                        have hJ1Nat : (BitVec.ofNat 64 j.toNat + 1).toNat = j.toNat + 1 := by
                          rw [← hJBv]; exact vkAlg_bv64_add1_toNat (x := j) (by omega)
                        have hJm1Nat : (BitVec.ofNat 64 j.toNat - 1).toNat = j.toNat - 1 := by
                          rw [← hJBv]; exact vkAlg_bv64_sub1_toNat (x := j) (by omega)
                        have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
                        apply vkAlg_wp_load64 hLdLP'; sym => fsteps_nogrp; ftactic =>
                        rw [hJBv]; apply vkAlg_wp_store64 okL; sym => fsteps_nogrp; ftactic =>
                        rw [hAdd1]; apply vkAlg_wp_store64 okLen; sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_store64 ot0
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot1
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot2
                        sym => fsteps_nogrp; ftactic =>
                        (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot3
                        sym => fsteps_nogrp; ftactic =>
                        floop_inv
                          (inv := fun (i, ()) mlI => i.toNat ≤ lenU ∧
                            ∃ (stI : VkAlgArenaState) (gI : List VkAlgNumModel),
                              stI.Wf ∧ st'.Extends stI ∧ gI.length = vkAlgMaxBivLen * outSu ∧
                              VkAlgNumInArena stI ⟨st'.len, 1, 0, 0⟩ ∧
                              VkAlgPoly2GridInArena stI lenU (j.toNat - 1) outSu gI ∧
                              (∀ k, k < i.toNat → ∀ hIdx : (j.toNat - 1) * outSu + k < gI.length,
                                VkAlgNumInArena stI (gI[(j.toNat - 1) * outSu + k]'hIdx)) ∧
                              VkAlgHide (vkAlgNumVal stI.limbs ⟨st'.len, 1, 0, 0⟩ =
                                (j.toNat : Int) ∧
                                (∀ jr ir, jr < j.toNat - 1 → ir < lenU →
                                  vkAlgNumVal stI.limbs (gI.getD (jr * outSu + ir) default) =
                                    ((jr + 1 : Nat) : Int) * vkAlgNumVal st.limbs
                                      (grid.getD ((jr + 1) * strideU + ir) default)) ∧
                                (∀ k, k < i.toNat → vkAlgNumVal stI.limbs
                                  (gI.getD ((j.toNat - 1) * outSu + k) default) = (j.toNat : Int) *
                                  vkAlgNumVal st.limbs (grid.getD (j.toNat * strideU + k) default)))
                              ∧ (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stI ⋆
                                 VkAlgWordSlots tmpPtr 16 ⋆
                                 VkAlgNumAt (tmpPtr + 128#64) ⟨st'.len, 1, 0, 0⟩ ⋆
                                 VkAlgNumSlot (tmpPtr + 160#64) ⋆ VkAlgNumSlot (tmpPtr + 192#64) ⋆
                                 VkAlgNumSlot (tmpPtr + 224#64) ⋆ VkAlgWordSlots (tmpPtr + 256#64)
                                   16 ⋆ array64 outPtr [outCPtr, oldLu, oldLv, BitVec.ofNat 64
                                   outSu] ⋆ VkAlgNumArrayAt outCPtr gI ⋆ Eq mR) mlI)
                          (μ := fun (i, ()) => lenU - i.toNat)
                        · fjump
                          refine ⟨Nat.zero_le _, _, g, hWf1, hExt1, hGLen', hInV1,
                            vkAlgPoly2GridInArena_extends hWf' hWf1 hExt1 hGIn',
                            fun _ hk => by have : (0 : BitVec 64).toNat = 0 := rfl; omega,
                            ⟨hValV1, fun jr ir hjr hir => ?_,
                              fun _ hk => by have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩,
                            fperm% hm1Hide.val⟩
                          have h1 : (jr + 1) * outSu ≤ vkAlgMaxBivLen * outSu :=
                            Nat.mul_le_mul_right outSu (by omega)
                          rw [Nat.add_mul, Nat.one_mul] at h1
                          have hIdx : jr * outSu + ir < g.length := by omega
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx,
                            Option.getD_some,
                            (vkAlgNumInArena_extends hWf' hWf1 hExt1 (hGIn' jr ir hjr hir hIdx)).2,
                            ← Option.getD_some (a := g[jr * outSu + ir]'hIdx) (b := default),
                            ← List.getElem?_eq_getElem hIdx, ← List.getD_eq_getElem?_getD]
                          exact hGVal'.val jr ir hjr hir
                        · rename_i mlI ihI hILe stI gI hWfI hExtI hGLenI hInVI hGInI hRowI hValI hmI
                          have hExt0I := vkAlgArenaExtends_trans hExt' hExtI
                          have hFRoI := vkAlgPoly2RoAt_lift (fperm% hmI : (_ ⋆ Eq mR) mlI) hFRoR
                          rcases hFRoI with ⟨cPtrI, _, _, _, _, hLdFCI, hLdLuI, _, hLdSuI, _⟩
                          have hLdOCI : loadVal mlI i64 outPtr = some outCPtr := by
                            simpa using loadVal_array64 (i := 0) (by simp)
                              (fperm% hmI : (array64 outPtr _ ⋆ _) mlI)
                          have hLdOSuI : loadVal mlI i64 (outPtr + 24#64) =
                              some (BitVec.ofNat 64 outSu) := by
                            simpa using loadVal_array64 (i := 3) (by simp)
                              (fperm% hmI : (array64 outPtr _ ⋆ _) mlI)
                          have hmIHide : VkAlgHide _ := ⟨hmI⟩; clear hmI
                          apply vkAlg_wp_load64 hLdLuI; sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hILt : i.toNat < lenU := by omega
                              have hI1Nat : (i + 1).toNat = i.toNat + 1 :=
                                vkAlg_bv64_add1_toNat (x := i) (by omega)
                              have hSrcIdx : j.toNat * strideU + i.toNat < grid.length := by
                                have h1 : (j.toNat + 1) * strideU ≤ lenV * strideU :=
                                  Nat.mul_le_mul_right strideU (by omega)
                                rw [Nat.add_mul, Nat.one_mul] at h1; omega
                              have hDstIdx : (j.toNat - 1) * outSu + i.toNat < gI.length := by
                                have h1 : j.toNat * outSu ≤ vkAlgMaxBivLen * outSu :=
                                  Nat.mul_le_mul_right outSu (by omega)
                                have h2 : (j.toNat - 1) * outSu + outSu = j.toNat * outSu := by
                                  rw [← Nat.succ_mul, show (j.toNat - 1).succ = j.toNat by omega]
                                omega
                              have hSrcNat : (BitVec.ofNat 64 j.toNat * BitVec.ofNat 64 strideU +
                                  i).toNat = j.toNat * strideU + i.toNat := by
                                rw [← hJBv]; exact vk_biv_idx_toNat (by omega) (by omega) (by omega)
                              have hDstNat : ((BitVec.ofNat 64 j.toNat - 1) * BitVec.ofNat 64 outSu
                                  + i).toNat = (j.toNat - 1) * outSu + i.toNat := by
                                have h1 := vk_biv_idx_toNat (j := BitVec.ofNat 64 j.toNat - 1)
                                  (i := i) (su := outSu) (by rw [hJm1Nat]; omega)
                                  (by omega) (by omega)
                                rwa [hJm1Nat] at h1
                              apply vkAlg_wp_load64 hLdFCI; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdSuI; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdOCI; sym => fsteps_nogrp; ftactic =>
                              apply vkAlg_wp_load64 hLdOSuI; sym => fsteps_nogrp; ftactic =>
                              have hSp := vkAlgNumArrayAt_split_elem hDstIdx
                                (fperm% hmIHide.val : (VkAlgNumArrayAt outCPtr gI ⋆ _) mlI)
                              have hSl := vkAlgNumAt_to_slot_sep (fperm% hSp :
                                (VkAlgNumAt (outCPtr + BitVec.ofNat 64
                                  (32 * ((j.toNat - 1) * outSu + i.toNat))) _ ⋆ _) mlI)
                              obtain ⟨hInSrc, hSrcVal⟩ := vkAlgNumInArena_extends hWf hWfI hExt0I
                                (hGridIn j.toNat i.toNat hJLt hILt hSrcIdx)
                              (try dsimp only)
                              rw [hI4, vkAlg_bv64_mul32 (base := outCPtr), hDstNat]
                              apply vk_call_bi_mul_chk (hMul := hMul) (hInA := hInSrc)
                                (hInB := hInVI)
                              · exact fperm% hSl
                              · intro mF hmF
                                exact ⟨by rw [vkAlg_bv64_mul32, hSrcNat]
                                          exact vk_poly2Ro_elem_at hSrcIdx hFRoR
                                            (fperm% hmIHide.val) hLdFCI (fperm% hmF),
                                       vkAlgNumAt_to_ro (fperm% hmF :
                                         (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) mF)⟩
                              · intro st2 m2 hWf2 hExt2 hm2
                                have s4 := vkAlgNumAt_to_slot_sep
                                  (fperm% hm2 : (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) m2)
                                exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2
                                  (vkAlgArenaExtends_trans hExt0I hExt2) (fun h => absurd h
                                    (by decide)) (fun _ => vk_poly2_err_from_split hRm hOutSuLe
                                      hGLenI hDstIdx (fperm% s4))
                              · intro st2 res m2 hWf2 hExt2 hInRes hResVal hm2; sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hI1Nat]; omega
                                  · ftactic =>
                                    have hJ := vkAlgNumArrayAt_join_elem hDstIdx res (fperm% hm2)
                                    have hGIn2 := vkAlgPoly2GridInArena_extends hWfI hWf2 hExt2
                                      hGInI
                                    obtain ⟨hInV2, hValV2⟩ :=
                                      vkAlgNumInArena_extends hWfI hWf2 hExt2 hInVI
                                    refine ⟨by rw [hI1Nat]; omega, st2,
                                      gI.set ((j.toNat - 1) * outSu + i.toNat) res, hWf2,
                                      vkAlgArenaExtends_trans hExtI hExt2,
                                      by rw [List.length_set, hGLenI], hInV2, ?_, ?_,
                                      ⟨hValV2.trans hValI.val.1, ?_, ?_⟩, fperm% hJ⟩
                                    · intro jr ir hjr hir hIdx
                                      have hNe : jr * outSu + ir ≠
                                          (j.toNat - 1) * outSu + i.toNat := by
                                        have h1 : (jr + 1) * outSu ≤ (j.toNat - 1) * outSu :=
                                          Nat.mul_le_mul_right outSu (by omega)
                                        rw [Nat.add_mul, Nat.one_mul] at h1; omega
                                      rw [List.getElem_set_ne (Ne.symm hNe)]
                                      exact hGIn2 jr ir hjr hir (by simpa using hIdx)
                                    · intro k hk hIdx; rw [hI1Nat] at hk
                                      by_cases hke : k = i.toNat
                                      · subst hke; rw [List.getElem_set_self]; exact hInRes
                                      · rw [List.getElem_set_ne (by omega)]
                                        exact (vkAlgNumInArena_extends hWfI hWf2 hExt2
                                          (hRowI k (by omega) (by simpa using hIdx))).1
                                    · intro jr ir hjr hir
                                      have h1 : (jr + 1) * outSu ≤ (j.toNat - 1) * outSu :=
                                        Nat.mul_le_mul_right outSu (by omega)
                                      rw [Nat.add_mul, Nat.one_mul] at h1
                                      have hIdx : jr * outSu + ir < gI.length := by omega
                                      rw [vk_bb_getD_set_ne hWfI hWf2 hExt2 hIdx (by omega)
                                        (hGInI jr ir hjr hir hIdx)]
                                      exact hValI.val.2.1 jr ir hjr hir
                                    · intro k hk; rw [hI1Nat] at hk
                                      have h1 : j.toNat * outSu ≤ vkAlgMaxBivLen * outSu :=
                                        Nat.mul_le_mul_right outSu (by omega)
                                      have h2 : (j.toNat - 1) * outSu + outSu = j.toNat * outSu :=
                                        by rw [← Nat.succ_mul, show (j.toNat - 1).succ = j.toNat
                                          by omega]
                                      have hIdx : (j.toNat - 1) * outSu + k < gI.length := by omega
                                      by_cases hke : k = i.toNat
                                      · subst hke
                                        rw [vk_bb_getD_set_self hIdx, hResVal, hSrcVal,
                                          hValI.val.1, Int.mul_comm, List.getD_eq_getElem?_getD,
                                          List.getElem?_eq_getElem hSrcIdx, Option.getD_some]
                                      · rw [vk_bb_getD_set_ne hWfI hWf2 hExt2 hIdx (by omega)
                                          (hRowI k (by omega) hIdx)]
                                        exact hValI.val.2.2 k (by omega)
                            · ftactic => rw [hJ1Nat]; omega
                            · ftactic =>
                              have hIEq : i.toNat = lenU := by omega
                              have s4 := vkAlgNumAt_to_slot_sep (fperm% hmIHide.val :
                                (VkAlgNumAt (tmpPtr + 128#64) _ ⋆ _) mlI)
                              refine ⟨by rw [hJ1Nat]; omega, by rw [hJ1Nat]; omega,
                                stI, gI, hWfI, hExt0I, hGLenI, fun jr ir hjr hir hIdx => ?_,
                                ⟨fun jr ir hjr hir => ?_⟩, fperm% s4⟩
                              · rw [hJ1Nat] at hjr; by_cases hjEq : jr = j.toNat - 1
                                · subst hjEq; exact hRowI ir (by omega) hIdx
                                · exact hGInI jr ir (by omega) hir hIdx
                              · rw [hJ1Nat] at hjr; by_cases hjEq : jr = j.toNat - 1
                                · subst hjEq; rw [show j.toNat - 1 + 1 = j.toNat by omega]
                                  exact hValI.val.2.2 ir (by omega)
                                · exact hValI.val.2.1 jr ir (by omega) hir
                  · ftactic =>
                    have hJEq : j.toNat = lenV := by omega
                    have hGInFull : VkAlgPoly2GridInArena st' lenU (lenV - 1) outSu g :=
                      hJEq ▸ hGIn'
                    have hGValFull : ∀ jr ir, jr < lenV - 1 → ir < lenU →
                        vkAlgNumVal st'.limbs (g.getD (jr * outSu + ir) default) =
                          ((jr + 1 : Nat) : Int) * vkAlgNumVal st.limbs
                            (grid.getD ((jr + 1) * strideU + ir) default) := hJEq ▸ hGVal'.val
                    have hLdOC' : loadVal ml i64 outPtr = some outCPtr := by
                      simpa using loadVal_array64 (i := 0) (by simp)
                        (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                    have hLdOSu' : loadVal ml i64 (outPtr + 24#64) =
                        some (BitVec.ofNat 64 outSu) := by
                      simpa using loadVal_array64 (i := 3) (by simp)
                        (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
                    floop_inv
                      (inv := fun (js, mu, mv, ()) mlS =>
                        ml = mlS ∧ js.toNat ≤ lenV - 1 ∧ mu.toNat ≤ lenU ∧ mv.toNat ≤ lenV - 1 ∧
                        VkAlgHide (VkBbScanInv outSu lenU (lenV - 1) js.toNat 0 mu.toNat
                          mv.toNat g))
                      (μ := fun (js, _, _, ()) => (lenV - 1) - js.toNat)
                    · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
                        ⟨vk_bb_scan_init outSu lenU (lenV - 1) g⟩⟩
                    · rename_i ihS hJsLe hMuLe hMvLe hScanS
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hJsLt : js.toNat < lenV - 1 := by
                            rw [show (BitVec.ofNat 64 lenV - 1).toNat = lenV - 1 from hNvNat] at *
                            omega
                          have hJs1 : (js + 1).toNat = js.toNat + 1 :=
                            vkAlg_bv64_add1_toNat (x := js) (by omega)
                          floop_inv
                            (inv := fun (muI, mvI, is_, ()) mlSI =>
                              ml = mlSI ∧ is_.toNat ≤ lenU ∧ muI.toNat ≤ lenU ∧
                              mvI.toNat ≤ lenV - 1 ∧ VkAlgHide (VkBbScanInv outSu lenU (lenV - 1)
                                js.toNat is_.toNat muI.toNat mvI.toNat g))
                            (μ := fun (_, _, is_, ()) => lenU - is_.toNat)
                          · fjump; exact ⟨rfl, Nat.zero_le _, hMuLe, hMvLe, hScanS⟩
                          · rename_i ihSI hIsLe hMuILe hMvILe hScanSI
                            apply vkAlg_wp_load64 hLdLuL; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hIsLt : is_.toNat < lenU := by omega
                                have hIs1 : (is_ + 1).toNat = is_.toNat + 1 :=
                                  vkAlg_bv64_add1_toNat (x := is_) (by omega)
                                apply vk_deriv_scan_step hGLen' hOutSuLe hLuLeOSu (by omega)
                                  hJsLt hIsLt hMuILe hMvILe hScanSI.val hLdOC' hLdOSu'
                                  (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr g ⋆ _) ml)
                                intro mu' mv' h1 h2 hSc'; sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hIs1]; omega
                                  · ftactic => exact ⟨rfl, by rw [hIs1]; omega, h1, h2,
                                      ⟨by rw [hIs1]; exact hSc'⟩⟩
                              · ftactic => rw [hJs1]; omega
                              · ftactic =>
                                have hIsEq : is_.toNat = lenU := by omega
                                exact ⟨rfl, by rw [hJs1]; omega, hMuILe, hMvILe,
                                  ⟨hJs1.symm ▸ vk_bb_scan_next_row (hIsEq ▸ hScanSI.val)⟩⟩
                        · ftactic =>
                          have hJsEq : js.toNat = lenV - 1 := by
                            have h1 : (1 : BitVec 64).toNat = 1 := rfl
                            rw [show (BitVec.ofNat 64 lenV - 1).toNat = lenV - 1 from hNvNat] at *
                            omega
                          have hMuBv : mu = BitVec.ofNat 64 mu.toNat :=
                            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                          have hMvBv : mv = BitVec.ofNat 64 mv.toNat :=
                            BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
                          obtain ⟨o1, o2, hmP⟩ := vk_poly2_buf_pack (st := st')
                            (maxU := mu.toNat) (maxV := mv.toNat) (by omega) hOutSuLe (by omega)
                            hGLen' (fun jr ir hjr hir hIdx =>
                              hGInFull jr ir (by omega) (by omega) hIdx) (fperm% hmLHide.val)
                          rw [hMuBv]; apply vkAlg_wp_store64 o1; sym => fsteps_nogrp; ftactic =>
                          rw [hMvBv]; apply vkAlg_wp_store64 o2
                          have h12 := vkAlg_prefix12_close_limbs (fperm% hmP)
                          have hFin := vk_bb_deriv_finish hLuLeOSu (by omega) hMuLe hMvLe hGLen'
                            hGInFull (hJsEq ▸ hScanS.val) (tgt := vkAlgPoly2DerivV
                              (vkAlgGridToPoly2 st.limbs lenU lenV strideU grid))
                            (fun jr ir hjr hir => by
                              rw [vkAlgPoly2DerivV_getD, vkAlgGridToPoly2_getD]
                              simp only [show jr + 1 < lenV by omega, hir, and_self, ↓reduceIte]
                              exact (hGValFull jr ir hjr hir).symm)
                            (fun jr ir hnot => by
                              rw [vkAlgPoly2DerivV_getD, vkAlgGridToPoly2_getD]
                              simp [show ¬ (jr + 1 < lenV ∧ ir < lenU) by omega])
                          exact hQ 1#64 st' _ vkAlg_statusOk_1 hWf' hExt'
                            (fun _ => ⟨mu.toNat, mv.toNat, g.take (mv.toNat * outSu), Or.inr rfl,
                              hFin.1, fun h => absurd h (by decide), fun _ => hFin.2,
                              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% h12 : (_ ⋆ Eq mR) _))⟩)
                            (fun h => absurd rfl h)


#assert_std3 vk_poly2Ro_elem_at
#assert_std3 vk_bv64_add_toNat
#assert_std3 vk_bv64_mul_toNat
#assert_std3 vk_biv_idx_toNat
#assert_std3 vk_poly1_nil_pack
#assert_std3 vk_call_bi_mul_chk
#assert_std3 vk_bb_call_bi_add_chk
#assert_std3 vk_bb_grid_getLastD
#assert_std3 vk_bb_lc_v_zero
#assert_std3 vk_bb_norm_take_of_len
#assert_std3 vk_bb_trim_loop_wp
#assert_std3 vk_poly2_zero_pack
#assert_std3 vk_poly2_buf_pack
#assert_std3 vk_poly2_err_from_grid
#assert_std3 vk_poly2_err_from_split
#assert_std3 vk_deriv_store_val_t4
#assert_std3 VkBbScanInv
#assert_std3 vk_bb_scan_init
#assert_std3 vk_bb_scan_next_row
#assert_std3 vk_bb_deriv_zero_eq
#assert_std3 vk_bb_deriv_finish
#assert_std3 vk_deriv_scan_step
#assert_std3 vk_bb_getD_set_ne
#assert_std3 vk_bb_getD_set_self
#assert_std3 vk_bb_deriv_open0
#assert_std3 vk_deriv_axis0_wp
#assert_std3 vk_deriv_axis1_wp

end LeanQbe.T.Examples.BRep.Proofs
