/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAlg
public import LeanQbe.T.Examples.BRep.Spec.VKernelAlg
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgWpBase
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgGcdBallWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgRatPolyWp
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

/-!
# Bivariate `v`-Squarefree Stripping & Exact `v`-Discriminant WPs
  (`BRep/Proofs/VKernelAlgBivVsfWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_poly2_v_squarefree_wp` (automatic `v`-squarefree stripping `F -> F_sf`)
2. `brep_vkalg_poly2_disc_v_wp` (exact `v`-discriminant `Disc_v(F) = Res_v(F_sf, dF_sf/dv)`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared AST Abbrevs, Check, Init, & Call-Check WP Combinators -/

private abbrev eVAdd {rs : List Ty} (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.add i64) a b) fun p => k p.fst

private abbrev eVIdx32 {rs : List Ty} (base idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.mul i64) idx (Arg.imm 32)) fun p1 => eVAdd base (Arg.var p1.fst) k

private abbrev eVChkRc {hc : Ty.bool = Ty.bool} (rc : Val i64)
    (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc) (Arg.imm 1)) fun c =>
  Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc, ())) kOk

private theorem vk_vsf_cmp_ult_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hGe : lim ≤ v) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var (BitVec.ofNat 64 v))
      (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_vsf_cmp_ugt_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hLe : v ≤ lim) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc) (Arg.var (BitVec.ofNat 64 v))
      (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_vsf_load_ult_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hLd : loadVal m i64 (p + off) = some (BitVec.ofNat 64 v))
    (hGe : lim ≤ v) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (eVAdd (Arg.var p) (Arg.imm off) fun pa => Expr.load i64 (Arg.var pa) fun ld =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var ld)
        (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLd; sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_vsf_load_ugt_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hLd : loadVal m i64 (p + off) = some (BitVec.ofNat 64 v))
    (hLe : v ≤ lim) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (eVAdd (Arg.var p) (Arg.imm off) fun pa => Expr.load i64 (Arg.var pa) fun ld =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc) (Arg.var ld)
        (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLd; sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_vsf_load2_ugt_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off1 off2 : BitVec 64} {v1 v2 : Nat} {eTrue eFalse : Expr Val Cont [i64]}
    {hc : Ty.bool = Ty.bool}
    (hLd1 : loadVal m i64 (p + off1) = some (BitVec.ofNat 64 v1))
    (hLd2 : loadVal m i64 (p + off2) = some (BitVec.ofNat 64 v2))
    (hLe : v1 ≤ v2) (hv1 : v1 < 2 ^ 64) (hv2 : v2 < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (eVAdd (Arg.var p) (Arg.imm off1) fun p1 => Expr.load i64 (Arg.var p1) fun ld1 =>
      eVAdd (Arg.var p) (Arg.imm off2) fun p2 => Expr.load i64 (Arg.var p2) fun ld2 =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc) (Arg.var ld1) (Arg.var ld2)) fun c =>
      Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv1; have h2 := vkAlg_bv64_ofNat_toNat hv2
  sym => fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLd1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLd2; sym => fsteps_nogrp; ftactic => exact hk

private theorem vk_vsf_wp_init3_poly1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m)
    (hk : ∀ m3, (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ F) m3 → wp Γ Q X k m3) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var bufPtr) (Arg.var hdrPtr)
      (eVAdd (Arg.var hdrPtr) (Arg.imm 16) fun p16 =>
       Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 cap)) (Arg.var p16)
         (eVAdd (Arg.var hdrPtr) (Arg.imm 8) fun p8 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p8) k))) m := by
  obtain ⟨o0, o1, o2, hm3⟩ := vkAlgPoly1BufSlot_init3_steps hCapLe hm
  apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o2; exact hk _ hm3

private theorem vk_vsf_wp_init4_poly2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hdrPtr bufPtr : BitVec 64} {su : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hSuLe : su ≤ vkAlgMaxBivLen)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * (vkAlgMaxBivLen * su)) ⋆ F) m)
    (hk : ∀ m4, (VkAlgPoly2BufSlot hdrPtr bufPtr su ⋆ F) m4 → wp Γ Q X k m4) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var bufPtr) (Arg.var hdrPtr)
      (eVAdd (Arg.var hdrPtr) (Arg.imm 8) fun p8 =>
       Expr.store (t := i64) (Arg.imm 0) (Arg.var p8)
         (eVAdd (Arg.var hdrPtr) (Arg.imm 16) fun p16 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p16)
            (eVAdd (Arg.var hdrPtr) (Arg.imm 24) fun p24 =>
             Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 su)) (Arg.var p24) k)))) m := by
  obtain ⟨o0, o1, o2, o3, hm4⟩ := vkAlgPoly2BufSlot_init4_steps hSuLe hm
  apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o3; exact hk _ hm4

private theorem vk_vsf_poly1_zero_ok {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ F) m) :
    storeOk m i64 (outPtr + 8#64) ∧
    (VkAlgPoly1BufAt outPtr outCPtr outCap st [] ⋆ F) (storeMem m i64 (outPtr + 8#64) 0#64) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hCap, ol, op, hSep⟩, h2⟩ := sep_iff.mp hm
  have hmOpen : (array64 outPtr [outCPtr, ol, BitVec.ofNat 64 outCap, op] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  obtain ⟨ok0, hm0⟩ := store_array64 0#64 (i := 1) (by simp) (fperm% hmOpen)
  simp only [List.set_cons_succ, List.set_cons_zero] at hm0
  have hNil : (VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * 0)) (4 * (outCap - 0)) ⋆
      array64 outPtr [outCPtr, 0#64, BitVec.ofNat 64 outCap, op] ⋆ F)
      (storeMem m i64 (outPtr + 8#64) 0#64) := by
    rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
    exact fperm% hm0
  have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0) hCap (Nat.le_refl _)
    (Nat.zero_le _) (fun _ h => by simp at h) (fun h => by omega) (fperm% hNil)
  exact ⟨ok0, fperm% hPk⟩

private theorem vk_vsf_poly2_zero_ok {outPtr outCPtr : BitVec 64} {outSu : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ F) m) :
    let m1 := storeMem m i64 (outPtr + 8#64) 0#64
    let m2 := storeMem m1 i64 (outPtr + 16#64) 0#64
    storeOk m i64 (outPtr + 8#64) ∧ storeOk m1 i64 (outPtr + 16#64) ∧
    (VkAlgPoly2BufAt outPtr outCPtr outSu st 0 0 ⋆ F) m2 := by
  obtain ⟨m1, m2, hu, hdj, ⟨hSuLe, lu, lv, hSep⟩, h2⟩ := sep_iff.mp hm
  have hmOpen : (array64 outPtr [outCPtr, lu, lv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ F) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  obtain ⟨ok1, hm1⟩ := store_array64 0#64 (i := 1) (by simp) (fperm% hmOpen)
  simp only [List.set_cons_succ, List.set_cons_zero] at hm1
  obtain ⟨ok2, hm2⟩ := store_array64 0#64 (i := 2) (by simp) (fperm% hm1)
  simp only [List.set_cons_succ, List.set_cons_zero] at hm2
  refine ⟨ok1, ok2, ?_⟩
  have hmIn : ((array64 outPtr [outCPtr, BitVec.ofNat 64 0, BitVec.ofNat 64 0,
      BitVec.ofNat 64 outSu] ⋆ VkAlgNumArrayAt outCPtr [] ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (0 * outSu)))
        (4 * ((vkAlgMaxBivLen - 0) * outSu))) ⋆ F)
      (storeMem (storeMem m i64 (outPtr + 8#64) 0#64) i64 (outPtr + 16#64) 0#64) := by
    rw [vkAlgNumArrayAt_nil, Nat.zero_mul, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, sep_emp]
    exact fperm% hm2
  obtain ⟨mA, mB, hu', hdj', hA, hB⟩ := sep_iff.mp hmIn
  exact sep_iff.mpr ⟨mA, mB, hu', hdj',
    ⟨Nat.zero_le _, hSuLe, Nat.zero_le _, [], by simp, fun _ _ h0 => by omega, hA⟩, hB⟩

private theorem vk_vsf_wp_copy_into_arr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arrPtr srcPtr : BitVec 64} {xs : List VkAlgNumModel} {i : Nat} {src : VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (VkAlgNumArrayAt arrPtr xs ⋆ F) m)
    (hSrcRo : ∀ mF, (VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)) ⋆ F) mF →
      VkAlgNumRoAt srcPtr src mF)
    (hk : ∀ m', (VkAlgNumArrayAt arrPtr (xs.set i { src with pad := 0 }) ⋆ F) m' →
      wp Γ Q X (k (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var (arrPtr + BitVec.ofNat 64 (32 * i)), Arg.var srcPtr, PUnit.unit) k) m := by
  have hSp := vkAlgNumArrayAt_split_elem hi hm
  have hSl := vkAlgNumAt_to_slot_sep
    (fperm% hSp : (VkAlgNumAt (arrPtr + BitVec.ofNat 64 (32 * i)) _ ⋆ _) m)
  apply wp_call_of_spec; apply hCopy
  dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨src, _, fperm% hSl, fun mF hmF => hSrcRo mF (fperm% hmF), fun m' hm' =>
    hk m' (vkAlgNumArrayAt_join_elem hi { src with pad := 0 } (fperm% hm'))⟩

private theorem vk_vsf_call_deriv_chk {Γ : Env}
    (hDeriv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    {arenaPtr fPtr outPtr limbsPtr tmpPtr outCPtr axisBv : BitVec 64}
    {lu lv su outSu : Nat} {st : VkAlgArenaState} {grid : List VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lu lv su grid mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (lu' lv' : Nat) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly2BufAt outPtr outCPtr outSu st' lu' lv' ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_deriv_uv"
      (Arg.var arenaPtr, Arg.var fPtr, Arg.imm axisBv, Arg.var outPtr, ()) fun rc =>
      eVChkRc (hc := hc) rc.fst kOk) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ outPtr = 0#64
  · apply wp_call_of_spec; apply hDeriv
    dsimp only [vals, Arg.val, brepVkAlgPoly2DerivUvSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hFP : fPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr h))
    apply wp_call_of_spec; apply hDeriv
    dsimp only [vals, Arg.val, brepVkAlgPoly2DerivUvSpec]
    right; refine ⟨hAP, hFP, hOP, limbsPtr, tmpPtr, outCPtr, st, lu, lv, su, outSu, grid, R,
      hGridIn, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        obtain ⟨lu', lv', hm'⟩ := h1Ok (by assumption)
        exact hOk st' lu' lv' m' hWf' hExt' hm'

private theorem vk_vsf_call_res_chk {Γ : Env}
    (hRes : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    {arenaPtr fPtr gPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr :
      BitVec 64} {nCap pCap bCap rCap outCap lu1 lv1 su1 lu2 lv2 su2 : Nat}
    {st : VkAlgArenaState} {g1 g2 : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hG1In : VkAlgPoly2GridInArena st lu1 lv1 su1 g1)
    (hG2In : VkAlgPoly2GridInArena st lu2 lv2 su2 g2)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
           VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lu1 lv1 su1 g1 mR ∧
      VkAlgPoly2RoAt gPtr lu2 lv2 su2 g2 mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
       VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (cs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' cs ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
       VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly2_resultant_v"
      (Arg.var arenaPtr, Arg.var fPtr, Arg.var gPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      eVChkRc (hc := hc) rc.fst kOk) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ gPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · apply wp_call_of_spec; apply hRes
    dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hFP : fPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hGP : gPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSP : scrPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h))))
    apply wp_call_of_spec; apply hRes
    dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
    right; refine ⟨hAP, hFP, hGP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr,
      bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, lu1, lv1, su1, lu2, lv2, su2, st, g1, g2,
      R, hG1In, hG2In, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        obtain ⟨cs, hm'⟩ := h1Ok (by assumption)
        exact hOk st' cs m' hWf' hExt' hm'

private theorem vk_vsf_call_lc_chk {Γ : Env}
    (hLc : Γ.Has "brep_vkalg_poly2_lc_v" brepVkAlgPoly2LcVSpec)
    {fPtr outPtr outCPtr : BitVec 64} {lu lv su outCap : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lu lv su grid mR)
    (hErr : ∀ (rc : BitVec 64) (m' : Mem 64), vkAlgStatusOk rc → rc ≠ 1#64 →
      (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (cs : List VkAlgNumModel) (m' : Mem 64),
      (VkAlgPoly1BufAt outPtr outCPtr outCap st cs ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_poly2_lc_v"
      (Arg.var fPtr, Arg.var outPtr, ()) fun rc => eVChkRc (hc := hc) rc.fst kOk) m := by
  have hErrH : VkAlgHide _ := ⟨hErr⟩; clear hErr
  by_cases hNull : fPtr = 0#64 ∨ outPtr = 0#64
  · apply wp_call_of_spec; apply hLc
    dsimp only [vals, Arg.val, brepVkAlgPoly2LcVSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic => exact hErrH.val 3#64 m vkAlg_statusOk_3 (by decide) hm
  · have hFP : fPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr h)
    apply wp_call_of_spec; apply hLc
    dsimp only [vals, Arg.val, brepVkAlgPoly2LcVSpec]
    right; refine ⟨hFP, hOP, outCPtr, st, lu, lv, su, outCap, grid, R, hGridIn, hm, hRo, ?_⟩
    intro rc m' hRc h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErrH.val rc m' hRc hNe (h1Err hNe)
      · ftactic =>
        obtain ⟨cs, hm'⟩ := h1Ok (by assumption)
        exact hOk cs m' hm'

private theorem vk_vsf_poly2_freeze {p cPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufAt p cPtr su st lu lv ⋆ F) m) :
    ∃ (mP : Mem 64) (grid : List VkAlgNumModel),
      VkAlgPoly2BufAt p cPtr su st lu lv mP ∧
      VkAlgPoly2GridInArena st lu lv su grid ∧
      VkAlgPoly2RoAt p lu lv su grid mP ∧
      (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hEmp : (VkAlgPoly2BufAt p cPtr su st lu lv ⋆ emp) mP := by rwa [sep_emp]
  obtain ⟨grid, hIn, _, _, _, hRo⟩ := vkAlgPoly2BufAt_to_ro hEmp
  exact ⟨mP, grid, hP, hIn, hRo, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

private theorem vk_vsf_poly1_freeze {p cPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ F) m) :
    ∃ (mP : Mem 64) (pad : Nat),
      VkAlgPoly1BufAt p cPtr cap st cs mP ∧
      (∀ x ∈ cs, VkAlgNumInArena st x) ∧
      VkAlgPoly1RoAt p ⟨cs, cap, pad⟩ mP ∧
      (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hIn : ∀ x ∈ cs, VkAlgNumInArena st x := hP.2.2.1
  have hEmp : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ emp) mP := by rwa [sep_emp]
  obtain ⟨pad, hRo⟩ := vkAlgPoly1BufAt_to_ro hEmp
  exact ⟨mP, pad, hP, hIn, hRo, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

private theorem vk_vsf_call_sample_chk {Γ : Env}
    (hSample : Γ.Has "brep_vkalg_poly2_vsf_sample" brepVkAlgPoly2VsfSampleSpec)
    {arenaPtr fPtr lcPtr degHBv scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap lu lv su : Nat} {st : VkAlgArenaState}
    {grid : List VkAlgNumModel} {lcv : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hDegLe : degHBv.toNat ≤ vkAlgMaxBivDeg) (hLvPos : 0 < lv)
    (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hLcvIn : ∀ x ∈ lcv.coeffs, VkAlgNumInArena st x)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
           VkAlgWordSlots numsPtr (4 * 264) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
           VkAlgWordSlots polysPtr (4 * 8) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
           VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lu lv su grid mR ∧ VkAlgPoly1RoAt lcPtr lcv mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
       VkAlgWordSlots polysPtr (4 * 8) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (dMax x0 : Nat) (samp : List VkAlgNumModel)
      (hC hSu : BitVec 64) (m' : Mem 64),
      st'.Wf → st.Extends st' → 2 ≤ dMax → dMax ≤ vkAlgMaxBivLen → x0 < 256 →
      samp.length = 169 →
      (∀ j k, j < dMax → k ≤ degHBv.toNat → ∀ h : j * 13 + k < samp.length,
        VkAlgNumInArena st' (samp[j * 13 + k]'h)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆
       VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
       VkAlgWordSlots polysPtr (4 * 8) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
       array64 (bivsPtr + 32#64) [hC, BitVec.ofNat 64 x0, BitVec.ofNat 64 dMax, hSu] ⋆
       VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly2_vsf_sample"
      (Arg.var arenaPtr, Arg.var fPtr, Arg.var lcPtr, Arg.var degHBv, Arg.var scrPtr, ())
      fun rc => eVChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hSample
  dsimp only [vals, Arg.val, brepVkAlgPoly2VsfSampleSpec]
  refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    lu, lv, su, st, grid, lcv, R, hDegLe, hLvPos, hGridIn, hLcvIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨dMax, x0, samp, hC, hSu, hDLo, hDHi, hX0, hSLen, hSIn, hm'⟩ := h1Ok (by assumption)
      exact hOk st' dMax x0 samp hC hSu m' hWf' hExt' hDLo hDHi hX0 hSLen hSIn hm'

private theorem vk_vsf_call_interp_chk {Γ : Env}
    (hInterp : Γ.Has "brep_vkalg_poly2_vsf_interp" brepVkAlgPoly2VsfInterpSpec)
    {arenaPtr degHBv x0Bv scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr
     hC hSu : BitVec 64}
    {nCap pCap bCap rCap dMax x0H : Nat} {st : VkAlgArenaState}
    {samp : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hDegLe : degHBv.toNat ≤ vkAlgMaxBivDeg) (hX0Lt : x0Bv.toNat < 256)
    (hDLo : 2 ≤ dMax) (hDHi : dMax ≤ vkAlgMaxBivLen) (hSLen : samp.length = 169)
    (hSIn : ∀ j k, j < dMax → k ≤ degHBv.toNat → ∀ h : j * 13 + k < samp.length,
      VkAlgNumInArena st (samp[j * 13 + k]'h))
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
           VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
           array64 (bivsPtr + 32#64) [hC, BitVec.ofNat 64 x0H, BitVec.ofNat 64 dMax, hSu] ⋆ R) m)
    (hRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 338) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (hMaxU : Nat) (m' : Mem 64),
      st'.Wf → st.Extends st' → hMaxU ≤ vkAlgMaxBivLen →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
       VkAlgPoly2BufAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372))
         vkAlgMaxBivLen st' hMaxU dMax ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_vsf_interp"
      (Arg.var arenaPtr, Arg.var degHBv, Arg.var x0Bv, Arg.var scrPtr, ()) fun rc =>
      eVChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hInterp
  dsimp only [vals, Arg.val, brepVkAlgPoly2VsfInterpSpec]
  refine ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, hC, hSu, nCap, pCap, bCap, rCap,
    dMax, x0H, st, samp, R, hDegLe, hX0Lt, hDLo, hDHi, hSLen, hSIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨hMaxU, hLe, hm'⟩ := h1Ok (by assumption)
      exact hOk st' hMaxU m' hWf' hExt' hLe hm'

private theorem vk_vsf_call_ucont_chk {Γ : Env}
    (hUcont : Γ.Has "brep_vkalg_poly2_vsf_ucontent" brepVkAlgPoly2VsfUcontentSpec)
    {arenaPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap hMaxU dMax outSu : Nat} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
           VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
           VkAlgPoly2BufAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372))
             vkAlgMaxBivLen st hMaxU dMax ⋆
           VkAlgWordSlots numsPtr (4 * 165) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
           VkAlgWordSlots polysPtr (4 * 5) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ R) m)
    (hRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
       VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (lu' lv' : Nat) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly2BufAt outPtr outCPtr outSu st' lu' lv' ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
       VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_vsf_ucontent"
      (Arg.var arenaPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      eVChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hUcont
  dsimp only [vals, Arg.val, brepVkAlgPoly2VsfUcontentSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    hMaxU, dMax, outSu, st, R, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨lu', lv', hm'⟩ := h1Ok (by assumption)
      exact hOk st' lu' lv' m' hWf' hExt' hm'

private theorem vk_vsf_call_sqf_chk {Γ : Env}
    (hSqf : Γ.Has "brep_vkalg_poly2_v_squarefree" brepVkAlgPoly2VSquarefreeSpec)
    {arenaPtr fPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
     ratsPtr : BitVec 64}
    {nCap pCap bCap rCap lu lv su outSu : Nat} {st : VkAlgArenaState}
    {grid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
           VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
           VkAlgWordSlots numsPtr (4 * 1710) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
           VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
           VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lu lv su grid mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
       VkAlgWordSlots numsPtr (4 * 1710) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
       VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
       VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (lu' lv' : Nat) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly2BufAt outPtr outCPtr outSu st' lu' lv' ⋆
       VkAlgWordSlots numsPtr (4 * 1710) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
       VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
       VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly2_v_squarefree"
      (Arg.var arenaPtr, Arg.var fPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      eVChkRc (hc := hc) rc.fst kOk) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · apply wp_call_of_spec; apply hSqf
    dsimp only [vals, Arg.val, brepVkAlgPoly2VSquarefreeSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hFP : fPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hSP : scrPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr h)))
    apply wp_call_of_spec; apply hSqf
    dsimp only [vals, Arg.val, brepVkAlgPoly2VSquarefreeSpec]
    right; refine ⟨hAP, hFP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr,
      ratsPtr, nCap, pCap, bCap, rCap, lu, lv, su, outSu, st, grid, R, hGridIn, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        obtain ⟨lu', lv', hm'⟩ := h1Ok (by assumption)
        exact hOk st' lu' lv' m' hWf' hExt' hm'

/-! ## 2. Function 21a: `brep_vkalg_poly2_v_squarefree_wp` -/

private theorem vk_vsf_copy_poly2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {fPtr outPtr outCPtr : BitVec 64} {lu lv su outSu : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {F : Mem 64 → Prop} {mR m : Mem 64}
    {hc1 hc2 hc3 : Ty.bool = Ty.bool}
    (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hFRoR : VkAlgPoly2RoAt fPtr lu lv su grid mR)
    (hm : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ F ⋆ Eq mR) m)
    (hErr5 : Q (5#64, ()) m)
    (hQOk : ∀ m', (VkAlgPoly2BufAt outPtr outCPtr outSu st lu lv ⋆ F ⋆ Eq mR) m' →
      Q (1#64, ()) m') :
    wp Γ Q X
      (eVAdd (Arg.var fPtr) (Arg.imm 8) fun p1 => Expr.load i64 (Arg.var p1) fun ldLu =>
       eVAdd (Arg.var outPtr) (Arg.imm 24) fun p2 => Expr.load i64 (Arg.var p2) fun ldOSu =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc1) (Arg.var ldLu) (Arg.var ldOSu))
         fun c1 => Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 5, ()))
         (Expr.group (sig := [[i64]])
           (fun JsJ => Blocks.cons (fun pj =>
             eVAdd (Arg.var fPtr) (Arg.imm 16) fun pf16 => Expr.load i64 (Arg.var pf16) fun ldLv =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc2) (Arg.var pj.fst) (Arg.var ldLv))
               fun c2 => Expr.jnz (Arg.var c2.fst)
               (Expr.group (sig := [[i64]])
                 (fun JsI => Blocks.cons (fun pi =>
                   eVAdd (Arg.var fPtr) (Arg.imm 8) fun pf8 =>
                   Expr.load i64 (Arg.var pf8) fun ldLu2 =>
                   Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc3) (Arg.var pi.fst)
                     (Arg.var ldLu2)) fun c3 => Expr.jnz (Arg.var c3.fst)
                     (Expr.load i64 (Arg.var outPtr) fun ldOC =>
                      eVAdd (Arg.var outPtr) (Arg.imm 24) fun po24 =>
                      Expr.load i64 (Arg.var po24) fun ldOSu2 =>
                      Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst) (Arg.var ldOSu2)) fun jsu =>
                      eVAdd (Arg.var jsu.fst) (Arg.var pi.fst) fun oidx =>
                      eVIdx32 (Arg.var ldOC) (Arg.var oidx) fun pDst =>
                      Expr.load i64 (Arg.var fPtr) fun ldFC =>
                      eVAdd (Arg.var fPtr) (Arg.imm 24) fun pf24 =>
                      Expr.load i64 (Arg.var pf24) fun ldFSu =>
                      Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst) (Arg.var ldFSu)) fun jfsu =>
                      eVAdd (Arg.var jfsu.fst) (Arg.var pi.fst) fun fidx =>
                      eVIdx32 (Arg.var ldFC) (Arg.var fidx) fun pSrc =>
                      Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                        (Arg.var pDst, Arg.var pSrc, ()) fun _ =>
                      eVAdd (Arg.var pi.fst) (Arg.imm 1) fun i1 =>
                      Expr.jump JsI.fst (Arg.var i1, ()))
                     (eVAdd (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
                      Expr.jump JsJ.fst (Arg.var j1, ()))) Blocks.nil)
                 (fun JsI => Expr.jump JsI.fst (Arg.imm 0, ())))
               (eVAdd (Arg.var fPtr) (Arg.imm 8) fun pf8e =>
                Expr.load i64 (Arg.var pf8e) fun ldLuE =>
                eVAdd (Arg.var outPtr) (Arg.imm 8) fun po8 =>
                Expr.store (t := i64) (Arg.var ldLuE) (Arg.var po8)
                  (eVAdd (Arg.var fPtr) (Arg.imm 16) fun pf16e =>
                   Expr.load i64 (Arg.var pf16e) fun ldLvE =>
                   eVAdd (Arg.var outPtr) (Arg.imm 16) fun po16 =>
                   Expr.store (t := i64) (Arg.var ldLvE) (Arg.var po16)
                     (Expr.ret (Arg.imm 1, ()))))) Blocks.nil)
           (fun JsJ => Expr.jump JsJ.fst (Arg.imm 0, ())))) m := by
  have hFRo0 := vkAlgPoly2RoAt_lift (fperm% hm : (_ ⋆ Eq mR) m) hFRoR
  rcases hFRo0 with ⟨fCPtr, hLuSu, hSuLe, hLvLe, hGLen, hLdFC0, hLdLu0, hLdLv0, hLdSu0, _⟩
  obtain ⟨m1, m2, hu, hdj, ⟨hOSuLe, olu, olv, hOSep⟩, h2⟩ :=
    sep_iff.mp (fperm% hm : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ (F ⋆ Eq mR)) m)
  have hmOpen : (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ F ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hOSep, h2⟩)
  have hLdOSu0 : loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmOpen : (array64 outPtr _ ⋆ _) m)
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hLu64 := vkAlg_bv64_ofNat_toNat (n := lu) (by omega)
  have hOSu64 := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega)
  have hmOpenH : VkAlgHide _ := ⟨hmOpen⟩; clear hmOpen hOSep h2
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLu0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOSu0; sym =>
    fsteps_nogrp
    · ftactic => exact hErr5
    ftactic =>
    have hLuLeOSu : lu ≤ outSu := by omega
    have hSp := vkAlgWordSlots_split_sep (n := 4 * (vkAlgMaxBivLen * outSu)) (4 * (lv * outSu))
      (by have := Nat.mul_le_mul_right outSu hLvLe; omega)
      (fperm% hmOpenH.val : (VkAlgWordSlots outCPtr _ ⋆ _) m)
    rw [show 8 * (4 * (lv * outSu)) = 32 * (lv * outSu) by omega,
      show 4 * (vkAlgMaxBivLen * outSu) - 4 * (lv * outSu) = 4 * ((vkAlgMaxBivLen - lv) * outSu)
        by have := Nat.sub_mul vkAlgMaxBivLen lv outSu; omega] at hSp
    obtain ⟨g0, hG0Len, hmG0⟩ := vkAlgWordSlots_to_numArray (n := lv * outSu)
      (fperm% hSp : (VkAlgWordSlots outCPtr (4 * (lv * outSu)) ⋆ _) m)
    have hmG0H : VkAlgHide _ := ⟨hmG0⟩; clear hSp hmG0
    floop_inv
      (inv := fun (j, ()) mlJ =>
        j.toNat ≤ lv ∧ ∃ gJ : List VkAlgNumModel, gJ.length = lv * outSu ∧
          (∀ jj ii, jj < j.toNat → ii < lu → ∀ h : jj * outSu + ii < gJ.length,
            VkAlgNumInArena st (gJ[jj * outSu + ii]'h)) ∧
          (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
           VkAlgNumArrayAt outCPtr gJ ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (lv * outSu)))
             (4 * ((vkAlgMaxBivLen - lv) * outSu)) ⋆ F ⋆ Eq mR) mlJ)
      (μ := fun (j, ()) => lv - j.toNat)
    · fjump; exact ⟨Nat.zero_le _, g0, hG0Len, fun _ _ h0 => by simp at h0, fperm% hmG0H.val⟩
    rename_i mlJ ihJ hJLe gJ hGJLen hGJIn hmJ
    have hFRoJ := vkAlgPoly2RoAt_lift (fperm% hmJ : (_ ⋆ Eq mR) mlJ) hFRoR
    rcases hFRoJ with ⟨_, _, _, _, _, _, hLdLuJ, hLdLvJ, _, _⟩
    have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLvJ; sym =>
      fsteps_nogrp
      · ftactic =>
        have hJLt : j.toNat < lv := by
          have := vkAlg_bv64_ofNat_toNat (n := lv) (by omega); omega
        have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
        floop_inv
          (inv := fun (i, ()) mlI =>
            i.toNat ≤ lu ∧ ∃ gI : List VkAlgNumModel, gI.length = lv * outSu ∧
              (∀ jj ii, (jj < j.toNat ∨ (jj = j.toNat ∧ ii < i.toNat)) → ii < lu →
                ∀ h : jj * outSu + ii < gI.length, VkAlgNumInArena st (gI[jj * outSu + ii]'h)) ∧
              (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
               VkAlgNumArrayAt outCPtr gI ⋆
               VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (lv * outSu)))
                 (4 * ((vkAlgMaxBivLen - lv) * outSu)) ⋆ F ⋆ Eq mR) mlI)
          (μ := fun (i, ()) => lu - i.toNat)
        · fjump
          exact ⟨Nat.zero_le _, gJ, hGJLen, fun jj ii hji hii h => match hji with
            | Or.inl hlt => hGJIn jj ii hlt hii h
            | Or.inr ⟨_, h0⟩ => by simp at h0, hmJH.val⟩
        rename_i mlI ihI hILe gI hGILen hGIIn hmI
        have hFRoI := vkAlgPoly2RoAt_lift (fperm% hmI : (_ ⋆ Eq mR) mlI) hFRoR
        rcases hFRoI with ⟨fCI, _, _, _, _, hLdFCI, hLdLuI, _, hLdSuI, _⟩
        have hLdOCI : loadVal mlI i64 outPtr = some outCPtr := by
          simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmI : (array64 outPtr _ ⋆ _) mlI)
        have hLdOSuI : loadVal mlI i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
          simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmI : (array64 outPtr _ ⋆ _) mlI)
        have hmIH : VkAlgHide _ := ⟨hmI⟩; clear hmI
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdLuI; sym =>
          fsteps_nogrp
          · ftactic =>
            have hILt : i.toNat < lu := by omega
            have hI1 : (i + 1).toNat = i.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
            have hOIdxLt : j.toNat * outSu + i.toNat < gI.length := by
              rw [hGILen]
              have h1 : j.toNat * outSu + i.toNat < (j.toNat + 1) * outSu := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (j.toNat + 1) * outSu ≤ lv * outSu := Nat.mul_le_mul_right _ (by omega)
              omega
            have hFIdxLt : j.toNat * su + i.toNat < grid.length := by
              rw [hGLen]
              have h1 : j.toNat * su + i.toNat < (j.toNat + 1) * su := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (j.toNat + 1) * su ≤ lv * su := Nat.mul_le_mul_right _ (by omega)
              omega
            have hOIdxBv : (j * BitVec.ofNat 64 outSu + i).toNat = j.toNat * outSu + i.toNat := by
              have hMulLe : j.toNat * outSu ≤ 13 * 13 :=
                Nat.mul_le_mul (by omega : j.toNat ≤ 13) (by omega : outSu ≤ 13)
              rw [BitVec.toNat_add, BitVec.toNat_mul, hOSu64, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            have hFIdxBv : (j * BitVec.ofNat 64 su + i).toNat = j.toNat * su + i.toNat := by
              have hSu64 := vkAlg_bv64_ofNat_toNat (n := su) (by omega)
              have hMulLe : j.toNat * su ≤ 13 * 13 :=
                Nat.mul_le_mul (by omega : j.toNat ≤ 13) (by omega : su ≤ 13)
              rw [BitVec.toNat_add, BitVec.toNat_mul, hSu64, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            apply vkAlg_wp_load64 hLdOCI; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdOSuI; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdFCI; sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdSuI; sym => fsteps_nogrp; ftactic =>
            (try dsimp only)
            rw [vkAlg_bv64_mul32 (i := j * BitVec.ofNat 64 outSu + i), hOIdxBv]
            apply vk_vsf_wp_copy_into_arr hCopy (src := grid[j.toNat * su + i.toNat]'hFIdxLt)
              hOIdxLt (fperm% hmIH.val) (fun mG hmG => by
                have hFRoG := vkAlgPoly2RoAt_lift (fperm% hmG : (_ ⋆ Eq mR) mG) hFRoR
                rcases hFRoG with ⟨fCG, _, _, _, _, hLdG, _, _, _, hArrG⟩
                have hCEq : fCG = fCI := by
                  rcases hFRoR with ⟨fC0, _, _, _, _, l0, _⟩
                  have h1 := loadVal_frame (fperm% hmIH.val : (Eq mR ⋆ _) mlI) l0
                  have h2 := loadVal_frame (fperm% hmG : (Eq mR ⋆ _) mG) l0
                  exact (Option.some.inj (hLdG.symm.trans h2)).trans
                    (Option.some.inj (hLdFCI.symm.trans h1)).symm
                rw [← hCEq, vkAlg_bv64_mul32, hFIdxBv]
                exact hArrG.2 (j.toNat * su + i.toNat) hFIdxLt)
            intro m1 hm1
            sym =>
              fsteps_nogrp
              · ftactic => rw [hI1]; omega
              · ftactic =>
                refine ⟨by rw [hI1]; omega,
                  gI.set (j.toNat * outSu + i.toNat) { grid[j.toNat * su + i.toNat]'hFIdxLt with
                    pad := 0 }, by simp [hGILen], fun jj ii hji hii h => ?_, fperm% hm1⟩
                by_cases hEq : jj * outSu + ii = j.toNat * outSu + i.toNat
                · simp only [hEq, List.getElem_set_self]
                  exact vkAlgNumInArena_zeroPad (hGridIn j.toNat i.toNat hJLt hILt hFIdxLt)
                · rw [List.getElem_set_ne (Ne.symm hEq)]
                  have hPrev : jj < j.toNat ∨ (jj = j.toNat ∧ ii < i.toNat) := by
                    rcases hji with h1 | ⟨rfl, h2⟩
                    · exact Or.inl h1
                    · rw [hI1] at h2
                      by_cases hiE : ii = i.toNat
                      · subst hiE; exact absurd rfl hEq
                      · exact Or.inr ⟨rfl, by omega⟩
                  exact hGIIn jj ii hPrev hii (by simp at h; exact h)
          · ftactic => rw [hJ1]; omega
          · ftactic =>
            have hIEq : i.toNat = lu := by omega
            exact ⟨by rw [hJ1]; omega, gI, hGILen, fun jj ii hjj hii h =>
              hGIIn jj ii (if hE : jj = j.toNat then Or.inr ⟨hE, by omega⟩
                else Or.inl (by rw [hJ1] at hjj; omega)) hii h, hmIH.val⟩
      ftactic =>
      have hJEq : j.toNat = lv := by
        have := vkAlg_bv64_ofNat_toNat (n := lv) (by omega); omega
      obtain ⟨okLu, hmLu⟩ := store_array64 (BitVec.ofNat 64 lu) (i := 1) (by simp)
        (fperm% hmJH.val : (array64 outPtr _ ⋆ _) mlJ)
      simp only [List.set_cons_succ, List.set_cons_zero] at hmLu
      have hFRoLu := vkAlgPoly2RoAt_lift (fperm% hmLu : (_ ⋆ Eq mR) _) hFRoR
      rcases hFRoLu with ⟨_, _, _, _, _, _, _, hLdLvLu, _, _⟩
      obtain ⟨okLv, hmLv⟩ := store_array64 (BitVec.ofNat 64 lv) (i := 2) (by simp) (fperm% hmLu)
      simp only [List.set_cons_succ, List.set_cons_zero] at hmLv
      have hmLvH : VkAlgHide _ := ⟨hmLv⟩; clear hmLu hmLv
      have hQOkH : VkAlgHide _ := ⟨hQOk⟩; clear hQOk
      apply vkAlg_wp_load64 hLdLuJ; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64 okLu; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdLvLu; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64 okLv; sym => fsteps_nogrp; ftactic =>
      have hPack : (VkAlgPoly2BufAt outPtr outCPtr outSu st lu lv ⋆ F ⋆ Eq mR)
          (storeMem (storeMem mlJ i64 (outPtr + 8#64) (BitVec.ofNat 64 lu)) i64
            (outPtr + 16#64) (BitVec.ofNat 64 lv)) := by
        obtain ⟨mA, mB, hu', hdj', hA, hB⟩ := sep_iff.mp (fperm% hmLvH.val :
          ((array64 outPtr [outCPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 outSu]
            ⋆ VkAlgNumArrayAt outCPtr gJ ⋆
            VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (lv * outSu)))
              (4 * ((vkAlgMaxBivLen - lv) * outSu))) ⋆ (F ⋆ Eq mR)) _)
        have hP2 : VkAlgPoly2BufAt outPtr outCPtr outSu st lu lv mA :=
          ⟨hLuLeOSu, hOSuLe, hLvLe, gJ, hGJLen,
           fun jj ii hjj hii h => hGJIn jj ii (by omega) hii h, hA⟩
        exact fperm% (sep_iff.mpr ⟨mA, mB, hu', hdj', hP2, hB⟩)
      exact hQOkH.val _ hPack

private theorem vk_vsf_scr_nums {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 scrPtr = some numsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hN, _⟩; exact hN

private theorem vk_vsf_scr_polys {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 16#64) = some polysPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hP, _⟩; exact hP

private theorem vk_vsf_scr_bivs {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 32#64) = some bivsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB, _⟩; exact hB

private theorem vk_vsf_p16_split {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ F) m := by
  have h := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4) hm
  rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide] at h
  exact h

private theorem vk_vsf_p12_join {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m := by
  have h := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4) (by
    rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]; exact hm)
  rw [show 12 + 4 = 16 by decide] at h
  exact h

private theorem vk_vsf_p2_13_slot_w {p cPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufSlot p cPtr 13 ⋆ F) m) :
    (VkAlgWordSlots p 4 ⋆ VkAlgWordSlots cPtr (4 * 169) ⋆ F) m := by
  have h := vkAlgPoly2BufSlot_to_words hm
  rw [show vkAlgMaxBivLen * 13 = 169 by decide] at h; exact h

private theorem vk_vsf_p2_13_at_w {p cPtr : BitVec 64} {st : VkAlgArenaState} {lu lv : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgPoly2BufAt p cPtr 13 st lu lv ⋆ F) m) :
    (VkAlgWordSlots p 4 ⋆ VkAlgWordSlots cPtr (4 * 169) ⋆ F) m := by
  have h := vkAlgPoly2BufAt_to_words hm
  rw [show vkAlgMaxBivLen * 13 = 169 by decide] at h; exact h

private theorem vk_vsf_sqf_carve {numsPtr polysPtr bivsPtr : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
           VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆ F) m) :
    (VkAlgWordSlots numsPtr (4 * 165) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 99) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 264)) (4 * 198) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 642) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1203)) (4 * 169) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2621)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2654)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 5) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 5)) (4 * 3) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 8)) (4 * 6) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 16)) (4 * 2) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 18)) 4 ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 20)) 4 ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 21)) 4 ⋆
     VkAlgWordSlots bivsPtr 4 ⋆ VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ F) m := by
  have n1 := vkAlgWordSlots_split_sep (n := 4 * 1710) (4 * 165) (by decide) (fperm% hm)
  rw [show 8 * (4 * 165) = 32 * 165 by decide, show 4 * 1710 - 4 * 165 = 4 * 1545 by decide] at n1
  have n2 := vkAlgWordSlots_split_sep (n := 4 * 1545) (4 * 99) (by decide)
    (fperm% n1 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 165 + 8 * (4 * 99) = 32 * 264 by decide,
    show 4 * 1545 - 4 * 99 = 4 * 1446 by decide] at n2
  have n3 := vkAlgWordSlots_split_sep (n := 4 * 1446) (4 * 198) (by decide)
    (fperm% n2 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 264)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 264 + 8 * (4 * 198) = 32 * 462 by decide,
    show 4 * 1446 - 4 * 198 = 4 * 1248 by decide] at n3
  have n4 := vkAlgWordSlots_split_sep (n := 4 * 1248) (4 * 642) (by decide)
    (fperm% n3 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 462 + 8 * (4 * 642) = 32 * 1104 by decide,
    show 4 * 1248 - 4 * 642 = 4 * 606 by decide] at n4
  have n5 := vkAlgWordSlots_split_sep (n := 4 * 606) (4 * 99) (by decide)
    (fperm% n4 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1104 + 8 * (4 * 99) = 32 * 1203 by decide,
    show 4 * 606 - 4 * 99 = 4 * 507 by decide] at n5
  have n6 := vkAlgWordSlots_split_sep (n := 4 * 507) (4 * 169) (by decide)
    (fperm% n5 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1203)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1203 + 8 * (4 * 169) = 32 * 1372 by decide,
    show 4 * 507 - 4 * 169 = 4 * 338 by decide] at n6
  have n7 := vkAlgWordSlots_split_sep (n := 4 * 338) (4 * 169) (by decide)
    (fperm% n6 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1372 + 8 * (4 * 169) = 32 * 1541 by decide,
    show 4 * 338 - 4 * 169 = 4 * 169 by decide] at n7
  have u1 := vkAlgWordSlots_split_sep (n := 4 * 132) (4 * 33) (by decide)
    (fperm% n7 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 2555 + 8 * (4 * 33) = 32 * 2588 by decide,
    show 4 * 132 - 4 * 33 = 4 * 99 by decide] at u1
  have u2 := vkAlgWordSlots_split_sep (n := 4 * 99) (4 * 33) (by decide)
    (fperm% u1 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 2588 + 8 * (4 * 33) = 32 * 2621 by decide,
    show 4 * 99 - 4 * 33 = 4 * 66 by decide] at u2
  have u3 := vkAlgWordSlots_split_sep (n := 4 * 66) (4 * 33) (by decide)
    (fperm% u2 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2621)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 2621 + 8 * (4 * 33) = 32 * 2654 by decide,
    show 4 * 66 - 4 * 33 = 4 * 33 by decide] at u3
  have p1 := vkAlgWordSlots_split_sep (n := 4 * 22) (4 * 5) (by decide)
    (fperm% u3 : (VkAlgWordSlots polysPtr _ ⋆ _) m)
  rw [show 8 * (4 * 5) = 32 * 5 by decide, show 4 * 22 - 4 * 5 = 4 * 17 by decide] at p1
  have p2 := vkAlgWordSlots_split_sep (n := 4 * 17) (4 * 3) (by decide)
    (fperm% p1 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 5)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 5 + 8 * (4 * 3) = 32 * 8 by decide,
    show 4 * 17 - 4 * 3 = 4 * 14 by decide] at p2
  have p3 := vkAlgWordSlots_split_sep (n := 4 * 14) (4 * 6) (by decide)
    (fperm% p2 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 8)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 8 + 8 * (4 * 6) = 32 * 14 by decide,
    show 4 * 14 - 4 * 6 = 4 * 8 by decide] at p3
  have p4 := vkAlgWordSlots_split_sep (n := 4 * 8) (4 * 2) (by decide)
    (fperm% p3 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 14 + 8 * (4 * 2) = 32 * 16 by decide,
    show 4 * 8 - 4 * 2 = 4 * 6 by decide] at p4
  have p5 := vkAlgWordSlots_split_sep (n := 4 * 6) (4 * 2) (by decide)
    (fperm% p4 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 16)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 16 + 8 * (4 * 2) = 32 * 18 by decide,
    show 4 * 6 - 4 * 2 = 4 * 4 by decide] at p5
  have p6 := vkAlgWordSlots_split_sep (n := 4 * 4) 4 (by decide)
    (fperm% p5 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 18)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 18 + 8 * 4 = 32 * 19 by decide, show 4 * 4 - 4 = 12 by decide]
    at p6
  have p7 := vkAlgWordSlots_split_sep (n := 12) 4 (by decide)
    (fperm% p6 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 19 + 8 * 4 = 32 * 20 by decide, show 12 - 4 = 8 by decide]
    at p7
  have p8 := vkAlgWordSlots_split_sep (n := 8) 4 (by decide)
    (fperm% p7 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 20)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 20 + 8 * 4 = 32 * 21 by decide,
    show 8 - 4 = 4 by decide] at p8
  have b1 := vkAlgWordSlots_split_sep (n := 4 * 2) 4 (by decide)
    (fperm% p8 : (VkAlgWordSlots bivsPtr _ ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, show 4 * 2 - 4 = 4 by decide] at b1
  exact fperm% b1

private theorem vk_vsf_sqf_uncarve {numsPtr polysPtr bivsPtr : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 165) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 99) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 264)) (4 * 198) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 642) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1203)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2621)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2654)) (4 * 33) ⋆
           VkAlgWordSlots polysPtr (4 * 5) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 5)) (4 * 3) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 8)) (4 * 6) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 16)) (4 * 2) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 18)) 4 ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 20)) 4 ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 21)) 4 ⋆
           VkAlgWordSlots bivsPtr 4 ⋆ VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ F) m) :
    (VkAlgWordSlots numsPtr (4 * 1710) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
     VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆ F) m := by
  have b1 := vkAlgWordSlots_join_sep (base := bivsPtr) (n := 4 * 2) 4 (by decide)
    (by rw [show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, show 4 * 2 - 4 = 4 by decide]
        exact fperm% hm)
  have p8 := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 20)) (n := 8) 4
    (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 20 + 8 * 4 = 32 * 21 by decide,
      show 8 - 4 = 4 by decide]; exact fperm% b1)
  have p7 := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 19)) (n := 12) 4
    (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 19 + 8 * 4 = 32 * 20 by decide,
      show 12 - 4 = 8 by decide]; exact fperm% p8)
  have p6 := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 18)) (n := 4 * 4) 4
    (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 18 + 8 * 4 = 32 * 19 by decide,
      show 4 * 4 - 4 = 12 by decide]; exact fperm% p7)
  have p5 := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 16)) (n := 4 * 6)
    (4 * 2) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 16 + 8 * (4 * 2) = 32 * 18 by
      decide, show 4 * 6 - 4 * 2 = 4 * 4 by decide]; exact fperm% p6)
  have p4 := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 14)) (n := 4 * 8)
    (4 * 2) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 14 + 8 * (4 * 2) = 32 * 16 by
      decide, show 4 * 8 - 4 * 2 = 4 * 6 by decide]; exact fperm% p5)
  have p3 := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 8)) (n := 4 * 14)
    (4 * 6) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 8 + 8 * (4 * 6) = 32 * 14 by
      decide, show 4 * 14 - 4 * 6 = 4 * 8 by decide]; exact fperm% p4)
  have p2 := vkAlgWordSlots_join_sep (base := polysPtr + BitVec.ofNat 64 (32 * 5)) (n := 4 * 17)
    (4 * 3) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 5 + 8 * (4 * 3) = 32 * 8 by decide,
      show 4 * 17 - 4 * 3 = 4 * 14 by decide]; exact fperm% p3)
  have p1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * 22) (4 * 5) (by decide)
    (by rw [show 8 * (4 * 5) = 32 * 5 by decide, show 4 * 22 - 4 * 5 = 4 * 17 by decide]
        exact fperm% p2)
  have u3 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 2621)) (n := 4 * 66)
    (4 * 33) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 2621 + 8 * (4 * 33) = 32 * 2654
      by decide, show 4 * 66 - 4 * 33 = 4 * 33 by decide]; exact fperm% p1)
  have u2 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 2588)) (n := 4 * 99)
    (4 * 33) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 2588 + 8 * (4 * 33) = 32 * 2621
      by decide, show 4 * 99 - 4 * 33 = 4 * 66 by decide]; exact fperm% u3)
  have u1 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 2555)) (n := 4 * 132)
    (4 * 33) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 2555 + 8 * (4 * 33) = 32 * 2588
      by decide, show 4 * 132 - 4 * 33 = 4 * 99 by decide]; exact fperm% u2)
  have n7 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1372)) (n := 4 * 338)
    (4 * 169) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 1372 + 8 * (4 * 169) = 32 * 1541
      by decide, show 4 * 338 - 4 * 169 = 4 * 169 by decide]; exact fperm% u1)
  have n6 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1203)) (n := 4 * 507)
    (4 * 169) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 1203 + 8 * (4 * 169) = 32 * 1372
      by decide, show 4 * 507 - 4 * 169 = 4 * 338 by decide]; exact fperm% n7)
  have n5 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1104)) (n := 4 * 606)
    (4 * 99) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 1104 + 8 * (4 * 99) = 32 * 1203
      by decide, show 4 * 606 - 4 * 99 = 4 * 507 by decide]; exact fperm% n6)
  have n4 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 462)) (n := 4 * 1248)
    (4 * 642) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 462 + 8 * (4 * 642) = 32 * 1104
      by decide, show 4 * 1248 - 4 * 642 = 4 * 606 by decide]; exact fperm% n5)
  have n3 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 264)) (n := 4 * 1446)
    (4 * 198) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 264 + 8 * (4 * 198) = 32 * 462
      by decide, show 4 * 1446 - 4 * 198 = 4 * 1248 by decide]; exact fperm% n4)
  have n2 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 165)) (n := 4 * 1545)
    (4 * 99) (by decide) (by rw [vkAlg_bv64_add_ofNat, show 32 * 165 + 8 * (4 * 99) = 32 * 264
      by decide, show 4 * 1545 - 4 * 99 = 4 * 1446 by decide]; exact fperm% n3)
  have n1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 1710) (4 * 165) (by decide)
    (by rw [show 8 * (4 * 165) = 32 * 165 by decide, show 4 * 1710 - 4 * 165 = 4 * 1545 by decide]
        exact fperm% n2)
  exact fperm% n1

private theorem vk_vsf_pair_join {base : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * a)) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots base (4 * (a + b)) ⋆ F) m := by
  apply vkAlgWordSlots_join_sep (n := 4 * (a + b)) (4 * a) (by omega)
  rw [show 8 * (4 * a) = 32 * a by omega, show 4 * (a + b) - 4 * a = 4 * b by omega]
  exact hm

private theorem vk_vsf_pair_split {base : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots base (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * a)) (4 * b) ⋆ F) m := by
  have h := vkAlgWordSlots_split_sep (n := 4 * (a + b)) (4 * a) (by omega) hm
  rw [show 8 * (4 * a) = 32 * a by omega, show 4 * (a + b) - 4 * a = 4 * b by omega] at h
  exact h

private theorem vk_vsf_pair_join_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m := by
  apply vk_vsf_pair_join
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 32 * a = 32 * (off + a) by omega]; exact hm

private theorem vk_vsf_pair_split_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m := by
  have h := vk_vsf_pair_split (a := a) (b := b) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 32 * a = 32 * (off + a) by omega] at h; exact h

private theorem vk_vsf_sample_join {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 165) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 99) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2621)) (4 * 33) ⋆
           VkAlgWordSlots polysPtr (4 * 5) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 5)) (4 * 3) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 20)) 4 ⋆ F) m) :
    (VkAlgWordSlots numsPtr (4 * 264) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
     VkAlgWordSlots polysPtr (4 * 8) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆ F) m := by
  have j1 := vk_vsf_pair_join (base := numsPtr) (a := 165) (b := 99) (fperm% hm)
  have j2 := vk_vsf_pair_join_off (base := numsPtr) (off := 2588) (a := 33) (b := 33) (fperm% j1)
  have j3 := vk_vsf_pair_join (base := polysPtr) (a := 5) (b := 3) (fperm% j2)
  have j4 := vk_vsf_pair_join_off (base := polysPtr) (off := 19) (a := 1) (b := 1) (fperm% j3)
  exact fperm% j4

private theorem vk_vsf_sample_split {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 264) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
           VkAlgWordSlots polysPtr (4 * 8) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆ F) m) :
    (VkAlgWordSlots numsPtr (4 * 165) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 165)) (4 * 99) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2621)) (4 * 33) ⋆
     VkAlgWordSlots polysPtr (4 * 5) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 5)) (4 * 3) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 20)) 4 ⋆ F) m := by
  have s1 := vk_vsf_pair_split (base := numsPtr) (a := 165) (b := 99) (fperm% hm)
  have s2 := vk_vsf_pair_split_off (base := numsPtr) (off := 2588) (a := 33) (b := 33) (fperm% s1)
  have s3 := vk_vsf_pair_split (base := polysPtr) (a := 5) (b := 3) (fperm% s2)
  have s4 := vk_vsf_pair_split_off (base := polysPtr) (off := 19) (a := 1) (b := 1) (fperm% s3)
  exact fperm% s4

private theorem vk_vsf_ucont_join {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2621)) (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2654)) (4 * 33) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 20)) 4 ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 21)) 4 ⋆ F) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ F) m := by
  have j1 := vk_vsf_pair_join_off (base := numsPtr) (off := 2588) (a := 33) (b := 33) (fperm% hm)
  have j2 := vk_vsf_pair_join_off (base := numsPtr) (off := 2588) (a := 66) (b := 33) (fperm% j1)
  have j3 := vk_vsf_pair_join_off (base := polysPtr) (off := 19) (a := 1) (b := 1) (fperm% j2)
  have j4 := vk_vsf_pair_join_off (base := polysPtr) (off := 19) (a := 2) (b := 1) (fperm% j3)
  exact fperm% j4

private theorem vk_vsf_ucont_split {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ F) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2621)) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2654)) (4 * 33) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 20)) 4 ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 21)) 4 ⋆ F) m := by
  have s1 := vk_vsf_pair_split_off (base := numsPtr) (off := 2588) (a := 66) (b := 33) (fperm% hm)
  have s2 := vk_vsf_pair_split_off (base := numsPtr) (off := 2588) (a := 33) (b := 33) (fperm% s1)
  have s3 := vk_vsf_pair_split_off (base := polysPtr) (off := 19) (a := 2) (b := 1) (fperm% s2)
  have s4 := vk_vsf_pair_split_off (base := polysPtr) (off := 19) (a := 1) (b := 1) (fperm% s3)
  exact fperm% s4

private theorem vk_vsf_degH_le {a b : Nat} (ha1 : 0 < a) (ha2 : a ≤ 33)
    (hb1 : 0 < b) (hb2 : b ≤ 13)
    (hNGt : ¬ (12 : BitVec 64).toNat <
      (2 ^ 64 - (1 : BitVec 64).toNat + a + (2 ^ 64 - (1 : BitVec 64).toNat + b)) % 2 ^ 64) :
    ((BitVec.ofNat 64 a - 1) + (BitVec.ofNat 64 b - 1)).toNat ≤ vkAlgMaxBivDeg := by
  have hL1 : (BitVec.ofNat 64 a - 1).toNat = a - 1 := by
    change (BitVec.ofNat 64 a - 1#64).toNat = _
    rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
      vkAlg_bv64_ofNat_toNat (by omega)]
  have hU1 : (BitVec.ofNat 64 b - 1).toNat = b - 1 := by
    change (BitVec.ofNat 64 b - 1#64).toNat = _
    rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
      vkAlg_bv64_ofNat_toNat (by omega)]
  rw [BitVec.toNat_add, hL1, hU1, Nat.mod_eq_of_lt (by omega)]
  rw [show (1 : BitVec 64).toNat = 1 from rfl, show (12 : BitVec 64).toNat = 12 from rfl,
    show 2 ^ 64 - 1 + a + (2 ^ 64 - 1 + b) = ((a - 1) + (b - 1)) + 2 ^ 64 * 2 by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hNGt
  have : vkAlgMaxBivDeg = 12 := rfl; omega

public theorem brep_vkalg_poly2_v_squarefree_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hDeriv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hRes : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec)
    (hLc : Γ.Has "brep_vkalg_poly2_lc_v" brepVkAlgPoly2LcVSpec)
    (hSample : Γ.Has "brep_vkalg_poly2_vsf_sample" brepVkAlgPoly2VsfSampleSpec)
    (hInterp : Γ.Has "brep_vkalg_poly2_vsf_interp" brepVkAlgPoly2VsfInterpSpec)
    (hUcont : Γ.Has "brep_vkalg_poly2_vsf_ucontent" brepVkAlgPoly2VsfUcontentSpec) :
    ∀ xs m Q X, brepVkAlgPoly2VSquarefreeSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_v_squarefree.body xs m Q X := by
  dsimp [brep_vkalg_poly2_v_squarefree]
  rintro ⟨arenaPtr, fPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_v_squarefree_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr,
      polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, lu, lv, su, outSu, st, grid, R,
      hGridIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
      (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ VkAlgWordSlots numsPtr (4 * 1710) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
        VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8) ⋆ R) m)
    have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
        VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ VkAlgWordSlots numsPtr (4 * 1710) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
        VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
        VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
    obtain ⟨hFRoR, hScrR⟩ := hRoR mR hRm
    have hFRo := vkAlgPoly2RoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hFRoR
    have hScr := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrR
    rcases hFRo with ⟨_, hLuSu, hSuLe, hLvLe, _, _, hLdLu, hLdLv, hLdSu, _⟩
    rcases hScr with ⟨_, _, _, _, _, _, _, _, hLdNums, _, hLdPolys, _, hLdBivs, _, _, _⟩
    obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
      (fperm% [VkAlgArenaPrefixAt] hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    obtain ⟨mB0, mRest0, huB0, hdjB0, ⟨hOSuLe, olu0, olv0, hOSep0⟩, hRest0⟩ := sep_iff.mp
      (fperm% hmEq0 : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ _) m)
    have hLdOSu : loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
      have hA : (array64 outPtr [outCPtr, olu0, olv0, BitVec.ofNat 64 outSu] ⋆ _) m :=
        fperm% (sep_iff.mpr ⟨mB0, mRest0, huB0, hdjB0, hOSep0, hRest0⟩)
      simpa using loadVal_array64 (i := 3) (by simp) hA
    have hMaxB : vkAlgMaxBivLen = 13 := rfl
    have hRet5_0 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
    obtain ⟨okZ1, okZ2, hmZ0⟩ := vk_vsf_poly2_zero_ok (st := st) (fperm% hm0)
    have hQZero : Q (1#64, ()) (storeMem (storeMem m i64 (outPtr + 8#64) 0#64) i64
        (outPtr + 16#64) 0#64) :=
      hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
        (fun _ => ⟨0, 0, fperm% hmZ0⟩) (fun h => absurd rfl h)
    have hmEq0H : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0 hOSep0 hRest0 hmZ0
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLu
    apply vk_vsf_cmp_ugt_false (lim := 13) (by omega) (by omega) (by decide)
    apply vk_vsf_load_ugt_false (lim := 13) hLdLv (by omega) (by omega) (by decide)
    apply vk_vsf_load2_ugt_false hLdLu hLdSu hLuSu (by omega) (by omega)
    apply vk_vsf_load_ugt_false (lim := 13) hLdOSu (by omega) (by omega) (by decide)
    apply wp_join_group (ts := []) (P := fun () mZ => mZ = m)
    · rintro _Jz ⟨⟩ _ rfl
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm okZ1; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm okZ2; exact hQZero
    intro Jz hJz
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdLv; sym =>
      fsteps_nogrp
      · ftactic => rfl
      ftactic =>
      have hLvPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lv ≠ 0)
      apply vkAlg_wp_load64 hLdLu; sym =>
        fsteps_nogrp
        · ftactic => rfl
        ftactic =>
        have hLuPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lu ≠ 0)
        apply vkAlg_wp_load64 hLdLv; sym =>
          fsteps_nogrp
          · ftactic =>
            exact vk_vsf_copy_poly2_wp hCopy hGridIn hFRoR (fperm% hmEq0H.val) hRet5_0
              (fun m' hm' => hQ 1#64 st m' vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
                (fun _ => ⟨lu, lv, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m'))⟩)
                (fun h => absurd rfl h))
          ftactic =>
          -- Main non-trivial path (lv >= 3): carve scratch bands!
          have hCarve := vk_vsf_sqf_carve (numsPtr := numsPtr) (polysPtr := polysPtr)
            (bivsPtr := bivsPtr) (fperm% hmEq0H.val)
          have hCarveH : VkAlgHide _ := ⟨hCarve⟩; clear hCarve hmEq0H
          have hI1203 := vkAlg_bv64_idx32_k (k := 1203#64) (c := BitVec.ofNat 64 (32 * 1203))
          have hI2555 := vkAlg_bv64_idx32_k (k := 2555#64) (c := BitVec.ofNat 64 (32 * 2555))
          have hI2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := BitVec.ofNat 64 (32 * 2588))
          have hI18 := vkAlg_bv64_idx32_k (k := 18#64) (c := BitVec.ofNat 64 (32 * 18))
          have hI19 := vkAlg_bv64_idx32_k (k := 19#64) (c := BitVec.ofNat 64 (32 * 19))
          -- Init dfv = &scr->bivs[0]
          apply vkAlg_wp_load64 hLdBivs; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdNums; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_idx32_0, hI1203]
          apply vk_vsf_wp_init4_poly2 (hdrPtr := bivsPtr)
            (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 1203)) (su := 13) (Nat.le_refl _)
            (fperm% hCarveH.val)
          intro m1 hm1
          have hSp16 := vk_vsf_p16_split
            (fperm% hm1 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ _) m1)
          clear hm1 hCarveH
          -- Call deriv_uv(arena, f, 1, dfv)
          apply vk_vsf_call_deriv_chk hDeriv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1203)) (outSu := 13) hWf hGridIn
            (fperm% hSp16) (fun mF hmF => vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR)
            (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
              have h16 := vk_vsf_p12_join (fperm% hmE :
                (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
                 VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) mE)
              have hDfvW := vk_vsf_p2_13_slot_w
                (fperm% h16 : (VkAlgPoly2BufSlot bivsPtr _ 13 ⋆ _) mE)
              have hUnc := vk_vsf_sqf_uncarve (fperm% hDfvW)
              exact hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE)
                (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
          intro st1 luD1 lvD1 m2 hWf1 hExt1 hm2
          have h16_2 := vk_vsf_p12_join (fperm% hm2 :
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 12 ⋆
             VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) m2)
          have hScr2 := vkAlgScratchHdrRoAt_lift (fperm% h16_2 : (_ ⋆ Eq mR) m2) hScrR
          have hm2H : VkAlgHide _ := ⟨h16_2⟩; clear hm2 h16_2
          sym => fsteps_nogrp; ftactic =>
          -- Init disc = &scr->polys[18]
          apply vkAlg_wp_load64 (vk_vsf_scr_polys hScr2); sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 (vk_vsf_scr_nums hScr2); sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [hI18, hI2555]
          apply vk_vsf_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 18))
            (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2555)) (cap := 33) (Nat.le_refl _)
            (fperm% hm2H.val)
          intro m3 hm3
          have hJ741 := vk_vsf_pair_join_off (base := numsPtr) (off := 462) (a := 642) (b := 99)
            (fperm% hm3)
          obtain ⟨mD1, gD1, hDfvM1, hGD1In, hDfvRo1, hm3Fr⟩ := vk_vsf_poly2_freeze
            (fperm% hJ741 : (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) m3)
          have hG1_1 := vkAlgPoly2GridInArena_extends hWf hWf1 hExt1 hGridIn
          clear hm3 hm2H hScr2 hJ741
          -- Call resultant_v(arena, f, dfv, disc, scr)
          apply vk_vsf_call_res_chk hRes (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2555)) (outCap := 33) hWf1 hG1_1 hGD1In
            (fperm% hm3Fr) (fun mF hmF =>
              ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
               vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mD1) mF) hDfvRo1,
               vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
            (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
              have hUnf := vkAlg_sep_eq_to_pred hDfvM1 (fperm% hmE : (_ ⋆ Eq mD1) mE)
              have hS741 := vk_vsf_pair_split_off (base := numsPtr) (off := 462) (a := 642)
                (b := 99) (fperm% hUnf)
              have hDfvW := vk_vsf_p2_13_at_w (fperm% hS741 :
                (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) mE)
              have hDiscW := vkAlgPoly1BufSlot_to_words (fperm% hDfvW :
                (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 ⋆ _) mE)
              have hUnc := vk_vsf_sqf_uncarve (fperm% hDiscW)
              exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt1 hExtE)
                (fun h => absurd h hNeE)
                (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
          intro st2 discCs m4 hWf2 hExt2 hm4
          have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
          have hUnf4 := vkAlg_sep_eq_to_pred hDfvM1 (fperm% hm4 : (_ ⋆ Eq mD1) m4)
          have hS741_4 := vk_vsf_pair_split_off (base := numsPtr) (off := 462) (a := 642) (b := 99)
            (fperm% hUnf4)
          obtain ⟨_, hDiscRo4⟩ := vkAlgPoly1BufAt_to_ro (fperm% hS741_4 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 discCs ⋆ _) m4)
          rcases hDiscRo4 with ⟨_, _, _, _, _, hLdDiscLen, _, _, _⟩
          have hS4Slot := vkAlgPoly1BufAt_to_slot_sep (fperm% hS741_4 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 discCs ⋆ _) m4)
          have hScr4 := vkAlgScratchHdrRoAt_lift (fperm% hS4Slot : (_ ⋆ Eq mR) m4) hScrR
          have hS4H : VkAlgHide _ := ⟨hS4Slot⟩
          clear hm4 hUnf4 hS741_4 hS4Slot hm3Fr hDfvM1 hDfvRo1
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdDiscLen; sym =>
            fsteps_nogrp
            · ftactic =>
              have hG1_2 := vkAlgPoly2GridInArena_extends hWf hWf2 hExt02 hGridIn
              have hUncErr : Q (5#64, ()) m4 := by
                have hDfvW := vk_vsf_p2_13_at_w (fperm% hS4H.val :
                  (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) m4)
                have hDiscW := vkAlgPoly1BufSlot_to_words (fperm% hDfvW :
                  (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 ⋆ _) m4)
                have hUnc := vk_vsf_sqf_uncarve (fperm% hDiscW)
                exact hQ 5#64 st2 m4 vkAlg_statusOk_5 hWf2 hExt02 (fun h => absurd h (by decide))
                  (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) m4)))
              exact vk_vsf_copy_poly2_wp hCopy hG1_2 hFRoR (fperm% hS4H.val) hUncErr
                (fun m' hm' => by
                  have hDfvW := vk_vsf_p2_13_at_w (fperm% hm' :
                    (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) m')
                  have hDiscW := vkAlgPoly1BufSlot_to_words (fperm% hDfvW :
                    (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 ⋆ _) m')
                  have hUnc := vk_vsf_sqf_uncarve (fperm% hDiscW)
                  exact hQ 1#64 st2 m' vkAlg_statusOk_1 hWf2 hExt02
                    (fun _ => ⟨lu, lv,
                      fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) m'))⟩)
                    (fun h => absurd rfl h))
            ftactic =>
            -- Pipeline: lc_v -> vsf_sample -> vsf_interp -> vsf_ucontent -> deriv_uv -> resultant_v
            have hG1_2 := vkAlgPoly2GridInArena_extends hWf hWf2 hExt02 hGridIn
            apply vkAlg_wp_load64 (vk_vsf_scr_polys hScr4); sym => fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI18]
            apply vk_vsf_call_lc_chk hLc (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2555))
              (outCap := 33) hG1_2 (fperm% hS4H.val)
              (fun mF hmF => vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR)
              (fun rcE mE hRcE hNeE hmE => by
                have hDfvW := vk_vsf_p2_13_at_w (fperm% hmE :
                  (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) mE)
                have hLcW := vkAlgPoly1BufSlot_to_words (fperm% hDfvW :
                  (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 ⋆ _) mE)
                have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                exact hQ rcE st2 mE hRcE hWf2 hExt02 (fun h => absurd h hNeE)
                  (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
            intro lcCs m5 hm5
            obtain ⟨mLc, lcPad, hLcM5, hLcIn, hLcRo, hm5Fr⟩ := vk_vsf_poly1_freeze (fperm% hm5 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) m5)
            have hLcRo5 := vkAlgPoly1RoAt_lift (fperm% hm5Fr : (_ ⋆ Eq mLc) m5) hLcRo
            rcases hLcRo5 with ⟨_, hLcLeCap, _, _, _, hLdLcLen, _, _, _⟩
            have hFRo5 := vkAlgPoly2RoAt_lift (fperm% hm5Fr : (_ ⋆ Eq mR) m5) hFRoR
            rcases hFRo5 with ⟨_, _, _, _, _, _, hLdLu5, _, _, _⟩
            have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
            have hRetErr5 : ∀ (rcE : BitVec 64), vkAlgStatusOk rcE → rcE ≠ 1#64 → Q (rcE, ()) m5 :=
              fun rcE hRcE hNeE => by
                have hDfvW := vk_vsf_p2_13_at_w (fperm% hm5 :
                  (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) m5)
                have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                  (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) m5)
                have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                exact hQ rcE st2 m5 hRcE hWf2 hExt02 (fun h => absurd h hNeE)
                  (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) m5)))
            have hm5FrH : VkAlgHide _ := ⟨hm5Fr⟩; clear hm5 hm5Fr hS4H hScr4
            sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdLcLen; sym =>
              fsteps_nogrp
              · ftactic => exact hRetErr5 3#64 vkAlg_statusOk_3 (by decide)
              ftactic =>
              have hLcPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 lcCs.length ≠ 0)
              apply vkAlg_wp_load64 hLdLcLen; sym => fsteps_nogrp; ftactic =>
              apply vkAlg_wp_load64 hLdLu5; sym =>
                fsteps_nogrp
                · ftactic => exact hRetErr5 5#64 vkAlg_statusOk_5 (by decide)
                ftactic =>
                let degHBv := (BitVec.ofNat 64 lcCs.length - 1) + (BitVec.ofNat 64 lu - 1)
                have hDegHLe : degHBv.toNat ≤ vkAlgMaxBivDeg := by
                  dsimp only at hLcLeCap
                  exact vk_vsf_degH_le hLcPos (by omega) hLuPos (by omega) (by assumption)
                have hJP2 := vk_vsf_sample_join (numsPtr := numsPtr) (polysPtr := polysPtr)
                  (fperm% hm5FrH.val)
                clear hm5FrH
                apply vk_vsf_call_sample_chk hSample (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                  (numsPtr := numsPtr) (polysPtr := polysPtr) (bivsPtr := bivsPtr)
                  (ratsPtr := ratsPtr) (lcv := ⟨lcCs, 33, lcPad⟩) hDegHLe hLvPos hG1_2 hLcIn
                  (fperm% hJP2) (fun mF hmF =>
                    ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
                     vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mLc) mF) hLcRo,
                     vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
                  (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                    have hUnf := vkAlg_sep_eq_to_pred hLcM5 (fperm% hmE : (_ ⋆ Eq mLc) mE)
                    have s4 := vk_vsf_sample_split (numsPtr := numsPtr) (polysPtr := polysPtr)
                      (fperm% hUnf)
                    have hDfvW := vk_vsf_p2_13_at_w (fperm% s4 :
                      (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) mE)
                    have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                      (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
                    have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                    exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt02 hExtE)
                      (fun h => absurd h hNeE)
                      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
                intro st3 dMax x0 samp hC hSu m6 hWf3 hExt3 hDLo hDHi hX0Lt hSLen hSIn hm6
                have hExt03 := vkAlgArenaExtends_trans hExt02 hExt3
                have hUnf6 := vkAlg_sep_eq_to_pred hLcM5 (fperm% hm6 : (_ ⋆ Eq mLc) m6)
                have hSP2 := vk_vsf_sample_split (numsPtr := numsPtr) (polysPtr := polysPtr)
                  (fperm% hUnf6)
                have hScr6 := vkAlgScratchHdrRoAt_lift (fperm% hSP2 : (_ ⋆ Eq mR) m6) hScrR
                have hLdX0 : loadVal m6 i64 (bivsPtr + 32#64 + 8#64) =
                    some (BitVec.ofNat 64 x0) := by
                  simpa using loadVal_array64 (i := 1) (by simp)
                    (fperm% hSP2 : (array64 (bivsPtr + 32#64) _ ⋆ _) m6)
                have hSP2H : VkAlgHide _ := ⟨hSP2⟩
                clear hm6 hUnf6 hSP2 hJP2 hLcM5 hLcRo
                sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 (vk_vsf_scr_bivs hScr6); sym => fsteps_nogrp; ftactic =>
                rw [vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)]
                apply vkAlg_wp_load64 hLdX0; sym => fsteps_nogrp; ftactic =>
                -- Call vsf_interp(arena, deg_h, x0, scr)
                apply vk_vsf_call_interp_chk hInterp (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                  (numsPtr := numsPtr) (polysPtr := polysPtr) (bivsPtr := bivsPtr)
                  (ratsPtr := ratsPtr) (hC := hC) (hSu := hSu) (dMax := dMax) (x0H := x0)
                  hDegHLe (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hX0Lt) hDLo hDHi hSLen
                  hSIn (fperm% hSP2H.val)
                  (fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR)
                  (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                    have hS338 := vk_vsf_pair_split_off (base := numsPtr) (off := 1372) (a := 169)
                      (b := 169) (fperm% hmE)
                    have hDfvW := vk_vsf_p2_13_at_w (fperm% hS338 :
                      (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) mE)
                    have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                      (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
                    have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                    exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt03 hExtE)
                      (fun h => absurd h hNeE)
                      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
                intro st4 hMaxU m7 hWf4 hExt4 _ hm7
                have hExt04 := vkAlgArenaExtends_trans hExt03 hExt4
                have hJP3_7 := vk_vsf_ucont_join (numsPtr := numsPtr) (polysPtr := polysPtr)
                  (fperm% hm7)
                clear hm7 hSP2H hScr6
                sym => fsteps_nogrp; ftactic =>
                -- Call vsf_ucontent(arena, out_sf, scr)
                apply vk_vsf_call_ucont_chk hUcont (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                  (outCPtr := outCPtr) (numsPtr := numsPtr) (polysPtr := polysPtr)
                  (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (hMaxU := hMaxU) (dMax := dMax)
                  (outSu := outSu) (fperm% hJP3_7)
                  (fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR)
                  (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                    have s4 := vk_vsf_ucont_split (numsPtr := numsPtr) (polysPtr := polysPtr)
                      (fperm% hmE)
                    have hDfvW := vk_vsf_p2_13_at_w (fperm% s4 :
                      (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) mE)
                    have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                      (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
                    have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                    exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt04 hExtE)
                      (fun h => absurd h hNeE)
                      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
                intro st5 luO lvO m8 hWf5 hExt5 hm8
                have hExt05 := vkAlgArenaExtends_trans hExt04 hExt5
                have s4 := vk_vsf_ucont_split (numsPtr := numsPtr) (polysPtr := polysPtr)
                  (fperm% hm8)
                have hDfvSl := vkAlgPoly2BufAt_to_slot_sep (fperm% s4 :
                  (VkAlgPoly2BufAt bivsPtr _ 13 st1 luD1 lvD1 ⋆ _) m8)
                have hSp16_8 := vk_vsf_p16_split
                  (fperm% hDfvSl : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st5 16 ⋆ _) m8)
                obtain ⟨mOut, gOut, hOutM8, hGOutIn, hOutRo, hm8Fr⟩ := vk_vsf_poly2_freeze
                  (fperm% hSp16_8 : (VkAlgPoly2BufAt outPtr outCPtr outSu st5 luO lvO ⋆ _) m8)
                clear hm8 hJP3_7 s4 hDfvSl hSp16_8
                sym => fsteps_nogrp; ftactic =>
                -- Call deriv_uv(arena, out_sf, 1, dfv)
                apply vk_vsf_call_deriv_chk hDeriv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                  (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1203)) (outSu := 13) hWf5 hGOutIn
                  (fperm% hm8Fr) (fun mF hmF =>
                    vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mOut) mF) hOutRo)
                  (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                    have hUnf := vkAlg_sep_eq_to_pred hOutM8 (fperm% hmE : (_ ⋆ Eq mOut) mE)
                    have h16 := vk_vsf_p12_join (fperm% hUnf :
                      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
                       VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) mE)
                    have hOutSl := vkAlgPoly2BufAt_to_slot_sep (fperm% h16 :
                      (VkAlgPoly2BufAt outPtr outCPtr outSu st5 luO lvO ⋆ _) mE)
                    have hDfvW := vk_vsf_p2_13_slot_w (fperm% hOutSl :
                      (VkAlgPoly2BufSlot bivsPtr _ 13 ⋆ _) mE)
                    have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                      (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
                    have hUnc := vk_vsf_sqf_uncarve (fperm% hLcW)
                    exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt05 hExtE)
                      (fun h => absurd h hNeE)
                      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
                intro st6 luD6 lvD6 m9 hWf6 hExt6 hm9
                have hExt06 := vkAlgArenaExtends_trans hExt05 hExt6
                have h16_9 := vk_vsf_p12_join (fperm% hm9 :
                  (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st6 12 ⋆
                   VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) m9)
                have hScr9 := vkAlgScratchHdrRoAt_lift (fperm% h16_9 : (_ ⋆ Eq mR) m9) hScrR
                have h16_9H : VkAlgHide _ := ⟨h16_9⟩; clear hm9 h16_9 hm8Fr
                sym => fsteps_nogrp; ftactic =>
                -- Init pv = &scr->polys[19], c = &scr->poly_nums[2588], cap = 33, len = 0
                apply vkAlg_wp_load64 (vk_vsf_scr_polys hScr9); sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 (vk_vsf_scr_nums hScr9); sym => fsteps_nogrp; ftactic =>
                (try dsimp only); rw [hI19, hI2588]
                apply vk_vsf_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
                  (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (cap := 33) (Nat.le_refl _)
                  (fperm% h16_9H.val)
                intro m10 hm10
                have hJ741_10 := vk_vsf_pair_join_off (base := numsPtr) (off := 462) (a := 642)
                  (b := 99) (fperm% hm10)
                obtain ⟨mD6, gD6, hDfvM6, hGD6In, hDfvRo6, hm10Fr⟩ := vk_vsf_poly2_freeze
                  (fperm% hJ741_10 : (VkAlgPoly2BufAt bivsPtr _ 13 st6 luD6 lvD6 ⋆ _) m10)
                have hGOut6 := vkAlgPoly2GridInArena_extends hWf5 hWf6 hExt6 hGOutIn
                clear hm10 hJ741_10 h16_9H hScr9
                -- Call resultant_v(arena, out_sf, dfv, pv, scr)
                apply vk_vsf_call_res_chk hRes (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                  (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (outCap := 33) hWf6 hGOut6
                  hGD6In (fperm% hm10Fr) (fun mF hmF =>
                    ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mOut) mF) hOutRo,
                     vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mD6) mF) hDfvRo6,
                     vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
                  (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                    have hUnf1 := vkAlg_sep_eq_to_pred hOutM8 (fperm% hmE : (_ ⋆ Eq mOut) mE)
                    have hUnf2 := vkAlg_sep_eq_to_pred hDfvM6 (fperm% hUnf1 : (_ ⋆ Eq mD6) mE)
                    have hS741 := vk_vsf_pair_split_off (base := numsPtr) (off := 462) (a := 642)
                      (b := 99) (fperm% hUnf2)
                    have hOutSl := vkAlgPoly2BufAt_to_slot_sep (fperm% hS741 :
                      (VkAlgPoly2BufAt outPtr outCPtr outSu st5 luO lvO ⋆ _) mE)
                    have hDfvW := vk_vsf_p2_13_at_w (fperm% hOutSl :
                      (VkAlgPoly2BufAt bivsPtr _ 13 st6 luD6 lvD6 ⋆ _) mE)
                    have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                      (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) mE)
                    have hPvW := vkAlgPoly1BufSlot_to_words (fperm% hLcW :
                      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) mE)
                    have hUnc := vk_vsf_sqf_uncarve (fperm% hPvW)
                    exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt06 hExtE)
                      (fun h => absurd h hNeE)
                      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) mE))))
                intro st7 pvCs m11 hWf7 hExt7 hm11
                have hExt07 := vkAlgArenaExtends_trans hExt06 hExt7
                have hExt57 := vkAlgArenaExtends_trans hExt6 hExt7
                have hUnf1 := vkAlg_sep_eq_to_pred hOutM8 (fperm% hm11 : (_ ⋆ Eq mOut) m11)
                have hUnf2 := vkAlg_sep_eq_to_pred hDfvM6 (fperm% hUnf1 : (_ ⋆ Eq mD6) m11)
                have hS741 := vk_vsf_pair_split_off (base := numsPtr) (off := 462) (a := 642)
                  (b := 99) (fperm% hUnf2)
                obtain ⟨_, hPvRo⟩ := vkAlgPoly1BufAt_to_ro (fperm% hS741 :
                  (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st7 pvCs ⋆ _) m11)
                rcases hPvRo with ⟨_, _, _, _, _, hLdPvLen, _, _, _⟩
                have hOutExt := vkAlgPoly2BufAt_extends hWf5 hWf7 hExt57 (fperm% hS741 :
                  (VkAlgPoly2BufAt outPtr outCPtr outSu st5 luO lvO ⋆ _) m11)
                have hDfvW := vk_vsf_p2_13_at_w (fperm% hOutExt :
                  (VkAlgPoly2BufAt bivsPtr _ 13 st6 luD6 lvD6 ⋆ _) m11)
                have hLcW := vkAlgPoly1BufAt_to_words (fperm% hDfvW :
                  (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 18)) _ 33 st2 lcCs ⋆ _) m11)
                have hPvW := vkAlgPoly1BufAt_to_words (fperm% hLcW :
                  (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st7 pvCs ⋆ _) m11)
                have hUnc := vk_vsf_sqf_uncarve (fperm% hPvW)
                have hFinal : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st7 16 ⋆
                    VkAlgPoly2BufAt outPtr outCPtr outSu st7 luO lvO ⋆
                    VkAlgWordSlots numsPtr (4 * 1710) ⋆
                    VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
                    VkAlgWordSlots polysPtr (4 * 22) ⋆ VkAlgWordSlots bivsPtr (4 * 2) ⋆
                    VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m11 :=
                  fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hUnc : (_ ⋆ Eq mR) m11))
                have hFinalH : VkAlgHide _ := ⟨hFinal⟩
                clear hm11 hUnf1 hUnf2 hS741 hOutExt hDfvW hLcW hPvW hUnc hFinal hm10Fr
                  hOutM8 hDfvM6
                sym => fsteps_nogrp; ftactic =>
                apply vkAlg_wp_load64 hLdPvLen; sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hSl := vkAlgPoly2BufAt_to_slot_sep (fperm% hFinalH.val :
                      (VkAlgPoly2BufAt outPtr outCPtr outSu st7 luO lvO ⋆ _) m11)
                    exact hQ 6#64 st7 m11 vkAlg_statusOk_6 hWf7 hExt07
                      (fun h => absurd h (by decide)) (fun _ => fperm% hSl)
                  · ftactic =>
                    exact hQ 1#64 st7 m11 vkAlg_statusOk_1 hWf7 hExt07
                      (fun _ => ⟨luO, lvO, hFinalH.val⟩) (fun h => absurd rfl h)

/-! ## 3. Function 21: `brep_vkalg_poly2_disc_v_wp` -/

private theorem vk_vsf_disc_carve {numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : 3584 ≤ nCap) (hp : 32 ≤ pCap) (hb : 8 ≤ bCap) (hr : 16 ≤ rCap)
    (hm : (VkAlgWordSlots numsPtr (4 * nCap) ⋆ VkAlgWordSlots polysPtr (4 * pCap) ⋆
           VkAlgWordSlots bivsPtr (4 * bCap) ⋆ VkAlgWordSlots ratsPtr (8 * rCap) ⋆ F) m) :
    (VkAlgWordSlots numsPtr (4 * 1710) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) (4 * 169) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1879)) (4 * 169) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 507) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * (nCap - 2687)) ⋆
     VkAlgWordSlots polysPtr (4 * 22) ⋆
     VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) (4 * (pCap - 22)) ⋆
     VkAlgWordSlots bivsPtr (4 * 2) ⋆
     VkAlgWordSlots (bivsPtr + 64#64) 4 ⋆
     VkAlgWordSlots (bivsPtr + 96#64) 4 ⋆
     VkAlgWordSlots (bivsPtr + 128#64) 4 ⋆
     VkAlgWordSlots (bivsPtr + 160#64) (4 * (bCap - 5)) ⋆
     VkAlgWordSlots ratsPtr 8 ⋆
     VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
     VkAlgWordSlots (ratsPtr + 128#64) (8 * (rCap - 2)) ⋆ F) m := by
  have n1 := vkAlgWordSlots_split_sep (n := 4 * nCap) (4 * 1710) (by omega) (fperm% hm)
  rw [show 8 * (4 * 1710) = 32 * 1710 by decide, show 4 * nCap - 4 * 1710 = 4 * (nCap - 1710) by
    omega] at n1
  have n2 := vkAlgWordSlots_split_sep (n := 4 * (nCap - 1710)) (4 * 169) (by omega)
    (fperm% n1 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1710 + 8 * (4 * 169) = 32 * 1879 by decide,
    show 4 * (nCap - 1710) - 4 * 169 = 4 * (nCap - 1879) by omega] at n2
  have n3 := vkAlgWordSlots_split_sep (n := 4 * (nCap - 1879)) (4 * 169) (by omega)
    (fperm% n2 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1879)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 1879 + 8 * (4 * 169) = 32 * 2048 by decide,
    show 4 * (nCap - 1879) - 4 * 169 = 4 * (nCap - 2048) by omega] at n3
  have n4 := vkAlgWordSlots_split_sep (n := 4 * (nCap - 2048)) (4 * 507) (by omega)
    (fperm% n3 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 2048 + 8 * (4 * 507) = 32 * 2555 by decide,
    show 4 * (nCap - 2048) - 4 * 507 = 4 * (nCap - 2555) by omega] at n4
  have n5 := vkAlgWordSlots_split_sep (n := 4 * (nCap - 2555)) (4 * 132) (by omega)
    (fperm% n4 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) _ ⋆ _) m)
  rw [vkAlg_bv64_add_ofNat, show 32 * 2555 + 8 * (4 * 132) = 32 * 2687 by decide,
    show 4 * (nCap - 2555) - 4 * 132 = 4 * (nCap - 2687) by omega] at n5
  have p1 := vkAlgWordSlots_split_sep (n := 4 * pCap) (4 * 22) (by omega)
    (fperm% n5 : (VkAlgWordSlots polysPtr _ ⋆ _) m)
  rw [show 8 * (4 * 22) = 32 * 22 by decide,
    show 4 * pCap - 4 * 22 = 4 * (pCap - 22) by omega] at p1
  have b1 := vkAlgWordSlots_split_sep (n := 4 * bCap) (4 * 2) (by omega)
    (fperm% p1 : (VkAlgWordSlots bivsPtr _ ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 2)) = 64#64 from rfl,
    show 4 * bCap - 4 * 2 = 4 * (bCap - 2) by omega] at b1
  have b2 := vkAlgWordSlots_split_sep (n := 4 * (bCap - 2)) 4 (by omega)
    (fperm% b1 : (VkAlgWordSlots (bivsPtr + 64#64) _ ⋆ _) m)
  rw [show bivsPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 96#64 by
      rw [BitVec.add_assoc]; rfl,
    show 4 * (bCap - 2) - 4 = 4 * (bCap - 3) by omega] at b2
  have b3 := vkAlgWordSlots_split_sep (n := 4 * (bCap - 3)) 4 (by omega)
    (fperm% b2 : (VkAlgWordSlots (bivsPtr + 96#64) _ ⋆ _) m)
  rw [show bivsPtr + 96#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 128#64 by
      rw [BitVec.add_assoc]; rfl,
    show 4 * (bCap - 3) - 4 = 4 * (bCap - 4) by omega] at b3
  have b4 := vkAlgWordSlots_split_sep (n := 4 * (bCap - 4)) 4 (by omega)
    (fperm% b3 : (VkAlgWordSlots (bivsPtr + 128#64) _ ⋆ _) m)
  rw [show bivsPtr + 128#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 160#64 by
      rw [BitVec.add_assoc]; rfl,
    show 4 * (bCap - 4) - 4 = 4 * (bCap - 5) by omega] at b4
  have r1 := vkAlgWordSlots_split_sep (n := 8 * rCap) 8 (by omega)
    (fperm% b4 : (VkAlgWordSlots ratsPtr _ ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, show 8 * rCap - 8 = 8 * (rCap - 1) by omega]
    at r1
  have r2 := vkAlgWordSlots_split_sep (n := 8 * (rCap - 1)) 8 (by omega)
    (fperm% r1 : (VkAlgWordSlots (ratsPtr + 64#64) _ ⋆ _) m)
  rw [show ratsPtr + 64#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 128#64 by
      rw [BitVec.add_assoc]; rfl,
    show 8 * (rCap - 1) - 8 = 8 * (rCap - 2) by omega] at r2
  exact fperm% r2

private theorem vk_vsf_disc_uncarve {numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : 3584 ≤ nCap) (hp : 32 ≤ pCap) (hb : 8 ≤ bCap) (hr : 16 ≤ rCap)
    (hm : (VkAlgWordSlots numsPtr (4 * 1710) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1879)) (4 * 169) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 507) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * (nCap - 2687)) ⋆
           VkAlgWordSlots polysPtr (4 * 22) ⋆
           VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) (4 * (pCap - 22)) ⋆
           VkAlgWordSlots bivsPtr (4 * 2) ⋆
           VkAlgWordSlots (bivsPtr + 64#64) 4 ⋆
           VkAlgWordSlots (bivsPtr + 96#64) 4 ⋆
           VkAlgWordSlots (bivsPtr + 128#64) 4 ⋆
           VkAlgWordSlots (bivsPtr + 160#64) (4 * (bCap - 5)) ⋆
           VkAlgWordSlots ratsPtr 8 ⋆
           VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
           VkAlgWordSlots (ratsPtr + 128#64) (8 * (rCap - 2)) ⋆ F) m) :
    (VkAlgWordSlots numsPtr (4 * nCap) ⋆ VkAlgWordSlots polysPtr (4 * pCap) ⋆
     VkAlgWordSlots bivsPtr (4 * bCap) ⋆ VkAlgWordSlots ratsPtr (8 * rCap) ⋆ F) m := by
  have r2 := vkAlgWordSlots_join_sep (base := ratsPtr + 64#64) (n := 8 * (rCap - 1)) 8 (by omega)
    (by rw [show ratsPtr + 64#64 + BitVec.ofNat 64 (8 * 8) = ratsPtr + 128#64 by
          rw [BitVec.add_assoc]; rfl, show 8 * (rCap - 1) - 8 = 8 * (rCap - 2) by omega]
        exact fperm% hm)
  have r1 := vkAlgWordSlots_join_sep (base := ratsPtr) (n := 8 * rCap) 8 (by omega)
    (by rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl, show 8 * rCap - 8 = 8 * (rCap - 1) by
          omega]; exact fperm% r2)
  have b4 := vkAlgWordSlots_join_sep (base := bivsPtr + 128#64) (n := 4 * (bCap - 4)) 4 (by omega)
    (by rw [show bivsPtr + 128#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 160#64 by
          rw [BitVec.add_assoc]; rfl, show 4 * (bCap - 4) - 4 = 4 * (bCap - 5) by omega]
        exact fperm% r1)
  have b3 := vkAlgWordSlots_join_sep (base := bivsPtr + 96#64) (n := 4 * (bCap - 3)) 4 (by omega)
    (by rw [show bivsPtr + 96#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 128#64 by
          rw [BitVec.add_assoc]; rfl, show 4 * (bCap - 3) - 4 = 4 * (bCap - 4) by omega]
        exact fperm% b4)
  have b2 := vkAlgWordSlots_join_sep (base := bivsPtr + 64#64) (n := 4 * (bCap - 2)) 4 (by omega)
    (by rw [show bivsPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = bivsPtr + 96#64 by
          rw [BitVec.add_assoc]; rfl, show 4 * (bCap - 2) - 4 = 4 * (bCap - 3) by omega]
        exact fperm% b3)
  have b1 := vkAlgWordSlots_join_sep (base := bivsPtr) (n := 4 * bCap) (4 * 2) (by omega)
    (by rw [show BitVec.ofNat 64 (8 * (4 * 2)) = 64#64 from rfl,
          show 4 * bCap - 4 * 2 = 4 * (bCap - 2) by omega]; exact fperm% b2)
  have p1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * pCap) (4 * 22) (by omega)
    (by rw [show 8 * (4 * 22) = 32 * 22 by decide, show 4 * pCap - 4 * 22 = 4 * (pCap - 22) by
          omega]; exact fperm% b1)
  have n5 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 2555))
    (n := 4 * (nCap - 2555)) (4 * 132) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 2555 + 8 * (4 * 132) = 32 * 2687 by decide,
          show 4 * (nCap - 2555) - 4 * 132 = 4 * (nCap - 2687) by omega]; exact fperm% p1)
  have n4 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 2048))
    (n := 4 * (nCap - 2048)) (4 * 507) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 2048 + 8 * (4 * 507) = 32 * 2555 by decide,
          show 4 * (nCap - 2048) - 4 * 507 = 4 * (nCap - 2555) by omega]; exact fperm% n5)
  have n3 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1879))
    (n := 4 * (nCap - 1879)) (4 * 169) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 1879 + 8 * (4 * 169) = 32 * 2048 by decide,
          show 4 * (nCap - 1879) - 4 * 169 = 4 * (nCap - 2048) by omega]; exact fperm% n4)
  have n2 := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * 1710))
    (n := 4 * (nCap - 1710)) (4 * 169) (by omega)
    (by rw [vkAlg_bv64_add_ofNat, show 32 * 1710 + 8 * (4 * 169) = 32 * 1879 by decide,
          show 4 * (nCap - 1710) - 4 * 169 = 4 * (nCap - 1879) by omega]; exact fperm% n3)
  have n1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * nCap) (4 * 1710) (by omega)
    (by rw [show 8 * (4 * 1710) = 32 * 1710 by decide,
          show 4 * nCap - 4 * 1710 = 4 * (nCap - 1710) by omega]; exact fperm% n2)
  exact fperm% n1

public theorem brep_vkalg_poly2_disc_v_wp (Γ : Env)
    (hSqf : Γ.Has "brep_vkalg_poly2_v_squarefree" brepVkAlgPoly2VSquarefreeSpec)
    (hDeriv : Γ.Has "brep_vkalg_poly2_deriv_uv" brepVkAlgPoly2DerivUvSpec)
    (hRes : Γ.Has "brep_vkalg_poly2_resultant_v" brepVkAlgPoly2ResultantVSpec) :
    ∀ xs m Q X, brepVkAlgPoly2DiscVSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_disc_v.body xs m Q X := by
  dsimp [brep_vkalg_poly2_disc_v]
  rintro ⟨arenaPtr, fPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_disc_v_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hFP, hOP, hSP, outCPtr, lu, lv, su, outCap, st, grid, R,
      hGridIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  · obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
      (fperm% hm0 : ((VkAlgArenaAt arenaPtr st ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgScratchAt scrPtr) ⋆ R) m)
    have hmEq0 : (VkAlgArenaAt arenaPtr st ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
        VkAlgScratchAt scrPtr ⋆ Eq mR) m :=
      fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
    have hFRoR := hRoR mR hRm
    obtain ⟨limbsPtr, tmpPtr, hmA0⟩ := vkAlgArenaAt_open (fperm% hmEq0)
    obtain ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
      hn1, hn2, hp1, hp2, hb1, hb2, hr1, hr2, hmS0⟩ := vkAlgScratchAt_open
        (fperm% hmA0 : (VkAlgScratchAt scrPtr ⋆ _) m)
    obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
      (fperm% [VkAlgArenaPrefixAt] hmS0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
    obtain ⟨mHdr, mBody, huH, hdjH, hHdr, hBody⟩ := sep_iff.mp
      (fperm% hmS0 : (array64 scrPtr _ ⋆ _) m)
    have hmFr0 : (Eq mHdr ⋆ _) m := sep_iff.mpr ⟨mHdr, mBody, huH, hdjH, rfl, hBody⟩
    have hScrH : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr
        nCap pCap bCap rCap mHdr :=
      vkAlgScratchHdr_to_ro hn1 hn2 hp1 hp2 hb1 hb2 hr1 hr2 (by rwa [sep_emp])
    have hCarve := vk_vsf_disc_carve hn1 hp1 hb1 hr1 (fperm% hmFr0)
    have hScr0 := vkAlgScratchHdrRoAt_lift (fperm% hCarve : (_ ⋆ Eq mHdr) m) hScrH
    rcases hScr0 with ⟨_, _, _, _, _, _, _, _, hLdNums, hLdNCap, _, _, hLdBivs, hLdBCap, _, _⟩
    have hMaxV : vkAlgMaxCount = 0x0FFFFFFF := rfl
    have hClose : ∀ {stE : VkAlgArenaState} {P : Mem 64 → Prop} {mE : Mem 64},
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆ P ⋆
         VkAlgWordSlots numsPtr (4 * 1710) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1710)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1879)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 507) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * (nCap - 2687)) ⋆
         VkAlgWordSlots polysPtr (4 * 22) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) (4 * (pCap - 22)) ⋆
         VkAlgWordSlots bivsPtr (4 * 2) ⋆ VkAlgWordSlots (bivsPtr + 64#64) 4 ⋆
         VkAlgWordSlots (bivsPtr + 96#64) 4 ⋆ VkAlgWordSlots (bivsPtr + 128#64) 4 ⋆
         VkAlgWordSlots (bivsPtr + 160#64) (4 * (bCap - 5)) ⋆
         VkAlgWordSlots ratsPtr 8 ⋆ VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
         VkAlgWordSlots (ratsPtr + 128#64) (8 * (rCap - 2)) ⋆ Eq mHdr ⋆ Eq mR) mE →
        (VkAlgArenaAt arenaPtr stE ⋆ P ⋆ VkAlgScratchAt scrPtr ⋆ R) mE := fun {stE P mE} hmE => by
      have hUnc := vk_vsf_disc_uncarve hn1 hp1 hb1 hr1 (fperm% hmE)
      have hHdrBack := vkAlg_sep_eq_to_pred hHdr (fperm% hUnc : (_ ⋆ Eq mHdr) mE)
      have hScrC := vkAlgScratchAt_close hn1 hn2 hp1 hp2 hb1 hb2 hr1 hr2 (fperm% hHdrBack)
      have hArC := vkAlgArenaAt_close (fperm% hScrC)
      exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hArC : (_ ⋆ Eq mR) mE))
    have hCarveH : VkAlgHide _ := ⟨hCarve⟩
    clear hm0 hmEq0 hmA0 hmS0 hmFr0 hCarve hBody
    have hIB3 := vkAlg_bv64_idx32_k (k := 3#64) (c := 96#64)
    have hIB4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
    have hI1710 := vkAlg_bv64_idx32_k (k := 1710#64) (c := BitVec.ofNat 64 (32 * 1710))
    have hI1879 := vkAlg_bv64_idx32_k (k := 1879#64) (c := BitVec.ofNat 64 (32 * 1879))
    sym => fsteps_nogrp; ftactic =>
    (try dsimp only); rw [hIB3, hI1710]
    apply vk_vsf_wp_init4_poly2 (hdrPtr := bivsPtr + 96#64)
      (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 1710)) (su := 13) (Nat.le_refl _)
      (fperm% hCarveH.val)
    intro m1 hm1
    have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mHdr) m1) hScrH
    have hm1H : VkAlgHide _ := ⟨hm1⟩; clear hm1 hCarveH
    apply vkAlg_wp_load64 hScr1.2.2.2.2.2.2.2.2.1; sym => fsteps_nogrp; ftactic =>
    (try dsimp only); rw [hIB4, hI1879]
    apply vk_vsf_wp_init4_poly2 (hdrPtr := bivsPtr + 128#64)
      (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 1879)) (su := 13) (Nat.le_refl _)
      (fperm% hm1H.val)
    intro m2 hm2
    clear hm1H hScr1
    -- Call v_squarefree(arena, f, fsf, scr)
    apply vk_vsf_call_sqf_chk hSqf (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
      (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1710)) (numsPtr := numsPtr) (polysPtr := polysPtr)
      (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outSu := 13) hWf hGridIn (fperm% hm2)
      (fun mF hmF =>
        ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
         vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mHdr) mF) hScrH⟩)
      (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
        have hFsfW := vkAlgPoly2BufSlot_to_words (fperm% hmE :
          (VkAlgPoly2BufSlot (bivsPtr + 96#64) _ 13 ⋆ _) mE)
        have hDfvW := vkAlgPoly2BufSlot_to_words (fperm% hFsfW :
          (VkAlgPoly2BufSlot (bivsPtr + 128#64) _ 13 ⋆ _) mE)
        exact hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE)
          (fun _ => hClose (fperm% hDfvW)))
    intro st1 lu1 lv1 m3 hWf1 hExt1 hm3
    obtain ⟨mFsf, gFsf, hFsfM3, hGFsfIn, hFsfRo, hm3Fr⟩ := vk_vsf_poly2_freeze (fperm% hm3 :
      (VkAlgPoly2BufAt (bivsPtr + 96#64) (numsPtr + BitVec.ofNat 64 (32 * 1710)) 13 st1 lu1 lv1 ⋆
        _) m3)
    have hFsfRo3 := vkAlgPoly2RoAt_lift (fperm% hm3Fr : (_ ⋆ Eq mFsf) m3) hFsfRo
    rcases hFsfRo3 with ⟨_, _, _, _, _, _, _, hLdFsfLv, _, _⟩
    have hm3H : VkAlgHide _ := ⟨hm3⟩; have hm3FrH : VkAlgHide _ := ⟨hm3Fr⟩
    clear hm3 hm3Fr
    sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_load64 hLdFsfLv; sym =>
      fsteps_nogrp
      · ftactic =>
        obtain ⟨ok0, hmZ⟩ := vk_vsf_poly1_zero_ok (st := st1) (fperm% hm3H.val)
        apply vkAlg_wp_store64_imm ok0
        have hFsfW := vkAlgPoly2BufAt_to_words (fperm% hmZ :
          (VkAlgPoly2BufAt (bivsPtr + 96#64) _ 13 st1 lu1 lv1 ⋆ _) _)
        have hDfvW := vkAlgPoly2BufSlot_to_words (fperm% hFsfW :
          (VkAlgPoly2BufSlot (bivsPtr + 128#64) _ 13 ⋆ _) _)
        exact hQ 1#64 st1 _ vkAlg_statusOk_1 hWf1 hExt1 (fun _ => ⟨[], hClose (fperm% hDfvW)⟩)
          (fun h => absurd rfl h)
      ftactic =>
      -- Call deriv_uv(arena, fsf, 1, dfv)
      have hSp16 := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4)
        (fperm% hm3FrH.val : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 16 ⋆ _) m3)
      rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide] at hSp16
      clear hm3H hm3FrH
      apply vk_vsf_call_deriv_chk hDeriv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
        (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 1879)) (outSu := 13) hWf1 hGFsfIn
        (fperm% hSp16) (fun mF hmF => vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mFsf) mF) hFsfRo)
        (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
          have hUnf := vkAlg_sep_eq_to_pred hFsfM3 (fperm% hmE : (_ ⋆ Eq mFsf) mE)
          have h16 := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4)
            (by rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
                exact fperm% hUnf)
          have hFsfW := vkAlgPoly2BufAt_to_words (fperm% h16 :
            (VkAlgPoly2BufAt (bivsPtr + 96#64) _ 13 st1 lu1 lv1 ⋆ _) mE)
          have hDfvW := vkAlgPoly2BufSlot_to_words (fperm% hFsfW :
            (VkAlgPoly2BufSlot (bivsPtr + 128#64) _ 13 ⋆ _) mE)
          exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt1 hExtE)
            (fun h => absurd h hNeE) (fun _ => hClose (fperm% hDfvW)))
      intro st2 lu2 lv2 m4 hWf2 hExt2 hm4
      have hExt02 := vkAlgArenaExtends_trans hExt1 hExt2
      have h16_4 := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4)
        (by rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
            exact fperm% hm4)
      obtain ⟨mDfv, gDfv, hDfvM4, hGDfvIn, hDfvRo, hm4Fr⟩ := vk_vsf_poly2_freeze (fperm% h16_4 :
        (VkAlgPoly2BufAt (bivsPtr + 128#64) (numsPtr + BitVec.ofNat 64 (32 * 1879)) 13 st2 lu2 lv2
          ⋆ _) m4)
      -- Carve nums[462..1202] from nums[0..1709] and polys[14..15] from polys[0..21]
      have hCN := vkAlgWordSlots_carve (base := numsPtr) (n := 4 * 1710) (4 * 462) (4 * 741)
        (by decide) (fperm% hm4Fr : (VkAlgWordSlots numsPtr (4 * 1710) ⋆ _) m4)
      rw [show 8 * (4 * 462) = 32 * 462 by decide] at hCN
      have hCP := vkAlgWordSlots_carve (base := polysPtr) (n := 4 * 22) (4 * 14) (4 * 2)
        (by decide) (fperm% hCN : (VkAlgWordSlots polysPtr (4 * 22) ⋆ _) m4)
      rw [show 8 * (4 * 14) = 32 * 14 by decide] at hCP
      have hGFsf2 := vkAlgPoly2GridInArena_extends hWf1 hWf2 hExt2 hGFsfIn
      clear hm4 h16_4 hm4Fr hCN
      sym => fsteps_nogrp; ftactic =>
      -- Tail call: return resultant_v(arena, fsf, dfv, out_disc, scr)
      by_cases hNullR : arenaPtr = 0#64 ∨ bivsPtr + 96#64 = 0#64 ∨ bivsPtr + 128#64 = 0#64 ∨
          outPtr = 0#64 ∨ scrPtr = 0#64
      · apply wp_call_of_spec; apply hRes
        dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
        left; refine ⟨hNullR, ?_⟩
        have hUP := vkAlgWordSlots_uncarve (base := polysPtr) (n := 4 * 22) (4 * 14) (4 * 2)
          (by decide) (by rw [show 8 * (4 * 14) = 32 * 14 by decide]; exact fperm% hCP)
        have hUN := vkAlgWordSlots_uncarve (base := numsPtr) (n := 4 * 1710) (4 * 462) (4 * 741)
          (by decide) (by rw [show 8 * (4 * 462) = 32 * 462 by decide]; exact fperm% hUP)
        have hU1 := vkAlg_sep_eq_to_pred hFsfM3 (fperm% hUN : (_ ⋆ Eq mFsf) m4)
        have hU2 := vkAlg_sep_eq_to_pred hDfvM4 (fperm% hU1 : (_ ⋆ Eq mDfv) m4)
        have hFsfW := vkAlgPoly2BufAt_to_words (fperm% hU2 :
          (VkAlgPoly2BufAt (bivsPtr + 96#64) _ 13 st1 lu1 lv1 ⋆ _) m4)
        have hDfvW := vkAlgPoly2BufAt_to_words (fperm% hFsfW :
          (VkAlgPoly2BufAt (bivsPtr + 128#64) _ 13 st2 lu2 lv2 ⋆ _) m4)
        exact hQ 3#64 st2 m4 vkAlg_statusOk_3 hWf2 hExt02 (fun h => absurd h (by decide))
          (fun _ => hClose (fperm% hDfvW))
      · have hB3Ne : bivsPtr + 96#64 ≠ 0#64 := fun h => hNullR (Or.inr (Or.inl h))
        have hB4Ne : bivsPtr + 128#64 ≠ 0#64 := fun h => hNullR (Or.inr (Or.inr (Or.inl h)))
        apply wp_call_of_spec; apply hRes
        dsimp only [vals, Arg.val, brepVkAlgPoly2ResultantVSpec]
        right; refine ⟨hAP, hB3Ne, hB4Ne, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr,
          bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, lu1, lv1, 13, lu2, lv2, 13, st2, gFsf,
          gDfv, _, hGFsf2, hGDfvIn, fperm% hCP, fun mF hmF =>
            ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mFsf) mF) hFsfRo,
             vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mDfv) mF) hDfvRo,
             vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mHdr) mF) hScrH⟩, ?_⟩
        intro rc3 st3 m5 hRc3 hWf3 hExt3 h3Ok h3Err
        have hWrap : ∀ {P : Mem 64 → Prop},
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st3 16 ⋆ P ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 462)) (4 * 741) ⋆
             VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 14)) (4 * 2) ⋆
             VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆
             VkAlgWordSlots polysPtr (4 * 14) ⋆
             VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 14 + 4 * 2)))
               (4 * 22 - (4 * 14 + 4 * 2)) ⋆
             VkAlgWordSlots numsPtr (4 * 462) ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 462 + 4 * 741)))
               (4 * 1710 - (4 * 462 + 4 * 741)) ⋆
             Eq mDfv ⋆ Eq mFsf ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2048)) (4 * 507) ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2555)) (4 * 132) ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2687)) (4 * (nCap - 2687)) ⋆
             VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 22)) (4 * (pCap - 22)) ⋆
             VkAlgWordSlots bivsPtr (4 * 2) ⋆ VkAlgWordSlots (bivsPtr + 64#64) 4 ⋆
             VkAlgWordSlots (bivsPtr + 160#64) (4 * (bCap - 5)) ⋆
             VkAlgWordSlots ratsPtr 8 ⋆
             VkAlgWordSlots (ratsPtr + 128#64) (8 * (rCap - 2)) ⋆ Eq mHdr ⋆ Eq mR) m5 →
            (VkAlgArenaAt arenaPtr st3 ⋆ P ⋆ VkAlgScratchAt scrPtr ⋆ R) m5 := fun hm5 => by
          have hUP := vkAlgWordSlots_uncarve (base := polysPtr) (n := 4 * 22) (4 * 14) (4 * 2)
            (by decide) (by rw [show 8 * (4 * 14) = 32 * 14 by decide]; exact fperm% hm5)
          have hUN := vkAlgWordSlots_uncarve (base := numsPtr) (n := 4 * 1710) (4 * 462) (4 * 741)
            (by decide) (by rw [show 8 * (4 * 462) = 32 * 462 by decide]; exact fperm% hUP)
          have hU1 := vkAlg_sep_eq_to_pred hFsfM3 (fperm% hUN : (_ ⋆ Eq mFsf) m5)
          have hU2 := vkAlg_sep_eq_to_pred hDfvM4 (fperm% hU1 : (_ ⋆ Eq mDfv) m5)
          have hFsfW := vkAlgPoly2BufAt_to_words (fperm% hU2 :
            (VkAlgPoly2BufAt (bivsPtr + 96#64) _ 13 st1 lu1 lv1 ⋆ _) m5)
          have hDfvW := vkAlgPoly2BufAt_to_words (fperm% hFsfW :
            (VkAlgPoly2BufAt (bivsPtr + 128#64) _ 13 st2 lu2 lv2 ⋆ _) m5)
          exact hClose (fperm% hDfvW)
        exact hQ rc3 st3 m5 hRc3 hWf3 (vkAlgArenaExtends_trans hExt02 hExt3)
          (fun h1 => let ⟨cs, hm5⟩ := h3Ok h1; ⟨cs, hWrap (fperm% hm5)⟩)
          (fun hNe => hWrap (fperm% (h3Err hNe)))

#assert_std3 brep_vkalg_poly2_v_squarefree_wp
#assert_std3 brep_vkalg_poly2_disc_v_wp

end LeanQbe.T.Examples.BRep.Proofs
