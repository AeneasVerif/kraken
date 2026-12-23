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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgMathBase
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgBivMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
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
# Helper Combinators & Math Bridges for Bivariate `v`-Squarefree & Discriminant WPs
  (`BRep/Proofs/VKernelAlgBivVsfHelpers.lean`)

Split from `VKernelAlgBivVsfWp.lean` to keep every module well below the 2,500 LOC ceiling.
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
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared AST Abbrevs, Check, Init, & Call-Check WP Combinators -/

public abbrev eVAdd {rs : List Ty} (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.add i64) a b) fun p => k p.fst

public abbrev eVIdx32 {rs : List Ty} (base idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.mul i64) idx (Arg.imm 32)) fun p1 => eVAdd base (Arg.var p1.fst) k

public abbrev eVChkRc {hc : Ty.bool = Ty.bool} (rc : Val i64)
    (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc) (Arg.imm 1)) fun c =>
  Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc, ())) kOk

public theorem vk_vsf_cmp_ult_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hGe : lim ≤ v) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var (BitVec.ofNat 64 v))
      (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic => exact hk

public theorem vk_vsf_cmp_ugt_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hLe : v ≤ lim) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc) (Arg.var (BitVec.ofNat 64 v))
      (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic => exact hk

public theorem vk_vsf_load_ult_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hLd : loadVal m i64 (p + off) = some (BitVec.ofNat 64 v))
    (hGe : lim ≤ v) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (eVAdd (Arg.var p) (Arg.imm off) fun pa => Expr.load i64 (Arg.var pa) fun ld =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var ld)
        (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLd; sym => fsteps_nogrp; ftactic => exact hk

public theorem vk_vsf_load_ugt_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {v lim : Nat} {eTrue eFalse : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hLd : loadVal m i64 (p + off) = some (BitVec.ofNat 64 v))
    (hLe : v ≤ lim) (hv : v < 2 ^ 64) (hl : lim < 2 ^ 64) (hk : wp Γ Q X eFalse m) :
    wp Γ Q X (eVAdd (Arg.var p) (Arg.imm off) fun pa => Expr.load i64 (Arg.var pa) fun ld =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc) (Arg.var ld)
        (Arg.imm (BitVec.ofNat 64 lim))) fun c => Expr.jnz (Arg.var c.fst) eTrue eFalse) m := by
  have h1 := vkAlg_bv64_ofNat_toNat hv; have h2 := vkAlg_bv64_ofNat_toNat hl
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLd; sym => fsteps_nogrp; ftactic => exact hk

public theorem vk_vsf_load2_ugt_false {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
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

public theorem vk_vsf_wp_init3_poly1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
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

public theorem vk_vsf_wp_init4_poly2 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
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

public theorem vk_vsf_poly1_zero_ok {outPtr outCPtr : BitVec 64} {outCap : Nat}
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

public theorem vk_vsf_poly2_zero_ok {outPtr outCPtr : BitVec 64} {outSu : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ F) m) :
    let m1 := storeMem m i64 (outPtr + 8#64) 0#64
    let m2 := storeMem m1 i64 (outPtr + 16#64) 0#64
    storeOk m i64 (outPtr + 8#64) ∧ storeOk m1 i64 (outPtr + 16#64) ∧
    (VkAlgPoly2BufGridAt outPtr outCPtr outSu st 0 0 [] ⋆ F) m2 := by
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
    ⟨Nat.zero_le _, hSuLe, Nat.zero_le _, by simp, fun _ _ h0 => by omega, hA⟩, hB⟩

public theorem vk_vsf_wp_copy_into_arr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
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

public theorem vk_vsf_call_deriv_chk {Γ : Env}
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
    (hOk : ∀ (st' : VkAlgArenaState) (lu' lv' : Nat) (grid' : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → (lu' = 0 ↔ lv' = 0) →
      (axisBv = 1#64 →
        vkAlgPoly2Eq (vkAlgGridToPoly2 st'.limbs lu' lv' outSu grid')
          (vkAlgPoly2DerivV (vkAlgGridToPoly2 st.limbs lu lv su grid)) ∧
        lv' = (vkAlgPoly2TrimV
          (vkAlgPoly2DerivV (vkAlgGridToPoly2 st.limbs lu lv su grid))).length) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly2BufGridAt outPtr outCPtr outSu st' lu' lv' grid' ⋆ R) m' → wp Γ Q X kOk m') :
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
        obtain ⟨lu', lv', grid', _, hZeroIff, _, hAx1, hm'⟩ := h1Ok (by assumption)
        exact hOk st' lu' lv' grid' m' hWf' hExt' hZeroIff hAx1 hm'

public theorem vk_vsf_call_res_chk {Γ : Env}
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
      ((lu1 = 0 ∨ lv1 = 0 ∨ lu2 = 0 ∨ lv2 = 0) → cs = []) →
      (0 < lu1 → 0 < lv1 → 0 < lu2 → 0 < lv2 →
        ∀ u : CReal, vkAlgEvalPoly1Real (cs.map (vkAlgNumVal st'.limbs)) u =
          vkAlgResultantReal (vkAlgGridToPoly2 st.limbs lu1 lv1 su1 g1)
            (vkAlgGridToPoly2 st.limbs lu2 lv2 su2 g2) (lv1 - 1) (lv2 - 1) u) →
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
        obtain ⟨cs, hZeroC, hResEq, hm'⟩ := h1Ok (by assumption)
        exact hOk st' cs m' hWf' hExt' hZeroC hResEq hm'

public theorem vk_vsf_call_lc_chk {Γ : Env}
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
      cs.map (vkAlgNumVal st.limbs) =
        vkAlgPoly2LcV (vkAlgGridToPoly2 st.limbs lu lv su grid) →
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
        obtain ⟨cs, hLcEq, hm'⟩ := h1Ok (by assumption)
        exact hOk cs m' hLcEq hm'

public theorem vk_vsf_poly2_grid_freeze {p cPtr : BitVec 64} {su lu lv : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufGridAt p cPtr su st lu lv grid ⋆ F) m) :
    ∃ mP : Mem 64,
      VkAlgPoly2BufGridAt p cPtr su st lu lv grid mP ∧
      VkAlgPoly2GridInArena st lu lv su grid ∧
      VkAlgPoly2RoAt p lu lv su grid mP ∧
      (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hEmp : (VkAlgPoly2BufGridAt p cPtr su st lu lv grid ⋆ emp) mP := by rwa [sep_emp]
  obtain ⟨hIn, _, _, _, _, hRo⟩ := vkAlgPoly2BufGridAt_to_ro hEmp
  exact ⟨mP, hP, hIn, hRo, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

public theorem vk_vsf_poly1_freeze {p cPtr : BitVec 64} {cap : Nat}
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

public theorem vk_vsf_call_sample_chk {Γ : Env}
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
      (0 < lu → ∀ k, k ≤ degHBv.toNat →
        let uM : CReal := CReal.ofRat (((x0 + k : Nat) : Int) : Rat)
        let fP := vkAlgGridToPoly2 st.limbs lu lv su grid
        let sPoly : List Int := (List.range dMax).map fun j =>
          vkAlgNumVal st'.limbs (samp.getD (j * 13 + k) default)
        vkAlgEvalPoly1Real (vkAlgPoly2LcV fP) uM ≠ (0 : CReal) ∧
        vkAlgNumVal st'.limbs (samp.getD ((dMax - 1) * 13 + k) default) =
          vkAlgEvalPoly1Int (vkAlgPoly2LcV fP) ((x0 + k : Nat) : Int) ∧
        (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) ↔
          vkAlgEvalPoly2Real fP uM v = (0 : CReal)) ∧
        (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) →
          vkAlgEvalPoly1Real (vkAlgPoly1Deriv sPoly) v ≠ (0 : CReal))) →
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
      obtain ⟨dMax, x0, samp, hC, hSu, hDLo, hDHi, hX0, hSLen, hSIn, hSampOk, hm'⟩ :=
        h1Ok (by assumption)
      exact hOk st' dMax x0 samp hC hSu m' hWf' hExt' hDLo hDHi hX0 hSLen hSIn hSampOk hm'

public theorem vk_vsf_call_interp_chk {Γ : Env}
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
    (hOk : ∀ (st' : VkAlgArenaState) (hMaxU : Nat) (hGrid : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → hMaxU ≤ vkAlgMaxBivLen →
      (∀ j k, j < dMax → k ≤ degHBv.toNat →
        vkAlgEvalPoly1Int
          ((vkAlgGridToPoly2 st'.limbs hMaxU dMax vkAlgMaxBivLen hGrid).getD j [])
          ((x0Bv.toNat + k : Nat) : Int) =
          vkAlgNumVal st.limbs (samp.getD (j * 13 + k) default)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
       VkAlgPoly2BufGridAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372))
         vkAlgMaxBivLen st' hMaxU dMax hGrid ⋆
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
      obtain ⟨hMaxU, hGrid, hLe, hInterpOk, hm'⟩ := h1Ok (by assumption)
      exact hOk st' hMaxU hGrid m' hWf' hExt' hLe hInterpOk hm'

public theorem vk_vsf_call_ucont_chk {Γ : Env}
    (hUcont : Γ.Has "brep_vkalg_poly2_vsf_ucontent" brepVkAlgPoly2VsfUcontentSpec)
    {arenaPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap hMaxU dMax outSu : Nat} {st : VkAlgArenaState}
    {hGrid : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
           VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
           VkAlgPoly2BufGridAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372))
             vkAlgMaxBivLen st hMaxU dMax hGrid ⋆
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
    (hOk : ∀ (st' : VkAlgArenaState) (lu' lv' : Nat) (outGrid : List VkAlgNumModel)
      (ucont : List Int) (m' : Mem 64),
      st'.Wf → st.Extends st' → lv' = dMax →
      ((∃ j i, j < dMax ∧ i < hMaxU ∧
        ((vkAlgGridToPoly2 st.limbs hMaxU dMax vkAlgMaxBivLen hGrid).getD j []).getD i 0 ≠ 0) →
        vkAlgPoly1Norm ucont ≠ [] ∧
        ∀ j, j < dMax →
          vkAlgPoly1Eq
            (vkAlgPoly1Mul ((vkAlgGridToPoly2 st'.limbs lu' lv' outSu outGrid).getD j []) ucont)
            ((vkAlgGridToPoly2 st.limbs hMaxU dMax vkAlgMaxBivLen hGrid).getD j [])) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly2BufGridAt outPtr outCPtr outSu st' lu' lv' outGrid ⋆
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
    hMaxU, dMax, outSu, st, hGrid, R, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨lu', lv', outGrid, ucont, hLvEq, hUcontOk, hm'⟩ := h1Ok (by assumption)
      exact hOk st' lu' lv' outGrid ucont m' hWf' hExt' hLvEq hUcontOk hm'

public theorem vk_vsf_call_sqf_chk {Γ : Env}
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
    (hOk : ∀ (st' : VkAlgArenaState) (lu' lv' : Nat) (outGrid : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      vkAlgPoly2VSqfreeRel (vkAlgGridToPoly2 st.limbs lu lv su grid)
        (vkAlgGridToPoly2 st'.limbs lu' lv' outSu outGrid) lu lv lu' lv' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly2BufGridAt outPtr outCPtr outSu st' lu' lv' outGrid ⋆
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
        obtain ⟨lu', lv', outGrid, hRel, hm'⟩ := h1Ok (by assumption)
        exact hOk st' lu' lv' outGrid m' hWf' hExt' hRel hm'

/-! ## 1b. Pure `v`-Squarefree Mathematical Bridges -/

public theorem vk_vw_poly1_exists_ne {st : VkAlgArenaState} {cs : List VkAlgNumModel}
    (hIn : ∀ x ∈ cs, VkAlgNumInArena st x) (hPos : 0 < cs.length)
    (hTop : 0 < (cs[cs.length - 1]'(by omega)).len) :
    ∃ u : CReal, vkAlgEvalPoly1Real (cs.map (vkAlgNumVal st.limbs)) u ≠ (0 : CReal) := by
  apply Classical.byContradiction; intro hall
  have h0 : vkAlgPoly1Norm (cs.map (vkAlgNumVal st.limbs)) = [] :=
    vkAlgPoly1Norm_eq_nil_of_evalReal_zero fun u =>
      Classical.byContradiction fun hne => hall ⟨u, hne⟩
  have h1 := ((vkAlgPoly1Eq_iff_getD _ []).mp h0) (cs.length - 1)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
    List.getElem_map, List.getD_nil] at h1
  have hL0 := (vkAlgNumVal_eq_zero_iff (hIn _ (List.getElem_mem (by omega))).2).mp h1
  omega

public theorem vk_vw_scale_evalPoly2 {sfP : VkAlgPoly2} {sPoly : List Int} {uM c : CReal}
    (hLen : sPoly.length = sfP.length)
    (hCoeff : ∀ j, j < sfP.length →
      CReal.ofRat (sPoly.getD j 0 : Rat) = c * vkAlgEvalPoly1Real (sfP.getD j []) uM) :
    ∀ v : CReal, vkAlgEvalPoly1Real sPoly v = c * vkAlgEvalPoly2Real sfP uM v := by
  induction sfP generalizing sPoly with
  | nil =>
    intro v
    cases sPoly with
    | nil => simp [vkAlgEvalPoly1Real, vkAlgEvalPoly2Real, CReal.mul_zero]
    | cons _ _ => simp at hLen
  | cons row rest ih =>
    intro v
    cases sPoly with
    | nil => simp at hLen
    | cons a as =>
      have h0 := hCoeff 0 (Nat.zero_lt_succ _)
      simp only [List.getD_cons_zero] at h0
      have hrec := ih (sPoly := as) (by simp at hLen; exact hLen)
        (fun j hj => by simpa using hCoeff (j + 1) (Nat.succ_lt_succ hj)) v
      simp only [vkAlgEvalPoly1Real, vkAlgEvalPoly2Real, h0, hrec, CReal.mul_add]
      congr 1
      rw [← CReal.mul_assoc, CReal.mul_comm v c, CReal.mul_assoc]

public theorem vk_vw_scale_derivV_evalPoly2 {sfP : VkAlgPoly2} {sPoly : List Int} {uM c : CReal}
    (hLen : sPoly.length = sfP.length)
    (hCoeff : ∀ j, j < sfP.length →
      CReal.ofRat (sPoly.getD j 0 : Rat) = c * vkAlgEvalPoly1Real (sfP.getD j []) uM) :
    ∀ v : CReal, vkAlgEvalPoly1Real (vkAlgPoly1Deriv sPoly) v =
      c * vkAlgEvalPoly2Real (vkAlgPoly2DerivV sfP) uM v := by
  have haux : ∀ (rs : VkAlgPoly2) (as : List Int) (idx : Nat),
      as.length = rs.length →
      (∀ j, j < rs.length →
        CReal.ofRat (as.getD j 0 : Rat) = c * vkAlgEvalPoly1Real (rs.getD j []) uM) →
      ∀ v : CReal, vkAlgEvalPoly1Real (vkAlgPoly1DerivAux idx as) v =
        c * vkAlgEvalPoly2Real (vkAlgPoly2DerivVAux idx rs) uM v := by
    intro rs; induction rs with
    | nil =>
      intro as idx hl _ v
      cases as with
      | nil => simp [vkAlgPoly1DerivAux, vkAlgPoly2DerivVAux, vkAlgEvalPoly1Real,
          vkAlgEvalPoly2Real, CReal.mul_zero]
      | cons _ _ => simp at hl
    | cons row rows ih =>
      intro as idx hl hc v
      cases as with
      | nil => simp at hl
      | cons a atail =>
        have h0 := hc 0 (Nat.zero_lt_succ _)
        simp only [List.getD_cons_zero] at h0
        have hrec := ih atail (idx + 1) (by simp at hl; exact hl)
          (fun j hj => by simpa using hc (j + 1) (Nat.succ_lt_succ hj)) v
        simp only [vkAlgPoly1DerivAux, vkAlgPoly2DerivVAux, vkAlgEvalPoly1Real,
          vkAlgEvalPoly2Real, vkAlg_ofInt_mul, vkAlgEvalPoly1Real_scale, h0, hrec, CReal.mul_add]
        congr 1
        · rw [← CReal.mul_assoc, CReal.mul_comm (CReal.ofRat ((idx : Int) : Rat)) c,
            CReal.mul_assoc]
        · rw [← CReal.mul_assoc, CReal.mul_comm v c, CReal.mul_assoc]
  intro v
  cases sfP with
  | nil =>
    cases sPoly with
    | nil => simp [vkAlgPoly1Deriv, vkAlgPoly2DerivV, vkAlgEvalPoly1Real,
        vkAlgEvalPoly2Real, CReal.mul_zero]
    | cons _ _ => simp at hLen
  | cons _ rows =>
    cases sPoly with
    | nil => simp at hLen
    | cons _ atail =>
      unfold vkAlgPoly1Deriv vkAlgPoly2DerivV
      rw [vkAlgEvalPoly1Real_norm]
      exact haux rows atail 1 (by simp at hLen; exact hLen)
        (fun j hj => by simpa using hCoeff (j + 1) (Nat.succ_lt_succ hj)) v

public theorem vk_vw_pipeline_rel {fP hP sfP : VkAlgPoly2}
    {lu lv luO lvO dMax x0 degH hMaxU : Nat} {ucont : List Int}
    {st3 : VkAlgArenaState} {samp : List VkAlgNumModel}
    (hLuPos : 0 < lu) (hLvPos : 0 < lv) (hNotSqf : ¬ vkAlgPoly2IsVSqfree fP)
    (hDLo : 2 ≤ dMax) (hDHi : dMax ≤ vkAlgMaxBivLen) (hLvO : lvO = dMax)
    (hSfLen : sfP.length = lvO) (hHRowLen : ∀ j, j < dMax → (hP.getD j []).length = hMaxU)
    (hDegEq : degH = (vkAlgPoly2LcV fP).length - 1 + (lu - 1))
    (hSampOk : ∀ k, k ≤ degH →
      let uM : CReal := CReal.ofRat (((x0 + k : Nat) : Int) : Rat)
      let sPoly : List Int := (List.range dMax).map fun j =>
        vkAlgNumVal st3.limbs (samp.getD (j * 13 + k) default)
      vkAlgEvalPoly1Real (vkAlgPoly2LcV fP) uM ≠ (0 : CReal) ∧
      vkAlgNumVal st3.limbs (samp.getD ((dMax - 1) * 13 + k) default) =
        vkAlgEvalPoly1Int (vkAlgPoly2LcV fP) ((x0 + k : Nat) : Int) ∧
      (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) ↔
        vkAlgEvalPoly2Real fP uM v = (0 : CReal)) ∧
      (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) →
        vkAlgEvalPoly1Real (vkAlgPoly1Deriv sPoly) v ≠ (0 : CReal)))
    (hInterpOk : ∀ j k, j < dMax → k ≤ degH →
      vkAlgEvalPoly1Int (hP.getD j []) ((x0 + k : Nat) : Int) =
        vkAlgNumVal st3.limbs (samp.getD (j * 13 + k) default))
    (hUcontOk : (∃ j i, j < dMax ∧ i < hMaxU ∧ (hP.getD j []).getD i 0 ≠ 0) →
      vkAlgPoly1Norm ucont ≠ [] ∧
      ∀ j, j < dMax → vkAlgPoly1Eq (vkAlgPoly1Mul (sfP.getD j []) ucont) (hP.getD j []))
    (hTrimPos : 0 < (vkAlgPoly2TrimV (vkAlgPoly2DerivV sfP)).length)
    (hResNe : ∃ u : CReal, vkAlgResultantReal sfP (vkAlgPoly2DerivV sfP) (lvO - 1)
      ((vkAlgPoly2TrimV (vkAlgPoly2DerivV sfP)).length - 1) u ≠ (0 : CReal)) :
    vkAlgPoly2VSqfreeRel fP sfP lu lv luO lvO := by
  have hHNonzero : ∃ j i, j < dMax ∧ i < hMaxU ∧ (hP.getD j []).getD i 0 ≠ 0 := by
    apply Classical.byContradiction; intro hall
    have hRow0 : vkAlgPoly1Eq (hP.getD (dMax - 1) []) [] := by
      rw [vkAlgPoly1Eq_iff_getD]; intro i
      by_cases hi : i < hMaxU
      · exact Classical.byContradiction fun hne => hall ⟨dMax - 1, i, by omega, hi, hne⟩
      · have hl := hHRowLen (dMax - 1) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hev0 : vkAlgEvalPoly1Int (hP.getD (dMax - 1) []) ((x0 + 0 : Nat) : Int) = 0 :=
      vkAlgPoly1Eq_evalInt hRow0 _
    have hS0 := hSampOk 0 (Nat.zero_le _)
    have hI0 := hInterpOk (dMax - 1) 0 (by omega) (Nat.zero_le _)
    rw [hS0.2.1] at hI0
    have hLcZ : vkAlgEvalPoly1Int (vkAlgPoly2LcV fP) ((x0 + 0 : Nat) : Int) = 0 :=
      hI0.symm.trans hev0
    have hLcR : vkAlgEvalPoly1Real (vkAlgPoly2LcV fP)
        (CReal.ofRat (((x0 + 0 : Nat) : Int) : Rat)) = 0 := by
      rw [vkAlgEvalPoly1Real_ofInt, hLcZ]; rfl
    exact hS0.1 hLcR
  obtain ⟨hUcNe, hUcDiv⟩ := hUcontOk hHNonzero
  refine ⟨fun h => by omega, fun _ _ hSq => absurd hSq hNotSqf,
    fun _ _ _ => ⟨by omega, by omega, hTrimPos, hResNe, x0, degH, ucont, hDegEq, hUcNe,
      fun k hk => ?_⟩⟩
  let uM : CReal := CReal.ofRat (((x0 + k : Nat) : Int) : Rat)
  let sPoly : List Int := (List.range dMax).map fun j =>
    vkAlgNumVal st3.limbs (samp.getD (j * 13 + k) default)
  have hSk := hSampOk k hk
  have hCoeff : ∀ j, j < sfP.length →
      CReal.ofRat (sPoly.getD j 0 : Rat) =
        vkAlgEvalPoly1Real ucont uM * vkAlgEvalPoly1Real (sfP.getD j []) uM := by
    intro j hj
    have hjD : j < dMax := by omega
    have hget : sPoly.getD j 0 = vkAlgNumVal st3.limbs (samp.getD (j * 13 + k) default) := by
      dsimp only [sPoly]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjD]), Option.getD_some,
        List.getElem_map, List.getElem_range]
    rw [hget, ← hInterpOk j k hjD hk, ← vkAlgEvalPoly1Real_ofInt,
      ← vkAlgPoly1Eq_evalReal (hUcDiv j hjD) uM, vkAlgEvalPoly1Real_mul, CReal.mul_comm]
  have hUcUMNe : vkAlgEvalPoly1Real ucont uM ≠ (0 : CReal) := by
    intro h0
    have htop := hCoeff (dMax - 1) (by omega)
    rw [h0, CReal.zero_mul] at htop
    have hget : sPoly.getD (dMax - 1) 0 =
        vkAlgNumVal st3.limbs (samp.getD ((dMax - 1) * 13 + k) default) := by
      dsimp only [sPoly]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_map, List.getElem_range]
    rw [hget, hSk.2.1, ← vkAlgEvalPoly1Real_ofInt] at htop
    exact hSk.1 htop
  have hSPolyLen : sPoly.length = sfP.length := by simp [sPoly, hSfLen, hLvO]
  have hEvEq := vk_vw_scale_evalPoly2 hSPolyLen hCoeff
  have hDrEq := vk_vw_scale_derivV_evalPoly2 hSPolyLen hCoeff
  refine ⟨hSk.1, hUcUMNe, fun v => ?_, fun v hv0 => ?_⟩
  · constructor
    · intro hsf0
      have hs0 : vkAlgEvalPoly1Real sPoly v = 0 := by rw [hEvEq v, hsf0, CReal.mul_zero]
      exact (hSk.2.2.1 v).mp hs0
    · intro hf0
      have hs0 : vkAlgEvalPoly1Real sPoly v = 0 := (hSk.2.2.1 v).mpr hf0
      rw [hEvEq v] at hs0
      exact (CReal.mul_eq_zero_iff.mp hs0).resolve_left hUcUMNe
  · have hs0 : vkAlgEvalPoly1Real sPoly v = 0 := by rw [hEvEq v, hv0, CReal.mul_zero]
    have hdsNe := hSk.2.2.2 v hs0
    rw [hDrEq v] at hdsNe
    intro hd0; rw [hd0, CReal.mul_zero] at hdsNe; exact hdsNe rfl

/-! ## 2. Function 21a: `brep_vkalg_poly2_v_squarefree_wp` -/

public theorem vk_vsf_copy_poly2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {fPtr outPtr outCPtr : BitVec 64} {lu lv su outSu : Nat}
    {st : VkAlgArenaState} {grid : List VkAlgNumModel} {F : Mem 64 → Prop} {mR m : Mem 64}
    {hc1 hc2 hc3 : Ty.bool = Ty.bool}
    (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hFRoR : VkAlgPoly2RoAt fPtr lu lv su grid mR)
    (hm : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ F ⋆ Eq mR) m)
    (hErr5 : Q (5#64, ()) m)
    (hQOk : ∀ (outGrid : List VkAlgNumModel) (m' : Mem 64),
      vkAlgPoly2Eq (vkAlgGridToPoly2 st.limbs lu lv outSu outGrid)
        (vkAlgGridToPoly2 st.limbs lu lv su grid) →
      (VkAlgPoly2BufGridAt outPtr outCPtr outSu st lu lv outGrid ⋆ F ⋆ Eq mR) m' →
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
          VkAlgHide (∀ jj ii, jj < j.toNat → ii < lu →
            vkAlgNumVal st.limbs (gJ.getD (jj * outSu + ii) default) =
              vkAlgNumVal st.limbs (grid.getD (jj * su + ii) default)) ∧
          (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
           VkAlgNumArrayAt outCPtr gJ ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (lv * outSu)))
             (4 * ((vkAlgMaxBivLen - lv) * outSu)) ⋆ F ⋆ Eq mR) mlJ)
      (μ := fun (j, ()) => lv - j.toNat)
    · fjump
      exact ⟨Nat.zero_le _, g0, hG0Len, fun _ _ h0 => by simp at h0,
        ⟨fun _ _ h0 => by simp at h0⟩, fperm% hmG0H.val⟩
    rename_i mlJ ihJ hJLe gJ hGJLen hGJIn hGJVal hmJ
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
              VkAlgHide (∀ jj ii, (jj < j.toNat ∨ (jj = j.toNat ∧ ii < i.toNat)) → ii < lu →
                vkAlgNumVal st.limbs (gI.getD (jj * outSu + ii) default) =
                  vkAlgNumVal st.limbs (grid.getD (jj * su + ii) default)) ∧
              (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
               VkAlgNumArrayAt outCPtr gI ⋆
               VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (lv * outSu)))
                 (4 * ((vkAlgMaxBivLen - lv) * outSu)) ⋆ F ⋆ Eq mR) mlI)
          (μ := fun (i, ()) => lu - i.toNat)
        · fjump
          exact ⟨Nat.zero_le _, gJ, hGJLen, fun jj ii hji hii h => match hji with
            | Or.inl hlt => hGJIn jj ii hlt hii h
            | Or.inr ⟨_, h0⟩ => by simp at h0,
            ⟨fun jj ii hji hii => match hji with
              | Or.inl hlt => hGJVal.val jj ii hlt hii
              | Or.inr ⟨_, h0⟩ => by simp at h0⟩, hmJH.val⟩
        rename_i mlI ihI hILe gI hGILen hGIIn hGIVal hmI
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
                    pad := 0 }, by simp [hGILen], fun jj ii hji hii h => ?_,
                  ⟨fun jj ii hji hii => ?_⟩, fperm% hm1⟩
                · by_cases hEq : jj * outSu + ii = j.toNat * outSu + i.toNat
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
                · have hLt : jj * outSu + ii < gI.length := by
                    rw [hGILen]
                    have h1 : jj * outSu + ii < (jj + 1) * outSu := by
                      rw [Nat.add_mul, Nat.one_mul]; omega
                    have hjjLt : jj < lv := by rcases hji with h1 | ⟨rfl, _⟩ <;> omega
                    have h2 : (jj + 1) * outSu ≤ lv * outSu := Nat.mul_le_mul_right _ (by omega)
                    omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
                    Option.getD_some]
                  by_cases hEq : jj * outSu + ii = j.toNat * outSu + i.toNat
                  · have hPair : jj = j.toNat ∧ ii = i.toNat := by
                      rcases hji with hlt | ⟨rfl, h2⟩
                      · exfalso
                        have h1 : jj * outSu + ii < (jj + 1) * outSu := by
                          rw [Nat.add_mul, Nat.one_mul]; omega
                        have h2 : (jj + 1) * outSu ≤ j.toNat * outSu :=
                          Nat.mul_le_mul_right _ (by omega)
                        omega
                      · exact ⟨rfl, by omega⟩
                    rcases hPair with ⟨rfl, rfl⟩
                    rw [List.getElem_set_self, vkAlgNumVal_zeroPad, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hFIdxLt, Option.getD_some]
                  · rw [List.getElem_set_ne (Ne.symm hEq),
                      ← Option.getD_some (a := gI[jj * outSu + ii]'hLt) (b := default),
                      ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
                    have hPrev : jj < j.toNat ∨ (jj = j.toNat ∧ ii < i.toNat) := by
                      rcases hji with h1 | ⟨rfl, h2⟩
                      · exact Or.inl h1
                      · rw [hI1] at h2
                        by_cases hiE : ii = i.toNat
                        · subst hiE; exact absurd rfl hEq
                        · exact Or.inr ⟨rfl, by omega⟩
                    exact hGIVal.val jj ii hPrev hii
          · ftactic => rw [hJ1]; omega
          · ftactic =>
            have hIEq : i.toNat = lu := by omega
            exact ⟨by rw [hJ1]; omega, gI, hGILen, fun jj ii hjj hii h =>
              hGIIn jj ii (if hE : jj = j.toNat then Or.inr ⟨hE, by omega⟩
                else Or.inl (by rw [hJ1] at hjj; omega)) hii h,
              ⟨fun jj ii hjj hii => hGIVal.val jj ii (if hE : jj = j.toNat then
                Or.inr ⟨hE, by omega⟩ else Or.inl (by rw [hJ1] at hjj; omega)) hii⟩, hmIH.val⟩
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
      have hPack : (VkAlgPoly2BufGridAt outPtr outCPtr outSu st lu lv gJ ⋆ F ⋆ Eq mR)
          (storeMem (storeMem mlJ i64 (outPtr + 8#64) (BitVec.ofNat 64 lu)) i64
            (outPtr + 16#64) (BitVec.ofNat 64 lv)) := by
        obtain ⟨mA, mB, hu', hdj', hA, hB⟩ := sep_iff.mp (fperm% hmLvH.val :
          ((array64 outPtr [outCPtr, BitVec.ofNat 64 lu, BitVec.ofNat 64 lv, BitVec.ofNat 64 outSu]
            ⋆ VkAlgNumArrayAt outCPtr gJ ⋆
            VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (lv * outSu)))
              (4 * ((vkAlgMaxBivLen - lv) * outSu))) ⋆ (F ⋆ Eq mR)) _)
        have hP2 : VkAlgPoly2BufGridAt outPtr outCPtr outSu st lu lv gJ mA :=
          ⟨hLuLeOSu, hOSuLe, hLvLe, hGJLen,
           fun jj ii hjj hii h => hGJIn jj ii (by omega) hii h, hA⟩
        exact fperm% (sep_iff.mpr ⟨mA, mB, hu', hdj', hP2, hB⟩)
      have hCopyEq : vkAlgPoly2Eq (vkAlgGridToPoly2 st.limbs lu lv outSu gJ)
          (vkAlgGridToPoly2 st.limbs lu lv su grid) := fun jj ii => by
        rw [vkAlgGridToPoly2_getD, vkAlgGridToPoly2_getD]
        by_cases h : jj < lv ∧ ii < lu
        · rw [ite_eq_left h, ite_eq_left h]; exact hGJVal.val jj ii (by omega) h.2
        · rw [ite_eq_right h, ite_eq_right h]
      exact hQOkH.val gJ _ hCopyEq hPack

public theorem vk_vsf_scr_nums {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 scrPtr = some numsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hN, _⟩; exact hN

public theorem vk_vsf_scr_polys {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 16#64) = some polysPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hP, _⟩; exact hP

public theorem vk_vsf_scr_bivs {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 32#64) = some bivsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB, _⟩; exact hB

public theorem vk_vsf_p16_split {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ F) m := by
  have h := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4) hm
  rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide] at h
  exact h

public theorem vk_vsf_p12_join {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m := by
  have h := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4) (by
    rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]; exact hm)
  rw [show 12 + 4 = 16 by decide] at h
  exact h

public theorem vk_vsf_p2_13_slot_w {p cPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufSlot p cPtr 13 ⋆ F) m) :
    (VkAlgWordSlots p 4 ⋆ VkAlgWordSlots cPtr (4 * 169) ⋆ F) m := by
  have h := vkAlgPoly2BufSlot_to_words hm
  rw [show vkAlgMaxBivLen * 13 = 169 by decide] at h; exact h

public theorem vk_vsf_p2_13_grid_w {p cPtr : BitVec 64} {st : VkAlgArenaState} {lu lv : Nat}
    {grid : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly2BufGridAt p cPtr 13 st lu lv grid ⋆ F) m) :
    (VkAlgWordSlots p 4 ⋆ VkAlgWordSlots cPtr (4 * 169) ⋆ F) m := by
  have h := vkAlgPoly2BufGridAt_to_words hm
  rw [show vkAlgMaxBivLen * 13 = 169 by decide] at h; exact h

public theorem vk_vsf_sqf_carve {numsPtr polysPtr bivsPtr : BitVec 64}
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

public theorem vk_vsf_sqf_uncarve {numsPtr polysPtr bivsPtr : BitVec 64}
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

public theorem vk_vsf_pair_join {base : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * a)) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots base (4 * (a + b)) ⋆ F) m := by
  apply vkAlgWordSlots_join_sep (n := 4 * (a + b)) (4 * a) (by omega)
  rw [show 8 * (4 * a) = 32 * a by omega, show 4 * (a + b) - 4 * a = 4 * b by omega]
  exact hm

public theorem vk_vsf_pair_split {base : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots base (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * a)) (4 * b) ⋆ F) m := by
  have h := vkAlgWordSlots_split_sep (n := 4 * (a + b)) (4 * a) (by omega) hm
  rw [show 8 * (4 * a) = 32 * a by omega, show 4 * (a + b) - 4 * a = 4 * b by omega] at h
  exact h

public theorem vk_vsf_pair_join_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m := by
  apply vk_vsf_pair_join
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 32 * a = 32 * (off + a) by omega]; exact hm

public theorem vk_vsf_pair_split_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m := by
  have h := vk_vsf_pair_split (a := a) (b := b) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 32 * a = 32 * (off + a) by omega] at h; exact h

public theorem vk_vsf_sample_join {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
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

public theorem vk_vsf_sample_split {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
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

public theorem vk_vsf_ucont_join {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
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

public theorem vk_vsf_ucont_split {numsPtr polysPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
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

public theorem vk_vsf_degH_le {a b : Nat} (ha1 : 0 < a) (ha2 : a ≤ 33)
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


#assert_std3 eVAdd
#assert_std3 eVIdx32
#assert_std3 eVChkRc
#assert_std3 vk_vsf_cmp_ult_false
#assert_std3 vk_vsf_cmp_ugt_false
#assert_std3 vk_vsf_load_ult_false
#assert_std3 vk_vsf_load_ugt_false
#assert_std3 vk_vsf_load2_ugt_false
#assert_std3 vk_vsf_wp_init3_poly1
#assert_std3 vk_vsf_wp_init4_poly2
#assert_std3 vk_vsf_poly1_zero_ok
#assert_std3 vk_vsf_poly2_zero_ok
#assert_std3 vk_vsf_wp_copy_into_arr
#assert_std3 vk_vsf_call_deriv_chk
#assert_std3 vk_vsf_call_res_chk
#assert_std3 vk_vsf_call_lc_chk
#assert_std3 vk_vsf_poly2_grid_freeze
#assert_std3 vk_vsf_poly1_freeze
#assert_std3 vk_vsf_call_sample_chk
#assert_std3 vk_vsf_call_interp_chk
#assert_std3 vk_vsf_call_ucont_chk
#assert_std3 vk_vsf_call_sqf_chk
#assert_std3 vk_vw_poly1_exists_ne
#assert_std3 vk_vw_scale_evalPoly2
#assert_std3 vk_vw_scale_derivV_evalPoly2
#assert_std3 vk_vw_pipeline_rel
#assert_std3 vk_vsf_copy_poly2_wp
#assert_std3 vk_vsf_scr_nums
#assert_std3 vk_vsf_scr_polys
#assert_std3 vk_vsf_scr_bivs
#assert_std3 vk_vsf_p16_split
#assert_std3 vk_vsf_p12_join
#assert_std3 vk_vsf_p2_13_slot_w
#assert_std3 vk_vsf_p2_13_grid_w
#assert_std3 vk_vsf_sqf_carve
#assert_std3 vk_vsf_sqf_uncarve
#assert_std3 vk_vsf_pair_join
#assert_std3 vk_vsf_pair_split
#assert_std3 vk_vsf_pair_join_off
#assert_std3 vk_vsf_pair_split_off
#assert_std3 vk_vsf_sample_join
#assert_std3 vk_vsf_sample_split
#assert_std3 vk_vsf_ucont_join
#assert_std3 vk_vsf_ucont_split
#assert_std3 vk_vsf_degH_le

end LeanQbe.T.Examples.BRep.Proofs
