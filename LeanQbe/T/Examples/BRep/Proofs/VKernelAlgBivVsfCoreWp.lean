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
# Bivariate `v`-Squarefree Core Helpers WPs
  (`BRep/Proofs/VKernelAlgBivVsfCoreWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proofs:
1. `brep_vkalg_poly2_vsf_interp_wp` (Newton-interpolate sampled `v`-slices into `scr->bivs[1]`)
2. `brep_vkalg_poly2_vsf_ucontent_wp` (strip `u`-content from `scr->bivs[1]` into `out_sf`)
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

/-! ## 1. Shared AST Abbrevs, Arithmetic, Memory, & Call-Check WP Combinators -/

private abbrev eCAdd {rs : List Ty} (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.add i64) a b) fun p => k p.fst

private abbrev eCIdx32 {rs : List Ty} (base idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.mul i64) idx (Arg.imm 32)) fun p1 => eCAdd base (Arg.var p1.fst) k

private abbrev eCChkRc {hc : Ty.bool = Ty.bool} (rc : Val i64)
    (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc) (Arg.imm 1)) fun c =>
  Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc, ())) kOk

private theorem vk_vc_zero_in_arena {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hLe : off ≤ st.len) : VkAlgNumInArena st ⟨off, 0, 0, 0⟩ :=
  ⟨by omega, vkAlgNumWf_mk (by have := hWf.1; have := hWf.2.2.1; omega)
    (by omega) (Nat.zero_le _) (fun _ => rfl) (fun _ h => by omega) (fun h => by omega)⟩

private theorem vk_vc_scr_nums {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 scrPtr = some numsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hN, _⟩; exact hN

private theorem vk_vc_scr_polys {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 16#64) = some polysPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hP, _⟩; exact hP

private theorem vk_vc_scr_bivs {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 32#64) = some bivsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB, _⟩; exact hB

private theorem vk_vc_pair_split {base : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots base (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * a)) (4 * b) ⋆ F) m := by
  have h := vkAlgWordSlots_split_sep (n := 4 * (a + b)) (4 * a) (by omega) hm
  rw [show 8 * (4 * a) = 32 * a by omega, show 4 * (a + b) - 4 * a = 4 * b by omega] at h
  exact fperm% h

private theorem vk_vc_pair_join {base : BitVec 64} {a b : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * a)) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots base (4 * (a + b)) ⋆ F) m := by
  apply vkAlgWordSlots_join_sep (n := 4 * (a + b)) (4 * a) (by omega)
  rw [show 8 * (4 * a) = 32 * a by omega, show 4 * (a + b) - 4 * a = 4 * b by omega]
  exact hm

private theorem vk_vc_pair_split_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m := by
  have h := vk_vc_pair_split (a := a) (b := b) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 32 * a = 32 * (off + a) by omega] at h; exact h

private theorem vk_vc_pair_join_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m := by
  apply vk_vc_pair_join (a := a) (b := b)
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 32 * a = 32 * (off + a) by omega]; exact hm

private theorem vk_vc_p16_split {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ F) m := by
  have h := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4) hm
  rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide] at h
  exact h

private theorem vk_vc_p12_join {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m := by
  have h := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4) (by
    rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]; exact hm)
  rw [show 12 + 4 = 16 by decide] at h; exact h

private theorem vk_vc_p2_13_at_w {p cPtr : BitVec 64} {st : VkAlgArenaState} {lu lv : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgPoly2BufAt p cPtr 13 st lu lv ⋆ F) m) :
    (VkAlgWordSlots p 4 ⋆ VkAlgWordSlots cPtr (4 * 169) ⋆ F) m := by
  have h := vkAlgPoly2BufAt_to_words hm
  rw [show vkAlgMaxBivLen * 13 = 169 by decide] at h; exact h

private theorem vk_vc_poly1_freeze {p cPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ F) m) :
    ∃ (mP : Mem 64) (pad : Nat),
      VkAlgPoly1BufAt p cPtr cap st cs mP ∧
      (∀ n ∈ cs, VkAlgNumInArena st n) ∧
      (∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
      VkAlgPoly1RoAt p ⟨cs, cap, pad⟩ mP ∧
      (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hEmp : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ emp) mP := by rwa [sep_emp]
  obtain ⟨pad, hRo⟩ := vkAlgPoly1BufAt_to_ro hEmp
  exact ⟨mP, pad, hP, hP.2.2.1, hP.2.2.2.1, hRo, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

private theorem vk_vc_poly2_freeze {p cPtr : BitVec 64} {su lu lv : Nat}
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

private theorem vk_vc_arr4_to_wordSlots {p w0 w1 w2 w3 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p [w0, w1, w2, w3] ⋆ F) m) : (VkAlgWordSlots p 4 ⋆ F) m :=
  sep_mono (fun _ h => ⟨[w0, w1, w2, w3], rfl, h⟩) hm

private theorem vk_vc_numRoArr_lift {p : BitVec 64} {xs : List VkAlgNumModel}
    {m0 m : Mem 64} {F : Mem 64 → Prop} (hm : (F ⋆ Eq m0) m) (hRo : VkAlgNumRoArrayAt p xs m0) :
    VkAlgNumRoArrayAt p xs m :=
  ⟨hRo.1, fun i hi => vkAlgNumRoAt_lift hm (hRo.2 i hi)⟩

private theorem vk_vc_numArr_freeze {p : BitVec 64} {xs : List VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} (hLen : xs.length < 2 ^ 58)
    (hm : (VkAlgNumArrayAt p xs ⋆ F) m) :
    ∃ mP : Mem 64, VkAlgNumArrayAt p xs mP ∧ VkAlgNumRoArrayAt p xs mP ∧ (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hEmp : (VkAlgNumArrayAt p xs ⋆ emp) mP := by rwa [sep_emp]
  exact ⟨mP, hP, vkAlgNumArrayAt_to_ro hLen hEmp, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

private theorem vk_vc_wp_init3_poly1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m)
    (hk : ∀ m3, (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ F) m3 → wp Γ Q X k m3) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var bufPtr) (Arg.var hdrPtr)
      (eCAdd (Arg.var hdrPtr) (Arg.imm 16) fun p16 =>
       Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 cap)) (Arg.var p16)
         (eCAdd (Arg.var hdrPtr) (Arg.imm 8) fun p8 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p8) k))) m := by
  obtain ⟨o0, o1, o2, hm3⟩ := vkAlgPoly1BufSlot_init3_steps hCapLe hm
  apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o2; exact hk _ hm3

private theorem vk_vc_poly1_init_nil {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m) :
    let m1 := storeMem m i64 hdrPtr bufPtr
    let m2 := storeMem m1 i64 (hdrPtr + 16#64) (BitVec.ofNat 64 cap)
    let m3 := storeMem m2 i64 (hdrPtr + 8#64) 0#64
    storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 16#64) ∧ storeOk m2 i64 (hdrPtr + 8#64) ∧
    (VkAlgPoly1BufAt hdrPtr bufPtr cap st [] ⋆ F) m3 := by
  obtain ⟨mH, mRest, hu, hdj, ⟨ws, hWLen, hWArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkAlgWordSlots hdrPtr 4 ⋆ (VkAlgWordSlots bufPtr (4 * cap) ⋆ F)) m)
  match ws, hWLen, hWArr with
  | [w0, w1, w2, w3], _, hArr =>
    have h0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ (VkAlgWordSlots bufPtr (4 * cap) ⋆ F)) m :=
      sep_iff.mpr ⟨mH, mRest, hu, hdj, hArr, hRest⟩
    obtain ⟨o0, hm1⟩ := store_array64 bufPtr (i := 0) (by simp) h0
    simp only [List.set_cons_zero, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      at o0 hm1
    obtain ⟨o1, hm2⟩ := store_array64 (BitVec.ofNat 64 cap) (i := 2) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at o1 hm2
    obtain ⟨o2, hm3⟩ := store_array64 0#64 (i := 1) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at o2 hm3
    have hNil : (VkAlgNumArrayAt bufPtr [] ⋆
        VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * 0)) (4 * (cap - 0)) ⋆
        array64 hdrPtr [bufPtr, 0#64, BitVec.ofNat 64 cap, w3] ⋆ F)
        (storeMem (storeMem (storeMem m i64 hdrPtr bufPtr) i64 (hdrPtr + 16#64)
          (BitVec.ofNat 64 cap)) i64 (hdrPtr + 8#64) 0#64) := by
      rw [vkAlgNumArrayAt_nil, show 32 * 0 = 0 by rfl, BitVec.add_zero, Nat.sub_zero, emp_sep]
      exact fperm% hm3
    have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := []) (dlen := 0) hCapLe (Nat.le_refl _)
      (Nat.zero_le _) (fun _ h => by simp at h) (fun h => by omega) (fperm% hNil)
    exact ⟨o0, o1, o2, fperm% hPk⟩

private theorem vk_vc_wp_init3_poly1_nil {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {st : VkAlgArenaState} {F : Mem 64 → Prop}
    {m : Mem 64} {k : Expr Val Cont rs} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m)
    (hk : ∀ m3, (VkAlgPoly1BufAt hdrPtr bufPtr cap st [] ⋆ F) m3 → wp Γ Q X k m3) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var bufPtr) (Arg.var hdrPtr)
      (eCAdd (Arg.var hdrPtr) (Arg.imm 16) fun p16 =>
       Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 cap)) (Arg.var p16)
         (eCAdd (Arg.var hdrPtr) (Arg.imm 8) fun p8 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p8) k))) m := by
  obtain ⟨o0, o1, o2, hm3⟩ := vk_vc_poly1_init_nil (st := st) hCapLe hm
  apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o2; exact hk _ hm3

private theorem vk_vc_poly1_zero_ok {outPtr outCPtr : BitVec 64} {outCap : Nat}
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

private theorem vk_vc_wp_copy_into_arr {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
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

private theorem vk_vc_store_zero_elem_steps {arrPtr : BitVec 64} {xs : List VkAlgNumModel}
    {i off : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hOff : off < 2 ^ 64) (hm : (VkAlgNumArrayAt arrPtr xs ⋆ F) m) :
    let p := arrPtr + BitVec.ofNat 64 (32 * i)
    let m1 := storeMem m i64 p (BitVec.ofNat 64 off)
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧
    (∃ w1 w2 w3, (array64 p [BitVec.ofNat 64 off, w1, w2, w3] ⋆ F ⋆
      VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) m1) ∧
    (∃ w2 w3, (array64 p [BitVec.ofNat 64 off, 0#64, w2, w3] ⋆ F ⋆
      VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) m2) ∧
    (∃ w3, (array64 p [BitVec.ofNat 64 off, 0#64, 0#64, w3] ⋆ F ⋆
      VkAlgNumArrayAt arrPtr (xs.take i) ⋆
      VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))) m3) ∧
    (VkAlgNumArrayAt arrPtr (xs.set i ⟨off, 0, 0, 0⟩) ⋆ F) m4 := by
  have hSp := vkAlgNumArrayAt_split_elem hi hm
  have hSl := vkAlgNumAt_to_slot_sep
    (fperm% hSp : (VkAlgNumAt (arrPtr + BitVec.ofNat 64 (32 * i)) _ ⋆ _) m)
  obtain ⟨mS, mRest, hu, hdj, ⟨ws, hWLen, hWArr⟩, hRest⟩ := sep_iff.mp
    (fperm% [VkAlgNumSlot] hSl : (VkAlgWordSlots (arrPtr + BitVec.ofNat 64 (32 * i)) 4 ⋆
      (F ⋆ VkAlgNumArrayAt arrPtr (xs.take i) ⋆
       VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)))) m)
  match ws, hWLen, hWArr with
  | [w0, w1, w2, w3], _, hArr =>
    have h0 : (array64 (arrPtr + BitVec.ofNat 64 (32 * i)) [w0, w1, w2, w3] ⋆
        (F ⋆ VkAlgNumArrayAt arrPtr (xs.take i) ⋆
         VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1)))) m :=
      sep_iff.mpr ⟨mS, mRest, hu, hdj, hArr, hRest⟩
    obtain ⟨o0, hm1⟩ := store_array64 (BitVec.ofNat 64 off) (i := 0) (by simp) h0
    simp only [List.set_cons_zero, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      at o0 hm1
    obtain ⟨o1, hm2⟩ := store_array64 0#64 (i := 1) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at o1 hm2
    obtain ⟨o2, hm3⟩ := store_array64 0#64 (i := 2) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at o2 hm3
    obtain ⟨o3, hm4⟩ := store_array64 0#64 (i := 3) (by simp) hm3
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at o3 hm4
    have hAt : (VkAlgNumAt (arrPtr + BitVec.ofNat 64 (32 * i)) ⟨off, 0, 0, 0⟩ ⋆
        (F ⋆ VkAlgNumArrayAt arrPtr (xs.take i) ⋆
         VkAlgNumArrayAt (arrPtr + BitVec.ofNat 64 (32 * (i + 1))) (xs.drop (i + 1))))
        (storeMem (storeMem (storeMem (storeMem m i64 (arrPtr + BitVec.ofNat 64 (32 * i))
          (BitVec.ofNat 64 off)) i64 (arrPtr + BitVec.ofNat 64 (32 * i) + 8#64) 0#64) i64
          (arrPtr + BitVec.ofNat 64 (32 * i) + 16#64) 0#64) i64
          (arrPtr + BitVec.ofNat 64 (32 * i) + 24#64) 0#64) := by
      obtain ⟨ma, mb, hua, hdja, ha, hb⟩ := sep_iff.mp hm4
      refine sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hOff, by simp, by simp, by simp, ?_⟩, hb⟩
      simpa [vkAlgNumWords] using ha
    exact ⟨o0, o1, o2, o3, ⟨w1, w2, w3, fperm% hm1⟩, ⟨w2, w3, fperm% hm2⟩, ⟨w3, fperm% hm3⟩,
      vkAlgNumArrayAt_join_elem hi ⟨off, 0, 0, 0⟩ (fperm% hAt)⟩

private theorem vk_vc_call_newton_chk {Γ : Env}
    (hNewt : Γ.Has "brep_vkalg_newton_interp" brepVkAlgNewtonInterpSpec)
    {arenaPtr yPtr degBv x0Bv outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
     ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat} {st : VkAlgArenaState}
    {ys : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hDeg : degBv.toNat ≤ vkAlgMaxDeg) (hX0 : x0Bv.toNat < 256)
    (hYLen : ys.length = degBv.toNat + 1) (hYIn : ∀ x ∈ ys, VkAlgNumInArena st x)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
           VkAlgNumArrayAt yPtr ys ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m)
    (hRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆ VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgWordSlots yPtr (4 * (degBv.toNat + 1)) ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_newton_interp"
      (Arg.var arenaPtr, Arg.var yPtr, Arg.var degBv, Arg.var x0Bv, Arg.var outPtr,
       Arg.var scrPtr, ()) fun rc => eCChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hNewt
  dsimp only [vals, Arg.val, brepVkAlgNewtonInterpSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, outCap, st, ys, R, hDeg, hX0, hYLen, hYIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨outCs, hm'⟩ := h1Ok (by assumption)
      exact hOk st' outCs m' hWf' hExt' hm'

private theorem vk_vc_call_prim_chk {Γ : Env}
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    {arenaPtr pPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64} {outCap : Nat}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hPIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_prim_part"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, ())
      fun rc => eCChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hPrim
  dsimp only [vals, Arg.val, brepVkAlgPoly1PrimPartSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, st, poly, outCap, R, hPIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨outCs, hm'⟩ := h1Ok (by assumption)
      exact hOk st' outCs m' hWf' hExt' hm'

private theorem vk_vc_call_gcd_chk {Γ : Env}
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    {arenaPtr aPtr bPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
     ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat} {st : VkAlgArenaState}
    {pa pb : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf)
    (hAIn : ∀ n ∈ pa.coeffs, VkAlgNumInArena st n) (hBIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆ R) m' →
      wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_gcd_prs"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ())
      fun rc => eCChkRc (hc := hc) rc.fst kOk) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · apply wp_call_of_spec; apply hGcd
    dsimp only [vals, Arg.val, brepVkAlgPoly1GcdPrsSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hA : aPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hB : bPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSP : scrPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h))))
    apply wp_call_of_spec; apply hGcd
    dsimp only [vals, Arg.val, brepVkAlgPoly1GcdPrsSpec]
    right; refine ⟨hAP, hA, hB, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr,
      bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, st, pa, pb, R, hAIn, hBIn, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        obtain ⟨outCs, hm'⟩ := h1Ok (by assumption)
        exact hOk st' outCs m' hWf' hExt' hm'

private theorem vk_vc_call_divex_chk {Γ : Env}
    (hDiv : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec)
    {arenaPtr aPtr bPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
     ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat} {st : VkAlgArenaState}
    {pa pb : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hAIn : ∀ n ∈ pa.coeffs, VkAlgNumInArena st n) (hBIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt aPtr pa mR ∧ VkAlgPoly1RoAt bPtr pb mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m' → wp Γ Q X kOk m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_div_exact"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ())
      fun rc => eCChkRc (hc := hc) rc.fst kOk) m := by
  apply wp_call_of_spec; apply hDiv
  dsimp only [vals, Arg.val, brepVkAlgPoly1DivExactSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, outCap, st, pa, pb, R, hAIn, hBIn, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      obtain ⟨outCs, hm'⟩ := h1Ok (by assumption)
      exact hOk st' outCs m' hWf' hExt' hm'

/-! ## 2. `brep_vkalg_poly2_vsf_interp_wp` -/

private theorem vk_vc_interp_fill_row_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {hPtr pvPtr hCPtr : BitVec 64} {jBv z0Bv : BitVec 64} {dMax z0 : Nat}
    {st : VkAlgArenaState} {hGrid pvCs : List VkAlgNumModel} {pvPad : Nat}
    {F : Mem 64 → Prop} {mP m0 : Mem 64} {kExit : Expr Val Cont [i64]} {hc1 hc2 : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hDMax : dMax ≤ 13) (hJLt : jBv.toNat < dMax) (hGLen : hGrid.length = dMax * 13)
    (hZ0Eq : z0Bv = BitVec.ofNat 64 z0) (hZ0Le : z0 ≤ st.len)
    (hPvIn : ∀ x ∈ pvCs, VkAlgNumInArena st x)
    (hPvRo : VkAlgPoly1RoAt pvPtr ⟨pvCs, 33, pvPad⟩ mP)
    (hPrev : ∀ jj kk, jj < jBv.toNat → kk < 13 → ∀ h : jj * 13 + kk < hGrid.length,
      VkAlgNumInArena st (hGrid[jj * 13 + kk]'h))
    (hHdrRo : ∀ mF, F mF → loadVal mF i64 hPtr = some hCPtr)
    (hm0 : (VkAlgNumArrayAt hCPtr hGrid ⋆ Eq mP ⋆ F) m0)
    (hAfter : ∀ (hGrid' : List VkAlgNumModel) (m' : Mem 64),
      hGrid'.length = dMax * 13 →
      (∀ jj kk, jj < jBv.toNat + 1 → kk < 13 → ∀ h : jj * 13 + kk < hGrid'.length,
        VkAlgNumInArena st (hGrid'[jj * 13 + kk]'h)) →
      (VkAlgNumArrayAt hCPtr hGrid' ⋆ Eq mP ⋆ F) m' → wp Γ Q X kExit m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pk =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pk.fst) (Arg.imm 13))
            fun ck => Expr.jnz (Arg.var ck.fst)
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ =>
                eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
                Expr.jump Js.fst (Arg.var k1, ())) Blocks.nil)
              (fun Jif =>
                eCAdd (Arg.var pvPtr) (Arg.imm 8) fun p8 =>
                Expr.load i64 (Arg.var p8) fun pvLen =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc2) (Arg.var pk.fst)
                  (Arg.var pvLen)) fun clt => Expr.jnz (Arg.var clt.fst)
                  (Expr.load i64 (Arg.var hPtr) fun hc1v =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm =>
                   eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
                   eCIdx32 (Arg.var hc1v) (Arg.var idx) fun pDst =>
                   Expr.load i64 (Arg.var pvPtr) fun pvc =>
                   eCIdx32 (Arg.var pvc) (Arg.var pk.fst) fun pSrc =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var pDst, Arg.var pSrc, ()) fun _ => Expr.jump Jif.fst ())
                  (Expr.load i64 (Arg.var hPtr) fun hc0 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm0 =>
                   eCAdd (Arg.var jm0.fst) (Arg.var pk.fst) fun idx0 =>
                   eCIdx32 (Arg.var hc0) (Arg.var idx0) fun pd0 =>
                   Expr.store (t := i64) (Arg.var z0Bv) (Arg.var pd0)
                     (Expr.load i64 (Arg.var hPtr) fun hc1v =>
                      Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm1 =>
                      eCAdd (Arg.var jm1.fst) (Arg.var pk.fst) fun idx1 =>
                      eCIdx32 (Arg.var hc1v) (Arg.var idx1) fun pd1 =>
                      eCAdd (Arg.var pd1) (Arg.imm 8) fun pd18 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var pd18)
                        (Expr.load i64 (Arg.var hPtr) fun hc2v =>
                         Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm2 =>
                         eCAdd (Arg.var jm2.fst) (Arg.var pk.fst) fun idx2 =>
                         eCIdx32 (Arg.var hc2v) (Arg.var idx2) fun pd2 =>
                         eCAdd (Arg.var pd2) (Arg.imm 16) fun pd216 =>
                         Expr.store (t := i64) (Arg.imm 0) (Arg.var pd216)
                           (Expr.load i64 (Arg.var hPtr) fun hc3v =>
                            Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm3 =>
                            eCAdd (Arg.var jm3.fst) (Arg.var pk.fst) fun idx3 =>
                            eCIdx32 (Arg.var hc3v) (Arg.var idx3) fun pd3 =>
                            eCAdd (Arg.var pd3) (Arg.imm 24) fun pd324 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var pd324)
                              (Expr.jump Jif.fst ())))))))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  have hLdF : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (F ⋆ P) mx → loadVal mx i64 hPtr = some hCPtr :=
    fun h => by
      obtain ⟨m1, m2, hu, hdj, h1, _⟩ := sep_iff.mp h
      exact loadVal_frame (F := Eq m2) (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) (hHdrRo m1 h1)
  have h13 : (13 : BitVec 64).toNat = 13 := rfl
  floop_inv
    (inv := fun (k, ()) mlK =>
      k.toNat ≤ 13 ∧ ∃ hG : List VkAlgNumModel, hG.length = dMax * 13 ∧
        (∀ jj kk, (jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat)) → kk < 13 →
          ∀ h : jj * 13 + kk < hG.length, VkAlgNumInArena st (hG[jj * 13 + kk]'h)) ∧
        (VkAlgNumArrayAt hCPtr hG ⋆ Eq mP ⋆ F) mlK)
    (μ := fun (k, ()) => 13 - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, hGrid, hGLen, fun jj kk hjk hkk h => match hjk with
      | Or.inl hlt => hPrev jj kk hlt hkk h
      | Or.inr ⟨_, h0⟩ => by simp at h0, hm0H.val⟩
  rename_i mlK ihK hKLe hG hGLenK hGInK hmK
  have hPvRoK := vkAlgPoly1RoAt_lift (fperm% hmK : (_ ⋆ Eq mP) mlK) hPvRo
  rcases hPvRoK with ⟨pvCK, hPvLenCap, _, _, hLdPvCK, hLdPvLenK, _, _, _⟩
  dsimp only at hPvLenCap hLdPvLenK
  have hLdHCK : loadVal mlK i64 hPtr = some hCPtr := hLdF (fperm% hmK : (F ⋆ _) mlK)
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLt : k.toNat < 13 := by omega
      have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hIdxLt : jBv.toNat * 13 + k.toNat < hG.length := by rw [hGLenK]; omega
      have hIdxBv : (jBv * 13 + k).toNat = jBv.toNat * 13 + k.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      apply wp_join_group (ts := []) (P := fun () mA =>
        ∃ hG' : List VkAlgNumModel, hG'.length = dMax * 13 ∧
          (∀ jj kk, (jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat + 1)) → kk < 13 →
            ∀ h : jj * 13 + kk < hG'.length, VkAlgNumInArena st (hG'[jj * 13 + kk]'h)) ∧
          (VkAlgNumArrayAt hCPtr hG' ⋆ Eq mP ⋆ F) mA)
      · rintro _Jif ⟨⟩ mA ⟨hG', hGLen', hGIn', hmA⟩
        have hmAH : VkAlgHide _ := ⟨hmA⟩; clear hmA
        sym =>
          fsteps_nogrp
          · ftactic => rw [hK1]; omega
          · ftactic => exact ⟨by rw [hK1]; omega, hG', hGLen',
              fun jj kk hjk hkk h => hGIn' jj kk (by rw [hK1] at hjk; exact hjk) hkk h, hmAH.val⟩
      intro Jif hJif
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdPvLenK; sym =>
        fsteps_nogrp
        · ftactic =>
          have hKLtPv : k.toNat < pvCs.length := by
            have := vkAlg_bv64_ofNat_toNat (n := pvCs.length) (by omega); omega
          apply vkAlg_wp_load64 hLdHCK; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdPvCK; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          apply vk_vc_wp_copy_into_arr hCopy (src := pvCs[k.toNat]'hKLtPv) hIdxLt (fperm% hmKH.val)
            (fun mF hmF => by
              have hPvF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mP) mF) hPvRo
              rcases hPvF with ⟨pvCF, _, _, _, hLdF', _, _, _, hArrF⟩
              have hCEq : pvCF = pvCK := by
                rcases hPvRo with ⟨pvC0, _, _, _, l0, _⟩
                have h1 := loadVal_frame (fperm% hmKH.val : (Eq mP ⋆ _) mlK) l0
                have h2 := loadVal_frame (fperm% hmF : (Eq mP ⋆ _) mF) l0
                exact (Option.some.inj (hLdF'.symm.trans h2)).trans
                  (Option.some.inj (hLdPvCK.symm.trans h1)).symm
              rw [← hCEq, vkAlg_bv64_mul32 (i := k)]
              exact hArrF.2 k.toNat hKLtPv)
          intro m1 hm1
          sym => fsteps_nogrp; ftactic =>
          refine ⟨hG.set (jBv.toNat * 13 + k.toNat) { pvCs[k.toNat]'hKLtPv with pad := 0 },
            by simp [hGLenK], fun jj kk hjk hkk h => ?_, fperm% hm1⟩
          by_cases hEq : jj * 13 + kk = jBv.toNat * 13 + k.toNat
          · simp only [hEq, List.getElem_set_self]
            exact vkAlgNumInArena_zeroPad (hPvIn _ (List.getElem_mem hKLtPv))
          · rw [List.getElem_set_ne (Ne.symm hEq)]
            have hPrevK : jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat) := by
              rcases hjk with h1 | ⟨rfl, h2⟩
              · exact Or.inl h1
              · by_cases hkE : kk = k.toNat
                · subst hkE; exact absurd rfl hEq
                · exact Or.inr ⟨rfl, by omega⟩
            exact hGInK jj kk hPrevK hkk (by simp at h; exact h)
        · ftactic =>
          have hZ064 : z0 < 2 ^ 64 := by
            have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
          obtain ⟨o0, o1, o2, o3, ⟨_, _, _, hM1⟩, ⟨_, _, hM2⟩, ⟨_, hM3⟩, hm4⟩ :=
            vk_vc_store_zero_elem_steps (off := z0) hIdxLt hZ064
              (fperm% hmKH.val : (VkAlgNumArrayAt hCPtr hG ⋆ (Eq mP ⋆ F)) mlK)
          have hLd1 : loadVal _ i64 hPtr = some hCPtr := hLdF (fperm% hM1 : (F ⋆ _) _)
          have hLd2 : loadVal _ i64 hPtr = some hCPtr := hLdF (fperm% hM2 : (F ⋆ _) _)
          have hLd3 : loadVal _ i64 hPtr = some hCPtr := hLdF (fperm% hM3 : (F ⋆ _) _)
          have hm4H : VkAlgHide _ := ⟨hm4⟩; clear hm4 hM1 hM2 hM3
          apply vkAlg_wp_load64 hLdHCK; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv, hZ0Eq]
          apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLd1; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLd2; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLd3; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          apply vkAlg_wp_store64_imm o3
          apply hJif
          refine ⟨hG.set (jBv.toNat * 13 + k.toNat) ⟨z0, 0, 0, 0⟩, by simp [hGLenK],
            fun jj kk hjk hkk h => ?_, fperm% hm4H.val⟩
          by_cases hEq : jj * 13 + kk = jBv.toNat * 13 + k.toNat
          · simp only [hEq, List.getElem_set_self]
            exact vk_vc_zero_in_arena hWf hZ0Le
          · rw [List.getElem_set_ne (Ne.symm hEq)]
            have hPrevK : jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat) := by
              rcases hjk with h1 | ⟨rfl, h2⟩
              · exact Or.inl h1
              · by_cases hkE : kk = k.toNat
                · subst hkE; exact absurd rfl hEq
                · exact Or.inr ⟨rfl, by omega⟩
            exact hGInK jj kk hPrevK hkk (by simp at h; exact h)
    ftactic =>
    exact hAfter hG mlK hGLenK (fun jj kk hjj hkk h =>
      hGInK jj kk (if hE : jj = jBv.toNat then Or.inr ⟨hE, by omega⟩
        else Or.inl (by omega)) hkk h) hmKH.val

public theorem brep_vkalg_poly2_vsf_interp_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hNewt : Γ.Has "brep_vkalg_newton_interp" brepVkAlgNewtonInterpSpec) :
    ∀ xs m Q X, brepVkAlgPoly2VsfInterpSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_vsf_interp.body xs m Q X := by
  dsimp [brep_vkalg_poly2_vsf_interp]
  rintro ⟨arenaPtr, degHBv, x0Bv, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_vsf_interp_body
  rcases hSpec with ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr, hC, hSu,
    nCap, pCap, bCap, rCap, dMax, x0H, st, samp, R,
    hDegLe, hX0Lt, hDLo, hDHi, hSampLen, hSampIn, hm0, hRoR, hQ⟩
  have hMaxBD : vkAlgMaxBivDeg = 12 := rfl
  have hMaxBL : vkAlgMaxBivLen = 13 := rfl
  have hMaxD : vkAlgMaxDeg = 32 := rfl
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp (fperm% hm0 : (_ ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
      VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆
      array64 (bivsPtr + 32#64) [hC, BitVec.ofNat 64 x0H, BitVec.ofNat 64 dMax, hSu] ⋆
      Eq mR) m := fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hScrR := hRoR mR hRm
  obtain ⟨hWf, hmAr0⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hScr0 := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hScrR
  have hLdDMax0 : loadVal m i64 (bivsPtr + 32#64 + 16#64) = some (BitVec.ofNat 64 dMax) := by
    simpa using loadVal_array64 (i := 2) (by simp)
      (fperm% hmEq0 : (array64 (bivsPtr + 32#64) _ ⋆ _) m)
  obtain ⟨mSamp, hSampM, hSampRo, hmFrS⟩ := vk_vc_numArr_freeze (by omega)
    (fperm% hmEq0 : (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆ _) m)
  have hSp99 := vk_vc_pair_split_off (base := numsPtr) (off := 1104) (a := 66) (b := 33)
    (fperm% hmFrS)
  have hSp169 := vkAlgWordSlots_split_sep (n := 4 * 169) (4 * (dMax * 13)) (by omega)
    (fperm% hSp99 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) _ ⋆ _) m)
  rw [show 8 * (4 * (dMax * 13)) = 32 * (dMax * 13) by omega,
    show 4 * 169 - 4 * (dMax * 13) = 4 * ((13 - dMax) * 13) by omega] at hSp169
  obtain ⟨hG0, hG0Len, hmG0⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSp169 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372))
      (4 * (dMax * 13)) ⋆ _) m)
  obtain ⟨okHC, hmHC⟩ := store_array64 (numsPtr + BitVec.ofNat 64 (32 * 1372)) (i := 0) (by simp)
    (fperm% hmG0 : (array64 (bivsPtr + 32#64) _ ⋆ _) m)
  simp only [List.set_cons_zero, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    at okHC hmHC
  obtain ⟨okHSu, hmHSu⟩ := store_array64 13#64 (i := 3) (by simp) (fperm% hmHC)
  simp only [List.set_cons_succ, List.set_cons_zero, show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl]
    at okHSu hmHSu
  have hScrHSu := vkAlgScratchHdrRoAt_lift (fperm% hmHSu : (_ ⋆ Eq mR) _) hScrR
  have hmHSuH : VkAlgHide _ := ⟨hmHSu⟩
  clear hm0 hmEq0 hmAr0 hmFrS hSp99 hSp169 hmG0 hmHC hmHSu hOwn0
  have hIB1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  have hI1372 := vkAlg_bv64_idx32_k (k := 1372#64) (c := BitVec.ofNat 64 (32 * 1372))
  have hI1541 := vkAlg_bv64_idx32_k (k := 1541#64) (c := BitVec.ofNat 64 (32 * 1541))
  have hI1170 := vkAlg_bv64_idx32_k (k := 1170#64) (c := BitVec.ofNat 64 (32 * 1170))
  have hI2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := BitVec.ofNat 64 (32 * 2588))
  have hIP19 := vkAlg_bv64_idx32_k (k := 19#64) (c := BitVec.ofNat 64 (32 * 19))
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_bivs hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIB1]
  apply vkAlg_wp_load64 hLdDMax0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI1372]
  apply vkAlg_wp_store64 okHC; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm okHSu; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_polys hScrHSu); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScrHSu); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIP19, hI2588]
  apply vk_vc_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (cap := 33) (Nat.le_refl _)
    (fperm% hmHSuH.val)
  intro m1 hm1
  have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) m1) hScrR
  obtain ⟨_, hmAr1⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hm1 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m1)
  obtain ⟨_, hLdZ0, _, _⟩ := vkAlg_arena_hdr_loads (fperm% hmAr1 : (array64 arenaPtr _ ⋆ _) m1)
  have hm1H : VkAlgHide _ := ⟨hm1⟩; clear hm1 hmAr1 hmHSuH hScrHSu hScr0
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr1); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr1); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdZ0; sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI1541, hI1170]
  -- Helper to close error postcondition
  have hCloseErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {hGE : List VkAlgNumModel}
      {mE : Mem 64}, vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
      hGE.length = dMax * 13 →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * 33) ⋆
       VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hGE ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) + BitVec.ofNat 64 (32 * (dMax * 13)))
         (4 * ((13 - dMax) * 13)) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       array64 (bivsPtr + 32#64)
         [numsPtr + BitVec.ofNat 64 (32 * 1372), BitVec.ofNat 64 x0H, BitVec.ofNat 64 dMax, 13#64] ⋆
       Eq mSamp ⋆ Eq mR) mE → Q (rcE, ()) mE :=
    fun {rcE stE hGE mE} hRcE hNeE hWfE hExtE hGLenE hmE => by
      have hJ99 := vk_vc_pair_join_off (base := numsPtr) (off := 1104) (a := 66) (b := 33)
        (fperm% hmE)
      have hGW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hJ99 :
        (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hGE ⋆ _) mE)
      rw [hGLenE] at hGW
      have hJ169 := vkAlgWordSlots_join_sep (n := 4 * 169) (4 * (dMax * 13)) (by omega)
        (by rw [show 8 * (4 * (dMax * 13)) = 32 * (dMax * 13) by omega,
              show 4 * 169 - 4 * (dMax * 13) = 4 * ((13 - dMax) * 13) by omega]; exact fperm% hGW)
      have hUnS := vkAlg_sep_eq_to_pred hSampM (fperm% hJ169 : (_ ⋆ Eq mSamp) mE)
      have hSW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hUnS :
        (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆ _) mE)
      rw [hSampLen] at hSW
      have hJ338 := vk_vc_pair_join_off (base := numsPtr) (off := 1372) (a := 169) (b := 169)
        (fperm% hSW)
      have hPvW := vkAlgPoly1BufSlot_to_words (fperm% hJ338 :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) mE)
      have hBW := vk_vc_arr4_to_wordSlots (fperm% hPvW : (array64 (bivsPtr + 32#64) _ ⋆ _) mE)
      exact hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE)
        (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hBW : (_ ⋆ Eq mR) mE)))
  floop_inv
    (inv := fun (j, hMaxU, ()) mlJ =>
      j.toNat ≤ dMax ∧ hMaxU.toNat ≤ 13 ∧
      ∃ (stJ : VkAlgArenaState) (hG : List VkAlgNumModel),
        stJ.Wf ∧ st.Extends stJ ∧ hG.length = dMax * 13 ∧
        (∀ jj kk, jj < j.toNat → kk < 13 → ∀ h : jj * 13 + kk < hG.length,
          VkAlgNumInArena stJ (hG[jj * 13 + kk]'h)) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 16 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * 33) ⋆
         VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hG ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) + BitVec.ofNat 64 (32 * (dMax * 13)))
           (4 * ((13 - dMax) * 13)) ⋆
         VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
           (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
         array64 (bivsPtr + 32#64)
           [numsPtr + BitVec.ofNat 64 (32 * 1372), BitVec.ofNat 64 x0H,
            BitVec.ofNat 64 dMax, 13#64] ⋆
         Eq mSamp ⋆ Eq mR) mlJ)
    (μ := fun (j, _, ()) => dMax - j.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, st, hG0, hWf, vkAlgArenaExtends_refl st, hG0Len,
      fun _ _ h0 => by simp at h0, fperm% hm1H.val⟩
  rename_i mlJ ihJ hJLe hHMaxLe stJ hG hWfJ hExtJ hGLenJ hGInJ hmJ
  have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hJLt : j.toNat < dMax := by
        have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      -- Split y_row (33) into (degH + 1) + (33 - (degH + 1)) and turn prefix into NumArrayAt
      have hSpY := vkAlgWordSlots_split_sep (n := 4 * 33) (4 * (degHBv.toNat + 1)) (by omega)
        (fperm% hmJH.val : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) _ ⋆ _) mlJ)
      rw [show 8 * (4 * (degHBv.toNat + 1)) = 32 * (degHBv.toNat + 1) by omega,
        show 4 * 33 - 4 * (degHBv.toNat + 1) = 4 * (33 - (degHBv.toNat + 1)) by omega] at hSpY
      obtain ⟨y0, hY0Len, hmY0⟩ := vkAlgWordSlots_to_numArray
        (fperm% hSpY : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170))
          (4 * (degHBv.toNat + 1)) ⋆ _) mlJ)
      have hmY0H : VkAlgHide _ := ⟨hmY0⟩; clear hSpY hmY0
      -- Inner loop: copy k = 0..degH from samp[j*13+k] to y_row[k]
      floop_inv
        (inv := fun (k, ()) mlK =>
          k.toNat ≤ degHBv.toNat + 1 ∧ ∃ ys : List VkAlgNumModel, ys.length = degHBv.toNat + 1 ∧
            (∀ ii, ii < k.toNat → ∀ h : ii < ys.length, VkAlgNumInArena stJ (ys[ii]'h)) ∧
            (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1170)) ys ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170) +
               BitVec.ofNat 64 (32 * (degHBv.toNat + 1))) (4 * (33 - (degHBv.toNat + 1))) ⋆
             VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 16 ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
             VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hG ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) +
               BitVec.ofNat 64 (32 * (dMax * 13))) (4 * ((13 - dMax) * 13)) ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
               (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
             array64 (bivsPtr + 32#64)
               [numsPtr + BitVec.ofNat 64 (32 * 1372), BitVec.ofNat 64 x0H,
                BitVec.ofNat 64 dMax, 13#64] ⋆ Eq mSamp ⋆ Eq mR) mlK)
        (μ := fun (k, ()) => degHBv.toNat + 1 - k.toNat)
      · fjump; exact ⟨Nat.zero_le _, y0, hY0Len, fun _ h0 => by simp at h0, fperm% hmY0H.val⟩
      rename_i mlK ihK hKLe ys hYLenK hYInK hmK
      have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hKLeD : k.toNat ≤ degHBv.toNat := by omega
          have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
          have hKLtY : k.toNat < ys.length := by omega
          have hSIdxLt : j.toNat * 13 + k.toNat < samp.length := by rw [hSampLen]; omega
          have hSIdxBv : (j * 13 + k).toNat = j.toNat * 13 + k.toNat := by
            rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := k)]
          apply vk_vc_wp_copy_into_arr hCopy (src := samp[j.toNat * 13 + k.toNat]'hSIdxLt)
            hKLtY (fperm% hmKH.val) (fun mF hmF => by
              have hSRoF := vk_vc_numRoArr_lift (fperm% hmF : (_ ⋆ Eq mSamp) mF) hSampRo
              rw [vkAlg_bv64_mul32 (i := j * 13 + k), hSIdxBv]
              exact hSRoF.2 (j.toNat * 13 + k.toNat) hSIdxLt)
          intro m2 hm2
          sym =>
            fsteps_nogrp
            · ftactic => rw [hK1]; omega
            · ftactic =>
              refine ⟨by rw [hK1]; omega,
                ys.set k.toNat { samp[j.toNat * 13 + k.toNat]'hSIdxLt with pad := 0 },
                by simp [hYLenK], fun ii hii h => ?_, fperm% hm2⟩
              by_cases hEq : ii = k.toNat
              · subst hEq; rw [List.getElem_set_self]
                exact vkAlgNumInArena_zeroPad
                  (vkAlgNumInArena_extends hWf hWfJ hExtJ
                    (hSampIn j.toNat k.toNat hJLt hKLeD hSIdxLt)).1
              · rw [List.getElem_set_ne (Ne.symm hEq)]
                exact hYInK ii (by rw [hK1] at hii; omega) (by simp at h; exact h)
        ftactic =>
        have hYAllIn : ∀ x ∈ ys, VkAlgNumInArena stJ x := by
          intro x hx; obtain ⟨ii, hii, rfl⟩ := List.getElem_of_mem hx
          exact hYInK ii (by omega) hii
        -- Call newton_interp(arena, y_row, deg_h, x0, pv, scr)
        apply vk_vc_call_newton_chk hNewt (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (numsPtr := numsPtr)
          (polysPtr := polysPtr) (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outCap := 33)
          (by omega) hX0Lt hYLenK hYAllIn (fperm% hmKH.val)
          (fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR)
          (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
            have hJY := vkAlgWordSlots_join_sep (n := 4 * 33) (4 * (degHBv.toNat + 1)) (by omega)
              (by rw [show 8 * (4 * (degHBv.toNat + 1)) = 32 * (degHBv.toNat + 1) by omega,
                    show 4 * 33 - 4 * (degHBv.toNat + 1) = 4 * (33 - (degHBv.toNat + 1)) by omega]
                  exact fperm% hmE)
            exact hCloseErr hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtJ hExtE) hGLenJ
              (fperm% hJY))
        intro st2 pvCs m2 hWf2 hExt2 hm2
        have hExt02 := vkAlgArenaExtends_trans hExtJ hExt2
        have hJY2 := vkAlgWordSlots_join_sep (n := 4 * 33) (4 * (degHBv.toNat + 1)) (by omega)
          (by rw [show 8 * (4 * (degHBv.toNat + 1)) = 32 * (degHBv.toNat + 1) by omega,
                show 4 * 33 - 4 * (degHBv.toNat + 1) = 4 * (33 - (degHBv.toNat + 1)) by omega]
              exact fperm% hm2)
        obtain ⟨mPv, pvPad, hPvM2, hPvIn2, _, hPvRo2, hm2Fr⟩ := vk_vc_poly1_freeze
          (fperm% hJY2 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33
            st2 pvCs ⋆ _) m2)
        have hPvRo2L := vkAlgPoly1RoAt_lift (fperm% hm2Fr : (_ ⋆ Eq mPv) m2) hPvRo2
        rcases hPvRo2L with ⟨_, hPvCap, _, _, _, hLdPvLen2, _, _, _⟩
        dsimp only at hPvCap hLdPvLen2
        have hm2FrH : VkAlgHide _ := ⟨hm2Fr⟩; clear hm2 hJY2 hm2Fr
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdPvLen2; sym =>
          fsteps_nogrp
          · ftactic =>
            have hUnP := vkAlg_sep_eq_to_pred hPvM2 (fperm% hm2FrH.val : (_ ⋆ Eq mPv) m2)
            have hSlP := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnP :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st2 pvCs ⋆ _) m2)
            exact hCloseErr vkAlg_statusOk_5 (by decide) hWf2 hExt02 hGLenJ (fperm% hSlP)
          ftactic =>
          have hPvLe13 : pvCs.length ≤ 13 := by
            have := vkAlg_bv64_ofNat_toNat (n := pvCs.length) (by omega)
            have : (13 : BitVec 64).toNat = 13 := rfl; omega
          apply wp_join_group (ts := [i64]) (P := fun (hmu', ()) mA =>
            mA = m2 ∧ hmu'.toNat ≤ 13)
          · rintro _Jmu ⟨hmu', ⟨⟩⟩ _ ⟨rfl, hHmuLe'⟩
            have hGIn2 : ∀ jj kk, jj < j.toNat → kk < 13 → ∀ h : jj * 13 + kk < hG.length,
                VkAlgNumInArena st2 (hG[jj * 13 + kk]'h) := fun jj kk hjj hkk h =>
              (vkAlgNumInArena_extends hWfJ hWf2 hExt2 (hGInJ jj kk hjj hkk h)).1
            have hHdrRo : ∀ mF,
                (array64 (bivsPtr + 32#64) [numsPtr + BitVec.ofNat 64 (32 * 1372),
                  BitVec.ofNat 64 x0H, BitVec.ofNat 64 dMax, 13#64] ⋆
                 VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st2 16 ⋆
                 VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 66) ⋆
                 VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1170)) (4 * 33) ⋆
                 VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) +
                   BitVec.ofNat 64 (32 * (dMax * 13))) (4 * ((13 - dMax) * 13)) ⋆
                 Eq mSamp ⋆ Eq mR) mF →
                loadVal mF i64 (bivsPtr + 32#64) = some (numsPtr + BitVec.ofNat 64 (32 * 1372)) :=
              fun mF hmF => by
                simpa using loadVal_array64 (i := 0) (by simp)
                  (fperm% hmF : (array64 (bivsPtr + 32#64) _ ⋆ _) mF)
            sym => fsteps_nogrp; ftactic =>
            apply vk_vc_interp_fill_row_wp hCopy (hPtr := bivsPtr + 32#64)
              (pvPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
              (hCPtr := numsPtr + BitVec.ofNat 64 (32 * 1372)) (jBv := j) (z0 := st.len)
              hWf2 (by omega) hJLt hGLenJ rfl (by have := hExt02.2.1; omega) hPvIn2 hPvRo2 hGIn2
              hHdrRo (fperm% hm2FrH.val)
            intro hG3 m3 hGLen3 hGIn3 hm3
            have hUnP3 := vkAlg_sep_eq_to_pred hPvM2 (fperm% hm3 : (_ ⋆ Eq mPv) m3)
            have hSlP3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnP3 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st2 pvCs ⋆ _) m3)
            have hSlP3H : VkAlgHide _ := ⟨hSlP3⟩; clear hm3 hUnP3 hSlP3
            sym =>
              fsteps_nogrp
              · ftactic => rw [hJ1]; omega
              · ftactic =>
                exact ⟨by rw [hJ1]; omega, hHmuLe', st2, hG3, hWf2, hExt02, hGLen3,
                  fun jj kk hjj hkk h => hGIn3 jj kk (by rw [hJ1] at hjj; exact hjj) hkk h,
                  fperm% hSlP3H.val⟩
          intro Jmu hJmu
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdPvLen2; sym =>
            fsteps_nogrp
            · ftactic =>
              apply vkAlg_wp_load64 hLdPvLen2; sym => fsteps_nogrp; ftactic =>
              exact ⟨rfl, by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hPvLe13⟩
            · ftactic => exact ⟨rfl, hHMaxLe⟩
    ftactic =>
    have hJEq : j.toNat = dMax := by
      have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
    obtain ⟨okHMu, hmHMu⟩ := store_array64 hMaxU (i := 1) (by simp)
      (fperm% hmJH.val : (array64 (bivsPtr + 32#64) _ ⋆ _) mlJ)
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okHMu hmHMu
    have hHMuBv : hMaxU = BitVec.ofNat 64 hMaxU.toNat :=
      BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
    have hmHMuH : VkAlgHide _ := ⟨hmHMu⟩; clear hmHMu
    apply vkAlg_wp_store64 okHMu; sym => fsteps_nogrp; ftactic =>
    have hJ99 := vk_vc_pair_join_off (base := numsPtr) (off := 1104) (a := 66) (b := 33)
      (fperm% hmHMuH.val)
    have hUnS := vkAlg_sep_eq_to_pred hSampM (fperm% hJ99 : (_ ⋆ Eq mSamp) _)
    have hSW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hUnS :
      (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆ _) _)
    rw [hSampLen] at hSW
    have hPvW := vkAlgPoly1BufSlot_to_words (fperm% hSW :
      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) _)
    have hPack : (VkAlgPoly2BufAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372)) 13
        stJ hMaxU.toNat dMax ⋆
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 16 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆ Eq mR))
        (storeMem mlJ i64 (bivsPtr + 32#64 + 8#64) hMaxU) := by
      rw [hHMuBv] at hPvW
      obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp (fperm% hPvW :
        ((array64 (bivsPtr + 32#64) [numsPtr + BitVec.ofNat 64 (32 * 1372),
            BitVec.ofNat 64 hMaxU.toNat, BitVec.ofNat 64 dMax, 13#64] ⋆
          VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1372)) hG ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372) +
            BitVec.ofNat 64 (32 * (dMax * 13))) (4 * ((13 - dMax) * 13))) ⋆
         (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 16 ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1104)) (4 * 99) ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
          VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 33) ⋆
          VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) 4 ⋆ Eq mR)) _)
      rw [← hHMuBv] at huA
      have hP2 : VkAlgPoly2BufAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372)) 13
          stJ hMaxU.toNat dMax mA :=
        ⟨hHMaxLe, Nat.le_refl _, by omega, hG, hGLenJ,
         fun jj ii hjj hii h => hGInJ jj ii (by omega) (by omega) h, hA⟩
      exact sep_iff.mpr ⟨mA, mB, huA, hdjA, hP2, hB⟩
    exact hQ 1#64 stJ _ vkAlg_statusOk_1 hWfJ hExtJ
      (fun _ => ⟨hMaxU.toNat, hHMaxLe,
        fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩)
      (fun h => absurd rfl h)

/-! ## 3. `brep_vkalg_poly2_vsf_ucontent_wp` -/

private theorem vk_vc_ucont_trim_row_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hPtr : BitVec 64} {jBv hMaxUBv : BitVec 64} {hMaxU dMax : Nat}
    {hGrid : List VkAlgNumModel} {mH m0 : Mem 64} {F : Mem 64 → Prop}
    {kAfter : Tup Val [i64] → Expr Val Cont [i64]} {hc1 hc2 : Ty.bool = Ty.bool}
    (hHMax : hMaxUBv = BitVec.ofNat 64 hMaxU) (hJLt : jBv.toNat < dMax)
    (hHRo : VkAlgPoly2RoAt hPtr hMaxU dMax 13 hGrid mH)
    (hm0 : (Eq mH ⋆ F) m0)
    (hk : ∀ rl : BitVec 64, ∀ hRlLe : rl.toNat ≤ hMaxU,
      (∀ _hp : 0 < rl.toNat,
        0 < (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'(by
          rcases hHRo with ⟨_, hLu, _, _, hGL, _⟩; omega)).len) →
      wp Γ Q X (kAfter (rl, ())) m0) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun prl =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => kAfter prl) Blocks.nil)
            (fun Jt =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc1) (Arg.var prl.fst) (Arg.imm 0))
                fun c1 => Expr.jnz (Arg.var c1.fst)
                (Expr.load i64 (Arg.var hPtr) fun hc =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm =>
                 eCAdd (Arg.var jm.fst) (Arg.var prl.fst) fun s1 =>
                 Expr.let_ (op2 (OpCode.sub i64) (Arg.var s1) (Arg.imm 1)) fun idx =>
                 eCIdx32 (Arg.var hc) (Arg.var idx.fst) fun pEl =>
                 eCAdd (Arg.var pEl) (Arg.imm 8) fun p8 =>
                 Expr.load i64 (Arg.var p8) fun ldL =>
                 Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var ldL) (Arg.imm 0))
                   fun c2 => Expr.jnz (Arg.var c2.fst)
                   (Expr.let_ (op2 (OpCode.sub i64) (Arg.var prl.fst) (Arg.imm 1)) fun r1 =>
                    Expr.jump Js.fst (Arg.var r1.fst, ()))
                   (Expr.jump Jt.fst ()))
                (Expr.jump Jt.fst ()))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var hMaxUBv, ()))) m0 := by
  have hHRo0 := vkAlgPoly2RoAt_lift (fperm% hm0 : (_ ⋆ Eq mH) m0) hHRo
  rcases hHRo0 with ⟨hCPtr, hLu13, _, hLv13, hGLen, hLdHC, _, _, _, hArr⟩
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (rl, ()) mlT => m0 = mlT ∧ rl.toNat ≤ hMaxU)
    (μ := fun (rl, ()) => rl.toNat)
  · fjump
    exact ⟨rfl, by rw [hHMax, vkAlg_bv64_ofNat_toNat (by omega)]; exact Nat.le_refl _⟩
  rename_i ihT hRlLe
  apply wp_join_group (ts := []) (P := fun () mF =>
    m0 = mF ∧ (∀ _hp : 0 < rl.toNat,
      0 < (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'(by omega)).len))
  · rintro _Jt ⟨⟩ _ ⟨rfl, hPos⟩; exact hk rl hRlLe hPos
  intro Jt hJt
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hRlPos : 0 < rl.toNat := by omega
      have hIdxLt : jBv.toNat * 13 + (rl.toNat - 1) < hGrid.length := by rw [hGLen]; omega
      have hIdxBv : (jBv * 13 + rl - 1).toNat = jBv.toNat * 13 + (rl.toNat - 1) := by
        have hSum : (jBv * 13 + rl).toNat = jBv.toNat * 13 + rl.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        change ((jBv * 13 + rl) - 1#64).toNat = _
        rw [vkAlg_bv64_sub1_toNat (by omega), hSum]; omega
      have hEl := hArr.2 (jBv.toNat * 13 + (rl.toNat - 1)) hIdxLt
      have hLdL : loadVal m0 i64 (hCPtr + BitVec.ofNat 64 (32 * (jBv.toNat * 13 + (rl.toNat - 1)))
          + 8#64) = some (BitVec.ofNat 64 (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'hIdxLt).len) :=
        hEl.2.2.2.2.2.1
      have hElLt : (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'hIdxLt).len < 2 ^ 64 := hEl.2.1
      have hR1 : (rl - 1).toNat = rl.toNat - 1 := by
        change (rl - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat hRlPos
      apply vkAlg_wp_load64 hLdHC; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * 13 + rl - 1), hIdxBv]
      apply vkAlg_wp_load64 hLdL; sym =>
        fsteps_nogrp
        · ftactic => rw [hR1]; omega
        · ftactic => exact ⟨rfl, by rw [hR1]; omega⟩
        · ftactic =>
          have hNz := vkAlg_bv64_ne0_pos (by assumption :
            BitVec.ofNat 64 (hGrid[jBv.toNat * 13 + (rl.toNat - 1)]'hIdxLt).len ≠ 0)
          exact ⟨rfl, fun _ => hNz⟩
    · ftactic => exact ⟨rfl, fun hp => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at *; omega⟩

private theorem vk_vc_ucont_copy_row_to_pv_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {hPtr pvPtr pvCPtr : BitVec 64} {jBv rlBv : BitVec 64} {hMaxU dMax : Nat}
    {st : VkAlgArenaState} {hGrid : List VkAlgNumModel} {F : Mem 64 → Prop} {mH m0 : Mem 64}
    {kAfter : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hJLt : jBv.toNat < dMax) (hRlLe : rlBv.toNat ≤ hMaxU) (hRlPos : 0 < rlBv.toNat)
    (hHRo : VkAlgPoly2RoAt hPtr hMaxU dMax 13 hGrid mH)
    (hHIn : VkAlgPoly2GridInArena st hMaxU dMax 13 hGrid)
    (hTopPos : 0 < (hGrid[jBv.toNat * 13 + (rlBv.toNat - 1)]'(by
      rcases hHRo with ⟨_, hLu, _, _, hGL, _⟩; omega)).len)
    (hm0 : (VkAlgPoly1BufSlot pvPtr pvCPtr 33 ⋆ Eq mH ⋆ F) m0)
    (hk : ∀ (kEnd : BitVec 64) (pvCs : List VkAlgNumModel) (m' : Mem 64),
      (VkAlgPoly1BufAt pvPtr pvCPtr 33 st pvCs ⋆ Eq mH ⋆ F) m' →
      wp Γ Q X (kAfter (kEnd, ())) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pk =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var pk.fst) (Arg.var rlBv))
            fun ck => Expr.jnz (Arg.var ck.fst)
            (Expr.load i64 (Arg.var pvPtr) fun pvc =>
             eCIdx32 (Arg.var pvc) (Arg.var pk.fst) fun pDst =>
             Expr.load i64 (Arg.var hPtr) fun hc =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.imm 13)) fun jm =>
             eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
             eCIdx32 (Arg.var hc) (Arg.var idx) fun pSrc =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var pDst, Arg.var pSrc, ()) fun _ =>
             eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 => Expr.jump Js.fst (Arg.var k1, ()))
            (eCAdd (Arg.var pvPtr) (Arg.imm 8) fun p8 =>
             Expr.store (t := i64) (Arg.var rlBv) (Arg.var p8) (kAfter pk))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have ⟨hC0, hLu13, _, hLv13, hGLen, _⟩ := hHRo
  obtain ⟨m1, m2, hu, hdj, ⟨hCapLe, ol, op, hSep⟩, h2⟩ := sep_iff.mp
    (fperm% hm0 : (VkAlgPoly1BufSlot pvPtr pvCPtr 33 ⋆ (Eq mH ⋆ F)) m0)
  have hmOpen : (array64 pvPtr [pvCPtr, ol, 33#64, op] ⋆
      VkAlgWordSlots pvCPtr (4 * 33) ⋆ Eq mH ⋆ F) m0 :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  have hSp := vkAlgWordSlots_split_sep (n := 4 * 33) (4 * rlBv.toNat) (by omega)
    (fperm% hmOpen : (VkAlgWordSlots pvCPtr _ ⋆ _) m0)
  rw [show 8 * (4 * rlBv.toNat) = 32 * rlBv.toNat by omega,
    show 4 * 33 - 4 * rlBv.toNat = 4 * (33 - rlBv.toNat) by omega] at hSp
  obtain ⟨pv0, hPv0Len, hmPv0⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSp : (VkAlgWordSlots pvCPtr (4 * rlBv.toNat) ⋆ _) m0)
  have hmPv0H : VkAlgHide _ := ⟨hmPv0⟩; clear hm0 hmOpen hSp hmPv0 hSep h2
  floop_inv
    (inv := fun (k, ()) mlK =>
      k.toNat ≤ rlBv.toNat ∧ ∃ pvCs : List VkAlgNumModel, pvCs.length = rlBv.toNat ∧
        (∀ ii, ii < k.toNat → ∀ h : ii < pvCs.length, VkAlgNumInArena st (pvCs[ii]'h)) ∧
        (∀ ii, ii < k.toNat → ∀ (h : ii < pvCs.length) (hG : jBv.toNat * 13 + ii < hGrid.length),
          (pvCs[ii]'h).len = (hGrid[jBv.toNat * 13 + ii]'hG).len) ∧
        (array64 pvPtr [pvCPtr, ol, 33#64, op] ⋆ VkAlgNumArrayAt pvCPtr pvCs ⋆
         VkAlgWordSlots (pvCPtr + BitVec.ofNat 64 (32 * rlBv.toNat)) (4 * (33 - rlBv.toNat)) ⋆
         Eq mH ⋆ F) mlK)
    (μ := fun (k, ()) => rlBv.toNat - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, pv0, hPv0Len, fun _ h0 => by simp at h0, fun _ h0 => by simp at h0,
      fperm% hmPv0H.val⟩
  rename_i mlK ihK hKLe pvCs hPvLen hPvInK hPvLens hmK
  have hLdPvC : loadVal mlK i64 pvPtr = some pvCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmK : (array64 pvPtr _ ⋆ _) mlK)
  have hHRoK := vkAlgPoly2RoAt_lift (fperm% hmK : (_ ⋆ Eq mH) mlK) hHRo
  rcases hHRoK with ⟨hCK, _, _, _, _, hLdHCK, _, _, _, _⟩
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLt : k.toNat < rlBv.toNat := by omega
      have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hKLtP : k.toNat < pvCs.length := by omega
      have hIdxLt : jBv.toNat * 13 + k.toNat < hGrid.length := by rw [hGLen]; omega
      have hIdxBv : (jBv * 13 + k).toNat = jBv.toNat * 13 + k.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      apply vkAlg_wp_load64 hLdPvC; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdHCK; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := k)]
      apply vk_vc_wp_copy_into_arr hCopy (src := hGrid[jBv.toNat * 13 + k.toNat]'hIdxLt)
        hKLtP (fperm% hmKH.val) (fun mF hmF => by
          have hHRoF := vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mH) mF) hHRo
          rcases hHRoF with ⟨hCF, _, _, _, _, hLdF, _, _, _, hArrF⟩
          have hCEq : hCF = hCK := by
            rcases hHRo with ⟨hC0', _, _, _, _, l0, _⟩
            have h1 := loadVal_frame (fperm% hmKH.val : (Eq mH ⋆ _) mlK) l0
            have h2 := loadVal_frame (fperm% hmF : (Eq mH ⋆ _) mF) l0
            exact (Option.some.inj (hLdF.symm.trans h2)).trans
              (Option.some.inj (hLdHCK.symm.trans h1)).symm
          rw [← hCEq, vkAlg_bv64_mul32 (i := jBv * 13 + k), hIdxBv]
          exact hArrF.2 (jBv.toNat * 13 + k.toNat) hIdxLt)
      intro m1 hm1
      sym =>
        fsteps_nogrp
        · ftactic => rw [hK1]; omega
        · ftactic =>
          refine ⟨by rw [hK1]; omega,
            pvCs.set k.toNat { hGrid[jBv.toNat * 13 + k.toNat]'hIdxLt with pad := 0 },
            by simp [hPvLen], fun ii hii h => ?_, fun ii hii h hG => ?_, fperm% hm1⟩
          · by_cases hEq : ii = k.toNat
            · subst hEq; rw [List.getElem_set_self]
              exact vkAlgNumInArena_zeroPad (hHIn jBv.toNat k.toNat hJLt (by omega) hIdxLt)
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hPvInK ii (by rw [hK1] at hii; omega) (by simp at h; exact h)
          · by_cases hEq : ii = k.toNat
            · subst hEq; simp
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hPvLens ii (by rw [hK1] at hii; omega) (by simp at h; exact h) hG
    ftactic =>
    have hKEq : k.toNat = rlBv.toNat := by omega
    obtain ⟨okLen, hmLen⟩ := store_array64 rlBv (i := 1) (by simp)
      (fperm% hmKH.val : (array64 pvPtr _ ⋆ _) mlK)
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okLen hmLen
    have hRlBvEq : rlBv = BitVec.ofNat 64 rlBv.toNat :=
      BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
    rw [hRlBvEq] at hmLen; rw [vkAlg_bv64_ofNat_toNat (by omega)] at hmLen
    have hAllIn : ∀ x ∈ pvCs, VkAlgNumInArena st x := by
      intro x hx; obtain ⟨ii, hii, rfl⟩ := List.getElem_of_mem hx
      exact hPvInK ii (by omega) hii
    have hTopPv : ∀ h : 0 < pvCs.length, 0 < (pvCs[pvCs.length - 1]'(by omega)).len := by
      intro _; have h1 := hPvLens (rlBv.toNat - 1) (by omega) (by omega) (by rw [hGLen]; omega)
      simp only [hPvLen]; rw [h1]; exact hTopPos
    have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := pvCs) (dlen := pvCs.length) hCapLe
      (Nat.le_refl _) (by omega) (by rw [List.take_length]; exact hAllIn)
      (fun h => by simpa [List.take_length] using hTopPv h) (by rw [hPvLen]; exact fperm% hmLen)
    rw [List.take_length, ← hRlBvEq] at hPk
    have hPkH : VkAlgHide _ := ⟨hPk⟩; clear hmLen hPk
    apply vkAlg_wp_store64 okLen
    exact hk k pvCs _ (fperm% hPkH.val)

private theorem vk_vc_ucont_copy_sfv_to_uc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {ucPtr ucCPtr sfvPtr : BitVec 64} {st : VkAlgArenaState}
    {sfvCs : List VkAlgNumModel} {sfvPad : Nat} {F : Mem 64 → Prop} {mSfv m0 : Mem 64}
    {kAfter : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hSfvIn : ∀ x ∈ sfvCs, VkAlgNumInArena st x)
    (hSfvTop : ∀ h : 0 < sfvCs.length, 0 < (sfvCs[sfvCs.length - 1]'(by omega)).len)
    (hSfvRo : VkAlgPoly1RoAt sfvPtr ⟨sfvCs, 33, sfvPad⟩ mSfv)
    (hm0 : (VkAlgPoly1BufSlot ucPtr ucCPtr 33 ⋆ Eq mSfv ⋆ F) m0)
    (hk : ∀ (kEnd : BitVec 64) (ucCs : List VkAlgNumModel) (m' : Mem 64),
      (VkAlgPoly1BufAt ucPtr ucCPtr 33 st ucCs ⋆ Eq mSfv ⋆ F) m' →
      wp Γ Q X (kAfter (kEnd, ())) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pk =>
          eCAdd (Arg.var sfvPtr) (Arg.imm 8) fun p8 =>
          Expr.load i64 (Arg.var p8) fun sLen =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var pk.fst) (Arg.var sLen))
            fun ck => Expr.jnz (Arg.var ck.fst)
            (Expr.load i64 (Arg.var ucPtr) fun ucc =>
             eCIdx32 (Arg.var ucc) (Arg.var pk.fst) fun pDst =>
             Expr.load i64 (Arg.var sfvPtr) fun sfvc =>
             eCIdx32 (Arg.var sfvc) (Arg.var pk.fst) fun pSrc =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var pDst, Arg.var pSrc, ()) fun _ =>
             eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 => Expr.jump Js.fst (Arg.var k1, ()))
            (eCAdd (Arg.var sfvPtr) (Arg.imm 8) fun ps8 =>
             Expr.load i64 (Arg.var ps8) fun sLen2 =>
             eCAdd (Arg.var ucPtr) (Arg.imm 8) fun pu8 =>
             Expr.store (t := i64) (Arg.var sLen2) (Arg.var pu8) (kAfter pk))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hSfvCap : sfvCs.length ≤ 33 := by
    rcases hSfvRo with ⟨_, h1, _⟩; exact h1
  obtain ⟨m1, m2, hu, hdj, ⟨hCapLe, ol, op, hSep⟩, h2⟩ := sep_iff.mp
    (fperm% hm0 : (VkAlgPoly1BufSlot ucPtr ucCPtr 33 ⋆ (Eq mSfv ⋆ F)) m0)
  have hmOpen : (array64 ucPtr [ucCPtr, ol, 33#64, op] ⋆
      VkAlgWordSlots ucCPtr (4 * 33) ⋆ Eq mSfv ⋆ F) m0 :=
    fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hSep, h2⟩)
  have hSp := vkAlgWordSlots_split_sep (n := 4 * 33) (4 * sfvCs.length) (by omega)
    (fperm% hmOpen : (VkAlgWordSlots ucCPtr _ ⋆ _) m0)
  rw [show 8 * (4 * sfvCs.length) = 32 * sfvCs.length by omega,
    show 4 * 33 - 4 * sfvCs.length = 4 * (33 - sfvCs.length) by omega] at hSp
  obtain ⟨uc0, hUc0Len, hmUc0⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSp : (VkAlgWordSlots ucCPtr (4 * sfvCs.length) ⋆ _) m0)
  have hmUc0H : VkAlgHide _ := ⟨hmUc0⟩; clear hm0 hmOpen hSp hmUc0 hSep h2
  floop_inv
    (inv := fun (k, ()) mlK =>
      k.toNat ≤ sfvCs.length ∧ ∃ ucCs : List VkAlgNumModel, ucCs.length = sfvCs.length ∧
        (∀ ii, ii < k.toNat → ∀ h : ii < ucCs.length, VkAlgNumInArena st (ucCs[ii]'h)) ∧
        (∀ ii, ii < k.toNat → ∀ (h : ii < ucCs.length) (hS : ii < sfvCs.length),
          (ucCs[ii]'h).len = (sfvCs[ii]'hS).len) ∧
        (array64 ucPtr [ucCPtr, ol, 33#64, op] ⋆ VkAlgNumArrayAt ucCPtr ucCs ⋆
         VkAlgWordSlots (ucCPtr + BitVec.ofNat 64 (32 * sfvCs.length)) (4 * (33 - sfvCs.length)) ⋆
         Eq mSfv ⋆ F) mlK)
    (μ := fun (k, ()) => sfvCs.length - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, uc0, hUc0Len, fun _ h0 => by simp at h0, fun _ h0 => by simp at h0,
      fperm% hmUc0H.val⟩
  rename_i mlK ihK hKLe ucCs hUcLen hUcInK hUcLens hmK
  have hLdUcC : loadVal mlK i64 ucPtr = some ucCPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmK : (array64 ucPtr _ ⋆ _) mlK)
  have hSfvRoK := vkAlgPoly1RoAt_lift (fperm% hmK : (_ ⋆ Eq mSfv) mlK) hSfvRo
  rcases hSfvRoK with ⟨sfvCK, _, _, _, hLdSfvCK, hLdSfvLenK, _, _, _⟩
  dsimp only at hLdSfvLenK
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdSfvLenK; sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLt : k.toNat < sfvCs.length := by
        have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
      have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hKLtU : k.toNat < ucCs.length := by omega
      apply vkAlg_wp_load64 hLdUcC; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdSfvCK; sym => fsteps_nogrp; ftactic =>
      (try dsimp only); rw [vkAlg_bv64_mul32 (i := k)]
      apply vk_vc_wp_copy_into_arr hCopy (src := sfvCs[k.toNat]'hKLt) hKLtU (fperm% hmKH.val)
        (fun mF hmF => by
          have hSRoF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mSfv) mF) hSfvRo
          rcases hSRoF with ⟨sfvCF, _, _, _, hLdF, _, _, _, hArrF⟩
          have hCEq : sfvCF = sfvCK := by
            rcases hSfvRo with ⟨s0, _, _, _, l0, _⟩
            have h1 := loadVal_frame (fperm% hmKH.val : (Eq mSfv ⋆ _) mlK) l0
            have h2 := loadVal_frame (fperm% hmF : (Eq mSfv ⋆ _) mF) l0
            exact (Option.some.inj (hLdF.symm.trans h2)).trans
              (Option.some.inj (hLdSfvCK.symm.trans h1)).symm
          rw [← hCEq, vkAlg_bv64_mul32 (i := k)]
          exact hArrF.2 k.toNat hKLt)
      intro m1 hm1
      sym =>
        fsteps_nogrp
        · ftactic => rw [hK1]; omega
        · ftactic =>
          refine ⟨by rw [hK1]; omega,
            ucCs.set k.toNat { sfvCs[k.toNat]'hKLt with pad := 0 }, by simp [hUcLen],
            fun ii hii h => ?_, fun ii hii h hS => ?_, fperm% hm1⟩
          · by_cases hEq : ii = k.toNat
            · subst hEq; rw [List.getElem_set_self]
              exact vkAlgNumInArena_zeroPad (hSfvIn _ (List.getElem_mem hKLt))
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hUcInK ii (by rw [hK1] at hii; omega) (by simp at h; exact h)
          · by_cases hEq : ii = k.toNat
            · subst hEq; simp
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              exact hUcLens ii (by rw [hK1] at hii; omega) (by simp at h; exact h) hS
    ftactic =>
    have hKEq : k.toNat = sfvCs.length := by
      have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
    obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 sfvCs.length) (i := 1) (by simp)
      (fperm% hmKH.val : (array64 ucPtr _ ⋆ _) mlK)
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okLen hmLen
    have hAllIn : ∀ x ∈ ucCs, VkAlgNumInArena st x := by
      intro x hx; obtain ⟨ii, hii, rfl⟩ := List.getElem_of_mem hx
      exact hUcInK ii (by omega) hii
    have hTopUc : ∀ h : 0 < ucCs.length, 0 < (ucCs[ucCs.length - 1]'(by omega)).len := by
      intro hPos
      have h1 := hUcLens (sfvCs.length - 1) (by omega) (by omega) (by omega)
      simp only [hUcLen]; rw [h1]; exact hSfvTop (by omega)
    have hPk := vkAlgPoly1BufSlot_pack (st := st) (xs := ucCs) (dlen := ucCs.length) hCapLe
      (Nat.le_refl _) (by omega) (by rw [List.take_length]; exact hAllIn)
      (fun h => by simpa [List.take_length] using hTopUc h) (by rw [hUcLen]; exact fperm% hmLen)
    rw [List.take_length] at hPk
    have hPkH : VkAlgHide _ := ⟨hPk⟩; clear hmLen hPk
    apply vkAlg_wp_load64 hLdSfvLenK; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 okLen
    exact hk k ucCs _ (fperm% hPkH.val)

private theorem vk_vc_ucont_fill_row_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {outPtr outCPtr sfvPtr : BitVec 64} {jBv z0Bv : BitVec 64} {dMax outSu z0 : Nat}
    {st : VkAlgArenaState} {outG sfvCs : List VkAlgNumModel} {sfvPad : Nat}
    {F : Mem 64 → Prop} {mSfv m0 : Mem 64} {kExit : Expr Val Cont [i64]}
    {hc1 hc2 : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hDMax : dMax ≤ 13) (hSuLe : outSu ≤ 13) (hJLt : jBv.toNat < dMax)
    (hGLen : outG.length = dMax * outSu) (hZ0Eq : z0Bv = BitVec.ofNat 64 z0) (hZ0Le : z0 ≤ st.len)
    (hSfvIn : ∀ x ∈ sfvCs, VkAlgNumInArena st x)
    (hSfvRo : VkAlgPoly1RoAt sfvPtr ⟨sfvCs, 33, sfvPad⟩ mSfv)
    (hPrev : ∀ jj kk, jj < jBv.toNat → kk < outSu → ∀ h : jj * outSu + kk < outG.length,
      VkAlgNumInArena st (outG[jj * outSu + kk]'h))
    (hOutRo : ∀ mF, F mF →
      loadVal mF i64 outPtr = some outCPtr ∧
      loadVal mF i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu))
    (hm0 : (VkAlgNumArrayAt outCPtr outG ⋆ Eq mSfv ⋆ F) m0)
    (hAfter : ∀ (outG' : List VkAlgNumModel) (m' : Mem 64),
      outG'.length = dMax * outSu →
      (∀ jj kk, jj < jBv.toNat + 1 → kk < outSu → ∀ h : jj * outSu + kk < outG'.length,
        VkAlgNumInArena st (outG'[jj * outSu + kk]'h)) →
      (VkAlgNumArrayAt outCPtr outG' ⋆ Eq mSfv ⋆ F) m' → wp Γ Q X kExit m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pk =>
          eCAdd (Arg.var outPtr) (Arg.imm 24) fun po24 =>
          Expr.load i64 (Arg.var po24) fun oSu =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pk.fst) (Arg.var oSu))
            fun ck => Expr.jnz (Arg.var ck.fst)
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ =>
                eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
                Expr.jump Js.fst (Arg.var k1, ())) Blocks.nil)
              (fun Jif =>
                eCAdd (Arg.var sfvPtr) (Arg.imm 8) fun p8 =>
                Expr.load i64 (Arg.var p8) fun sLen =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc2) (Arg.var pk.fst)
                  (Arg.var sLen)) fun clt => Expr.jnz (Arg.var clt.fst)
                  (Expr.load i64 (Arg.var outPtr) fun oc =>
                   eCAdd (Arg.var outPtr) (Arg.imm 24) fun osu1 =>
                   Expr.load i64 (Arg.var osu1) fun ldSu =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var ldSu)) fun jm =>
                   eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
                   eCIdx32 (Arg.var oc) (Arg.var idx) fun pDst =>
                   Expr.load i64 (Arg.var sfvPtr) fun sc =>
                   eCIdx32 (Arg.var sc) (Arg.var pk.fst) fun pSrc =>
                   Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                     (Arg.var pDst, Arg.var pSrc, ()) fun _ => Expr.jump Jif.fst ())
                  (Expr.load i64 (Arg.var outPtr) fun oc0 =>
                   eCAdd (Arg.var outPtr) (Arg.imm 24) fun os0 =>
                   Expr.load i64 (Arg.var os0) fun su0 =>
                   Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su0)) fun jm0 =>
                   eCAdd (Arg.var jm0.fst) (Arg.var pk.fst) fun idx0 =>
                   eCIdx32 (Arg.var oc0) (Arg.var idx0) fun pd0 =>
                   Expr.store (t := i64) (Arg.var z0Bv) (Arg.var pd0)
                     (Expr.load i64 (Arg.var outPtr) fun oc1 =>
                      eCAdd (Arg.var outPtr) (Arg.imm 24) fun os1 =>
                      Expr.load i64 (Arg.var os1) fun su1 =>
                      Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su1)) fun jm1 =>
                      eCAdd (Arg.var jm1.fst) (Arg.var pk.fst) fun idx1 =>
                      eCIdx32 (Arg.var oc1) (Arg.var idx1) fun pd1 =>
                      eCAdd (Arg.var pd1) (Arg.imm 8) fun pd18 =>
                      Expr.store (t := i64) (Arg.imm 0) (Arg.var pd18)
                        (Expr.load i64 (Arg.var outPtr) fun oc2 =>
                         eCAdd (Arg.var outPtr) (Arg.imm 24) fun os2 =>
                         Expr.load i64 (Arg.var os2) fun su2 =>
                         Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su2)) fun jm2 =>
                         eCAdd (Arg.var jm2.fst) (Arg.var pk.fst) fun idx2 =>
                         eCIdx32 (Arg.var oc2) (Arg.var idx2) fun pd2 =>
                         eCAdd (Arg.var pd2) (Arg.imm 16) fun pd216 =>
                         Expr.store (t := i64) (Arg.imm 0) (Arg.var pd216)
                           (Expr.load i64 (Arg.var outPtr) fun oc3 =>
                            eCAdd (Arg.var outPtr) (Arg.imm 24) fun os3 =>
                            Expr.load i64 (Arg.var os3) fun su3 =>
                            Expr.let_ (op2 (OpCode.mul i64) (Arg.var jBv) (Arg.var su3)) fun jm3 =>
                            eCAdd (Arg.var jm3.fst) (Arg.var pk.fst) fun idx3 =>
                            eCIdx32 (Arg.var oc3) (Arg.var idx3) fun pd3 =>
                            eCAdd (Arg.var pd3) (Arg.imm 24) fun pd324 =>
                            Expr.store (t := i64) (Arg.imm 0) (Arg.var pd324)
                              (Expr.jump Jif.fst ())))))))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  have hLdOF : ∀ {P : Mem 64 → Prop} {mx : Mem 64}, (F ⋆ P) mx →
      loadVal mx i64 outPtr = some outCPtr ∧
      loadVal mx i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := fun h => by
    obtain ⟨m1, m2, hu, hdj, h1, _⟩ := sep_iff.mp h
    obtain ⟨l1, l2⟩ := hOutRo m1 h1
    exact ⟨loadVal_frame (F := Eq m2) (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) l1,
      loadVal_frame (F := Eq m2) (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) l2⟩
  floop_inv
    (inv := fun (k, ()) mlK =>
      k.toNat ≤ outSu ∧ ∃ gK : List VkAlgNumModel, gK.length = dMax * outSu ∧
        (∀ jj kk, (jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat)) → kk < outSu →
          ∀ h : jj * outSu + kk < gK.length, VkAlgNumInArena st (gK[jj * outSu + kk]'h)) ∧
        (VkAlgNumArrayAt outCPtr gK ⋆ Eq mSfv ⋆ F) mlK)
    (μ := fun (k, ()) => outSu - k.toNat)
  · fjump
    exact ⟨Nat.zero_le _, outG, hGLen, fun jj kk hjk hkk h => match hjk with
      | Or.inl hlt => hPrev jj kk hlt hkk h
      | Or.inr ⟨_, h0⟩ => by simp at h0, hm0H.val⟩
  rename_i mlK ihK hKLe gK hGLenK hGInK hmK
  have hSfvRoK := vkAlgPoly1RoAt_lift (fperm% hmK : (_ ⋆ Eq mSfv) mlK) hSfvRo
  rcases hSfvRoK with ⟨sfvCK, hSfvCap, _, _, hLdSfvCK, hLdSfvLenK, _, _, _⟩
  dsimp only at hSfvCap hLdSfvLenK
  obtain ⟨hLdOCK, hLdOSuK⟩ := hLdOF (fperm% hmK : (F ⋆ _) mlK)
  have hSu64 := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega)
  have hmKH : VkAlgHide _ := ⟨hmK⟩; clear hmK
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdOSuK; sym =>
    fsteps_nogrp
    · ftactic =>
      have hKLt : k.toNat < outSu := by omega
      have hK1 : (k + 1).toNat = k.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hIdxLt : jBv.toNat * outSu + k.toNat < gK.length := by
        rw [hGLenK]
        have h1 : jBv.toNat * outSu + k.toNat < (jBv.toNat + 1) * outSu := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (jBv.toNat + 1) * outSu ≤ dMax * outSu := Nat.mul_le_mul_right _ (by omega)
        omega
      have hIdxBv : (jBv * BitVec.ofNat 64 outSu + k).toNat = jBv.toNat * outSu + k.toNat := by
        have hMulLe : jBv.toNat * outSu ≤ 13 * 13 :=
          Nat.mul_le_mul (by omega : jBv.toNat ≤ 13) (by omega : outSu ≤ 13)
        rw [BitVec.toNat_add, BitVec.toNat_mul, hSu64, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      apply wp_join_group (ts := []) (P := fun () mA =>
        ∃ gK' : List VkAlgNumModel, gK'.length = dMax * outSu ∧
          (∀ jj kk, (jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat + 1)) → kk < outSu →
            ∀ h : jj * outSu + kk < gK'.length, VkAlgNumInArena st (gK'[jj * outSu + kk]'h)) ∧
          (VkAlgNumArrayAt outCPtr gK' ⋆ Eq mSfv ⋆ F) mA)
      · rintro _Jif ⟨⟩ mA ⟨gK', hGLen', hGIn', hmA⟩
        have hmAH : VkAlgHide _ := ⟨hmA⟩; clear hmA
        sym =>
          fsteps_nogrp
          · ftactic => rw [hK1]; omega
          · ftactic => exact ⟨by rw [hK1]; omega, gK', hGLen',
              fun jj kk hjk hkk h => hGIn' jj kk (by rw [hK1] at hjk; exact hjk) hkk h, hmAH.val⟩
      intro Jif hJif
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdSfvLenK; sym =>
        fsteps_nogrp
        · ftactic =>
          have hKLtS : k.toNat < sfvCs.length := by
            have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega); omega
          apply vkAlg_wp_load64 hLdOCK; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdOSuK; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSfvCK; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv]
          apply vk_vc_wp_copy_into_arr hCopy (src := sfvCs[k.toNat]'hKLtS) hIdxLt (fperm% hmKH.val)
            (fun mF hmF => by
              have hSF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mSfv) mF) hSfvRo
              rcases hSF with ⟨sfvCF, _, _, _, hLdF', _, _, _, hArrF⟩
              have hCEq : sfvCF = sfvCK := by
                rcases hSfvRo with ⟨s0, _, _, _, l0, _⟩
                have h1 := loadVal_frame (fperm% hmKH.val : (Eq mSfv ⋆ _) mlK) l0
                have h2 := loadVal_frame (fperm% hmF : (Eq mSfv ⋆ _) mF) l0
                exact (Option.some.inj (hLdF'.symm.trans h2)).trans
                  (Option.some.inj (hLdSfvCK.symm.trans h1)).symm
              rw [← hCEq, vkAlg_bv64_mul32 (i := k)]
              exact hArrF.2 k.toNat hKLtS)
          intro m1 hm1
          sym => fsteps_nogrp; ftactic =>
          refine ⟨gK.set (jBv.toNat * outSu + k.toNat) { sfvCs[k.toNat]'hKLtS with pad := 0 },
            by simp [hGLenK], fun jj kk hjk hkk h => ?_, fperm% hm1⟩
          by_cases hEq : jj * outSu + kk = jBv.toNat * outSu + k.toNat
          · simp only [hEq, List.getElem_set_self]
            exact vkAlgNumInArena_zeroPad (hSfvIn _ (List.getElem_mem hKLtS))
          · rw [List.getElem_set_ne (Ne.symm hEq)]
            have hPrevK : jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat) := by
              rcases hjk with h1 | ⟨rfl, h2⟩
              · exact Or.inl h1
              · by_cases hkE : kk = k.toNat
                · subst hkE; exact absurd rfl hEq
                · exact Or.inr ⟨rfl, by omega⟩
            exact hGInK jj kk hPrevK hkk (by simp at h; exact h)
        · ftactic =>
          have hZ064 : z0 < 2 ^ 64 := by
            have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
          obtain ⟨o0, o1, o2, o3, ⟨_, _, _, hM1⟩, ⟨_, _, hM2⟩, ⟨_, hM3⟩, hm4⟩ :=
            vk_vc_store_zero_elem_steps (off := z0) hIdxLt hZ064
              (fperm% hmKH.val : (VkAlgNumArrayAt outCPtr gK ⋆ (Eq mSfv ⋆ F)) mlK)
          obtain ⟨hLdO1, hLdSu1⟩ := hLdOF (fperm% hM1 : (F ⋆ _) _)
          obtain ⟨hLdO2, hLdSu2⟩ := hLdOF (fperm% hM2 : (F ⋆ _) _)
          obtain ⟨hLdO3, hLdSu3⟩ := hLdOF (fperm% hM3 : (F ⋆ _) _)
          have hm4H : VkAlgHide _ := ⟨hm4⟩; clear hm4 hM1 hM2 hM3
          apply vkAlg_wp_load64 hLdOCK; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdOSuK; sym => fsteps_nogrp; ftactic =>
          (try dsimp only)
          rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv, hZ0Eq]
          apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdO1; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSu1; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv]
          apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdO2; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSu2; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv]
          apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdO3; sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSu3; sym => fsteps_nogrp; ftactic =>
          (try dsimp only); rw [vkAlg_bv64_mul32 (i := jBv * BitVec.ofNat 64 outSu + k), hIdxBv]
          apply vkAlg_wp_store64_imm o3
          apply hJif
          refine ⟨gK.set (jBv.toNat * outSu + k.toNat) ⟨z0, 0, 0, 0⟩, by simp [hGLenK],
            fun jj kk hjk hkk h => ?_, fperm% hm4H.val⟩
          by_cases hEq : jj * outSu + kk = jBv.toNat * outSu + k.toNat
          · simp only [hEq, List.getElem_set_self]
            exact vk_vc_zero_in_arena hWf hZ0Le
          · rw [List.getElem_set_ne (Ne.symm hEq)]
            have hPrevK : jj < jBv.toNat ∨ (jj = jBv.toNat ∧ kk < k.toNat) := by
              rcases hjk with h1 | ⟨rfl, h2⟩
              · exact Or.inl h1
              · by_cases hkE : kk = k.toNat
                · subst hkE; exact absurd rfl hEq
                · exact Or.inr ⟨rfl, by omega⟩
            exact hGInK jj kk hPrevK hkk (by simp at h; exact h)
    ftactic =>
    exact hAfter gK mlK hGLenK (fun jj kk hjj hkk h =>
      hGInK jj kk (if hE : jj = jBv.toNat then Or.inr ⟨hE, by omega⟩
        else Or.inl (by omega)) hkk h) hmKH.val

private abbrev VkUcontLoop1State (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr
    polysPtr : BitVec 64) (outSu : Nat) (st : VkAlgArenaState)
    (ucCs : List VkAlgNumModel) (mH mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
  VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
  VkAlgWordSlots numsPtr (4 * 165) ⋆
  VkAlgWordSlots polysPtr (4 * 5) ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
    (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
    (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
  VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21))
    (numsPtr + BitVec.ofNat 64 (32 * 2654)) 33 st ucCs ⋆
  Eq mH ⋆ Eq mR

private theorem vk_vc_ucont_loop1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    {arenaPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap hMaxU dMax outSu : Nat} {st : VkAlgArenaState}
    {hGrid : List VkAlgNumModel} {mH mR m0 : Mem 64} {kExit : Expr Val Cont [i64]}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hHIn : VkAlgPoly2GridInArena st hMaxU dMax 13 hGrid)
    (hHRo : VkAlgPoly2RoAt (bivsPtr + 32#64) hMaxU dMax 13 hGrid mH)
    (hScrR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hm0 : VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
      outSu st [] mH mR m0)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 21))
         (numsPtr + BitVec.ofNat 64 (32 * 2654)) 33 ⋆ Eq mH ⋆ Eq mR) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (ucCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
        outSu st' ucCs mH mR m' → wp Γ Q X kExit m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pj =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pj.fst)
            (Arg.var (BitVec.ofNat 64 dMax))) fun cj => Expr.jnz (Arg.var cj.fst)
            (Expr.group (sig := [[i64]])
              (fun Jtr => Blocks.cons (fun prl =>
                Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ =>
                    Expr.group (sig := [[]])
                      (fun _ => Blocks.cons (fun _ =>
                        eCAdd (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
                        Expr.jump Js.fst (Arg.var j1, ())) Blocks.nil)
                      (fun Jif =>
                        Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc4) (Arg.var prl.fst)
                          (Arg.imm 0)) fun crl => Expr.jnz (Arg.var crl.fst)
                          (Expr.group (sig := [[i64]])
                            (fun Jcp => Blocks.cons (fun pk =>
                              Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc5) (Arg.var pk.fst)
                                (Arg.var prl.fst)) fun ck => Expr.jnz (Arg.var ck.fst)
                                (Expr.load i64 (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)))
                                   fun pvc =>
                                 eCIdx32 (Arg.var pvc) (Arg.var pk.fst) fun pDst =>
                                 Expr.load i64 (Arg.var (bivsPtr + 32#64)) fun hc =>
                                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst) (Arg.imm 13))
                                   fun jm =>
                                 eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
                                 eCIdx32 (Arg.var hc) (Arg.var idx) fun pSrc =>
                                 Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                                   (Arg.var pDst, Arg.var pSrc, ()) fun _ =>
                                 eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
                                 Expr.jump Jcp.fst (Arg.var k1, ()))
                                (eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19))) (Arg.imm 8)
                                   fun p8 =>
                                 Expr.store (t := i64) (Arg.var prl.fst) (Arg.var p8)
                                   (Expr.group (sig := [[i64]])
                                     (fun _ => Blocks.cons (fun _ => Expr.jump Jif.fst ())
                                       Blocks.nil)
                                     (fun Juc =>
                                       eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 21)))
                                         (Arg.imm 8) fun pu8 =>
                                       Expr.load i64 (Arg.var pu8) fun uLen =>
                                       Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc6)
                                         (Arg.var uLen) (Arg.imm 0)) fun cu0 =>
                                       Expr.jnz (Arg.var cu0.fst)
                                         (Expr.call (as := [i64, i64, i64]) (bs := [i64])
                                           "brep_vkalg_poly1_prim_part"
                                           (Arg.var arenaPtr,
                                            Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)),
                                            Arg.var (polysPtr + BitVec.ofNat 64 (32 * 21)), ())
                                           fun rc => eCChkRc (hc := hc7) rc.fst
                                             (Expr.jump Juc.fst (Arg.var pk.fst, ())))
                                         (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                           "brep_vkalg_poly1_gcd_prs"
                                           (Arg.var arenaPtr,
                                            Arg.var (polysPtr + BitVec.ofNat 64 (32 * 21)),
                                            Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)),
                                            Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20)),
                                            Arg.var scrPtr, ()) fun rc =>
                                          eCChkRc (hc := hc8) rc.fst
                                            (Expr.group (sig := [[i64]])
                                              (fun Jcu => Blocks.cons (fun pk2 =>
                                                eCAdd (Arg.var (polysPtr +
                                                  BitVec.ofNat 64 (32 * 20))) (Arg.imm 8) fun ps8 =>
                                                Expr.load i64 (Arg.var ps8) fun sLen =>
                                                Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool
                                                  hc9) (Arg.var pk2.fst) (Arg.var sLen)) fun ck2 =>
                                                Expr.jnz (Arg.var ck2.fst)
                                                  (Expr.load i64 (Arg.var (polysPtr +
                                                     BitVec.ofNat 64 (32 * 21))) fun ucc =>
                                                   eCIdx32 (Arg.var ucc) (Arg.var pk2.fst)
                                                     fun pD2 =>
                                                   Expr.load i64 (Arg.var (polysPtr +
                                                     BitVec.ofNat 64 (32 * 20))) fun sc =>
                                                   eCIdx32 (Arg.var sc) (Arg.var pk2.fst) fun pS2 =>
                                                   Expr.call (as := [i64, i64]) (bs := [i64])
                                                     "brep_vkalg_copy_num"
                                                     (Arg.var pD2, Arg.var pS2, ()) fun _ =>
                                                   eCAdd (Arg.var pk2.fst) (Arg.imm 1) fun k2 =>
                                                   Expr.jump Jcu.fst (Arg.var k2, ()))
                                                  (eCAdd (Arg.var (polysPtr + BitVec.ofNat 64
                                                     (32 * 20))) (Arg.imm 8) fun ps8b =>
                                                   Expr.load i64 (Arg.var ps8b) fun sLen2 =>
                                                   eCAdd (Arg.var (polysPtr + BitVec.ofNat 64
                                                     (32 * 21))) (Arg.imm 8) fun pu8b =>
                                                   Expr.store (t := i64) (Arg.var sLen2)
                                                     (Arg.var pu8b)
                                                     (Expr.jump Juc.fst (Arg.var pk2.fst, ()))))
                                                Blocks.nil)
                                              (fun Jcu => Expr.jump Jcu.fst (Arg.imm 0, ()))))))))
                            Blocks.nil) (fun Jcp => Expr.jump Jcp.fst (Arg.imm 0, ())))
                          (Expr.jump Jif.fst ()))) Blocks.nil)
                  (fun Jt =>
                    Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc2) (Arg.var prl.fst)
                      (Arg.imm 0)) fun c1 => Expr.jnz (Arg.var c1.fst)
                      (Expr.load i64 (Arg.var (bivsPtr + 32#64)) fun hc =>
                       Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst) (Arg.imm 13)) fun jm =>
                       eCAdd (Arg.var jm.fst) (Arg.var prl.fst) fun s1 =>
                       Expr.let_ (op2 (OpCode.sub i64) (Arg.var s1) (Arg.imm 1)) fun idx =>
                       eCIdx32 (Arg.var hc) (Arg.var idx.fst) fun pEl =>
                       eCAdd (Arg.var pEl) (Arg.imm 8) fun p8 =>
                       Expr.load i64 (Arg.var p8) fun ldL =>
                       Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc3) (Arg.var ldL)
                         (Arg.imm 0)) fun c2 => Expr.jnz (Arg.var c2.fst)
                         (Expr.let_ (op2 (OpCode.sub i64) (Arg.var prl.fst) (Arg.imm 1)) fun r1 =>
                          Expr.jump Jtr.fst (Arg.var r1.fst, ()))
                         (Expr.jump Jt.fst ()))
                      (Expr.jump Jt.fst ()))) Blocks.nil)
              (fun Jtr => Expr.jump Jtr.fst (Arg.var (BitVec.ofNat 64 hMaxU), ())))
            kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m0 := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have ⟨_, hHMax13, _, hDMax13, _⟩ := hHRo
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (j, ()) mlJ =>
      j.toNat ≤ dMax ∧ ∃ (stJ : VkAlgArenaState) (ucCs : List VkAlgNumModel),
        stJ.Wf ∧ st.Extends stJ ∧
        VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
          outSu stJ ucCs mH mR mlJ)
    (μ := fun (j, ()) => dMax - j.toNat)
  · fjump; exact ⟨Nat.zero_le _, st, [], hWf, vkAlgArenaExtends_refl st, hm0H.val⟩
  rename_i mlJ ihJ hJLe stJ ucCs hWfJ hExtJ hmJ
  have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hJLt : j.toNat < dMax := by
        have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      (try dsimp only)
      apply vk_vc_ucont_trim_row_wp rfl hJLt hHRo (fperm% hmJH.val)
      intro rl hRlLe hTopPos
      apply wp_join_group (ts := []) (P := fun () mA =>
        ∃ (stA : VkAlgArenaState) (ucA : List VkAlgNumModel), stA.Wf ∧ stJ.Extends stA ∧
          VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
            outSu stA ucA mH mR mA)
      · rintro _Jif ⟨⟩ mA ⟨stA, ucA, hWfA, hExtA, hmA⟩
        have hmAH : VkAlgHide _ := ⟨hmA⟩; clear hmA
        sym =>
          fsteps_nogrp
          · ftactic => rw [hJ1]; omega
          · ftactic =>
            exact ⟨by rw [hJ1]; omega, stA, ucA, hWfA, vkAlgArenaExtends_trans hExtJ hExtA,
              hmAH.val⟩
      intro Jif hJif
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hRlPos : 0 < rl.toNat := by omega
          have hHInJ := vkAlgPoly2GridInArena_extends hWf hWfJ hExtJ hHIn
          (try dsimp only)
          apply vk_vc_ucont_copy_row_to_pv_wp hCopy
            (pvPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
            (pvCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) hJLt hRlLe hRlPos hHRo hHInJ
            (hTopPos hRlPos) (fperm% hmJH.val)
          intro _kEnd pvCs m1 hm1
          apply wp_join_group (ts := [i64]) (P := fun _ mA =>
            ∃ (stA : VkAlgArenaState) (ucA : List VkAlgNumModel), stA.Wf ∧ stJ.Extends stA ∧
              VkUcontLoop1State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
                outSu stA ucA mH mR mA)
          · rintro _Juc ⟨_, ⟨⟩⟩ mA hA; apply hJif; exact hA
          intro Juc hJuc
          obtain ⟨mPv, pvPad, hPvM1, hPvIn1, _, hPvRo1, hm1Fr⟩ := vk_vc_poly1_freeze
            (fperm% hm1 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33
              stJ pvCs ⋆ _) m1)
          obtain ⟨mUc, ucPad, hUcM1, hUcIn1, _, hUcRo1, hm1Fr2⟩ := vk_vc_poly1_freeze
            (fperm% hm1Fr : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33
              stJ ucCs ⋆ _) m1)
          have hUcRo1L := vkAlgPoly1RoAt_lift (fperm% hm1Fr2 : (_ ⋆ Eq mUc) m1) hUcRo1
          rcases hUcRo1L with ⟨_, _, _, _, _, hLdUcLen1, _, _, _⟩
          dsimp only at hLdUcLen1
          have hm1H : VkAlgHide _ := ⟨hm1Fr2⟩; clear hm1 hm1Fr hm1Fr2
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdUcLen1; sym =>
            fsteps_nogrp
            · ftactic =>
              have hUnUc := vkAlg_sep_eq_to_pred hUcM1 (fperm% hm1H.val : (_ ⋆ Eq mUc) m1)
              have hSlUc := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 stJ ucCs ⋆ _) m1)
              apply vk_vc_call_prim_chk hPrim (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2654)) (outCap := 33)
                (poly := ⟨pvCs, 33, pvPad⟩) hPvIn1 (fperm% hSlUc)
                (fun mF hmF => vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo1)
                (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                  have hUnPv := vkAlg_sep_eq_to_pred hPvM1 (fperm% hmE : (_ ⋆ Eq mPv) mE)
                  have hSlPv := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnPv :
                    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) mE)
                  exact hErr rcE stE mE hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtJ hExtE)
                    (fperm% hSlPv))
              intro st2 uc2 m2 hWf2 hExt2 hm2
              have hUnPv2 := vkAlg_sep_eq_to_pred hPvM1 (fperm% hm2 : (_ ⋆ Eq mPv) m2)
              have hSlPv2 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnPv2 :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) m2)
              sym => fsteps_nogrp; ftactic => exact ⟨st2, uc2, hWf2, hExt2, fperm% hSlPv2⟩
            · ftactic =>
              apply vk_vc_call_gcd_chk hGcd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
                (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (numsPtr := numsPtr)
                (polysPtr := polysPtr) (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outCap := 33)
                (pa := ⟨ucCs, 33, ucPad⟩) (pb := ⟨pvCs, 33, pvPad⟩) hWfJ hUcIn1 hPvIn1
                (fperm% hm1H.val) (fun mF hmF =>
                  ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mUc) mF) hUcRo1,
                   vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo1,
                   vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
                (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                  have hUnPv := vkAlg_sep_eq_to_pred hPvM1 (fperm% hmE : (_ ⋆ Eq mPv) mE)
                  have hUnUc := vkAlg_sep_eq_to_pred hUcM1 (fperm% hUnPv : (_ ⋆ Eq mUc) mE)
                  have hSlPv := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc :
                    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) mE)
                  have hSlUc := vkAlgPoly1BufAt_to_slot_sep (fperm% hSlPv :
                    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 stJ ucCs ⋆ _) mE)
                  exact hErr rcE stE mE hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtJ hExtE)
                    (fperm% hSlUc))
              intro st2 sfvCs m2 hWf2 hExt2 hm2
              have hUnUc2 := vkAlg_sep_eq_to_pred hUcM1 (fperm% hm2 : (_ ⋆ Eq mUc) m2)
              have hSlUc2 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc2 :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 stJ ucCs ⋆ _) m2)
              obtain ⟨mSfv, sfvPad, hSfvM2, hSfvIn2, hSfvTop2, hSfvRo2, hm2Fr⟩ := vk_vc_poly1_freeze
                (fperm% hSlUc2 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33
                  st2 sfvCs ⋆ _) m2)
              apply vk_vc_ucont_copy_sfv_to_uc_wp hCopy hSfvIn2 hSfvTop2 hSfvRo2 (fperm% hm2Fr)
              intro _k2 uc2 m3 hm3
              have hUnPv3 := vkAlg_sep_eq_to_pred hPvM1 (fperm% hm3 : (_ ⋆ Eq mPv) m3)
              have hUnSfv3 := vkAlg_sep_eq_to_pred hSfvM2 (fperm% hUnPv3 : (_ ⋆ Eq mSfv) m3)
              have hSlPv3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnSfv3 :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) m3)
              have hSlSfv3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hSlPv3 :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 st2 sfvCs ⋆ _) m3)
              apply hJuc
              exact ⟨st2, uc2, hWf2, hExt2, fperm% hSlSfv3⟩
        · ftactic => exact ⟨stJ, ucCs, hWfJ, vkAlgArenaExtends_refl stJ, hmJH.val⟩
    ftactic =>
    exact hOk stJ ucCs mlJ hWfJ hExtJ hmJH.val

private abbrev VkUcontLoop2State (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr
    polysPtr : BitVec 64) (dMax outSu : Nat) (olu olv : BitVec 64) (st : VkAlgArenaState)
    (outG : List VkAlgNumModel) (mH mUc mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
  array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
  VkAlgNumArrayAt outCPtr outG ⋆
  VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
    (4 * ((vkAlgMaxBivLen - dMax) * outSu)) ⋆
  VkAlgWordSlots numsPtr (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 132) ⋆
  VkAlgWordSlots polysPtr (4 * 5) ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
    (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
    (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
  Eq mH ⋆ Eq mUc ⋆ Eq mR

private theorem vk_vc_ucont_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hDiv : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec)
    {arenaPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr ratsPtr
     olu olv : BitVec 64} {nCap pCap bCap rCap hMaxU dMax outSu ucPad : Nat}
    {st1 : VkAlgArenaState} {hGrid ucCs outG0 : List VkAlgNumModel} {mH mUc mR m0 : Mem 64}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 : Ty.bool = Ty.bool}
    (hWf1 : st1.Wf) (hOutSuLe : outSu ≤ 13) (hG0Len : outG0.length = dMax * outSu)
    (hHIn1 : VkAlgPoly2GridInArena st1 hMaxU dMax 13 hGrid)
    (hHRo : VkAlgPoly2RoAt (bivsPtr + 32#64) hMaxU dMax 13 hGrid mH)
    (hUcIn1 : ∀ x ∈ ucCs, VkAlgNumInArena st1 x)
    (hUcRo : VkAlgPoly1RoAt (polysPtr + BitVec.ofNat 64 (32 * 21)) ⟨ucCs, 33, ucPad⟩ mUc)
    (hScrR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hm0 : VkUcontLoop2State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
      dMax outSu olu olv st1 outG0 mH mUc mR m0)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (outG : List VkAlgNumModel) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st1.Extends st' → outG.length = dMax * outSu →
      VkUcontLoop2State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
        dMax outSu olu olv st' outG mH mUc mR m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outMaxU : BitVec 64) (outG : List VkAlgNumModel)
      (m' : Mem 64), st'.Wf → st1.Extends st' → outMaxU.toNat ≤ outSu →
      outG.length = dMax * outSu → VkAlgPoly2GridInArena st' outMaxU.toNat dMax outSu outG →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
       array64 outPtr [outCPtr, outMaxU, BitVec.ofNat 64 dMax, BitVec.ofNat 64 outSu] ⋆
       VkAlgNumArrayAt outCPtr outG ⋆
       VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
         (4 * ((vkAlgMaxBivLen - dMax) * outSu)) ⋆
       VkAlgWordSlots numsPtr (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 132) ⋆
       VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
       Eq mH ⋆ Eq mUc ⋆ Eq mR) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun pj =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pj.fst)
            (Arg.var (BitVec.ofNat 64 dMax))) fun cj => Expr.jnz (Arg.var cj.fst)
            (Expr.group (sig := [[i64]])
              (fun Jtr => Blocks.cons (fun prl =>
                Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ =>
                    Expr.group (sig := [[]])
                      (fun _ => Blocks.cons (fun _ =>
                        eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) (Arg.imm 8)
                          fun ps8 =>
                        Expr.load i64 (Arg.var ps8) fun sLen =>
                        eCAdd (Arg.var outPtr) (Arg.imm 24) fun po24 =>
                        Expr.load i64 (Arg.var po24) fun oSu =>
                        Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc7) (Arg.var sLen)
                          (Arg.var oSu)) fun cgt => Expr.jnz (Arg.var cgt.fst)
                          (Expr.ret (Arg.imm 5, ()))
                          (Expr.group (sig := [[i64]])
                            (fun _ => Blocks.cons (fun pmu =>
                              Expr.group (sig := [[i64]])
                                (fun Jfl => Blocks.cons (fun pk =>
                                  eCAdd (Arg.var outPtr) (Arg.imm 24) fun po24b =>
                                  Expr.load i64 (Arg.var po24b) fun oSuB =>
                                  Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc9)
                                    (Arg.var pk.fst) (Arg.var oSuB)) fun ck =>
                                  Expr.jnz (Arg.var ck.fst)
                                    (Expr.group (sig := [[]])
                                      (fun _ => Blocks.cons (fun _ =>
                                        eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
                                        Expr.jump Jfl.fst (Arg.var k1, ())) Blocks.nil)
                                      (fun Jif =>
                                        eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20)))
                                          (Arg.imm 8) fun ps8b =>
                                        Expr.load i64 (Arg.var ps8b) fun sLenB =>
                                        Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc10)
                                          (Arg.var pk.fst) (Arg.var sLenB)) fun clt =>
                                        Expr.jnz (Arg.var clt.fst)
                                          (Expr.load i64 (Arg.var outPtr) fun oc =>
                                           eCAdd (Arg.var outPtr) (Arg.imm 24) fun osu1 =>
                                           Expr.load i64 (Arg.var osu1) fun ldSu =>
                                           Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst)
                                             (Arg.var ldSu)) fun jm =>
                                           eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
                                           eCIdx32 (Arg.var oc) (Arg.var idx) fun pDst =>
                                           Expr.load i64 (Arg.var (polysPtr + BitVec.ofNat 64
                                             (32 * 20))) fun sc =>
                                           eCIdx32 (Arg.var sc) (Arg.var pk.fst) fun pSrc =>
                                           Expr.call (as := [i64, i64]) (bs := [i64])
                                             "brep_vkalg_copy_num"
                                             (Arg.var pDst, Arg.var pSrc, ()) fun _ =>
                                           Expr.jump Jif.fst ())
                                          (Expr.load i64 (Arg.var outPtr) fun oc0 =>
                                           eCAdd (Arg.var outPtr) (Arg.imm 24) fun os0 =>
                                           Expr.load i64 (Arg.var os0) fun su0 =>
                                           Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst)
                                             (Arg.var su0)) fun jm0 =>
                                           eCAdd (Arg.var jm0.fst) (Arg.var pk.fst) fun idx0 =>
                                           eCIdx32 (Arg.var oc0) (Arg.var idx0) fun pd0 =>
                                           Expr.store (t := i64)
                                             (Arg.var (BitVec.ofNat 64 st1.len)) (Arg.var pd0)
                                             (Expr.load i64 (Arg.var outPtr) fun oc1 =>
                                              eCAdd (Arg.var outPtr) (Arg.imm 24) fun os1 =>
                                              Expr.load i64 (Arg.var os1) fun su1 =>
                                              Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst)
                                                (Arg.var su1)) fun jm1 =>
                                              eCAdd (Arg.var jm1.fst) (Arg.var pk.fst) fun idx1 =>
                                              eCIdx32 (Arg.var oc1) (Arg.var idx1) fun pd1 =>
                                              eCAdd (Arg.var pd1) (Arg.imm 8) fun pd18 =>
                                              Expr.store (t := i64) (Arg.imm 0) (Arg.var pd18)
                                                (Expr.load i64 (Arg.var outPtr) fun oc2 =>
                                                 eCAdd (Arg.var outPtr) (Arg.imm 24) fun os2 =>
                                                 Expr.load i64 (Arg.var os2) fun su2 =>
                                                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst)
                                                   (Arg.var su2)) fun jm2 =>
                                                 eCAdd (Arg.var jm2.fst) (Arg.var pk.fst)
                                                   fun idx2 =>
                                                 eCIdx32 (Arg.var oc2) (Arg.var idx2) fun pd2 =>
                                                 eCAdd (Arg.var pd2) (Arg.imm 16) fun pd216 =>
                                                 Expr.store (t := i64) (Arg.imm 0) (Arg.var pd216)
                                                   (Expr.load i64 (Arg.var outPtr) fun oc3 =>
                                                    eCAdd (Arg.var outPtr) (Arg.imm 24) fun os3 =>
                                                    Expr.load i64 (Arg.var os3) fun su3 =>
                                                    Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst)
                                                      (Arg.var su3)) fun jm3 =>
                                                    eCAdd (Arg.var jm3.fst) (Arg.var pk.fst)
                                                      fun idx3 =>
                                                    eCIdx32 (Arg.var oc3) (Arg.var idx3) fun pd3 =>
                                                    eCAdd (Arg.var pd3) (Arg.imm 24) fun pd324 =>
                                                    Expr.store (t := i64) (Arg.imm 0)
                                                      (Arg.var pd324) (Expr.jump Jif.fst ())))))))
                                    (eCAdd (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
                                     Expr.jump Js.fst (Arg.var j1, Arg.var pmu.fst, ())))
                                  Blocks.nil)
                                (fun Jfl => Expr.jump Jfl.fst (Arg.imm 0, ()))) Blocks.nil)
                            (fun Jmu =>
                              eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) (Arg.imm 8)
                                fun ps8c =>
                              Expr.load i64 (Arg.var ps8c) fun sLenC =>
                              Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc8) (Arg.var sLenC)
                                (Arg.var pj.snd.fst)) fun cmu => Expr.jnz (Arg.var cmu.fst)
                                (eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) (Arg.imm 8)
                                   fun ps8d =>
                                 Expr.load i64 (Arg.var ps8d) fun sLenD =>
                                 Expr.jump Jmu.fst (Arg.var sLenD, ()))
                                (Expr.jump Jmu.fst (Arg.var pj.snd.fst, ()))))) Blocks.nil)
                      (fun Jdv =>
                        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc4) (Arg.var prl.fst)
                          (Arg.imm 0)) fun cr0 => Expr.jnz (Arg.var cr0.fst)
                          (eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) (Arg.imm 8)
                             fun ps8z =>
                           Expr.store (t := i64) (Arg.imm 0) (Arg.var ps8z) (Expr.jump Jdv.fst ()))
                          (Expr.group (sig := [[i64]])
                            (fun Jcp => Blocks.cons (fun pk =>
                              Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc5) (Arg.var pk.fst)
                                (Arg.var prl.fst)) fun ck => Expr.jnz (Arg.var ck.fst)
                                (Expr.load i64 (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)))
                                   fun pvc =>
                                 eCIdx32 (Arg.var pvc) (Arg.var pk.fst) fun pDst =>
                                 Expr.load i64 (Arg.var (bivsPtr + 32#64)) fun hc =>
                                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst) (Arg.imm 13))
                                   fun jm =>
                                 eCAdd (Arg.var jm.fst) (Arg.var pk.fst) fun idx =>
                                 eCIdx32 (Arg.var hc) (Arg.var idx) fun pSrc =>
                                 Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                                   (Arg.var pDst, Arg.var pSrc, ()) fun _ =>
                                 eCAdd (Arg.var pk.fst) (Arg.imm 1) fun k1 =>
                                 Expr.jump Jcp.fst (Arg.var k1, ()))
                                (eCAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19))) (Arg.imm 8)
                                   fun p8 =>
                                 Expr.store (t := i64) (Arg.var prl.fst) (Arg.var p8)
                                   (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                     "brep_vkalg_poly1_div_exact"
                                     (Arg.var arenaPtr,
                                      Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)),
                                      Arg.var (polysPtr + BitVec.ofNat 64 (32 * 21)),
                                      Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20)),
                                      Arg.var scrPtr, ()) fun rc =>
                                    eCChkRc (hc := hc6) rc.fst (Expr.jump Jdv.fst ())))) Blocks.nil)
                            (fun Jcp => Expr.jump Jcp.fst (Arg.imm 0, ()))))) Blocks.nil)
                  (fun Jt =>
                    Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc2) (Arg.var prl.fst)
                      (Arg.imm 0)) fun c1 => Expr.jnz (Arg.var c1.fst)
                      (Expr.load i64 (Arg.var (bivsPtr + 32#64)) fun hc =>
                       Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.fst) (Arg.imm 13)) fun jm =>
                       eCAdd (Arg.var jm.fst) (Arg.var prl.fst) fun s1 =>
                       Expr.let_ (op2 (OpCode.sub i64) (Arg.var s1) (Arg.imm 1)) fun idx =>
                       eCIdx32 (Arg.var hc) (Arg.var idx.fst) fun pEl =>
                       eCAdd (Arg.var pEl) (Arg.imm 8) fun p8 =>
                       Expr.load i64 (Arg.var p8) fun ldL =>
                       Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc3) (Arg.var ldL)
                         (Arg.imm 0)) fun c2 => Expr.jnz (Arg.var c2.fst)
                         (Expr.let_ (op2 (OpCode.sub i64) (Arg.var prl.fst) (Arg.imm 1)) fun r1 =>
                          Expr.jump Jtr.fst (Arg.var r1.fst, ()))
                         (Expr.jump Jt.fst ()))
                      (Expr.jump Jt.fst ()))) Blocks.nil)
              (fun Jtr => Expr.jump Jtr.fst (Arg.var (BitVec.ofNat 64 hMaxU), ())))
            (eCAdd (Arg.var outPtr) (Arg.imm 8) fun po8 =>
             Expr.store (t := i64) (Arg.var pj.snd.fst) (Arg.var po8)
               (eCAdd (Arg.var outPtr) (Arg.imm 16) fun po16 =>
                Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 dMax)) (Arg.var po16)
                  (Expr.ret (Arg.imm 1, ()))))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ()))) m0 := by
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  have ⟨_, hHMax13, _, hDMax13, _⟩ := hHRo
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  floop_inv
    (inv := fun (j, outMaxU, ()) mlJ =>
      j.toNat ≤ dMax ∧ outMaxU.toNat ≤ outSu ∧
      ∃ (stJ : VkAlgArenaState) (outG : List VkAlgNumModel),
        stJ.Wf ∧ st1.Extends stJ ∧ outG.length = dMax * outSu ∧
        (∀ jj kk, jj < j.toNat → kk < outSu → ∀ h : jj * outSu + kk < outG.length,
          VkAlgNumInArena stJ (outG[jj * outSu + kk]'h)) ∧
        VkUcontLoop2State arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
          dMax outSu olu olv stJ outG mH mUc mR mlJ)
    (μ := fun (j, _, ()) => dMax - j.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, st1, outG0, hWf1, vkAlgArenaExtends_refl st1, hG0Len,
      fun _ _ h0 => by simp at h0, hm0H.val⟩
  rename_i mlJ ihJ hJLe hOMaxLe stJ outG hWfJ hExtJ hGLenJ hGInJ hmJ
  have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hJLt : j.toNat < dMax := by
        have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      (try dsimp only)
      apply vk_vc_ucont_trim_row_wp rfl hJLt hHRo (fperm% hmJH.val)
      intro rl hRlLe hTopPos
      apply wp_join_group (ts := []) (P := fun () mA =>
        ∃ (stA : VkAlgArenaState) (sfvCs : List VkAlgNumModel), stA.Wf ∧ stJ.Extends stA ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
           VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
           array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
           VkAlgNumArrayAt outCPtr outG ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
             (4 * ((vkAlgMaxBivLen - dMax) * outSu)) ⋆
           VkAlgWordSlots numsPtr (4 * 33) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 132) ⋆
           VkAlgWordSlots polysPtr (4 * 5) ⋆
           VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
             (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
           VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20))
             (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 stA sfvCs ⋆
           Eq mH ⋆ Eq mUc ⋆ Eq mR) mA)
      · rintro _Jdv ⟨⟩ mA ⟨stA, sfvCs, hWfA, hExtA, hmA⟩
        have hExt1A := vkAlgArenaExtends_trans hExtJ hExtA
        obtain ⟨mSfv, sfvPad, hSfvMA, hSfvInA, _, hSfvRoA, hmAFr⟩ := vk_vc_poly1_freeze
          (fperm% hmA : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33
            stA sfvCs ⋆ _) mA)
        have hSfvRoAL := vkAlgPoly1RoAt_lift (fperm% hmAFr : (_ ⋆ Eq mSfv) mA) hSfvRoA
        rcases hSfvRoAL with ⟨_, hSfvCap, _, _, _, hLdSfvLenA, _, _, _⟩
        dsimp only at hSfvCap hLdSfvLenA
        have hLdOSuA : loadVal mA i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := by
          simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmAFr : (array64 outPtr _ ⋆ _) mA)
        have hmAFrH : VkAlgHide _ := ⟨hmAFr⟩; clear hmA hmAFr
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdSfvLenA; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdOSuA; sym =>
          fsteps_nogrp
          · ftactic =>
            have hUnS := vkAlg_sep_eq_to_pred hSfvMA (fperm% hmAFrH.val : (_ ⋆ Eq mSfv) mA)
            have hSlS := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnS :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 stA sfvCs ⋆ _) mA)
            exact hErr 5#64 stA outG mA vkAlg_statusOk_5 (by decide) hWfA hExt1A hGLenJ
              (fperm% hSlS)
          ftactic =>
          have hSfvLeSu : sfvCs.length ≤ outSu := by
            have := vkAlg_bv64_ofNat_toNat (n := sfvCs.length) (by omega)
            have := vkAlg_bv64_ofNat_toNat (n := outSu) (by omega); omega
          apply wp_join_group (ts := [i64]) (P := fun (omu', ()) mB =>
            mB = mA ∧ omu'.toNat ≤ outSu)
          · rintro _Jmu ⟨omu', ⟨⟩⟩ _ ⟨rfl, hOmuLe'⟩
            have hGInA : ∀ jj kk, jj < j.toNat → kk < outSu → ∀ h : jj * outSu + kk < outG.length,
                VkAlgNumInArena stA (outG[jj * outSu + kk]'h) := fun jj kk hjj hkk h =>
              (vkAlgNumInArena_extends hWfJ hWfA hExtA (hGInJ jj kk hjj hkk h)).1
            have hOutRo : ∀ mF,
                (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
                 VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
                 VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆
                 VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
                   (4 * ((vkAlgMaxBivLen - dMax) * outSu)) ⋆
                 VkAlgWordSlots numsPtr (4 * 33) ⋆
                 VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 132) ⋆
                 VkAlgWordSlots polysPtr (4 * 5) ⋆
                 VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
                   (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
                 Eq mH ⋆ Eq mUc ⋆ Eq mR) mF →
                loadVal mF i64 outPtr = some outCPtr ∧
                loadVal mF i64 (outPtr + 24#64) = some (BitVec.ofNat 64 outSu) := fun mF hmF =>
              ⟨by simpa using loadVal_array64 (i := 0) (by simp)
                    (fperm% hmF : (array64 outPtr _ ⋆ _) mF),
               by simpa using loadVal_array64 (i := 3) (by simp)
                    (fperm% hmF : (array64 outPtr _ ⋆ _) mF)⟩
            sym => fsteps_nogrp; ftactic =>
            apply vk_vc_ucont_fill_row_wp hCopy (outPtr := outPtr) (outCPtr := outCPtr)
              (sfvPtr := polysPtr + BitVec.ofNat 64 (32 * 20)) (jBv := j) (z0 := st1.len)
              hWfA (by omega) hOutSuLe hJLt hGLenJ rfl (by have := hExt1A.2.1; omega) hSfvInA
              hSfvRoA hGInA hOutRo (fperm% hmAFrH.val)
            intro outG' m3 hGLen3 hGIn3 hm3
            have hUnS3 := vkAlg_sep_eq_to_pred hSfvMA (fperm% hm3 : (_ ⋆ Eq mSfv) m3)
            have hSlS3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnS3 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 stA sfvCs ⋆ _) m3)
            have hSlS3H : VkAlgHide _ := ⟨hSlS3⟩; clear hm3 hUnS3 hSlS3
            sym =>
              fsteps_nogrp
              · ftactic => rw [hJ1]; omega
              · ftactic =>
                exact ⟨by rw [hJ1]; omega, hOmuLe', stA, outG', hWfA, hExt1A, hGLen3,
                  fun jj kk hjj hkk h => hGIn3 jj kk (by rw [hJ1] at hjj; exact hjj) hkk h,
                  fperm% hSlS3H.val⟩
          intro Jmu hJmu
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSfvLenA; sym =>
            fsteps_nogrp
            · ftactic =>
              apply vkAlg_wp_load64 hLdSfvLenA; sym => fsteps_nogrp; ftactic =>
              exact ⟨rfl, by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hSfvLeSu⟩
            · ftactic => exact ⟨rfl, hOMaxLe⟩
      intro Jdv hJdv
      sym =>
        fsteps_nogrp
        · ftactic =>
          obtain ⟨okZ, hmZ⟩ := vk_vc_poly1_zero_ok (st := stJ) (fperm% hmJH.val :
            (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 ⋆ _) mlJ)
          have hmZH : VkAlgHide _ := ⟨hmZ⟩; clear hmZ
          apply vkAlg_wp_store64_imm okZ
          apply hJdv
          exact ⟨stJ, [], hWfJ, vkAlgArenaExtends_refl stJ, fperm% hmZH.val⟩
        · ftactic =>
          have hRlPos : 0 < rl.toNat := by
            have hNe : rl ≠ 0 := by assumption
            exact Nat.pos_of_ne_zero (fun h0 => hNe (BitVec.eq_of_toNat_eq (by simpa using h0)))
          have hHInJ := vkAlgPoly2GridInArena_extends hWf1 hWfJ hExtJ hHIn1
          (try dsimp only)
          apply vk_vc_ucont_copy_row_to_pv_wp hCopy
            (pvPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
            (pvCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) hJLt hRlLe hRlPos hHRo hHInJ
            (hTopPos hRlPos) (fperm% hmJH.val)
          intro _kEnd pvCs m1 hm1
          obtain ⟨mPv, pvPad, hPvM1, hPvIn1, _, hPvRo1, hm1Fr⟩ := vk_vc_poly1_freeze
            (fperm% hm1 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33
              stJ pvCs ⋆ _) m1)
          have hUcInJ := (vkAlgListNumInArena_extends hWf1 hWfJ hExtJ hUcIn1).1
          apply vk_vc_call_divex_chk hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (numsPtr := numsPtr)
            (polysPtr := polysPtr) (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outCap := 33)
            (pa := ⟨pvCs, 33, pvPad⟩) (pb := ⟨ucCs, 33, ucPad⟩) hPvIn1 hUcInJ (fperm% hm1Fr)
            (fun mF hmF =>
              ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo1,
               vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mUc) mF) hUcRo,
               vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
            (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
              have hUnPv := vkAlg_sep_eq_to_pred hPvM1 (fperm% hmE : (_ ⋆ Eq mPv) mE)
              have hSlPv := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnPv :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) mE)
              exact hErr rcE stE outG mE hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtJ hExtE)
                hGLenJ (fperm% hSlPv))
          intro st2 sfvCs m2 hWf2 hExt2 hm2
          have hUnPv2 := vkAlg_sep_eq_to_pred hPvM1 (fperm% hm2 : (_ ⋆ Eq mPv) m2)
          have hSlPv2 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnPv2 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 stJ pvCs ⋆ _) m2)
          sym => fsteps_nogrp; ftactic => exact ⟨st2, sfvCs, hWf2, hExt2, fperm% hSlPv2⟩
    ftactic =>
    have hJEq : j.toNat = dMax := by
      have := vkAlg_bv64_ofNat_toNat (n := dMax) (by omega); omega
    obtain ⟨okLu, hmLu⟩ := store_array64 outMaxU (i := 1) (by simp)
      (fperm% hmJH.val : (array64 outPtr _ ⋆ _) mlJ)
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okLu hmLu
    obtain ⟨okLv, hmLv⟩ := store_array64 (BitVec.ofNat 64 dMax) (i := 2) (by simp) hmLu
    simp only [List.set_cons_succ, List.set_cons_zero,
      show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at okLv hmLv
    have hmLvH : VkAlgHide _ := ⟨hmLv⟩; clear hmLu hmLv
    have hOkH : VkAlgHide _ := ⟨hOk⟩; clear hOk
    apply vkAlg_wp_store64 okLu; sym => fsteps_nogrp; ftactic =>
    apply vkAlg_wp_store64 okLv; sym => fsteps_nogrp; ftactic =>
    exact hOkH.val stJ outMaxU outG _ hWfJ hExtJ hOMaxLe hGLenJ
      (fun jj ii hjj hii h => hGInJ jj ii (by omega) (by omega) h) (fperm% hmLvH.val)

public theorem brep_vkalg_poly2_vsf_ucontent_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hGcd : Γ.Has "brep_vkalg_poly1_gcd_prs" brepVkAlgPoly1GcdPrsSpec)
    (hDiv : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec) :
    ∀ xs m Q X, brepVkAlgPoly2VsfUcontentSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_vsf_ucontent.body xs m Q X := by
  dsimp [brep_vkalg_poly2_vsf_ucontent]
  rintro ⟨arenaPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_vsf_ucontent_body
  rcases hSpec with ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, hMaxU, dMax, outSu, st, R, hm0, hRoR, hQ⟩
  have hMaxB : vkAlgMaxBivLen = 13 := rfl
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp (fperm% hm0 : (_ ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆
      VkAlgPoly2BufAt (bivsPtr + 32#64) (numsPtr + BitVec.ofNat 64 (32 * 1372)) 13 st hMaxU dMax ⋆
      VkAlgWordSlots numsPtr (4 * 165) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
      VkAlgWordSlots polysPtr (4 * 5) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hScrR := hRoR mR hRm
  obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hSp16 := vk_vc_p16_split
    (fperm% hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ _) m)
  obtain ⟨mH, hGrid, hHM, hHIn, hHRo, hmFrH⟩ := vk_vc_poly2_freeze
    (fperm% hSp16 : (VkAlgPoly2BufAt (bivsPtr + 32#64) _ 13 st hMaxU dMax ⋆ _) m)
  have hSpN1 := vk_vc_pair_split_off (base := numsPtr) (off := 2588) (a := 33) (b := 66)
    (fperm% hmFrH)
  have hSpN2 := vk_vc_pair_split_off (base := numsPtr) (off := 2621) (a := 33) (b := 33)
    (fperm% hSpN1)
  have hSpP1 := vk_vc_pair_split_off (base := polysPtr) (off := 19) (a := 1) (b := 2) (fperm% hSpN2)
  have hSpP2 := vk_vc_pair_split_off (base := polysPtr) (off := 20) (a := 1) (b := 1) (fperm% hSpP1)
  have hScr0 := vkAlgScratchHdrRoAt_lift (fperm% hSpP2 : (_ ⋆ Eq mR) m) hScrR
  have hHRo0 := vkAlgPoly2RoAt_lift (fperm% hSpP2 : (_ ⋆ Eq mH) m) hHRo
  rcases hHRo0 with ⟨_, hHMax13, _, hDMax13, _, _, hLdHMax0, hLdDMax0, _, _⟩
  have hSpP2H : VkAlgHide _ := ⟨hSpP2⟩
  clear hm0 hmEq0 hOwn0 hSp16 hmFrH hSpN1 hSpN2 hSpP1 hSpP2
  have hIB1 := vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)
  have hIP19 := vkAlg_bv64_idx32_k (k := 19#64) (c := BitVec.ofNat 64 (32 * 19))
  have hIP20 := vkAlg_bv64_idx32_k (k := 20#64) (c := BitVec.ofNat 64 (32 * 20))
  have hIP21 := vkAlg_bv64_idx32_k (k := 21#64) (c := BitVec.ofNat 64 (32 * 21))
  have hI2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := BitVec.ofNat 64 (32 * 2588))
  have hI2621 := vkAlg_bv64_idx32_k (k := 2621#64) (c := BitVec.ofNat 64 (32 * 2621))
  have hI2654 := vkAlg_bv64_idx32_k (k := 2654#64) (c := BitVec.ofNat 64 (32 * 2654))
  -- Helper to close all scratch slots on error/exit
  have hCloseSlots : ∀ {stE : VkAlgArenaState} {P : Mem 64 → Prop} {mE : Mem 64},
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
       VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ P ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆ VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 21))
         (numsPtr + BitVec.ofNat 64 (32 * 2654)) 33 ⋆ Eq mH ⋆ Eq mR) mE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 16 ⋆ P ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1372)) (4 * 169) ⋆
       VkAlgWordSlots numsPtr (4 * 165) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 99) ⋆
       VkAlgWordSlots polysPtr (4 * 5) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 3) ⋆ R) mE :=
    fun {stE P mE} hmE => by
      have h16 := vk_vc_p12_join (fperm% hmE :
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
         VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) mE)
      have hUnH := vkAlg_sep_eq_to_pred hHM (fperm% h16 : (_ ⋆ Eq mH) mE)
      have hHW := vk_vc_p2_13_at_w (fperm% hUnH :
        (VkAlgPoly2BufAt (bivsPtr + 32#64) _ 13 st hMaxU dMax ⋆ _) mE)
      have w1 := vkAlgPoly1BufSlot_to_words (fperm% hHW :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) mE)
      have w2 := vkAlgPoly1BufSlot_to_words (fperm% w1 :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 ⋆ _) mE)
      have w3 := vkAlgPoly1BufSlot_to_words (fperm% w2 :
        (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 ⋆ _) mE)
      have jn1 := vk_vc_pair_join_off (base := numsPtr) (off := 2621) (a := 33) (b := 33)
        (fperm% w3)
      have jn2 := vk_vc_pair_join_off (base := numsPtr) (off := 2588) (a := 33) (b := 66)
        (fperm% jn1)
      have jp1 := vk_vc_pair_join_off (base := polysPtr) (off := 20) (a := 1) (b := 1) (fperm% jn2)
      have jp2 := vk_vc_pair_join_off (base := polysPtr) (off := 19) (a := 1) (b := 2) (fperm% jp1)
      exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% jp2 : (_ ⋆ Eq mR) mE))
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_bivs hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIB1]
  apply vkAlg_wp_load64 hLdDMax0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdHMax0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_polys hScr0); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_polys hScr0); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_polys hScr0); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIP19, hIP20, hIP21, hI2588]
  apply vk_vc_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (cap := 33) (Nat.le_refl _)
    (fperm% hSpP2H.val)
  intro m1 hm1
  have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) m1) hScrR
  have hm1H : VkAlgHide _ := ⟨hm1⟩; clear hm1 hSpP2H hScr0
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr1); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI2621]
  apply vk_vc_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 20))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (cap := 33) (Nat.le_refl _) (fperm% hm1H.val)
  intro m2 hm2
  have hScr2 := vkAlgScratchHdrRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) m2) hScrR
  have hm2H : VkAlgHide _ := ⟨hm2⟩; clear hm2 hm1H hScr1
  apply vkAlg_wp_load64 (vk_vc_scr_nums hScr2); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI2654]
  apply vk_vc_wp_init3_poly1_nil (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 21))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2654)) (cap := 33) (st := st) (Nat.le_refl _)
    (fperm% hm2H.val)
  intro m3 hm3
  clear hm2H hScr2
  apply vk_vc_ucont_loop1_wp hCopy hPrim hGcd (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
    (outCPtr := outCPtr) (numsPtr := numsPtr) (polysPtr := polysPtr) (bivsPtr := bivsPtr)
    (ratsPtr := ratsPtr) (outSu := outSu) hWf hHIn hHRo hScrR (fperm% hm3)
    (fun rcE stE mE hRcE hNeE hWfE hExtE hmE =>
      hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE) (fun _ => hCloseSlots (fperm% hmE)))
  intro st1 ucCs m4 hWf1 hExt1 hm4
  dsimp only [VkUcontLoop1State] at hm4
  obtain ⟨_, hmAr4⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hm4 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ _) m4)
  obtain ⟨_, hLdZ0, _, _⟩ := vkAlg_arena_hdr_loads (fperm% hmAr4 : (array64 arenaPtr _ ⋆ _) m4)
  obtain ⟨mUc, ucPad, hUcM4, hUcIn4, _, hUcRo4, hm4Fr⟩ := vk_vc_poly1_freeze
    (fperm% hm4 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 st1 ucCs ⋆ _) m4)
  have hSp165 := vk_vc_pair_split (base := numsPtr) (a := 33) (b := 132) (fperm% hm4Fr)
  obtain ⟨mO1, mO2, huO, hdjO, ⟨hOutSuLe, olu, olv, hOSep⟩, hO2⟩ := sep_iff.mp
    (fperm% hSp165 : (VkAlgPoly2BufSlot outPtr outCPtr outSu ⋆ _) m4)
  have hmOpenO : (array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
      VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu)) ⋆ _) m4 :=
    fperm% (sep_iff.mpr ⟨mO1, mO2, huO, hdjO, hOSep, hO2⟩)
  have hSpOut := vkAlgWordSlots_split_sep (n := 4 * (vkAlgMaxBivLen * outSu)) (4 * (dMax * outSu))
    (by have := Nat.mul_le_mul_right outSu hDMax13; omega)
    (fperm% hmOpenO : (VkAlgWordSlots outCPtr _ ⋆ _) m4)
  rw [show 8 * (4 * (dMax * outSu)) = 32 * (dMax * outSu) by omega,
    show 4 * (vkAlgMaxBivLen * outSu) - 4 * (dMax * outSu) =
      4 * ((vkAlgMaxBivLen - dMax) * outSu) by rw [Nat.sub_mul, Nat.mul_sub]] at hSpOut
  obtain ⟨outG0, hOutG0Len, hmOut0⟩ := vkAlgWordSlots_to_numArray
    (fperm% hSpOut : (VkAlgWordSlots outCPtr (4 * (dMax * outSu)) ⋆ _) m4)
  have hHIn1 := vkAlgPoly2GridInArena_extends hWf hWf1 hExt1 hHIn
  have hmOut0H : VkAlgHide _ := ⟨hmOut0⟩
  clear hm4 hm4Fr hSp165 hmOpenO hSpOut hmOut0 hOSep hO2
  sym => fsteps_nogrp; ftactic =>
  apply vk_vc_ucont_loop2_wp hCopy hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
    (outCPtr := outCPtr) (numsPtr := numsPtr) (polysPtr := polysPtr) (bivsPtr := bivsPtr)
    (ratsPtr := ratsPtr) (olu := olu) (olv := olv) hWf1 (by omega) hOutG0Len hHIn1 hHRo hUcIn4
    hUcRo4 hScrR (fperm% hmOut0H.val)
    (fun rcE stE outGE mE hRcE hNeE hWfE hExtE hGLenE hmE => by
      have hJ165 := vk_vc_pair_join (base := numsPtr) (a := 33) (b := 132) (fperm% hmE)
      have hUnUc := vkAlg_sep_eq_to_pred hUcM4 (fperm% hJ165 : (_ ⋆ Eq mUc) mE)
      have hSlUc := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc :
        (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 st1 ucCs ⋆ _) mE)
      have hGW := vkAlgNumArrayAt_to_wordSlots_sep
        (fperm% hSlUc : (VkAlgNumArrayAt outCPtr outGE ⋆ _) mE)
      rw [hGLenE] at hGW
      have hJOut := vkAlgWordSlots_join_sep (n := 4 * (vkAlgMaxBivLen * outSu))
        (4 * (dMax * outSu)) (by have := Nat.mul_le_mul_right outSu hDMax13; omega)
        (by rw [show 8 * (4 * (dMax * outSu)) = 32 * (dMax * outSu) by omega,
              show 4 * (vkAlgMaxBivLen * outSu) - 4 * (dMax * outSu) =
                4 * ((vkAlgMaxBivLen - dMax) * outSu) by rw [Nat.sub_mul, Nat.mul_sub]]
            exact fperm% hGW)
      obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp (fperm% hJOut :
        ((array64 outPtr [outCPtr, olu, olv, BitVec.ofNat 64 outSu] ⋆
          VkAlgWordSlots outCPtr (4 * (vkAlgMaxBivLen * outSu))) ⋆ _) mE)
      have hSlotO : VkAlgPoly2BufSlot outPtr outCPtr outSu mA := ⟨hOutSuLe, olu, olv, hA⟩
      have hPackE := sep_iff.mpr ⟨mA, mB, huA, hdjA, hSlotO, hB⟩
      exact hQ rcE stE mE hRcE hWfE (vkAlgArenaExtends_trans hExt1 hExtE) (fun h => absurd h hNeE)
        (fun _ => hCloseSlots (fperm% hPackE)))
    (fun st2 outMaxU outG2 m5 hWf2 hExt2 hOMaxLe hGLen2 hGIn2 hm5 => by
      have hJ165 := vk_vc_pair_join (base := numsPtr) (a := 33) (b := 132) (fperm% hm5)
      have hUnUc := vkAlg_sep_eq_to_pred hUcM4 (fperm% hJ165 : (_ ⋆ Eq mUc) m5)
      have hSlUc := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnUc :
        (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 21)) _ 33 st1 ucCs ⋆ _) m5)
      have hOMBv : outMaxU = BitVec.ofNat 64 outMaxU.toNat :=
        BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
      rw [hOMBv] at hSlUc
      obtain ⟨mA, mB, huA, hdjA, hA, hB⟩ := sep_iff.mp (fperm% hSlUc :
        ((array64 outPtr [outCPtr, BitVec.ofNat 64 outMaxU.toNat, BitVec.ofNat 64 dMax,
            BitVec.ofNat 64 outSu] ⋆
          VkAlgNumArrayAt outCPtr outG2 ⋆
          VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * (dMax * outSu)))
            (4 * ((vkAlgMaxBivLen - dMax) * outSu))) ⋆ _) m5)
      have hP2O : VkAlgPoly2BufAt outPtr outCPtr outSu st2 outMaxU.toNat dMax mA :=
        ⟨hOMaxLe, hOutSuLe, hDMax13, outG2, hGLen2, hGIn2, hA⟩
      have hPackO := sep_iff.mpr ⟨mA, mB, huA, hdjA, hP2O, hB⟩
      exact hQ 1#64 st2 m5 vkAlg_statusOk_1 hWf2 (vkAlgArenaExtends_trans hExt1 hExt2)
        (fun _ => ⟨outMaxU.toNat, dMax, hCloseSlots (fperm% hPackO)⟩) (fun h => absurd rfl h))

#assert_std3 brep_vkalg_poly2_vsf_interp_wp
#assert_std3 brep_vkalg_poly2_vsf_ucontent_wp

end LeanQbe.T.Examples.BRep.Proofs
