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
# Bivariate `v`-Squarefree Slice Sampling WP
  (`BRep/Proofs/VKernelAlgBivVsfSampleWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proof:
1. `brep_vkalg_poly2_vsf_sample_wp` (sample `L(u)`-monic square-free slices into `scr->bivs[1]`)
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

/-! ## 1. Shared AST Abbrevs, Stack, Arena, & Call-Check WP Combinators -/

private abbrev eSAdd {rs : List Ty} (a b : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.add i64) a b) fun p => k p.fst

private abbrev eSIdx32 {rs : List Ty} (base idx : Arg Val i64)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (op2 (OpCode.mul i64) idx (Arg.imm 32)) fun p1 => eSAdd base (Arg.var p1.fst) k

private abbrev eSSext {rs : List Ty} (n : BitVec 32)
    (k : Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm n, ()) } fun p => k p.fst

private abbrev eSChkRc {hc : Ty.bool = Ty.bool} (rc : Val i64)
    (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc) (Arg.imm 1)) fun c =>
  Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc, ())) kOk

private abbrev eSSetUmNum {hc1 hc2 : Ty.bool = Ty.bool}
    (arenaPtr ratsPtr mBv base1Bv : Val i64) (kOk : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => kOk) Blocks.nil) (fun Jm =>
    Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc1) (Arg.var mBv) (Arg.imm 0)) fun c0 =>
    Expr.jnz (Arg.var c0.fst)
      (Expr.store (t := i64) (Arg.var base1Bv) (Arg.var (ratsPtr + 64#64))
        (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 8) fun p8 =>
         Expr.store (t := i64) (Arg.imm 0) (Arg.var p8)
           (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 16) fun p16 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var p16)
              (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 24) fun p24 =>
               Expr.store (t := i64) (Arg.imm 0) (Arg.var p24) (Expr.jump Jm.fst ())))))
      (eSAdd (Arg.var arenaPtr) (Arg.imm 8) fun pa8 =>
       Expr.load i64 (Arg.var pa8) fun bm =>
       eSAdd (Arg.var arenaPtr) (Arg.imm 16) fun pa16 =>
       Expr.load i64 (Arg.var pa16) fun cap =>
       Expr.let_ (op2 (OpCode.sub i64) (Arg.var cap) (Arg.var bm)) fun diff =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc2) (Arg.imm 1) (Arg.var diff.fst))
         fun ccap => Expr.jnz (Arg.var ccap.fst) (Expr.ret (Arg.imm 5, ()))
         (Expr.load i64 (Arg.var arenaPtr) fun lp =>
          Expr.let_ (op2 (OpCode.mul i64) (Arg.var bm) (Arg.imm 8)) fun off =>
          eSAdd (Arg.var lp) (Arg.var off.fst) fun lp2 =>
          Expr.store (t := i64) (Arg.var mBv) (Arg.var lp2)
            (eSAdd (Arg.var bm) (Arg.imm 1) fun bm1 =>
             eSAdd (Arg.var arenaPtr) (Arg.imm 8) fun pa8b =>
             Expr.store (t := i64) (Arg.var bm1) (Arg.var pa8b)
               (Expr.store (t := i64) (Arg.var bm) (Arg.var (ratsPtr + 64#64))
                 (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 8) fun pn8 =>
                  Expr.store (t := i64) (Arg.imm 1) (Arg.var pn8)
                    (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 16) fun pn16 =>
                     Expr.store (t := i64) (Arg.imm 0) (Arg.var pn16)
                       (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 24) fun pn24 =>
                        Expr.store (t := i64) (Arg.imm 0) (Arg.var pn24)
                          (Expr.jump Jm.fst ())))))))))

private theorem vk_vs_zero_in_arena {st : VkAlgArenaState} {off : Nat}
    (hWf : st.Wf) (hLe : off ≤ st.len) : VkAlgNumInArena st ⟨off, 0, 0, 0⟩ :=
  ⟨by omega, vkAlgNumWf_mk (by have := hWf.1; have := hWf.2.2.1; omega)
    (by omega) (Nat.zero_le _) (fun _ => rfl) (fun _ h => by omega) (fun h => by omega)⟩

private theorem vk_vs_stack8_of_eq_bytes0 {p : BitVec 64} {P : Mem 64 → Prop} {m m' : Mem 64}
    (hm : P m) (hEq : (Eq m ⋆ bytes p (Int.toBytes 8 (0#64).toInt)) m') :
    (cell64 p 0#64 ⋆ P) m' := by
  obtain ⟨m1, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hEq
  have hc : cell64 p 0#64 m2 := by rw [cell64_eq_cell]; exact hbs
  exact fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hc⟩)

private theorem vk_vs_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  have hm' : (P ⋆ cell64 p v) m_out := by fperm hm
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp hm'
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp) (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

private theorem vk_vs_scr_nums {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 scrPtr = some numsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hN, _⟩; exact hN

private theorem vk_vs_scr_polys {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 16#64) = some polysPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hP, _⟩; exact hP

private theorem vk_vs_scr_bivs {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 32#64) = some bivsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB, _⟩; exact hB

private theorem vk_vs_scr_rats {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 (scrPtr + 48#64) = some ratsPtr := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hR, _⟩; exact hR

private theorem vk_vs_pair_split_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m := by
  have h := vkAlgWordSlots_split_sep (n := 4 * (a + b)) (4 * a) (by omega) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 8 * (4 * a) = 32 * (off + a) by omega,
    show 4 * (a + b) - 4 * a = 4 * b by omega] at h
  exact fperm% h

private theorem vk_vs_pair_join_off {base : BitVec 64} {off a b : Nat} {F : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * a) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (off + a))) (4 * b) ⋆ F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * off)) (4 * (a + b)) ⋆ F) m := by
  apply vkAlgWordSlots_join_sep (n := 4 * (a + b)) (4 * a) (by omega)
  rw [vkAlg_bv64_add_ofNat, show 32 * off + 8 * (4 * a) = 32 * (off + a) by omega,
    show 4 * (a + b) - 4 * a = 4 * b by omega]
  exact hm

private theorem vk_vs_p16_split12_1_3 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆ F) m := by
  have h1 := vkAlgArenaPrefixAt_split (k1 := 12) (k2 := 4) hm
  rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide] at h1
  have h2 := vkAlgWordSlots_split_sep (n := 16) 4 (by decide)
    (fperm% h1 : (VkAlgWordSlots (tmpPtr + 384#64) 16 ⋆ _) m)
  rw [show tmpPtr + 384#64 + BitVec.ofNat 64 (8 * 4) = tmpPtr + 416#64 by
      rw [BitVec.add_assoc]; rfl, show 16 - 4 = 12 by decide] at h2
  exact fperm% [VkAlgNumSlot] h2

private theorem vk_vs_p12_1_3_join16 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆ F) m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ F) m := by
  have h1 := vkAlgWordSlots_join_sep (base := tmpPtr + 384#64) (n := 16) 4 (by decide) (by
    rw [show tmpPtr + 384#64 + BitVec.ofNat 64 (8 * 4) = tmpPtr + 416#64 by
        rw [BitVec.add_assoc]; rfl, show 16 - 4 = 12 by decide]
    exact fperm% [VkAlgNumSlot] hm)
  have h2 := vkAlgArenaPrefixAt_join (k1 := 12) (k2 := 4) (by
    rw [show BitVec.ofNat 64 (32 * 12) = 384#64 from rfl, show 4 * 4 = 16 by decide]
    exact fperm% h1)
  rw [show 12 + 4 = 16 by decide] at h2; exact h2

private theorem vk_vs_rat8_split {ratsPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ F) m) :
    (VkAlgNumSlot (ratsPtr + 64#64) ⋆ VkAlgNumSlot (ratsPtr + 96#64) ⋆ F) m := by
  have h := vkAlgWordSlots_split_sep (n := 8) 4 (by decide) hm
  rw [show ratsPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = ratsPtr + 96#64 by
      rw [BitVec.add_assoc]; rfl, show 8 - 4 = 4 by decide] at h
  exact fperm% [VkAlgNumSlot] h

private theorem vk_vs_rat8_join {ratsPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumSlot (ratsPtr + 64#64) ⋆ VkAlgNumSlot (ratsPtr + 96#64) ⋆ F) m) :
    (VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ F) m := by
  apply vkAlgWordSlots_join_sep (n := 8) 4 (by decide)
  rw [show ratsPtr + 64#64 + BitVec.ofNat 64 (8 * 4) = ratsPtr + 96#64 by
      rw [BitVec.add_assoc]; rfl, show 8 - 4 = 4 by decide]
  exact fperm% [VkAlgNumSlot] hm

private theorem vk_vs_numSlot_to_at {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumSlot p ⋆ F) m) : ∃ x : VkAlgNumModel, (VkAlgNumAt p x ⋆ F) m := by
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hL, hA⟩, h2⟩ :=
    sep_iff.mp (fperm% [VkAlgNumSlot] hm : (VkAlgWordSlots p 4 ⋆ F) m)
  match ws, hL, hA with
  | [w0, w1, w2, w3], _, hArr =>
    refine ⟨⟨w0.toNat, w1.toNat, w2.toNat, w3.toNat⟩, sep_iff.mpr ⟨m1, m2, hu, hdj,
      ⟨w0.isLt, w1.isLt, w2.isLt, w3.isLt, ?_⟩, h2⟩⟩
    simpa [vkAlgNumWords] using hArr

private theorem vk_vs_ratAt_pack64 {ratsPtr : BitVec 64} {n d : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgNumAt (ratsPtr + 64#64) n ⋆ VkAlgNumAt (ratsPtr + 96#64) d ⋆ F) m) :
    (VkAlgRatAt (ratsPtr + 64#64) ⟨n, d⟩ ⋆ F) m := by
  unfold VkAlgRatAt
  rw [show ratsPtr + 64#64 + 32#64 = ratsPtr + 96#64 by rw [BitVec.add_assoc]; rfl]
  exact fperm% hm

private theorem vk_vs_ratAt_unpack64 {ratsPtr : BitVec 64} {n d : VkAlgNumModel} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (VkAlgRatAt (ratsPtr + 64#64) ⟨n, d⟩ ⋆ F) m) :
    (VkAlgNumAt (ratsPtr + 64#64) n ⋆ VkAlgNumAt (ratsPtr + 96#64) d ⋆ F) m := by
  unfold VkAlgRatAt at hm
  rw [show ratsPtr + 64#64 + 32#64 = ratsPtr + 96#64 by rw [BitVec.add_assoc]; rfl] at hm
  exact fperm% hm

private theorem vk_vs_poly1_freeze {p cPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ F) m) :
    ∃ (mP : Mem 64) (pad : Nat),
      VkAlgPoly1BufAt p cPtr cap st cs mP ∧
      (∀ n ∈ cs, VkAlgNumInArena st n) ∧
      VkAlgPoly1RoAt p ⟨cs, cap, pad⟩ mP ∧
      (Eq mP ⋆ F) m := by
  obtain ⟨mP, mF, hu, hdj, hP, hF⟩ := sep_iff.mp hm
  have hEmp : (VkAlgPoly1BufAt p cPtr cap st cs ⋆ emp) mP := by rwa [sep_emp]
  obtain ⟨pad, hRo⟩ := vkAlgPoly1BufAt_to_ro hEmp
  exact ⟨mP, pad, hP, hP.2.2.1, hRo, sep_iff.mpr ⟨mP, mF, hu, hdj, rfl, hF⟩⟩

private theorem vk_vs_wp_init3_poly1 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hCapLe : cap ≤ vkAlgMaxPoly1Len)
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * cap) ⋆ F) m)
    (hk : ∀ m3, (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ F) m3 → wp Γ Q X k m3) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var bufPtr) (Arg.var hdrPtr)
      (eSAdd (Arg.var hdrPtr) (Arg.imm 16) fun p16 =>
       Expr.store (t := i64) (Arg.imm (BitVec.ofNat 64 cap)) (Arg.var p16)
         (eSAdd (Arg.var hdrPtr) (Arg.imm 8) fun p8 =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p8) k))) m := by
  obtain ⟨o0, o1, o2, hm3⟩ := vkAlgPoly1BufSlot_init3_steps hCapLe hm
  apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm o2; exact hk _ hm3

private theorem vk_vs_store_u1_slot {arenaPtr limbsPtr tmpPtr slotPtr : BitVec 64}
    {st : VkAlgArenaState} {v : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hvPos : 0 < v) (hvLt : v < 2 ^ 32)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot slotPtr ⋆ F) m) :
    let st1 : VkAlgArenaState := ⟨st.limbs.set st.len v, st.len + 1, st.cap⟩
    let rv : VkAlgNumModel := ⟨st.len, 1, 0, 0⟩
    let m1 := storeMem m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64))
      (BitVec.ofNat 64 v)
    let m2 := storeMem m1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 (st.len + 1))
    let m3 := storeMem m2 i64 slotPtr (BitVec.ofNat 64 st.len)
    let m4 := storeMem m3 i64 (slotPtr + 8#64) 1#64
    let m5 := storeMem m4 i64 (slotPtr + 16#64) 0#64
    let m6 := storeMem m5 i64 (slotPtr + 24#64) 0#64
    st1.Wf ∧ st.Extends st1 ∧ VkAlgNumInArena st1 rv ∧
    BitVec.ofNat 64 st.len + 1 = BitVec.ofNat 64 (st.len + 1) ∧
    storeOk m i64 (limbsPtr + BitVec.ofNat 64 st.len * (8 : BitVec 64)) ∧
    storeOk m1 i64 (arenaPtr + 8#64) ∧ storeOk m2 i64 slotPtr ∧
    storeOk m3 i64 (slotPtr + 8#64) ∧ storeOk m4 i64 (slotPtr + 16#64) ∧
    storeOk m5 i64 (slotPtr + 24#64) ∧
    (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ VkAlgNumAt slotPtr rv ⋆ F) m6 := by
  obtain ⟨hWf1, hExt1, hIn1, hAdd1, okL1, okLen1, hm2⟩ :=
    vkAlg_arena_store1_steps hWf hFit hvPos hvLt (fperm% hm)
  have hLenLt : st.len < 2 ^ 64 := by
    have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
  obtain ⟨od0, od1, od2, od3, _, _, _, hm6⟩ := vkAlgNumSlot_store_steps ⟨st.len, 1, 0, 0⟩
    hLenLt (by simp) (by simp) (by simp) (fperm% hm2 : (VkAlgNumSlot slotPtr ⋆ _) _)
  exact ⟨hWf1, hExt1, hIn1, hAdd1, okL1, okLen1, od0, od1, od2, od3, fperm% hm6⟩

private theorem vk_vs_wp_store_u1_den {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {arenaPtr limbsPtr tmpPtr ratsPtr : BitVec 64} {st : VkAlgArenaState}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hWf : st.Wf) (hFit : 1 ≤ st.cap - st.len) (hLdLP : loadVal m i64 arenaPtr = some limbsPtr)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot (ratsPtr + 96#64) ⋆ F) m)
    (hk : ∀ (st1 : VkAlgArenaState) (m6 : Mem 64),
      st1.Wf → st.Extends st1 → st.len < st1.len → VkAlgNumInArena st1 ⟨st.len, 1, 0, 0⟩ →
      vkAlgNumVal st1.limbs ⟨st.len, 1, 0, 0⟩ = 1 →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆
       VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ F) m6 → wp Γ Q X k m6) :
    wp Γ Q X (Expr.load i64 (Arg.var arenaPtr) fun lp =>
      Expr.let_ (op2 (OpCode.mul i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.imm 8)) fun off =>
      eSAdd (Arg.var lp) (Arg.var off.fst) fun lp2 =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var lp2)
        (eSAdd (Arg.var (BitVec.ofNat 64 st.len)) (Arg.imm 1) fun len1 =>
         eSAdd (Arg.var arenaPtr) (Arg.imm 8) fun pa8 =>
         Expr.store (t := i64) (Arg.var len1) (Arg.var pa8)
           (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 32) fun pd0 =>
            Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 st.len)) (Arg.var pd0)
              (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 40) fun pd1 =>
               Expr.store (t := i64) (Arg.imm 1) (Arg.var pd1)
                 (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 48) fun pd2 =>
                  Expr.store (t := i64) (Arg.imm 0) (Arg.var pd2)
                    (eSAdd (Arg.var (ratsPtr + 64#64)) (Arg.imm 56) fun pd3 =>
                     Expr.store (t := i64) (Arg.imm 0) (Arg.var pd3) k)))))) m := by
  obtain ⟨hWf1, hExt1, hIn1, hAdd1, okL1, okLen1, od0, od1, od2, od3, hmDen⟩ :=
    vk_vs_store_u1_slot hWf hFit (v := 1) (by decide) (by decide) hm
  have hmDenH : VkAlgHide _ := ⟨hmDen⟩; clear hmDen
  apply vkAlg_wp_load64 hLdLP; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_store64_imm okL1; sym => fsteps_nogrp; ftactic =>
  rw [hAdd1]; apply vkAlg_wp_store64 okLen1; sym => fsteps_nogrp; ftactic =>
  (try dsimp only)
  rw [show ratsPtr + 64#64 + 32 = ratsPtr + 96#64 by rw [BitVec.add_assoc]; rfl]
  apply vkAlg_wp_store64 od0; sym => fsteps_nogrp; ftactic =>
  (try dsimp only)
  rw [show ratsPtr + 64#64 + 40 = ratsPtr + 96#64 + 8#64 by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  apply vkAlg_wp_store64_imm od1; sym => fsteps_nogrp; ftactic =>
  (try dsimp only)
  rw [show ratsPtr + 64#64 + 48 = ratsPtr + 96#64 + 16#64 by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  apply vkAlg_wp_store64_imm od2; sym => fsteps_nogrp; ftactic =>
  (try dsimp only)
  rw [show ratsPtr + 64#64 + 56 = ratsPtr + 96#64 + 24#64 by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  apply vkAlg_wp_store64_imm od3
  exact hk _ _ hWf1 hExt1 (by dsimp; omega) hIn1
    (vkAlg_arena_store1_val hWf hFit (by decide) (by decide)) hmDenH.val

private theorem vk_vs_wp_set_um_num {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr ratsPtr mBv : BitVec 64} {base1 : Nat} {st : VkAlgArenaState}
    {F : Mem 64 → Prop} {m : Mem 64} {kOk : Expr Val Cont [i64]} {hc1 hc2 : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hBase1 : base1 < st.len) (hMLt : mBv.toNat < 2 ^ 32)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgNumSlot (ratsPtr + 64#64) ⋆
           VkAlgNumAt (ratsPtr + 96#64) ⟨base1, 1, 0, 0⟩ ⋆ F) m)
    (hCapErr : Q (5#64, ()) m)
    (hk : ∀ (st' : VkAlgArenaState) (uNum : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' uNum →
      vkAlgNumVal st'.limbs uNum = (mBv.toNat : Int) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgRatAt (ratsPtr + 64#64) ⟨uNum, ⟨base1, 1, 0, 0⟩⟩ ⋆ F) m' → wp Γ Q X kOk m') :
    wp Γ Q X (eSSetUmNum (hc1 := hc1) (hc2 := hc2) arenaPtr ratsPtr mBv (BitVec.ofNat 64 base1)
      kOk) m := by
  have hmH : VkAlgHide _ := ⟨hm⟩; clear hm
  have hCapH : VkAlgHide _ := ⟨hCapErr⟩; clear hCapErr
  apply wp_join_group (ts := []) (P := fun () mA =>
    ∃ (stA : VkAlgArenaState) (uNum : VkAlgNumModel),
      stA.Wf ∧ st.Extends stA ∧ VkAlgNumInArena stA uNum ∧
      vkAlgNumVal stA.limbs uNum = (mBv.toNat : Int) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
       VkAlgRatAt (ratsPtr + 64#64) ⟨uNum, ⟨base1, 1, 0, 0⟩⟩ ⋆ F) mA)
  · rintro _Jm ⟨⟩ mA ⟨stA, uNum, hWfA, hExtA, hInA, hValA, hmA⟩
    exact hk stA uNum mA hWfA hExtA hInA hValA hmA
  intro Jm hJm
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hM0 : mBv = 0 := by assumption
      have hB1Lt : base1 < 2 ^ 64 := by
        have := hWf.1; have := hWf.2.1; have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega
      obtain ⟨o0, o1, o2, o3, _, _, _, hm4⟩ := vkAlgNumSlot_store_steps ⟨base1, 0, 0, 0⟩
        hB1Lt (by simp) (by simp) (by simp)
        (fperm% hmH.val : (VkAlgNumSlot (ratsPtr + 64#64) ⋆ _) m)
      have hm4H : VkAlgHide _ := ⟨vk_vs_ratAt_pack64 (ratsPtr := ratsPtr) (fperm% hm4)⟩
      clear hm4
      apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_store64_imm o3
      apply hJm
      have hIn0 := vk_vs_zero_in_arena hWf (by omega : base1 ≤ st.len)
      exact ⟨st, ⟨base1, 0, 0, 0⟩, hWf, vkAlgArenaExtends_refl st, hIn0,
        by rw [(vkAlgNumVal_eq_zero_iff hIn0.2).mpr rfl, hM0]; rfl, fperm% hm4H.val⟩
    · ftactic =>
      have hMPos : 0 < mBv.toNat := by
        have hNe : mBv ≠ 0 := by assumption
        exact Nat.pos_of_ne_zero (fun h0 => hNe (BitVec.eq_of_toNat_eq (by simpa using h0)))
      obtain ⟨_, hmAr⟩ := vkAlgArenaLimbsAt_open
        (fperm% [VkAlgArenaPrefixAt] hmH.val :
          (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
      obtain ⟨hLdLP, hLdLen, hLdCap, _⟩ :=
        vkAlg_arena_hdr_loads (fperm% hmAr : (array64 arenaPtr _ ⋆ _) m)
      clear hmAr
      apply vkAlg_wp_load64 hLdLen; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdCap; sym =>
        fsteps_nogrp
        · ftactic => exact hCapH.val
        ftactic =>
        have hFit := vkAlg_bv64_fit_of_not_ult hWf (need := 1) (by decide) (by assumption)
        obtain ⟨hWf1, hExt1, hIn1, hAdd1, okL1, okLen1, o0, o1, o2, o3, hm6⟩ :=
          vk_vs_store_u1_slot hWf hFit hMPos hMLt
            (fperm% [VkAlgArenaPrefixAt] hmH.val :
              (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
               VkAlgNumSlot (ratsPtr + 64#64) ⋆ _) m)
        have hMEq : mBv = BitVec.ofNat 64 mBv.toNat :=
          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
        have hm6P : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr ⟨st.limbs.set st.len mBv.toNat,
            st.len + 1, st.cap⟩ 12 ⋆ VkAlgNumAt (ratsPtr + 64#64) ⟨st.len, 1, 0, 0⟩ ⋆
            VkAlgNumAt (ratsPtr + 96#64) ⟨base1, 1, 0, 0⟩ ⋆ F) _ :=
          fperm% [VkAlgArenaPrefixAt] hm6
        have hm6H : VkAlgHide _ := ⟨vk_vs_ratAt_pack64 (ratsPtr := ratsPtr) (fperm% hm6P)⟩
        clear hm6 hm6P
        apply vkAlg_wp_load64 hLdLP; sym => fsteps_nogrp; ftactic =>
        rw [hMEq]; apply vkAlg_wp_store64 okL1; sym => fsteps_nogrp; ftactic =>
        rw [hAdd1]; apply vkAlg_wp_store64 okLen1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 o0; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm o1; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm o2; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64_imm o3
        apply hJm
        exact ⟨_, ⟨st.len, 1, 0, 0⟩, hWf1, hExt1, hIn1,
          vkAlg_arena_store1_val hWf hFit hMPos hMLt, fperm% hm6H.val⟩

private theorem vk_vs_call_eval_u_chk {Γ : Env}
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    {arenaPtr fPtr uPtr outPtr scrPtr limbsPtr tmpPtr outCPtr : BitVec 64}
    {lu lv su outCap : Nat} {st : VkAlgArenaState} {grid : List VkAlgNumModel}
    {uq : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hGridIn : VkAlgPoly2GridInArena st lu lv su grid)
    (hUN : VkAlgNumInArena st uq.num) (hUD : VkAlgNumInArena st uq.den)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly2RoAt fPtr lu lv su grid mR ∧ VkAlgRatRoAt uPtr uq mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      outCs.map (vkAlgNumVal st'.limbs) =
        (if lu = 0 ∨ lv = 0 then []
         else vkAlgPoly1Norm (vkAlgPoly2EvalURat
           (vkAlgGridToPoly2 st.limbs lu lv su grid)
           (lu - 1) (vkAlgNumVal st.limbs uq.num) (vkAlgNumVal st.limbs uq.den))) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆ R) m' → wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly2_eval_u_rat"
      (Arg.var arenaPtr, Arg.var fPtr, Arg.var uPtr, Arg.var outPtr, Arg.var scrPtr, ())
      fun rc => eSChkRc (hc := hc) rc.fst (kOk rc)) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ fPtr = 0#64 ∨ uPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · apply wp_call_of_spec; apply hEvalU
    dsimp only [vals, Arg.val, brepVkAlgPoly2EvalURatSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hFP : fPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hUP : uPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSP : scrPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr (Or.inr h))))
    apply wp_call_of_spec; apply hEvalU
    dsimp only [vals, Arg.val, brepVkAlgPoly2EvalURatSpec]
    right; refine ⟨hAP, hFP, hUP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, st, lu, lv, su, outCap,
      grid, uq, R, hGridIn, hUN, hUD, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        have hEq1 : rc = 1#64 := by assumption
        obtain ⟨outCs, _, _, hOutEq, hm'⟩ := h1Ok hEq1
        subst hEq1; exact hOk st' outCs m' hWf' hExt' hOutEq hm'

private theorem vk_vs_call_sqf_chk {Γ : Env}
    (hSqf : Γ.Has "brep_vkalg_poly1_squarefree" brepVkAlgPoly1SquarefreeSpec)
    {arenaPtr pPtr outPtr scrPtr limbsPtr tmpPtr outCPtr numsPtr polysPtr bivsPtr
     ratsPtr : BitVec 64} {nCap pCap bCap rCap outCap : Nat} {st : VkAlgArenaState}
    {poly : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hPIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
           VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt pPtr poly mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      vkAlgPoly1IsSquarefreeOf (poly.toIntList st.limbs) (outCs.map (vkAlgNumVal st'.limbs)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_squarefree"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, Arg.var scrPtr, ())
      fun rc => eSChkRc (hc := hc) rc.fst (kOk rc)) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · apply wp_call_of_spec; apply hSqf
    dsimp only [vals, Arg.val, brepVkAlgPoly1SquarefreeSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hP : pPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hOP : outPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hSP : scrPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr h)))
    apply wp_call_of_spec; apply hSqf
    dsimp only [vals, Arg.val, brepVkAlgPoly1SquarefreeSpec]
    right; refine ⟨hAP, hP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr,
      ratsPtr, nCap, pCap, bCap, rCap, outCap, st, poly, R, hPIn, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        have hEq1 : rc = 1#64 := by assumption
        obtain ⟨outCs, hSqfOut, hm'⟩ := h1Ok hEq1
        subst hEq1; exact hOk st' outCs m' hWf' hExt' hSqfOut hm'

private theorem vk_vs_call_bi_div_chk {Γ : Env}
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hAIn : VkAlgNumInArena st a) (hBIn : VkAlgNumInArena st b)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (q : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' q →
      vkAlgNumVal st'.limbs q * vkAlgNumVal st.limbs b = vkAlgNumVal st.limbs a →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ VkAlgNumAt outPtr q ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_div_exact"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ())
      fun rc => eSChkRc (hc := hc) rc.fst (kOk rc)) m := by
  have hSp := vkAlgArenaPrefixAt_split (k1 := 4) (k2 := 8) (fperm% hm)
  apply wp_call_of_spec; apply hDiv
  dsimp only [vals, Arg.val, brepVkAlgBiDivExactSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b,
    VkAlgWordSlots (tmpPtr + BitVec.ofNat 64 (32 * 4)) (4 * 8) ⋆ R,
    hAIn, hBIn, fperm% hSp, fun mF hmF => by
      obtain ⟨m1, m2, hu, hdj, _, h2⟩ := sep_iff.mp hmF
      obtain ⟨r1, r2⟩ := hRo m2 h2
      exact ⟨vkAlgNumRoAt_lift (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) r1,
        vkAlgNumRoAt_lift (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) r2⟩, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  have hRcOk := vkAlg_statusOk_of_1356 hRc
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      have hJ := vkAlgArenaPrefixAt_join (k1 := 4) (k2 := 8) (fperm% (h1Err hNe))
      exact hErr rc st' m' hRcOk hNe hWf' hExt' (fperm% hJ)
    · ftactic =>
      have hEq1 : rc = 1#64 := by assumption
      obtain ⟨q, hQIn, hDivEq, hm'⟩ := h1Ok hEq1
      have hJ := vkAlgArenaPrefixAt_join (k1 := 4) (k2 := 8) (fperm% hm')
      subst hEq1; exact hOk st' q m' hWf' hExt' hQIn hDivEq (fperm% hJ)

private theorem vk_vs_call_bi_mul_chk {Γ : Env}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr aPtr bPtr outPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {a b : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hAIn : VkAlgNumInArena st a) (hBIn : VkAlgNumInArena st b)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgNumSlot outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgNumRoAt aPtr a mR ∧ VkAlgNumRoAt bPtr b mR)
    (hErr : ∀ (st' : VkAlgArenaState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ VkAlgNumSlot outPtr ⋆ R) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (res : VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → VkAlgNumInArena st' res →
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a * vkAlgNumVal st.limbs b →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, ())
      fun rc => eSChkRc (hc := hc) rc.fst (kOk rc)) m := by
  apply wp_call_of_spec; apply hMul
  dsimp only [vals, Arg.val, brepVkAlgBiMulSpec]
  refine ⟨limbsPtr, tmpPtr, st, a, b, VkAlgWordSlots tmpPtr (4 * 12) ⋆ R, hAIn, hBIn,
    fperm% [VkAlgArenaPrefixAt] hm, fun mF hmF => by
      obtain ⟨m1, m2, hu, hdj, _, h2⟩ := sep_iff.mp hmF
      obtain ⟨r1, r2⟩ := hRo m2 h2
      exact ⟨vkAlgNumRoAt_lift (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) r1,
        vkAlgNumRoAt_lift (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩) r2⟩, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h5Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      have hRc5 : rc = 5#64 := vkAlg_bv64_rc5_of_15 hRc hNe
      rw [hRc5]
      exact hErr st' m' hWf' hExt' (fperm% [VkAlgArenaPrefixAt] (h5Err hRc5))
    · ftactic =>
      have hEq1 : rc = 1#64 := by assumption
      obtain ⟨res, hResIn, hMulEq, hm'⟩ := h1Ok hEq1
      subst hEq1; exact hOk st' res m' hWf' hExt' hResIn hMulEq (fperm% [VkAlgArenaPrefixAt] hm')

private theorem vk_vs_mul_samp_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr limbsPtr tmpPtr sfvPtr sampPtr dMaxBv runBv rc0Bv : BitVec 64}
    {dMax degH sfvPad : Nat} {st : VkAlgArenaState} {q : VkAlgNumModel}
    {sfvCs samp : List VkAlgNumModel} {F : Mem 64 → Prop} {mSfv m0 : Mem 64}
    {kExit : Tup Val [i64, i64] → Expr Val Cont [i64]} {hc1 hc2 : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hDMax : dMaxBv = BitVec.ofNat 64 dMax) (hDLe : dMax ≤ 13)
    (hDegLe : degH ≤ 12) (hRunLe : runBv.toNat ≤ degH)
    (hSLen : sfvCs.length = dMax) (hSampLen : samp.length = 169)
    (hQIn : VkAlgNumInArena st q) (hSfvIn : ∀ x ∈ sfvCs, VkAlgNumInArena st x)
    (hSfvRo : VkAlgPoly1RoAt sfvPtr ⟨sfvCs, 33, sfvPad⟩ mSfv)
    (hPrev : ∀ jj kk, jj < dMax → kk < runBv.toNat → ∀ h : jj * 13 + kk < samp.length,
      VkAlgNumInArena st (samp[jj * 13 + kk]'h))
    (hm0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
            VkAlgNumAt (tmpPtr + 384#64) q ⋆ VkAlgNumArrayAt sampPtr samp ⋆ Eq mSfv ⋆ F) m0)
    (hErr : ∀ (st' : VkAlgArenaState) (samp' : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' → samp'.length = 169 →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgNumAt (tmpPtr + 384#64) q ⋆ VkAlgNumArrayAt sampPtr samp' ⋆ Eq mSfv ⋆ F) m' →
      Q (5#64, ()) m')
    (hOk : ∀ (rcE jE : BitVec 64) (st' : VkAlgArenaState) (samp' : List VkAlgNumModel)
      (m' : Mem 64),
      st'.Wf → st.Extends st' → samp'.length = 169 →
      (∀ jj kk, jj < dMax → kk < runBv.toNat + 1 → ∀ h : jj * 13 + kk < samp'.length,
        VkAlgNumInArena st' (samp'[jj * 13 + kk]'h)) →
      (∀ jj kk, jj < dMax → kk < runBv.toNat →
        samp'.getD (jj * 13 + kk) default = samp.getD (jj * 13 + kk) default) →
      (∀ (jj : Nat), jj < dMax →
        vkAlgNumVal st'.limbs (samp'.getD (jj * 13 + runBv.toNat) default) =
          vkAlgNumVal st.limbs (sfvCs.getD jj default) * vkAlgNumVal st.limbs q) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgNumAt (tmpPtr + 384#64) q ⋆ VkAlgNumArrayAt sampPtr samp' ⋆ Eq mSfv ⋆ F) m' →
      wp Γ Q X (kExit (rcE, jE, ())) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js => Blocks.cons (fun pj =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var pj.snd.fst)
            (Arg.var dMaxBv)) fun cj => Expr.jnz (Arg.var cj.fst)
            (Expr.load i64 (Arg.var sfvPtr) fun sfvc =>
             eSIdx32 (Arg.var sfvc) (Arg.var pj.snd.fst) fun pSrc =>
             eSSext 12 fun p12 =>
             eSIdx32 (Arg.var tmpPtr) (Arg.var p12) fun pT12 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.snd.fst) (Arg.imm 13)) fun jm =>
             eSAdd (Arg.var jm.fst) (Arg.var runBv) fun idx =>
             eSIdx32 (Arg.var sampPtr) (Arg.var idx) fun pDst =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
               (Arg.var arenaPtr, Arg.var pSrc, Arg.var pT12, Arg.var pDst, ()) fun rc =>
             eSChkRc (hc := hc2) rc.fst
               (eSAdd (Arg.var pj.snd.fst) (Arg.imm 1) fun j1 =>
                Expr.jump Js.fst (Arg.var rc.fst, Arg.var j1, ())))
            (kExit pj)) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.var rc0Bv, Arg.imm 0, ()))) m0 := by
  have hm0H : VkAlgHide _ := ⟨hm0⟩; clear hm0
  have hI12 := vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)
  floop_inv
    (inv := fun (_, j, ()) mlJ =>
      j.toNat ≤ dMax ∧ ∃ (stJ : VkAlgArenaState) (sampJ : List VkAlgNumModel),
        stJ.Wf ∧ st.Extends stJ ∧ sampJ.length = 169 ∧
        (∀ jj kk, jj < dMax → (kk < runBv.toNat ∨ (kk = runBv.toNat ∧ jj < j.toNat)) →
          ∀ h : jj * 13 + kk < sampJ.length, VkAlgNumInArena stJ (sampJ[jj * 13 + kk]'h)) ∧
        VkAlgHide ((∀ jj kk, jj < dMax → kk < runBv.toNat →
          sampJ.getD (jj * 13 + kk) default = samp.getD (jj * 13 + kk) default) ∧
          (∀ (jj : Nat), jj < j.toNat →
            vkAlgNumVal stJ.limbs (sampJ.getD (jj * 13 + runBv.toNat) default) =
              vkAlgNumVal st.limbs (sfvCs.getD jj default) * vkAlgNumVal st.limbs q)) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stJ 12 ⋆
         VkAlgNumAt (tmpPtr + 384#64) q ⋆ VkAlgNumArrayAt sampPtr sampJ ⋆ Eq mSfv ⋆ F) mlJ)
    (μ := fun (_, j, ()) => dMax - j.toNat)
  · fjump
    exact ⟨Nat.zero_le _, st, samp, hWf, vkAlgArenaExtends_refl st, hSampLen,
      fun jj kk hjj hkk h => match hkk with
        | Or.inl hlt => hPrev jj kk hjj hlt h
        | Or.inr ⟨_, h0⟩ => by simp at h0,
      ⟨fun _ _ _ _ => rfl, fun _ h0 => by simp at h0⟩, hm0H.val⟩
  rename_i mlJ ihJ hJLe stJ sampJ hWfJ hExtJ hSLenJ hSInJ hValJH hmJ
  have hSfvRoJ := vkAlgPoly1RoAt_lift (fperm% hmJ : (_ ⋆ Eq mSfv) mlJ) hSfvRo
  rcases hSfvRoJ with ⟨sfvCJ, _, _, _, hLdSfvCJ, _, _, _, _⟩
  have hmJH : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hJLt : j.toNat < dMax := by
        rw [hDMax, vkAlg_bv64_ofNat_toNat (by omega)] at *; omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hIdxLt : j.toNat * 13 + runBv.toNat < sampJ.length := by rw [hSLenJ]; omega
      have hIdxBv : (j * 13 + runBv).toNat = j.toNat * 13 + runBv.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, show (13 : BitVec 64).toNat = 13 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hSp := vkAlgNumArrayAt_split_elem hIdxLt
        (fperm% hmJH.val : (VkAlgNumArrayAt sampPtr sampJ ⋆ _) mlJ)
      have hSl := vkAlgNumAt_to_slot_sep (fperm% hSp :
        (VkAlgNumAt (sampPtr + BitVec.ofNat 64 (32 * (j.toNat * 13 + runBv.toNat))) _ ⋆ _) mlJ)
      have hSlH : VkAlgHide _ := ⟨hSl⟩; clear hSp hSl
      apply vkAlg_wp_load64 hLdSfvCJ; sym => fsteps_nogrp; ftactic =>
      (try dsimp only)
      rw [hI12, vkAlg_bv64_mul32 (i := j * 13 + runBv), hIdxBv]
      have hSfvJIn := (vkAlgNumInArena_extends hWf hWfJ hExtJ
        (hSfvIn _ (List.getElem_mem (by omega : j.toNat < sfvCs.length)))).1
      have hQJIn := (vkAlgNumInArena_extends hWf hWfJ hExtJ hQIn).1
      apply vk_vs_call_bi_mul_chk hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
        (a := sfvCs[j.toNat]'(by omega)) (b := q) hSfvJIn hQJIn (fperm% hSlH.val)
        (fun mF hmF => by
          have hSF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mSfv) mF) hSfvRo
          rcases hSF with ⟨sfvCF, _, _, _, hLdF, _, _, _, hArrF⟩
          have hCEq : sfvCF = sfvCJ := by
            rcases hSfvRo with ⟨s0, _, _, _, l0, _⟩
            have h1 := loadVal_frame (fperm% hmJH.val : (Eq mSfv ⋆ _) mlJ) l0
            have h2 := loadVal_frame (fperm% hmF : (Eq mSfv ⋆ _) mF) l0
            exact (Option.some.inj (hLdF.symm.trans h2)).trans
              (Option.some.inj (hLdSfvCJ.symm.trans h1)).symm
          refine ⟨?_, vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 384#64) q ⋆ _) mF)⟩
          rw [← hCEq, vkAlg_bv64_mul32 (i := j)]
          exact hArrF.2 j.toNat (by dsimp only; omega))
        (fun stE mE hWfE hExtE hmE => by
          obtain ⟨x0, hX0⟩ := vk_vs_numSlot_to_at (fperm% hmE :
            (VkAlgNumSlot (sampPtr + BitVec.ofNat 64 (32 * (j.toNat * 13 + runBv.toNat))) ⋆ _) mE)
          have hJn := vkAlgNumArrayAt_join_elem hIdxLt x0 (fperm% hX0)
          exact hErr stE (sampJ.set (j.toNat * 13 + runBv.toNat) x0) mE hWfE
            (vkAlgArenaExtends_trans hExtJ hExtE) (by simp [hSLenJ]) (fperm% hJn))
      intro st2 res m2 hWf2 hExt2 hResIn hMulEq hm2
      have hJn2 := vkAlgNumArrayAt_join_elem hIdxLt res (fperm% hm2)
      have hJn2H : VkAlgHide _ := ⟨hJn2⟩; clear hm2 hJn2
      have hSfvJVal := (vkAlgNumInArena_extends hWf hWfJ hExtJ
        (hSfvIn _ (List.getElem_mem (by omega : j.toNat < sfvCs.length)))).2
      have hQJVal := (vkAlgNumInArena_extends hWf hWfJ hExtJ hQIn).2
      sym =>
        fsteps_nogrp
        · ftactic => rw [hJ1]; omega
        · ftactic =>
          refine ⟨by rw [hJ1]; omega, st2, sampJ.set (j.toNat * 13 + runBv.toNat) res,
            hWf2, vkAlgArenaExtends_trans hExtJ hExt2, by simp [hSLenJ],
            fun jj kk hjj hkk h => ?_, ⟨fun jj kk hjj hkk => ?_, fun jj hjj => ?_⟩,
            fperm% hJn2H.val⟩
          · by_cases hEq : jj * 13 + kk = j.toNat * 13 + runBv.toNat
            · simp only [hEq, List.getElem_set_self]; exact hResIn
            · rw [List.getElem_set_ne (Ne.symm hEq)]
              have hPrevJ : kk < runBv.toNat ∨ (kk = runBv.toNat ∧ jj < j.toNat) := by
                rcases hkk with h1 | ⟨rfl, h2⟩
                · exact Or.inl h1
                · rw [hJ1] at h2
                  by_cases hjE : jj = j.toNat
                  · subst hjE; exact absurd rfl hEq
                  · exact Or.inr ⟨rfl, by omega⟩
              exact (vkAlgNumInArena_extends hWfJ hWf2 hExt2
                (hSInJ jj kk hjj hPrevJ (by simp at h; exact h))).1
          · have hNe : jj * 13 + kk ≠ j.toNat * 13 + runBv.toNat := by omega
            have hLt : jj * 13 + kk < sampJ.length := by rw [hSLenJ]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some, List.getElem_set_ne (Ne.symm hNe),
              ← Option.getD_some (a := sampJ[jj * 13 + kk]'hLt) (b := default),
              ← List.getElem?_eq_getElem hLt, ← List.getD_eq_getElem?_getD]
            exact hValJH.val.1 jj kk hjj hkk
          · rw [hJ1] at hjj
            have hLt : jj * 13 + runBv.toNat < sampJ.length := by rw [hSLenJ]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hLt),
              Option.getD_some]
            by_cases hEq : jj = j.toNat
            · subst hEq
              rw [List.getElem_set_self, hMulEq, hSfvJVal, hQJVal,
                List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : j.toNat < sfvCs.length),
                Option.getD_some]
            · have hNe : j.toNat * 13 + runBv.toNat ≠ jj * 13 + runBv.toNat := by omega
              rw [List.getElem_set_ne hNe]
              have hInPrev := hSInJ jj runBv.toNat (by omega) (Or.inr ⟨rfl, by omega⟩) hLt
              rw [(vkAlgNumInArena_extends hWfJ hWf2 hExt2 hInPrev).2]
              have hOld := hValJH.val.2 jj (by omega)
              rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt,
                Option.getD_some] at hOld
    ftactic =>
    have hJEq : j.toNat = dMax := by
      rw [hDMax, vkAlg_bv64_ofNat_toNat (by omega)] at *; omega
    exact hOk _ j stJ sampJ mlJ hWfJ hExtJ hSLenJ (fun jj kk hjj hkk h =>
      hSInJ jj kk hjj (if hE : kk = runBv.toNat then Or.inr ⟨hE, by omega⟩
        else Or.inl (by omega)) h) hValJH.val.1 (fun jj hjj => hValJH.val.2 jj (by omega))
      hmJH.val

/-! ## 2. `brep_vkalg_poly2_vsf_sample_wp` -/

private theorem vk_vs_call_eval_sgn_chk {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hEvalS : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr lcPtr uPtr lcsPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {lcv : VkAlgPoly1Model} {uq : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : Ty.bool = Ty.bool}
    (hWf : st.Wf) (hLcIn : ∀ n ∈ lcv.coeffs, VkAlgNumInArena st n)
    (hUN : VkAlgNumInArena st uq.num) (hUD : VkAlgNumInArena st uq.den)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 lcsPtr 0#64 ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgPoly1RoAt lcPtr lcv mR ∧ VkAlgRatRoAt uPtr uq mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 lcsPtr 0#64 ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (lcsV : BitVec 64) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 lcsPtr lcsV ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_eval_rat_sgn"
      (Arg.var arenaPtr, Arg.var lcPtr, Arg.var uPtr, Arg.var lcsPtr, ())
      fun rc => eSChkRc (hc := hc) rc.fst (kOk rc)) m := by
  by_cases hNull : arenaPtr = 0#64 ∨ lcPtr = 0#64 ∨ uPtr = 0#64 ∨ lcsPtr = 0#64
  · apply wp_call_of_spec; apply hEvalS
    dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
    left; refine ⟨hNull, ?_⟩
    sym => fsteps_nogrp; ftactic =>
    exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · have hAP : arenaPtr ≠ 0#64 := fun h => hNull (Or.inl h)
    have hL : lcPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inl h))
    have hU : uPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inl h)))
    have hO : lcsPtr ≠ 0#64 := fun h => hNull (Or.inr (Or.inr (Or.inr h)))
    apply wp_call_of_spec; apply hEvalS
    dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
    right; refine ⟨hAP, hL, hU, hO, limbsPtr, tmpPtr, st, lcv, uq, 0#64, R,
      hLcIn, hUN, hUD, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    have hRcOk := vkAlg_statusOk_of_1356 hRc
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRcOk hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        have hEq1 : rc = 1#64 := by assumption
        obtain ⟨_, _, hm'⟩ := h1Ok hEq1
        subst hEq1; exact hOk st' _ m' hWf' hExt' hm'

private abbrev VkSampleState2 (arenaPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr
    ratsPtr : BitVec 64) (base1 : Nat) (st : VkAlgArenaState)
    (samp : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
  VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
  VkAlgWordSlots numsPtr (4 * 264) ⋆
  VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆
  VkAlgWordSlots polysPtr (4 * 8) ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
    (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
    (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
  VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ VkAlgNumSlot (ratsPtr + 64#64) ⋆
  VkAlgNumAt (ratsPtr + 96#64) ⟨base1, 1, 0, 0⟩ ⋆ Eq mR

private def VkVsColOk (fP : VkAlgPoly2) (dMax x0 k : Nat)
    (limbs : List Nat) (samp : List VkAlgNumModel) : Prop :=
  let uM : CReal := CReal.ofRat (((x0 + k : Nat) : Int) : Rat)
  let sPoly : List Int := (List.range dMax).map fun j =>
    vkAlgNumVal limbs (samp.getD (j * 13 + k) default)
  vkAlgEvalPoly1Real (vkAlgPoly2LcV fP) uM ≠ (0 : CReal) ∧
  vkAlgNumVal limbs (samp.getD ((dMax - 1) * 13 + k) default) =
    vkAlgEvalPoly1Int (vkAlgPoly2LcV fP) ((x0 + k : Nat) : Int) ∧
  (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) ↔
    vkAlgEvalPoly2Real fP uM v = (0 : CReal)) ∧
  (∀ v : CReal, vkAlgEvalPoly1Real sPoly v = (0 : CReal) →
    vkAlgEvalPoly1Real (vkAlgPoly1Deriv sPoly) v ≠ (0 : CReal))

private theorem vk_vs_colOk_congr {fP : VkAlgPoly2} {dMax x0 k : Nat}
    {l1 l2 : List Nat} {s1 s2 : List VkAlgNumModel} (hd : 2 ≤ dMax)
    (heq : ∀ j, j < dMax →
      vkAlgNumVal l2 (s2.getD (j * 13 + k) default) =
      vkAlgNumVal l1 (s1.getD (j * 13 + k) default))
    (h : VkVsColOk fP dMax x0 k l1 s1) : VkVsColOk fP dMax x0 k l2 s2 := by
  have hmap : (List.range dMax).map (fun j => vkAlgNumVal l2 (s2.getD (j * 13 + k) default)) =
      (List.range dMax).map (fun j => vkAlgNumVal l1 (s1.getD (j * 13 + k) default)) :=
    List.map_congr_left fun j hj => heq j (List.mem_range.mp hj)
  unfold VkVsColOk at h ⊢
  dsimp only at h ⊢
  rw [hmap, heq (dMax - 1) (by omega)]
  exact h

private theorem vk_vs_deriv_scale (c : Int) (p : List Int) :
    vkAlgPoly1Eq (vkAlgPoly1Deriv (vkAlgPoly1Scale c p))
      (vkAlgPoly1Scale c (vkAlgPoly1Deriv p)) := by
  have haux : ∀ (idx : Nat) (l : List Int) (i : Nat),
      (vkAlgPoly1DerivAux idx (vkAlgPoly1Scale c l)).getD i 0 =
        c * (vkAlgPoly1DerivAux idx l).getD i 0 := by
    intro idx l; induction l generalizing idx with
    | nil => intro i; simp [vkAlgPoly1Scale, vkAlgPoly1DerivAux]
    | cons a rest ih =>
      intro i; cases i with
      | zero =>
        change ((idx : Int) * (c * a)) = c * ((idx : Int) * a)
        rw [← Int.mul_assoc, Int.mul_comm (idx : Int) c, Int.mul_assoc]
      | succ m =>
        change (vkAlgPoly1DerivAux (idx + 1) (vkAlgPoly1Scale c rest)).getD m 0 =
          c * (vkAlgPoly1DerivAux (idx + 1) rest).getD m 0
        exact ih (idx + 1) m
  rw [vkAlgPoly1Eq_iff_getD]; intro i
  cases p with
  | nil => simp [vkAlgPoly1Scale, vkAlgPoly1Deriv]
  | cons a rest =>
    change (vkAlgPoly1Norm (vkAlgPoly1DerivAux 1 (vkAlgPoly1Scale c rest))).getD i 0 =
      (vkAlgPoly1Scale c (vkAlgPoly1Norm (vkAlgPoly1DerivAux 1 rest))).getD i 0
    rw [vkAlgPoly1Norm_getD, vkAlgPoly1Scale_getD, vkAlgPoly1Norm_getD]
    exact haux 1 rest i

private theorem vk_vs_colOk_of_step {st0 st4 stA st6 : VkAlgArenaState}
    {lu lv su dMax x0 k : Nat} {grid pvCs sfvCs samp6 : List VkAlgNumModel} {qVal : Int}
    (hLuPos : 0 < lu) (hLvPos : 0 < lv) (hDLo : 2 ≤ dMax)
    (hPvLen : pvCs.length = lv) (hSfvLen : sfvCs.length = dMax)
    (hPvEq : pvCs.map (vkAlgNumVal st4.limbs) =
      vkAlgPoly1Norm (vkAlgPoly2EvalURat (vkAlgGridToPoly2 st0.limbs lu lv su grid)
        (lu - 1) ((x0 + k : Nat) : Int) 1))
    (hPvTop : vkAlgNumVal st4.limbs (pvCs[lv - 1]'(by omega)) ≠ 0)
    (hSqf : vkAlgPoly1IsSquarefreeOf (pvCs.map (vkAlgNumVal st4.limbs))
      (sfvCs.map (vkAlgNumVal stA.limbs)))
    (hDiv : qVal * vkAlgNumVal stA.limbs (sfvCs[dMax - 1]'(by omega)) =
      vkAlgNumVal st4.limbs (pvCs[lv - 1]'(by omega)))
    (hSamp : ∀ j, j < dMax →
      vkAlgNumVal st6.limbs (samp6.getD (j * 13 + k) default) =
        vkAlgNumVal stA.limbs (sfvCs.getD j default) * qVal) :
    VkVsColOk (vkAlgGridToPoly2 st0.limbs lu lv su grid) dMax x0 k st6.limbs samp6 := by
  let fP := vkAlgGridToPoly2 st0.limbs lu lv su grid
  let z : Int := ((x0 + k : Nat) : Int)
  let uM : CReal := CReal.ofRat (z : Rat)
  let pvVals := pvCs.map (vkAlgNumVal st4.limbs)
  let sfvVals := sfvCs.map (vkAlgNumVal stA.limbs)
  have hRowLen : ∀ row ∈ fP, row.length ≤ (lu - 1) + 1 := by
    intro row hrow
    unfold fP vkAlgGridToPoly2 at hrow
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrow
    simp; omega
  have hFLen : fP.length = lv := vkAlgGridToPoly2_length ..
  have hLcRow : fP.getLastD [] = fP.getD (lv - 1) [] := by
    have hne : fP ≠ [] := fun h => by rw [h] at hFLen; simp at hFLen; omega
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 1; omega
  have hTopEq : vkAlgNumVal st4.limbs (pvCs[lv - 1]'(by omega)) =
      vkAlgEvalPoly1Int (vkAlgPoly2LcV fP) z := by
    have h1 : pvVals.getD (lv - 1) 0 = vkAlgNumVal st4.limbs (pvCs[lv - 1]'(by omega)) := by
      dsimp only [pvVals]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hPvLen]; omega),
        Option.getD_some, List.getElem_map]
    rw [← h1]
    have h2 : pvVals.getD (lv - 1) 0 = (vkAlgPoly2EvalURat fP (lu - 1) z 1).getD (lv - 1) 0 := by
      dsimp only [pvVals]; rw [hPvEq, vkAlgPoly1Norm_getD]
    rw [h2, vkAlgPoly2EvalURat_den_one fP (lu - 1) z hRowLen (lv - 1)]
    unfold vkAlgPoly2LcV
    rw [hLcRow, vkAlgPoly1Eq_evalInt (vkAlgPoly1Norm_idemp _)]
  have hLcNe : vkAlgEvalPoly1Real (vkAlgPoly2LcV fP) uM ≠ (0 : CReal) := by
    rw [vkAlgEvalPoly1Real_ofInt, ← hTopEq]; exact vkAlg_ofInt_ne_zero hPvTop
  have hQNe : qVal ≠ 0 := by
    intro h0; rw [h0, Int.zero_mul] at hDiv; exact hPvTop hDiv.symm
  have hQNeR : CReal.ofRat (qVal : Rat) ≠ (0 : CReal) := vkAlg_ofInt_ne_zero hQNe
  have hTopSamp : vkAlgNumVal st6.limbs (samp6.getD ((dMax - 1) * 13 + k) default) =
      vkAlgEvalPoly1Int (vkAlgPoly2LcV fP) z := by
    rw [hSamp (dMax - 1) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : dMax - 1 < sfvCs.length), Option.getD_some,
      Int.mul_comm, hDiv, hTopEq]
  have hSPolyEq : (List.range dMax).map (fun j =>
      vkAlgNumVal st6.limbs (samp6.getD (j * 13 + k) default)) = vkAlgPoly1Scale qVal sfvVals := by
    apply List.ext_getElem (by simp [vkAlgPoly1Scale, sfvVals, hSfvLen])
    intro j hj1 hj2
    simp only [List.length_map, List.length_range] at hj1
    simp only [vkAlgPoly1Scale, sfvVals, List.getElem_map, List.getElem_range]
    rw [hSamp j hj1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j < sfvCs.length), Option.getD_some, Int.mul_comm]
  have hPow1 : ∀ n, vkAlgRealPow (CReal.ofRat ((1 : Int) : Rat)) n = (1 : CReal) := by
    intro n; induction n with
    | zero => rfl
    | succ m ih => simp only [vkAlgRealPow, ih, CReal.mul_one]; rfl
  have hRat1 : vkAlgRatToReal ⟨z, 1⟩ = uM := by
    unfold vkAlgRatToReal
    change CReal.ofRat (z : Rat) / (1 : CReal) = uM
    rw [CReal.div_eq_mul_inv, vkAlg_inv_one, CReal.mul_one]
  have hPvEval : ∀ v : CReal, vkAlgEvalPoly1Real pvVals v = vkAlgEvalPoly2Real fP uM v := by
    intro v
    dsimp only [pvVals]
    have hV : VkAlgRat.Valid ⟨z, 1⟩ := by unfold VkAlgRat.Valid; dsimp; omega
    rw [hPvEq, vkAlgEvalPoly1Real_norm,
      vkAlgPoly2EvalURat_exact fP (lu - 1) ⟨z, 1⟩ hV hRowLen v,
      hPow1, CReal.one_mul, hRat1]
  have hSfvNe : sfvVals ≠ [] := by
    intro h0; have := congrArg List.length h0; simp [sfvVals, hSfvLen] at this; omega
  unfold VkVsColOk; dsimp only
  refine ⟨hLcNe, hTopSamp, fun v => ?_, fun v hv0 => ?_⟩
  · rw [hSPolyEq, vkAlgEvalPoly1Real_scale]
    constructor
    · intro h0
      have hs0 := (CReal.mul_eq_zero_iff.mp h0).resolve_left hQNeR
      rw [← hPvEval v]; exact (hSqf.2.2.2.1 v).mp hs0
    · intro hf0
      rw [← hPvEval v] at hf0
      rw [(hSqf.2.2.2.1 v).mpr hf0, CReal.mul_zero]
  · rw [hSPolyEq, vkAlgEvalPoly1Real_scale] at hv0
    have hs0 := (CReal.mul_eq_zero_iff.mp hv0).resolve_left hQNeR
    have hdsNe := hSqf.2.2.2.2 hSfvNe v hs0
    rw [hSPolyEq, vkAlgPoly1Eq_evalReal (vk_vs_deriv_scale qVal sfvVals) v,
      vkAlgEvalPoly1Real_scale]
    intro h0
    exact (CReal.mul_eq_zero_iff.mp h0).elim hQNeR hdsNe

private theorem vk_vs_loop2_ok_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr fPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr
     degHBv dMaxBv x0Bv runBv mBv rcIn okPt : BitVec 64}
    {lu lv su base1 pvPad : Nat} {st0 stL st2 st4 stA : VkAlgArenaState}
    {grid pvCs samp2 : List VkAlgNumModel} {mR mPv mA : Mem 64}
    {jLoop : Cont [i64, i64, i64]} {hc1 hc2 hc3 hc4 hc5 : Ty.bool = Ty.bool}
    (hDegLe : degHBv.toNat ≤ 12) (hLvPos : 0 < lv) (hLv13 : lv ≤ 13)
    (hDLo : 2 ≤ dMaxBv.toNat) (hDHi : dMaxBv.toNat ≤ 13)
    (hRunLeD : runBv.toNat ≤ degHBv.toNat) (hMLt256 : mBv.toNat < 256)
    (hX0Inv : 0 < runBv.toNat → x0Bv.toNat < 256 ∧ x0Bv.toNat + runBv.toNat = mBv.toNat)
    (hWf2 : st2.Wf) (hWf4 : st4.Wf) (hWfA : stA.Wf)
    (hExt2A : st2.Extends stA) (hExt4A : st4.Extends stA) (hExtLA : stL.Extends stA)
    (hSLen2 : samp2.length = 169)
    (hSIn2 : ∀ jj kk, jj < dMaxBv.toNat → kk < runBv.toNat →
      ∀ h : jj * 13 + kk < samp2.length, VkAlgNumInArena st2 (samp2[jj * 13 + kk]'h))
    (hCols2 : VkAlgHide (0 < lu → ∀ kk, kk < runBv.toNat →
      VkVsColOk (vkAlgGridToPoly2 st0.limbs lu lv su grid) dMaxBv.toNat x0Bv.toNat kk
        st2.limbs samp2))
    (hPvEq : VkAlgHide (0 < lu → pvCs.map (vkAlgNumVal st4.limbs) =
      vkAlgPoly1Norm (vkAlgPoly2EvalURat (vkAlgGridToPoly2 st0.limbs lu lv su grid)
        (lu - 1) (mBv.toNat : Int) 1)))
    (hFRoR : VkAlgPoly2RoAt fPtr lu lv su grid mR)
    (hPvM4 : VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19))
      (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 st4 pvCs mPv)
    (hPvIn4 : ∀ x ∈ pvCs, VkAlgNumInArena st4 x)
    (hPvRo4 : VkAlgPoly1RoAt (polysPtr + BitVec.ofNat 64 (32 * 19)) ⟨pvCs, 33, pvPad⟩ mPv)
    (hOk1 : okPt = 1#64 → pvCs.length = lv ∧ ∃ sfvCs : List VkAlgNumModel,
      sfvCs.length = dMaxBv.toNat ∧
      VkAlgHide (vkAlgPoly1IsSquarefreeOf (pvCs.map (vkAlgNumVal st4.limbs))
        (sfvCs.map (vkAlgNumVal stA.limbs))) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆
       VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp2 ⋆
       VkAlgWordSlots polysPtr (4 * 8) ⋆ Eq mPv ⋆
       VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 stA sfvCs ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ VkAlgNumSlot (ratsPtr + 64#64) ⋆
       VkAlgNumAt (ratsPtr + 96#64) ⟨base1, 1, 0, 0⟩ ⋆ Eq mR) mA)
    (hOk0 : okPt ≠ 1#64 →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆
       VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp2 ⋆
       VkAlgWordSlots polysPtr (4 * 8) ⋆ Eq mPv ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ VkAlgNumSlot (ratsPtr + 64#64) ⋆
       VkAlgNumAt (ratsPtr + 96#64) ⟨base1, 1, 0, 0⟩ ⋆ Eq mR) mA)
    (hErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {sampE : List VkAlgNumModel} {mE : Mem 64},
      vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → stL.Extends stE → sampE.length = 169 →
      VkSampleState2 arenaPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr base1 stE sampE
        mR mE → Q (rcE, ()) mE)
    (hNext : ∀ (x0N runN : BitVec 64) (stB : VkAlgArenaState) (sampB : List VkAlgNumModel)
      (mB : Mem 64), runN.toNat ≤ degHBv.toNat + 1 →
      (0 < runN.toNat → x0N.toNat < 256 ∧ x0N.toNat + runN.toNat = mBv.toNat + 1) →
      stB.Wf → stL.Extends stB → sampB.length = 169 →
      (∀ jj kk, jj < dMaxBv.toNat → kk < runN.toNat → ∀ h : jj * 13 + kk < sampB.length,
        VkAlgNumInArena stB (sampB[jj * 13 + kk]'h)) →
      VkAlgHide (0 < lu → ∀ kk, kk < runN.toNat →
        VkVsColOk (vkAlgGridToPoly2 st0.limbs lu lv su grid) dMaxBv.toNat x0N.toNat kk
          stB.limbs sampB) →
      VkSampleState2 arenaPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr base1 stB sampB
        mR mB → jLoop (x0N, runN, mBv + 1, ()) mB) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64]])
        (fun _ => Blocks.cons (fun p =>
          eSAdd (Arg.var mBv) (Arg.imm 1) fun m1 =>
          Expr.jump jLoop (Arg.var p.fst, Arg.var p.snd.fst, Arg.var m1, ())) Blocks.nil)
        (fun Jrn =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc1) (Arg.var okPt) (Arg.imm 1)) fun c1 =>
          Expr.jnz (Arg.var c1.fst)
            (Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun px0 =>
                Expr.load i64 (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19))) fun pvc =>
                eSAdd (Arg.var fPtr) (Arg.imm 16) fun pf16 =>
                Expr.load i64 (Arg.var pf16) fun flv =>
                Expr.let_ (op2 (OpCode.sub i64) (Arg.var flv) (Arg.imm 1)) fun lv1 =>
                eSIdx32 (Arg.var pvc) (Arg.var lv1.fst) fun pPvTop =>
                Expr.load i64 (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) fun sfvc =>
                Expr.let_ (op2 (OpCode.sub i64) (Arg.var dMaxBv) (Arg.imm 1)) fun dm1 =>
                eSIdx32 (Arg.var sfvc) (Arg.var dm1.fst) fun pSfvTop =>
                eSSext 12 fun p12 =>
                eSIdx32 (Arg.var tmpPtr) (Arg.var p12) fun pT12 =>
                Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_div_exact"
                  (Arg.var arenaPtr, Arg.var pPvTop, Arg.var pSfvTop, Arg.var pT12, ()) fun rc =>
                eSChkRc (hc := hc3) rc.fst
                  (Expr.group (sig := [[i64, i64]])
                    (fun Jm => Blocks.cons (fun pj =>
                      Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc4) (Arg.var pj.snd.fst)
                        (Arg.var dMaxBv)) fun cj => Expr.jnz (Arg.var cj.fst)
                        (Expr.load i64 (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) fun sc =>
                         eSIdx32 (Arg.var sc) (Arg.var pj.snd.fst) fun pSrc =>
                         eSSext 12 fun p12b =>
                         eSIdx32 (Arg.var tmpPtr) (Arg.var p12b) fun pT12b =>
                         Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.snd.fst) (Arg.imm 13))
                           fun jm =>
                         eSAdd (Arg.var jm.fst) (Arg.var runBv) fun idx =>
                         eSIdx32 (Arg.var (numsPtr + BitVec.ofNat 64 (32 * 1541))) (Arg.var idx)
                           fun pDst =>
                         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_mul"
                           (Arg.var arenaPtr, Arg.var pSrc, Arg.var pT12b, Arg.var pDst, ())
                           fun rc2 => eSChkRc (hc := hc5) rc2.fst
                           (eSAdd (Arg.var pj.snd.fst) (Arg.imm 1) fun j1 =>
                            Expr.jump Jm.fst (Arg.var rc2.fst, Arg.var j1, ())))
                        (eSAdd (Arg.var runBv) (Arg.imm 1) fun r1 =>
                         Expr.jump Jrn.fst (Arg.var px0.fst, Arg.var r1, Arg.var pj.fst, ())))
                      Blocks.nil)
                    (fun Jm => Expr.jump Jm.fst (Arg.var rc.fst, Arg.imm 0, ())))) Blocks.nil)
              (fun Jx0 =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var runBv) (Arg.imm 0))
                  fun cr0 => Expr.jnz (Arg.var cr0.fst)
                  (Expr.jump Jx0.fst (Arg.var mBv, ())) (Expr.jump Jx0.fst (Arg.var x0Bv, ()))))
            (Expr.jump Jrn.fst (Arg.var x0Bv, Arg.imm 0, Arg.var rcIn, ())))) mA := by
  have hDMaxEq : dMaxBv = BitVec.ofNat 64 dMaxBv.toNat :=
    BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
  apply wp_join_group (ts := [i64, i64, i64]) (P := fun (x0N, runN, _, ()) mB =>
    runN.toNat ≤ degHBv.toNat + 1 ∧
    (0 < runN.toNat → x0N.toNat < 256 ∧ x0N.toNat + runN.toNat = mBv.toNat + 1) ∧
    ∃ (stB : VkAlgArenaState) (sampB : List VkAlgNumModel),
      stB.Wf ∧ stL.Extends stB ∧ sampB.length = 169 ∧
      (∀ jj kk, jj < dMaxBv.toNat → kk < runN.toNat →
        ∀ h : jj * 13 + kk < sampB.length, VkAlgNumInArena stB (sampB[jj * 13 + kk]'h)) ∧
      VkAlgHide (0 < lu → ∀ kk, kk < runN.toNat →
        VkVsColOk (vkAlgGridToPoly2 st0.limbs lu lv su grid) dMaxBv.toNat x0N.toNat kk
          stB.limbs sampB) ∧
      VkSampleState2 arenaPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr base1 stB sampB
        mR mB)
  · rintro _Jrn ⟨x0N, runN, _, ⟨⟩⟩ mB
      ⟨hRNLe, hX0N, stB, sampB, hWfB, hExtLB, hSLB, hSInB, hColsB, hmB⟩
    have hmBH : VkAlgHide _ := ⟨hmB⟩; clear hmB
    sym => fsteps_nogrp; ftactic =>
    exact hNext x0N runN stB sampB mB hRNLe hX0N hWfB hExtLB hSLB hSInB hColsB hmBH.val
  intro Jrn hJrn
  sym =>
    fsteps_nogrp
    · ftactic =>
      obtain ⟨hPvEqLv, sfvCs, hSfvEqD, hSqfH, hmA1⟩ := hOk1 (by assumption)
      obtain ⟨mSfv, sfvPad, hSfvMA, hSfvInA, hSfvRoA, hmAFr⟩ := vk_vs_poly1_freeze
        (fperm% hmA1 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33
          stA sfvCs ⋆ _) mA)
      have hmAFrH : VkAlgHide _ := ⟨hmAFr⟩; clear hmA1 hmAFr
      apply wp_join_group (ts := [i64]) (P := fun (x0N, ()) mX =>
        mA = mX ∧ x0N.toNat < 256 ∧ x0N.toNat + runBv.toNat = mBv.toNat ∧
        (0 < runBv.toNat → x0N = x0Bv))
      · rintro _Jx0 ⟨x0N, ⟨⟩⟩ _ ⟨rfl, hX0NLt, hX0Sum, hX0EqPrev⟩
        have hPvRoA := vkAlgPoly1RoAt_lift (fperm% hmAFrH.val : (_ ⋆ Eq mPv) mA) hPvRo4
        rcases hPvRoA with ⟨pvCA, _, _, _, hLdPvCA, _, _, _, _⟩
        have hFRoA := vkAlgPoly2RoAt_lift (fperm% hmAFrH.val : (_ ⋆ Eq mR) mA) hFRoR
        rcases hFRoA with ⟨_, _, _, _, _, _, _, hLdFLvA, _, _⟩
        have hSfvRoAL := vkAlgPoly1RoAt_lift (fperm% hmAFrH.val : (_ ⋆ Eq mSfv) mA) hSfvRoA
        rcases hSfvRoAL with ⟨sfvCA, _, _, _, hLdSfvCA, _, _, _, _⟩
        have hLvSub1 : (BitVec.ofNat 64 lv - 1).toNat = lv - 1 := by
          change (BitVec.ofNat 64 lv - 1#64).toNat = _
          rw [vkAlg_bv64_sub1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
            vkAlg_bv64_ofNat_toNat (by omega)]
        have hDSub1 : (dMaxBv - 1).toNat = dMaxBv.toNat - 1 := by
          change (dMaxBv - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat (by omega)
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdPvCA; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdFLvA; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdSfvCA; sym => fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [vkAlg_bv64_idx32_k (k := 12#64) (c := 384#64)]
        have hPvTopIn := (vkAlgNumInArena_extends hWf4 hWfA hExt4A
          (hPvIn4 _ (List.getElem_mem (by omega : lv - 1 < pvCs.length)))).1
        have hSfvTopIn := hSfvInA _ (List.getElem_mem (by omega : dMaxBv.toNat - 1 < sfvCs.length))
        apply vk_vs_call_bi_div_chk hDiv (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (outPtr := tmpPtr + 384#64) (a := pvCs[lv - 1]'(by omega))
          (b := sfvCs[dMaxBv.toNat - 1]'(by omega)) hPvTopIn hSfvTopIn (fperm% hmAFrH.val)
          (fun mF hmF => by
            have hPF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo4
            rcases hPF with ⟨pvCF, _, _, _, hLdPF, _, _, _, hArrPF⟩
            have hSF := vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mSfv) mF) hSfvRoA
            rcases hSF with ⟨sfvCF, _, _, _, hLdSF, _, _, _, hArrSF⟩
            have hPEq : pvCF = pvCA := by
              rcases hPvRo4 with ⟨p0, _, _, _, l0, _⟩
              have h1 := loadVal_frame (fperm% hmAFrH.val : (Eq mPv ⋆ _) mA) l0
              have h2 := loadVal_frame (fperm% hmF : (Eq mPv ⋆ _) mF) l0
              exact (Option.some.inj (hLdPF.symm.trans h2)).trans
                (Option.some.inj (hLdPvCA.symm.trans h1)).symm
            have hSEq : sfvCF = sfvCA := by
              rcases hSfvRoA with ⟨s0, _, _, _, l0, _⟩
              have h1 := loadVal_frame (fperm% hmAFrH.val : (Eq mSfv ⋆ _) mA) l0
              have h2 := loadVal_frame (fperm% hmF : (Eq mSfv ⋆ _) mF) l0
              exact (Option.some.inj (hLdSF.symm.trans h2)).trans
                (Option.some.inj (hLdSfvCA.symm.trans h1)).symm
            refine ⟨?_, ?_⟩
            · rw [← hPEq, vkAlg_bv64_mul32, hLvSub1]; exact hArrPF.2 (lv - 1) (by dsimp only; omega)
            · rw [← hSEq, vkAlg_bv64_mul32, hDSub1]
              exact hArrSF.2 (dMaxBv.toNat - 1) (by dsimp only; omega))
          (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
            have hUnP := vkAlg_sep_eq_to_pred hPvM4 (fperm% hmE : (_ ⋆ Eq mPv) mE)
            have hUnS := vkAlg_sep_eq_to_pred hSfvMA (fperm% hUnP : (_ ⋆ Eq mSfv) mE)
            have hSlP := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnS :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st4 pvCs ⋆ _) mE)
            have hSlS := vkAlgPoly1BufAt_to_slot_sep (fperm% hSlP :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 stA sfvCs ⋆ _) mE)
            exact hErr hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtLA hExtE) hSLen2 (fperm% hSlS))
        intro st5 q m5 hWf5 hExtA5 hQIn5 hDivEq hm5
        have hExtL5 := vkAlgArenaExtends_trans hExtLA hExtA5
        have hSfvIn5 := (vkAlgListNumInArena_extends hWfA hWf5 hExtA5 hSfvInA).1
        have hSIn5 : ∀ jj kk, jj < dMaxBv.toNat → kk < runBv.toNat →
            ∀ h : jj * 13 + kk < samp2.length, VkAlgNumInArena st5 (samp2[jj * 13 + kk]'h) :=
          fun jj kk hjj hkk h =>
            (vkAlgNumInArena_extends hWf2 hWf5 (vkAlgArenaExtends_trans hExt2A hExtA5)
              (hSIn2 jj kk hjj hkk h)).1
        apply vk_vs_mul_samp_loop_wp hMul (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (sfvPtr := polysPtr + BitVec.ofNat 64 (32 * 20))
          (sampPtr := numsPtr + BitVec.ofNat 64 (32 * 1541)) (dMax := dMaxBv.toNat)
          (degH := degHBv.toNat) hWf5 hDMaxEq hDHi hDegLe hRunLeD hSfvEqD hSLen2 hQIn5 hSfvIn5
          hSfvRoA hSIn5 (fperm% hm5)
          (fun stE sampE mE hWfE hExtE hSLE hmE => by
            have hSlQ := vkAlgNumAt_to_slot_sep (fperm% hmE :
              (VkAlgNumAt (tmpPtr + 384#64) q ⋆ _) mE)
            have hUnP := vkAlg_sep_eq_to_pred hPvM4 (fperm% hSlQ : (_ ⋆ Eq mPv) mE)
            have hUnS := vkAlg_sep_eq_to_pred hSfvMA (fperm% hUnP : (_ ⋆ Eq mSfv) mE)
            have hSlP := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnS :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st4 pvCs ⋆ _) mE)
            have hSlS := vkAlgPoly1BufAt_to_slot_sep (fperm% hSlP :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 stA sfvCs ⋆ _) mE)
            exact hErr vkAlg_statusOk_5 (by decide) hWfE (vkAlgArenaExtends_trans hExtL5 hExtE)
              hSLE (fperm% hSlS))
        intro _rcE _jE st6 samp6 m6 hWf6 hExt56 hSL6 hSIn6 hOldS6 hNewS6 hm6
        have hSlQ := vkAlgNumAt_to_slot_sep (fperm% hm6 :
          (VkAlgNumAt (tmpPtr + 384#64) q ⋆ _) m6)
        have hUnP := vkAlg_sep_eq_to_pred hPvM4 (fperm% hSlQ : (_ ⋆ Eq mPv) m6)
        have hUnS := vkAlg_sep_eq_to_pred hSfvMA (fperm% hUnP : (_ ⋆ Eq mSfv) m6)
        have hSlP := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnS :
          (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st4 pvCs ⋆ _) m6)
        have hSlS := vkAlgPoly1BufAt_to_slot_sep (fperm% hSlP :
          (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 stA sfvCs ⋆ _) m6)
        have hSlSH : VkAlgHide _ := ⟨hSlS⟩; clear hm6 hSlQ hUnP hUnS hSlP hSlS
        have hRun1 : (runBv + 1).toNat = runBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
        have hCols6 : VkAlgHide (0 < lu → ∀ kk, kk < (runBv + 1).toNat →
            VkVsColOk (vkAlgGridToPoly2 st0.limbs lu lv su grid) dMaxBv.toNat x0N.toNat kk
              st6.limbs samp6) := ⟨fun hLu kk hkk => by
          rw [hRun1] at hkk
          by_cases hCur : kk = runBv.toNat
          · subst hCur
            have hPvTopLen : 0 < (pvCs[lv - 1]'(by omega)).len := by
              have h := hPvM4.2.2.2.1 (by omega); simp only [hPvEqLv] at h; exact h
            have hPvTopNe : vkAlgNumVal st4.limbs (pvCs[lv - 1]'(by omega)) ≠ 0 := fun h0 => by
              have hInT := hPvIn4 _ (List.getElem_mem (by omega : lv - 1 < pvCs.length))
              have hL0 := (vkAlgNumVal_eq_zero_iff hInT.2).mp h0; omega
            have hPvTopExt := (vkAlgNumInArena_extends hWf4 hWfA hExt4A
              (hPvIn4 _ (List.getElem_mem (by omega : lv - 1 < pvCs.length)))).2
            rw [hPvTopExt] at hDivEq
            have hPvEqX : pvCs.map (vkAlgNumVal st4.limbs) =
                vkAlgPoly1Norm (vkAlgPoly2EvalURat (vkAlgGridToPoly2 st0.limbs lu lv su grid)
                  (lu - 1) ((x0N.toNat + runBv.toNat : Nat) : Int) 1) := by
              rw [hX0Sum]; exact hPvEq.val hLu
            refine vk_vs_colOk_of_step hLu hLvPos hDLo hPvEqLv hSfvEqD hPvEqX hPvTopNe hSqfH.val
              hDivEq (fun jj hjj => ?_)
            rw [hNewS6 jj hjj, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : jj < sfvCs.length), Option.getD_some]
            have hSfvExt := (vkAlgNumInArena_extends hWfA hWf5 hExtA5
              (hSfvInA _ (List.getElem_mem (by omega : jj < sfvCs.length)))).2
            rw [hSfvExt]
          · have hkkLt : kk < runBv.toNat := by omega
            have hX0Eq := hX0EqPrev (by omega)
            subst hX0Eq
            have hExt26 := vkAlgArenaExtends_trans hExt2A (vkAlgArenaExtends_trans hExtA5 hExt56)
            apply vk_vs_colOk_congr hDLo (fun jj hjj => ?_) (hCols2.val hLu kk hkkLt)
            rw [hOldS6 jj kk hjj hkkLt]
            have hLt2 : jj * 13 + kk < samp2.length := by rw [hSLen2]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt2, Option.getD_some]
            exact (vkAlgNumInArena_extends hWf2 hWf6 hExt26 (hSIn2 jj kk hjj hkkLt hLt2)).2⟩
        sym => fsteps_nogrp; ftactic =>
        exact ⟨by rw [hRun1]; omega, fun _ => ⟨hX0NLt, by rw [hRun1]; omega⟩, st6, samp6, hWf6,
          vkAlgArenaExtends_trans hExtL5 hExt56, hSL6,
          fun jj kk hjj hkk h => hSIn6 jj kk hjj (by rw [hRun1] at hkk; exact hkk) h,
          hCols6, fperm% hSlSH.val⟩
      intro Jx0 hJx0
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hR0 : runBv = 0 := by assumption
          exact ⟨rfl, hMLt256, by rw [hR0]; simp, fun h => by rw [hR0] at h; simp at h⟩
        · ftactic =>
          have hRPos : 0 < runBv.toNat := by
            have hNe : runBv ≠ 0 := by assumption
            exact Nat.pos_of_ne_zero (fun h0 => hNe (BitVec.eq_of_toNat_eq (by simpa using h0)))
          have ⟨h1, h2⟩ := hX0Inv hRPos
          exact ⟨rfl, h1, h2, fun _ => rfl⟩
    · ftactic =>
      have hmA0 := hOk0 (by assumption)
      have hUnP := vkAlg_sep_eq_to_pred hPvM4 (fperm% hmA0 : (_ ⋆ Eq mPv) mA)
      have hSlP := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnP :
        (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st4 pvCs ⋆ _) mA)
      exact ⟨Nat.zero_le _, fun h0 => by simp at h0, stA, samp2, hWfA, hExtLA, hSLen2,
        fun _ _ _ h0 => by simp at h0, ⟨fun _ _ h0 => by simp at h0⟩, fperm% hSlP⟩

private theorem vk_vs_loop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    (hSqf : Γ.Has "brep_vkalg_poly1_squarefree" brepVkAlgPoly1SquarefreeSpec)
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    {arenaPtr fPtr scrPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr
     degHBv dMaxBv : BitVec 64}
    {nCap pCap bCap rCap lu lv su : Nat} {st st1 stL : VkAlgArenaState}
    {grid samp0 : List VkAlgNumModel} {R : Mem 64 → Prop} {mR ml1 : Mem 64}
    {hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc10 hc11 hc12 hc13 hc14 hc15 : Ty.bool = Ty.bool}
    (hDegLe : degHBv.toNat ≤ 12) (hLvPos : 0 < lv) (hDLo : 2 ≤ dMaxBv.toNat)
    (hDHi : dMaxBv.toNat ≤ 13) (hWf : st.Wf) (hWf1 : st1.Wf) (hWfL : stL.Wf)
    (hExt01 : st.Extends st1) (hExtL : st1.Extends stL) (hB1Lt : st.len < st1.len)
    (hDenIn1 : VkAlgNumInArena st1 ⟨st.len, 1, 0, 0⟩)
    (hDenVal1 : vkAlgNumVal st1.limbs ⟨st.len, 1, 0, 0⟩ = 1)
    (hGridIn : VkAlgPoly2GridInArena st lu lv su grid) (hSamp0Len : samp0.length = 169)
    (hRm : R mR) (hFRoR : VkAlgPoly2RoAt fPtr lu lv su grid mR)
    (hScrR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hmS0 : VkSampleState2 arenaPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr st.len stL
      samp0 mR ml1)
    (hErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {sampE : List VkAlgNumModel} {mE : Mem 64},
      vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → stL.Extends stE → sampE.length = 169 →
      VkSampleState2 arenaPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr st.len stE sampE
        mR mE → Q (rcE, ()) mE)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ (dMax x0 : Nat) (samp : List VkAlgNumModel) (hC hSu : BitVec 64),
        2 ≤ dMax ∧ dMax ≤ vkAlgMaxBivLen ∧ x0 < 256 ∧ samp.length = 169 ∧
        (∀ j k, j < dMax → k ≤ degHBv.toNat → ∀ h : j * 13 + k < samp.length,
          VkAlgNumInArena st' (samp[j * 13 + k]'h)) ∧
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
            vkAlgEvalPoly1Real (vkAlgPoly1Deriv sPoly) v ≠ (0 : CReal))) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgWordSlots numsPtr (4 * 264) ⋆
         VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
         VkAlgWordSlots polysPtr (4 * 8) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
         array64 (bivsPtr + 32#64) [hC, BitVec.ofNat 64 x0, BitVec.ofNat 64 dMax, hSu] ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
         VkAlgWordSlots numsPtr (4 * 264) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
         VkAlgWordSlots polysPtr (4 * 8) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
         VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
         VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R) m') → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64, i64]])
        (fun Js => Blocks.cons (fun p =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc15) (Arg.var p.snd.fst)
                (Arg.var degHBv)) fun cle => Expr.jnz (Arg.var cle.fst) (Expr.ret (Arg.imm 2, ()))
                (eSAdd (Arg.var scrPtr) (Arg.imm 32) fun ps32 =>
                 Expr.load i64 (Arg.var ps32) fun bv1 =>
                 eSSext 1 fun p1a =>
                 eSIdx32 (Arg.var bv1) (Arg.var p1a) fun pb1 =>
                 eSAdd (Arg.var pb1) (Arg.imm 16) fun pb16 =>
                 Expr.store (t := i64) (Arg.var dMaxBv) (Arg.var pb16)
                   (eSAdd (Arg.var scrPtr) (Arg.imm 32) fun ps32b =>
                    Expr.load i64 (Arg.var ps32b) fun bv2 =>
                    eSSext 1 fun p1b =>
                    eSIdx32 (Arg.var bv2) (Arg.var p1b) fun pb2 =>
                    eSAdd (Arg.var pb2) (Arg.imm 8) fun pb8 =>
                    Expr.store (t := i64) (Arg.var p.fst) (Arg.var pb8)
                      (Expr.ret (Arg.imm 1, ()))))) Blocks.nil)
            (fun Jex =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ule i64 Ty.bool hc1) (Arg.var p.snd.fst)
                (Arg.var degHBv)) fun c1 => Expr.jnz (Arg.var c1.fst)
                (Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc2) (Arg.var p.snd.snd.fst)
                  (Arg.imm 256)) fun c2 => Expr.jnz (Arg.var c2.fst)
                  (eSSetUmNum (hc1 := hc3) (hc2 := hc4) arenaPtr ratsPtr p.snd.snd.fst
                    (BitVec.ofNat 64 st.len)
                    (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                      "brep_vkalg_poly2_eval_u_rat"
                      (Arg.var arenaPtr, Arg.var fPtr, Arg.var (ratsPtr + 64#64),
                       Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)), Arg.var scrPtr, ())
                      fun rc1 => eSChkRc (hc := hc5) rc1.fst
                      (Expr.group (sig := [[i64, i64]])
                        (fun _ => Blocks.cons (fun pok =>
                          Expr.group (sig := [[i64, i64, i64]])
                            (fun _ => Blocks.cons (fun prn =>
                              eSAdd (Arg.var p.snd.snd.fst) (Arg.imm 1) fun m1 =>
                              Expr.jump Js.fst (Arg.var prn.fst, Arg.var prn.snd.fst,
                                Arg.var m1, ())) Blocks.nil)
                            (fun Jrn =>
                              Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc10)
                                (Arg.var pok.snd.fst) (Arg.imm 1)) fun cok =>
                              Expr.jnz (Arg.var cok.fst)
                                (Expr.group (sig := [[i64]])
                                  (fun _ => Blocks.cons (fun px0 =>
                                    Expr.load i64
                                      (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19))) fun pvc =>
                                    eSAdd (Arg.var fPtr) (Arg.imm 16) fun pf16 =>
                                    Expr.load i64 (Arg.var pf16) fun flv =>
                                    Expr.let_ (op2 (OpCode.sub i64) (Arg.var flv) (Arg.imm 1))
                                      fun lv1 =>
                                    eSIdx32 (Arg.var pvc) (Arg.var lv1.fst) fun pPvT =>
                                    Expr.load i64
                                      (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20))) fun sfvc =>
                                    Expr.let_ (op2 (OpCode.sub i64) (Arg.var dMaxBv) (Arg.imm 1))
                                      fun dm1 =>
                                    eSIdx32 (Arg.var sfvc) (Arg.var dm1.fst) fun pSfvT =>
                                    eSSext 12 fun p12 =>
                                    eSIdx32 (Arg.var tmpPtr) (Arg.var p12) fun pT12 =>
                                    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                      "brep_vkalg_bi_div_exact"
                                      (Arg.var arenaPtr, Arg.var pPvT, Arg.var pSfvT,
                                       Arg.var pT12, ()) fun rcD => eSChkRc (hc := hc12) rcD.fst
                                      (Expr.group (sig := [[i64, i64]])
                                        (fun Jm => Blocks.cons (fun pj =>
                                          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc13)
                                            (Arg.var pj.snd.fst) (Arg.var dMaxBv)) fun cj =>
                                          Expr.jnz (Arg.var cj.fst)
                                            (Expr.load i64 (Arg.var (polysPtr +
                                               BitVec.ofNat 64 (32 * 20))) fun sc =>
                                             eSIdx32 (Arg.var sc) (Arg.var pj.snd.fst) fun pSrc =>
                                             eSSext 12 fun p12b =>
                                             eSIdx32 (Arg.var tmpPtr) (Arg.var p12b)
                                               fun pT12b =>
                                             Expr.let_ (op2 (OpCode.mul i64) (Arg.var pj.snd.fst)
                                               (Arg.imm 13)) fun jm =>
                                             eSAdd (Arg.var jm.fst) (Arg.var p.snd.fst) fun idx =>
                                             eSIdx32 (Arg.var (numsPtr +
                                               BitVec.ofNat 64 (32 * 1541))) (Arg.var idx)
                                               fun pDst =>
                                             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                               "brep_vkalg_bi_mul"
                                               (Arg.var arenaPtr, Arg.var pSrc, Arg.var pT12b,
                                                Arg.var pDst, ()) fun rcM =>
                                             eSChkRc (hc := hc14) rcM.fst
                                               (eSAdd (Arg.var pj.snd.fst) (Arg.imm 1) fun j1 =>
                                                Expr.jump Jm.fst (Arg.var rcM.fst,
                                                  Arg.var j1, ())))
                                            (eSAdd (Arg.var p.snd.fst) (Arg.imm 1) fun r1 =>
                                             Expr.jump Jrn.fst (Arg.var px0.fst, Arg.var r1,
                                               Arg.var pj.fst, ())))
                                          Blocks.nil)
                                        (fun Jm => Expr.jump Jm.fst (Arg.var rcD.fst,
                                          Arg.imm 0, ())))) Blocks.nil)
                                  (fun Jx0 =>
                                    Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc11)
                                      (Arg.var p.snd.fst) (Arg.imm 0)) fun cr0 =>
                                    Expr.jnz (Arg.var cr0.fst)
                                      (Expr.jump Jx0.fst (Arg.var p.snd.snd.fst, ()))
                                      (Expr.jump Jx0.fst (Arg.var p.fst, ()))))
                                (Expr.jump Jrn.fst (Arg.var p.fst, Arg.imm 0,
                                  Arg.var pok.fst, ())))) Blocks.nil)
                        (fun Jok =>
                          eSAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19))) (Arg.imm 8)
                            fun pp8 =>
                          Expr.load i64 (Arg.var pp8) fun pvL =>
                          eSAdd (Arg.var fPtr) (Arg.imm 16) fun pf16 =>
                          Expr.load i64 (Arg.var pf16) fun fLv =>
                          Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc6) (Arg.var pvL)
                            (Arg.var fLv)) fun ceq => Expr.jnz (Arg.var ceq.fst)
                            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                              "brep_vkalg_poly1_squarefree"
                              (Arg.var arenaPtr, Arg.var (polysPtr + BitVec.ofNat 64 (32 * 19)),
                               Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20)), Arg.var scrPtr, ())
                              fun rc2 => eSChkRc (hc := hc7) rc2.fst
                              (Expr.group (sig := [[i64]])
                                (fun _ => Blocks.cons (fun po =>
                                  Expr.jump Jok.fst (Arg.var rc2.fst, Arg.var po.fst, ()))
                                  Blocks.nil)
                                (fun Jsf =>
                                  eSAdd (Arg.var (polysPtr + BitVec.ofNat 64 (32 * 20)))
                                    (Arg.imm 8) fun ps8 =>
                                  Expr.load i64 (Arg.var ps8) fun sfL =>
                                  Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc8)
                                    (Arg.var sfL) (Arg.var dMaxBv)) fun csd =>
                                  Expr.jnz (Arg.var csd.fst)
                                    (Expr.jump Jsf.fst (Arg.imm 1, ()))
                                    (Expr.jump Jsf.fst (Arg.imm 0, ())))))
                            (Expr.jump Jok.fst (Arg.var rc1.fst, Arg.imm 0, ()))))))
                  (Expr.jump Jex.fst ()))
                (Expr.jump Jex.fst ()))) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ()))) ml1 := by
  have hMaxBL : vkAlgMaxBivLen = 13 := rfl
  have hDMaxEq : dMaxBv = BitVec.ofNat 64 dMaxBv.toNat :=
    BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
  have hmS0H : VkAlgHide _ := ⟨hmS0⟩; clear hmS0
  floop_inv
    (inv := fun (x0Bv, runBv, mBv, ()) ml2 =>
      runBv.toNat ≤ degHBv.toNat + 1 ∧ mBv.toNat ≤ 256 ∧
      (0 < runBv.toNat → x0Bv.toNat < 256 ∧ x0Bv.toNat + runBv.toNat = mBv.toNat) ∧
      ∃ (st2 : VkAlgArenaState) (samp2 : List VkAlgNumModel),
        st2.Wf ∧ stL.Extends st2 ∧ samp2.length = 169 ∧
        (∀ jj kk, jj < dMaxBv.toNat → kk < runBv.toNat →
          ∀ h : jj * 13 + kk < samp2.length, VkAlgNumInArena st2 (samp2[jj * 13 + kk]'h)) ∧
        VkAlgHide (0 < lu → ∀ kk, kk < runBv.toNat →
          VkVsColOk (vkAlgGridToPoly2 st.limbs lu lv su grid) dMaxBv.toNat x0Bv.toNat kk
            st2.limbs samp2) ∧
        VkSampleState2 arenaPtr limbsPtr tmpPtr numsPtr polysPtr bivsPtr ratsPtr st.len st2 samp2
          mR ml2)
    (μ := fun (_, _, mBv, ()) => 256 - mBv.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, fun h0 => by simp at h0, stL, samp0, hWfL,
      vkAlgArenaExtends_refl stL, hSamp0Len, fun _ _ _ h0 => by simp at h0,
      ⟨fun _ _ h0 => by simp at h0⟩, hmS0H.val⟩
  rename_i ml2 ih2 hRunLe2 hMLe2 hX0Inv st2 samp2 hWf2 hExt2 hSLen2 hSIn2 hCols2 hm2
  have hm2H : VkAlgHide _ := ⟨hm2⟩; clear hm2
  apply wp_join_group (ts := []) (P := fun () mEx2 => ml2 = mEx2)
  · rintro _Jex2 ⟨⟩ _ rfl
    sym =>
      fsteps_nogrp
      · ftactic => exact hErr vkAlg_statusOk_2 (by decide) hWf2 hExt2 hSLen2 hm2H.val
      ftactic =>
      have hRunDone : runBv.toNat = degHBv.toNat + 1 := by omega
      have hX0Lt : x0Bv.toNat < 256 := (hX0Inv (by omega)).1
      have hScrF := vkAlgScratchHdrRoAt_lift (fperm% hm2H.val : (_ ⋆ Eq mR) ml2) hScrR
      obtain ⟨mB, mRestB, huB, hdjB, ⟨wsB, hWBLen, hWBArr⟩, hRestB⟩ := sep_iff.mp
        (fperm% hm2H.val : (VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ _) ml2)
      match wsB, hWBLen, hWBArr with
      | [hC, w1, w2, hSu], _, hArrB =>
        have hmB0 : (array64 (bivsPtr + 32#64) [hC, w1, w2, hSu] ⋆ _) ml2 :=
          sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hArrB, hRestB⟩
        obtain ⟨okDv, hmB1⟩ := store_array64 dMaxBv (i := 2) (by simp) hmB0
        simp only [List.set_cons_succ, List.set_cons_zero,
          show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl] at okDv hmB1
        have hScrB1 := vkAlgScratchHdrRoAt_lift (fperm% hmB1 : (_ ⋆ Eq mR) _) hScrR
        obtain ⟨okX0, hmB2⟩ := store_array64 x0Bv (i := 1) (by simp) hmB1
        simp only [List.set_cons_succ, List.set_cons_zero,
          show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl] at okX0 hmB2
        have hX0Eq : x0Bv = BitVec.ofNat 64 x0Bv.toNat :=
          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
        have hmB2H : VkAlgHide _ := ⟨hmB2⟩; clear hmB0 hmB1 hmB2 hRestB hArrB
        apply vkAlg_wp_load64 (vk_vs_scr_bivs hScrF); sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)]
        apply vkAlg_wp_store64 okDv; sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 (vk_vs_scr_bivs hScrB1); sym => fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_idx32_k (k := 1#64) (c := 32#64)]
        apply vkAlg_wp_store64 okX0; sym => fsteps_nogrp; ftactic =>
        have h16 := vk_vs_p12_1_3_join16 (fperm% hmB2H.val)
        have hPvW := vkAlgPoly1BufSlot_to_words (fperm% h16 :
          (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) _)
        have hSfvW := vkAlgPoly1BufSlot_to_words (fperm% hPvW :
          (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 ⋆ _) _)
        have hJN := vk_vs_pair_join_off (base := numsPtr) (off := 2588) (a := 33) (b := 33)
          (fperm% hSfvW)
        have hJP := vk_vs_pair_join_off (base := polysPtr) (off := 19) (a := 1) (b := 1)
          (fperm% hJN)
        have hDenSl := vkAlgNumAt_to_slot_sep (fperm% hJP :
          (VkAlgNumAt (ratsPtr + 96#64) _ ⋆ _) _)
        have hJR := vk_vs_rat8_join (ratsPtr := ratsPtr) (fperm% hDenSl)
        have hFinal : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st2 16 ⋆
            VkAlgWordSlots numsPtr (4 * 264) ⋆
            VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp2 ⋆
            VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
            VkAlgWordSlots polysPtr (4 * 8) ⋆
            VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
            array64 (bivsPtr + 32#64)
              [hC, BitVec.ofNat 64 x0Bv.toNat, BitVec.ofNat 64 dMaxBv.toNat, hSu] ⋆
            VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ R)
            (storeMem (storeMem ml2 i64 (bivsPtr + 32#64 + 16#64) dMaxBv) i64
              (bivsPtr + 32#64 + 8#64) x0Bv) := by
          have hR := vkAlg_sep_eq_to_pred hRm (fperm% hJR : (_ ⋆ Eq mR) _)
          conv at hR => arg 1; rw [hDMaxEq, hX0Eq]
          exact fperm% hR
        exact hQ 1#64 st2 _ vkAlg_statusOk_1 hWf2
          (vkAlgArenaExtends_trans hExt01 (vkAlgArenaExtends_trans hExtL hExt2))
          (fun _ => ⟨dMaxBv.toNat, x0Bv.toNat, samp2, hC, hSu, hDLo, hDHi, hX0Lt, hSLen2,
            fun jj kk hjj hkk h => hSIn2 jj kk hjj (by omega) h,
            fun hLu k hk => hCols2.val hLu k (by omega), hFinal⟩)
          (fun h => absurd rfl h)
  intro Jex2 hJex2
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hRunLeD : runBv.toNat ≤ degHBv.toNat := by omega
      have hMLt256 : mBv.toNat < 256 := by
        have : (256 : BitVec 64).toNat = 256 := rfl; omega
      have hM1 : (mBv + 1).toNat = mBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
      have hExt02 := vkAlgArenaExtends_trans hExt01 (vkAlgArenaExtends_trans hExtL hExt2)
      (try dsimp only)
      apply vk_vs_wp_set_um_num hWf2 (by have := hExtL.2.1; have := hExt2.2.1; omega)
        (by omega) (fperm% hm2H.val)
        (hErr vkAlg_statusOk_5 (by decide) hWf2 hExt2 hSLen2 hm2H.val)
      intro st3 uNum m3 hWf3 hExt23 hUNIn hUNVal hm3
      have hExt03 := vkAlgArenaExtends_trans hExt02 hExt23
      have hExtL3 := vkAlgArenaExtends_trans hExt2 hExt23
      have hDenExt3 := vkAlgNumInArena_extends hWf1 hWf3
        (vkAlgArenaExtends_trans hExtL hExtL3) hDenIn1
      have hDenIn3 := hDenExt3.1
      have hDenVal3 : vkAlgNumVal st3.limbs ⟨st.len, 1, 0, 0⟩ = 1 :=
        hDenExt3.2.trans hDenVal1
      have hGIn3 := vkAlgPoly2GridInArena_extends hWf hWf3 hExt03 hGridIn
      apply vk_vs_call_eval_u_chk hEvalU (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
        (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (outCap := 33)
        (uq := ⟨uNum, ⟨st.len, 1, 0, 0⟩⟩) hWf3 hGIn3 hUNIn hDenIn3 (fperm% hm3)
        (fun mF hmF =>
          ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
           vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 64#64) _ ⋆ _) mF)⟩)
        (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
          have hUnR := vk_vs_ratAt_unpack64 (ratsPtr := ratsPtr)
            (fperm% hmE : (VkAlgRatAt (ratsPtr + 64#64) _ ⋆ _) mE)
          have hSlN := vkAlgNumAt_to_slot_sep (fperm% hUnR :
            (VkAlgNumAt (ratsPtr + 64#64) uNum ⋆ _) mE)
          exact hErr hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtL3 hExtE) hSLen2 (fperm% hSlN))
      intro st4 pvCs m4 hWf4 hExt34 hPvOutEq hm4
      have hPvEqH : VkAlgHide (0 < lu → pvCs.map (vkAlgNumVal st4.limbs) =
          vkAlgPoly1Norm (vkAlgPoly2EvalURat (vkAlgGridToPoly2 st.limbs lu lv su grid)
            (lu - 1) (mBv.toNat : Int) 1)) := ⟨fun hLu => by
        rcases hFRoR with ⟨_, hLuSu, _, _, hGLenF, _⟩
        have hGExt := vkAlgGridToPoly2_extends hWf hWf3 hExt03 hLuSu hGLenF hGridIn
        rw [hPvOutEq, ite_eq_right (by omega), hGExt, hUNVal, hDenVal3]⟩
      have hExtL4 := vkAlgArenaExtends_trans hExtL3 hExt34
      have hUnR4 := vk_vs_ratAt_unpack64 (ratsPtr := ratsPtr)
        (fperm% hm4 : (VkAlgRatAt (ratsPtr + 64#64) _ ⋆ _) m4)
      have hSlN4 := vkAlgNumAt_to_slot_sep (fperm% hUnR4 :
        (VkAlgNumAt (ratsPtr + 64#64) uNum ⋆ _) m4)
      obtain ⟨mPv, pvPad, hPvM4, hPvIn4, hPvRo4, hm4Fr⟩ := vk_vs_poly1_freeze
        (fperm% hSlN4 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33
          st4 pvCs ⋆ _) m4)
      have hPvRo4L := vkAlgPoly1RoAt_lift (fperm% hm4Fr : (_ ⋆ Eq mPv) m4) hPvRo4
      rcases hPvRo4L with ⟨_, _, _, _, _, hLdPvLen4, _, _, _⟩
      dsimp only at hLdPvLen4
      have hFRo4 := vkAlgPoly2RoAt_lift (fperm% hm4Fr : (_ ⋆ Eq mR) m4) hFRoR
      rcases hFRo4 with ⟨_, _, _, hLv13, _, _, _, hLdFLv4, _, _⟩
      have hm4H : VkAlgHide _ := ⟨hm4Fr⟩; clear hm4 hUnR4 hSlN4 hm4Fr
      sym => fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64, i64]) (P := fun (_rc, okPt, ()) mA =>
        ∃ stA : VkAlgArenaState, stA.Wf ∧ st4.Extends stA ∧
          (okPt = 1#64 → pvCs.length = lv ∧ ∃ sfvCs : List VkAlgNumModel,
            sfvCs.length = dMaxBv.toNat ∧
            VkAlgHide (vkAlgPoly1IsSquarefreeOf (pvCs.map (vkAlgNumVal st4.limbs))
              (sfvCs.map (vkAlgNumVal stA.limbs))) ∧
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
             VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
             VkAlgWordSlots numsPtr (4 * 264) ⋆
             VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp2 ⋆
             VkAlgWordSlots polysPtr (4 * 8) ⋆ Eq mPv ⋆
             VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20))
               (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 stA sfvCs ⋆
             VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ VkAlgNumSlot (ratsPtr + 64#64) ⋆
             VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ Eq mR) mA) ∧
          (okPt ≠ 1#64 →
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
             VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
             VkAlgWordSlots numsPtr (4 * 264) ⋆
             VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) samp2 ⋆
             VkAlgWordSlots polysPtr (4 * 8) ⋆ Eq mPv ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
               (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
             VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆ VkAlgNumSlot (ratsPtr + 64#64) ⋆
             VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ Eq mR) mA))
      · rintro _Jok ⟨_, okPt, ⟨⟩⟩ mA ⟨stA, hWfA, hExt4A, hOk1, hOk0⟩
        have hExtLA := vkAlgArenaExtends_trans hExtL4 hExt4A
        have hExt2A := vkAlgArenaExtends_trans hExt23 (vkAlgArenaExtends_trans hExt34 hExt4A)
        exact vk_vs_loop2_ok_wp hDiv hMul (st0 := st) hDegLe hLvPos (by omega) hDLo hDHi hRunLeD
          hMLt256 hX0Inv hWf2 hWf4 hWfA hExt2A hExt4A hExtLA hSLen2 hSIn2 hCols2 hPvEqH hFRoR
          hPvM4 hPvIn4 hPvRo4 hOk1 hOk0 hErr
          (fun x0N runN stB sampB mB hRN hX0N hWfB hExtLB hSLB hSInB hColsB hmB =>
            ih2 (x0N, runN, mBv + 1, ()) mB (by rw [hM1]; omega)
              ⟨hRN, by rw [hM1]; omega, fun hp => by
                have ⟨h1, h2⟩ := hX0N hp; exact ⟨h1, by rw [hM1]; exact h2⟩,
                stB, sampB, hWfB, hExtLB, hSLB, hSInB, hColsB, hmB⟩)
      intro Jok hJok
      sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdPvLen4; sym => fsteps_nogrp; ftactic =>
      apply vkAlg_wp_load64 hLdFLv4; sym =>
        fsteps_nogrp
        · ftactic =>
          have hPvLenEqLv : pvCs.length = lv := by
            have hCap : pvCs.length ≤ 33 := by rcases hPvRo4 with ⟨_, h1, _⟩; exact h1
            have := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 pvCs.length =
              BitVec.ofNat 64 lv)
            rw [vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega)] at this
            exact this
          apply vk_vs_call_sqf_chk hSqf (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
            (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (numsPtr := numsPtr)
            (polysPtr := polysPtr) (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outCap := 33)
            (poly := ⟨pvCs, 33, pvPad⟩) hWf4 hPvIn4 (fperm% hm4H.val)
            (fun mF hmF =>
              ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo4,
               vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
            (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
              have hUnP := vkAlg_sep_eq_to_pred hPvM4 (fperm% hmE : (_ ⋆ Eq mPv) mE)
              have hSlP := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnP :
                (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st4 pvCs ⋆ _) mE)
              exact hErr hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtL4 hExtE) hSLen2 (fperm% hSlP))
          intro st5 sfvCs m5 hWf5 hExt45 hSqfOut5 hm5
          obtain ⟨_, hSfvRo5⟩ := vkAlgPoly1BufAt_to_ro (fperm% hm5 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 st5 sfvCs ⋆ _) m5)
          rcases hSfvRo5 with ⟨_, hSfvCap, _, _, _, hLdSfvLen5, _, _, _⟩
          dsimp only at hSfvCap hLdSfvLen5
          have hm5H : VkAlgHide _ := ⟨hm5⟩; clear hm5
          apply wp_join_group (ts := [i64]) (P := fun (okPt, ()) mB =>
            m5 = mB ∧ (okPt = 1#64 → sfvCs.length = dMaxBv.toNat))
          · rintro _Js ⟨okPt, ⟨⟩⟩ _ ⟨rfl, hEqD⟩
            apply hJok
            refine ⟨st5, hWf5, hExt45,
              fun h1 => ⟨hPvLenEqLv, sfvCs, hEqD h1, ⟨hSqfOut5⟩, fperm% hm5H.val⟩, fun _ => ?_⟩
            have hSlS := vkAlgPoly1BufAt_to_slot_sep (fperm% hm5H.val :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 st5 sfvCs ⋆ _) m5)
            exact fperm% hSlS
          intro Js hJs
          sym => fsteps_nogrp; ftactic =>
          apply vkAlg_wp_load64 hLdSfvLen5; sym =>
            fsteps_nogrp
            · ftactic =>
              have hSfvEqD : sfvCs.length = dMaxBv.toNat := by
                have := congrArg BitVec.toNat
                  (by assumption : BitVec.ofNat 64 sfvCs.length = dMaxBv)
                rw [vkAlg_bv64_ofNat_toNat (by omega)] at this; exact this
              exact ⟨rfl, fun _ => hSfvEqD⟩
            · ftactic => exact ⟨rfl, fun h => absurd h (by decide)⟩
        · ftactic =>
          exact ⟨st4, hWf4, vkAlgArenaExtends_refl st4,
            fun h => absurd h (by decide), fun _ => fperm% hm4H.val⟩
    · ftactic => rfl
    · ftactic => rfl

public theorem brep_vkalg_poly2_vsf_sample_wp (Γ : Env)
    (hEvalS : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hEvalU : Γ.Has "brep_vkalg_poly2_eval_u_rat" brepVkAlgPoly2EvalURatSpec)
    (hSqf : Γ.Has "brep_vkalg_poly1_squarefree" brepVkAlgPoly1SquarefreeSpec)
    (hDiv : Γ.Has "brep_vkalg_bi_div_exact" brepVkAlgBiDivExactSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec) :
    ∀ xs m Q X, brepVkAlgPoly2VsfSampleSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly2_vsf_sample.body xs m Q X := by
  dsimp [brep_vkalg_poly2_vsf_sample]
  rintro ⟨arenaPtr, fPtr, lcPtr, degHBv, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly2_vsf_sample_body
  rcases hSpec with ⟨limbsPtr, tmpPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, lu, lv, su, st, grid, lcv, R,
    hDegLe, hLvPos, hGridIn, hLcIn, hm0, hRoR, hQ⟩
  have hMaxBD : vkAlgMaxBivDeg = 12 := rfl
  have hMaxBL : vkAlgMaxBivLen = 13 := rfl
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp (fperm% hm0 : (_ ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgWordSlots numsPtr (4 * 264) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2588)) (4 * 66) ⋆
      VkAlgWordSlots polysPtr (4 * 8) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 19)) (4 * 2) ⋆
      VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
      VkAlgWordSlots (ratsPtr + 64#64) 8 ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hFRoR, hLcRoR, hScrR⟩ := hRoR mR hRm
  obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hmEq0 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  have hSp16 := vk_vs_p16_split12_1_3
    (fperm% hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ _) m)
  have hSpN := vk_vs_pair_split_off (base := numsPtr) (off := 2588) (a := 33) (b := 33)
    (fperm% hSp16)
  have hSpP := vk_vs_pair_split_off (base := polysPtr) (off := 19) (a := 1) (b := 1) (fperm% hSpN)
  have hSpR := vk_vs_rat8_split (ratsPtr := ratsPtr) (fperm% hSpP)
  have hScr0 := vkAlgScratchHdrRoAt_lift (fperm% hSpR : (_ ⋆ Eq mR) m) hScrR
  have hSpRH : VkAlgHide _ := ⟨hSpR⟩
  clear hm0 hmEq0 hOwn0 hSp16 hSpN hSpP hSpR
  have hIP19 := vkAlg_bv64_idx32_k (k := 19#64) (c := BitVec.ofNat 64 (32 * 19))
  have hIP20 := vkAlg_bv64_idx32_k (k := 20#64) (c := BitVec.ofNat 64 (32 * 20))
  have hI2588 := vkAlg_bv64_idx32_k (k := 2588#64) (c := BitVec.ofNat 64 (32 * 2588))
  have hI2621 := vkAlg_bv64_idx32_k (k := 2621#64) (c := BitVec.ofNat 64 (32 * 2621))
  have hI1541 := vkAlg_bv64_idx32_k (k := 1541#64) (c := BitVec.ofNat 64 (32 * 1541))
  have hIR1 : (1#64 : BitVec 64) * 64 = 64#64 := rfl
  -- Helper: close error state with WordSlots samp + Poly1BufSlot pv/sfv + NumSlot um.num/den
  have hCloseErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
      vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
       VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
       VkAlgWordSlots numsPtr (4 * 264) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
       VkAlgWordSlots polysPtr (4 * 8) ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
         (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
       VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
         (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
       VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
       VkAlgNumSlot (ratsPtr + 64#64) ⋆ VkAlgNumSlot (ratsPtr + 96#64) ⋆ Eq mR) mE →
      Q (rcE, ()) mE := fun {rcE stE mE} hRcE hNeE hWfE hExtE hmE => by
    have h16 := vk_vs_p12_1_3_join16 (fperm% hmE)
    have hPvW := vkAlgPoly1BufSlot_to_words (fperm% h16 :
      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 ⋆ _) mE)
    have hSfvW := vkAlgPoly1BufSlot_to_words (fperm% hPvW :
      (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 ⋆ _) mE)
    have hJN := vk_vs_pair_join_off (base := numsPtr) (off := 2588) (a := 33) (b := 33)
      (fperm% hSfvW)
    have hJP := vk_vs_pair_join_off (base := polysPtr) (off := 19) (a := 1) (b := 1) (fperm% hJN)
    have hJR := vk_vs_rat8_join (ratsPtr := ratsPtr) (fperm% hJP)
    exact hQ rcE stE mE hRcE hWfE hExtE (fun h => absurd h hNeE)
      (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hJR : (_ ⋆ Eq mR) mE)))
  -- Init pv, sfv, samp, um
  sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vs_scr_polys hScr0); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vs_scr_polys hScr0); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vs_scr_nums hScr0); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hIP19, hIP20, hI2588]
  apply vk_vs_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 19))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (cap := 33) (Nat.le_refl _) (fperm% hSpRH.val)
  intro m1 hm1
  have hScr1 := vkAlgScratchHdrRoAt_lift (fperm% hm1 : (_ ⋆ Eq mR) m1) hScrR
  have hm1H : VkAlgHide _ := ⟨hm1⟩; clear hm1 hSpRH hScr0
  apply vkAlg_wp_load64 (vk_vs_scr_nums hScr1); sym => fsteps_nogrp; ftactic =>
  (try dsimp only); rw [hI2621]
  apply vk_vs_wp_init3_poly1 (hdrPtr := polysPtr + BitVec.ofNat 64 (32 * 20))
    (bufPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (cap := 33) (Nat.le_refl _) (fperm% hm1H.val)
  intro m2 hm2
  have hScr2 := vkAlgScratchHdrRoAt_lift (fperm% hm2 : (_ ⋆ Eq mR) m2) hScrR
  obtain ⟨_, hmAr2⟩ := vkAlgArenaLimbsAt_open
    (fperm% [VkAlgArenaPrefixAt] hm2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m2)
  obtain ⟨hLdLP2, hLdLen2, hLdCap2, _⟩ :=
    vkAlg_arena_hdr_loads (fperm% hmAr2 : (array64 arenaPtr _ ⋆ _) m2)
  have hm2H : VkAlgHide _ := ⟨hm2⟩; clear hm2 hmAr2 hm1H hScr1
  apply vkAlg_wp_load64 (vk_vs_scr_nums hScr2); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 (vk_vs_scr_rats hScr2); sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdLen2; sym => fsteps_nogrp; ftactic =>
  apply vkAlg_wp_load64 hLdCap2; sym =>
    fsteps_nogrp
    · ftactic =>
      exact hCloseErr vkAlg_statusOk_5 (by decide) hWf (vkAlgArenaExtends_refl st)
        (fperm% hm2H.val)
    ftactic =>
    have hFit0 := vkAlg_bv64_fit_of_not_ult hWf (need := 1) (by decide) (by assumption)
    (try dsimp only); rw [hI1541, vkAlg_bv64_mul64 (i := 1#64), show 64 * (1#64 : BitVec 64).toNat =
      64 by decide]
    apply vk_vs_wp_store_u1_den hWf hFit0 hLdLP2
      (fperm% [VkAlgArenaPrefixAt] hm2H.val :
        (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgNumSlot (ratsPtr + 96#64) ⋆ _) m2)
    intro st1 m3 hWf1 hExt01 hB1Lt hDenIn1 hDenVal1 hm3
    have hm3P : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st1 12 ⋆
        VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
        VkAlgWordSlots numsPtr (4 * 264) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
        VkAlgWordSlots polysPtr (4 * 8) ⋆
        VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
          (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
        VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
          (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
        VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
        VkAlgNumSlot (ratsPtr + 64#64) ⋆
        VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ Eq mR) m3 :=
      fperm% [VkAlgArenaPrefixAt] hm3
    have hm3H : VkAlgHide _ := ⟨hm3P⟩; clear hm3 hm3P hm2H hScr2
    have hCloseErr1 : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {mE : Mem 64},
        vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st1.Extends stE →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
         VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
         VkAlgWordSlots numsPtr (4 * 264) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
         VkAlgWordSlots polysPtr (4 * 8) ⋆
         VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
           (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
         VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
           (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
         VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
         VkAlgNumSlot (ratsPtr + 64#64) ⋆
         VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ Eq mR) mE →
        Q (rcE, ()) mE := fun {rcE stE mE} hRcE hNeE hWfE hExtE hmE =>
      hCloseErr hRcE hNeE hWfE (vkAlgArenaExtends_trans hExt01 hExtE)
        (fperm% (vkAlgNumAt_to_slot_sep (fperm% hmE : (VkAlgNumAt (ratsPtr + 96#64) _ ⋆ _) mE)))
    sym => fsteps_nogrp; ftactic =>
    -- Loop 1: while (probes < deg_h + 4 && probe_m < 128)
    floop_inv
      (inv := fun (dMaxBv, probesBv, probeMBv, ()) ml1 =>
        probeMBv.toNat ≤ 128 ∧ ∃ stL : VkAlgArenaState, stL.Wf ∧ st1.Extends stL ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 12 ⋆
           VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
           VkAlgWordSlots numsPtr (4 * 264) ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
           VkAlgWordSlots polysPtr (4 * 8) ⋆
           VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
             (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
           VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
             (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
           VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
           VkAlgNumSlot (ratsPtr + 64#64) ⋆
           VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ Eq mR) ml1)
      (μ := fun (_, _, probeMBv, ()) => 128 - probeMBv.toNat)
    · fjump; exact ⟨Nat.zero_le _, st1, hWf1, vkAlgArenaExtends_refl st1, fperm% hm3H.val⟩
    rename_i ml1 ih1 hPmLe stL hWfL hExtL hmL
    have hmLH : VkAlgHide _ := ⟨hmL⟩; clear hmL
    -- Outer exit join of `while (A && B)`
    apply wp_join_group (ts := []) (P := fun () mEx => ml1 = mEx)
    · rintro _Jex ⟨⟩ _ rfl
      -- Check if (d_max < 2 || d_max > 13) return 6;
      sym =>
        fsteps_nogrp
        · ftactic => exact hCloseErr1 vkAlg_statusOk_6 (by decide) hWfL hExtL hmLH.val
        · ftactic => exact hCloseErr1 vkAlg_statusOk_6 (by decide) hWfL hExtL hmLH.val
        ftactic =>
        have hDLo : 2 ≤ dMaxBv.toNat := by
          have : (2 : BitVec 64).toNat = 2 := rfl; omega
        have hDHi : dMaxBv.toNat ≤ 13 := by
          have : (13 : BitVec 64).toNat = 13 := rfl; omega
        have hDMaxEq : dMaxBv = BitVec.ofNat 64 dMaxBv.toNat :=
          BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
        -- Load t = arena->tmp, convert samp (4*169) -> VkAlgNumArrayAt samp0
        obtain ⟨_, hmArEx⟩ := vkAlgArenaLimbsAt_open
          (fperm% [VkAlgArenaPrefixAt] hmLH.val :
            (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr stL ⋆ _) ml1)
        obtain ⟨_, _, _, hLdTmp⟩ :=
          vkAlg_arena_hdr_loads (fperm% hmArEx : (array64 arenaPtr _ ⋆ _) ml1)
        clear hmArEx
        obtain ⟨samp0, hSamp0Len, hmSamp0⟩ := vkAlgWordSlots_to_numArray
          (fperm% hmLH.val : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541))
            (4 * 169) ⋆ _) ml1)
        have hmS0H : VkAlgHide _ := ⟨hmSamp0⟩; clear hmSamp0
        have hCloseErr2 : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {sampE : List VkAlgNumModel}
            {mE : Mem 64}, vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → stL.Extends stE →
            sampE.length = 169 →
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
             VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
             VkAlgWordSlots numsPtr (4 * 264) ⋆
             VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) sampE ⋆
             VkAlgWordSlots polysPtr (4 * 8) ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
               (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
               (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
             VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
             VkAlgNumSlot (ratsPtr + 64#64) ⋆
             VkAlgNumAt (ratsPtr + 96#64) ⟨st.len, 1, 0, 0⟩ ⋆ Eq mR) mE →
            Q (rcE, ()) mE := fun {rcE stE sampE mE} hRcE hNeE hWfE hExtE hSLenE hmE => by
          have hSW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hmE :
            (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * 1541)) sampE ⋆ _) mE)
          rw [hSLenE] at hSW
          exact hCloseErr1 hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtL hExtE) (fperm% hSW)
        apply vkAlg_wp_load64 hLdTmp; sym => fsteps_nogrp; ftactic =>
        (try dsimp only)
        exact vk_vs_loop2_wp hEvalU hSqf hDiv hMul (by omega) hLvPos hDLo hDHi hWf hWf1 hWfL
          hExt01 hExtL hB1Lt hDenIn1 hDenVal1 hGridIn hSamp0Len hRm hFRoR hScrR (fperm% hmS0H.val)
          (fun hRcE hNeE hWfE hExtE hSLenE hmE => hCloseErr2 hRcE hNeE hWfE hExtE hSLenE hmE) hQ
    intro Jex hJex
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hPmLt : probeMBv.toNat < 128 := by
          have : (128 : BitVec 64).toNat = 128 := rfl; omega
        have hPm1 : (probeMBv + 1).toNat = probeMBv.toNat + 1 := vkAlg_bv64_add1_toNat (by omega)
        have hExt0L := vkAlgArenaExtends_trans hExt01 hExtL
        (try dsimp only)
        apply vk_vs_wp_set_um_num hWfL (by have := hExtL.2.1; omega) (by omega)
          (fperm% hmLH.val) (hCloseErr1 vkAlg_statusOk_5 (by decide) hWfL hExtL hmLH.val)
        intro st2 uNum m2 hWf2 hExtL2 hUNIn _ hm2
        have hExt02 := vkAlgArenaExtends_trans hExt0L hExtL2
        have hDenIn2 := (vkAlgNumInArena_extends hWf1 hWf2
          (vkAlgArenaExtends_trans hExtL hExtL2) hDenIn1).1
        have hLcIn2 := (vkAlgListNumInArena_extends hWf hWf2 hExt02 hLcIn).1
        have hm2H : VkAlgHide _ := ⟨hm2⟩; clear hm2
        sym => fsteps_nogrp; ftactic =>
        rename_i lcsPtr _ _ _ _ _ doneL hDoneL mS hmSEq
        have hmSH : VkAlgHide _ := ⟨vk_vs_stack8_of_eq_bytes0 hm2H.val hmSEq⟩
        clear hmSEq
        have hExitErr : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {lvE : BitVec 64} {mE : Mem 64},
            vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st1.Extends stE →
            (cell64 lcsPtr lvE ⋆
             VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
             VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
             VkAlgWordSlots numsPtr (4 * 264) ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
             VkAlgWordSlots polysPtr (4 * 8) ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
               (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
               (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
             VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
             VkAlgRatAt (ratsPtr + 64#64) ⟨uNum, ⟨st.len, 1, 0, 0⟩⟩ ⋆ Eq mR) mE →
            ∃ m', (Eq m' ⋆ region lcsPtr 8) mE ∧ Q (rcE, ()) m' :=
          fun {rcE stE lvE mE} hRcE hNeE hWfE hExtE hmE =>
            vk_vs_stack8_exit (fperm% hmE : (cell64 lcsPtr lvE ⋆ _) mE) (fun m' hm' => by
              have hUnR := vk_vs_ratAt_unpack64 (ratsPtr := ratsPtr)
                (fperm% hm' : (VkAlgRatAt (ratsPtr + 64#64) _ ⋆ _) m')
              have hSlN := vkAlgNumAt_to_slot_sep (fperm% hUnR :
                (VkAlgNumAt (ratsPtr + 64#64) uNum ⋆ _) m')
              exact hCloseErr1 hRcE hNeE hWfE hExtE (fperm% hSlN))
        apply vk_vs_call_eval_sgn_chk hEvalS (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
          (lcv := lcv) (uq := ⟨uNum, ⟨st.len, 1, 0, 0⟩⟩) hWf2 hLcIn2 hUNIn hDenIn2
          (fperm% hmSH.val) (fun mF hmF =>
            ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hLcRoR,
             vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 64#64) _ ⋆ _) mF)⟩)
          (fun rcE stE mE hRcE hNeE hWfE hExtE hmE =>
            hExitErr hRcE hNeE hWfE
              (vkAlgArenaExtends_trans hExtL (vkAlgArenaExtends_trans hExtL2 hExtE)) (fperm% hmE))
        intro st3 lcsV m3 hWf3 hExt23 hm3
        have hExtL3 := vkAlgArenaExtends_trans hExtL2 hExt23
        have hExt03 := vkAlgArenaExtends_trans hExt02 hExt23
        have hLdLcs : loadVal m3 i64 lcsPtr = some lcsV :=
          loadVal_cell64 (fperm% hm3 : (cell64 lcsPtr lcsV ⋆ _) m3)
        have hm3H : VkAlgHide _ := ⟨hm3⟩; clear hm3
        apply wp_join_group (ts := [i64, i64, i64]) (P := fun _ mA =>
          ∃ stA : VkAlgArenaState, stA.Wf ∧ st1.Extends stA ∧
            (cell64 lcsPtr lcsV ⋆
             VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆
             VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgWordSlots (tmpPtr + 416#64) 12 ⋆
             VkAlgWordSlots numsPtr (4 * 264) ⋆
             VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 1541)) (4 * 169) ⋆
             VkAlgWordSlots polysPtr (4 * 8) ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 19))
               (numsPtr + BitVec.ofNat 64 (32 * 2588)) 33 ⋆
             VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 20))
               (numsPtr + BitVec.ofNat 64 (32 * 2621)) 33 ⋆
             VkAlgWordSlots (bivsPtr + 32#64) 4 ⋆
             VkAlgRatAt (ratsPtr + 64#64) ⟨uNum, ⟨st.len, 1, 0, 0⟩⟩ ⋆ Eq mR) mA)
        · rintro _Jlc ⟨dN, prN, _, ⟨⟩⟩ mA ⟨stA, hWfA, hExt1A, hmA⟩
          have hmAH : VkAlgHide _ := ⟨hmA⟩; clear hmA
          sym => fsteps_nogrp; ftactic =>
          exact vk_vs_stack8_exit (fperm% hmAH.val : (cell64 lcsPtr lcsV ⋆ _) mA) (fun m' hm' => by
            have hUnR := vk_vs_ratAt_unpack64 (ratsPtr := ratsPtr)
              (fperm% hm' : (VkAlgRatAt (ratsPtr + 64#64) _ ⋆ _) m')
            have hSlN := vkAlgNumAt_to_slot_sep (fperm% hUnR :
              (VkAlgNumAt (ratsPtr + 64#64) uNum ⋆ _) m')
            have hSlNH : VkAlgHide _ := ⟨hSlN⟩; clear hUnR hSlN
            sym =>
              fsteps_nogrp
              · ftactic => rw [hPm1]; omega
              · ftactic => exact ⟨by rw [hPm1]; omega, stA, hWfA, hExt1A, fperm% hSlNH.val⟩)
        intro Jlc hJlc
        sym => fsteps_nogrp; ftactic =>
        apply vkAlg_wp_load64 hLdLcs; sym =>
          fsteps_nogrp
          · ftactic =>
            have hGIn3 := vkAlgPoly2GridInArena_extends hWf hWf3 hExt03 hGridIn
            have hUN3 := (vkAlgNumInArena_extends hWf2 hWf3 hExt23 hUNIn).1
            have hUD3 := (vkAlgNumInArena_extends hWf2 hWf3 hExt23 hDenIn2).1
            apply vk_vs_call_eval_u_chk hEvalU (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
              (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2588)) (outCap := 33)
              (uq := ⟨uNum, ⟨st.len, 1, 0, 0⟩⟩) hWf3 hGIn3 hUN3 hUD3 (fperm% hm3H.val)
              (fun mF hmF =>
                ⟨vkAlgPoly2RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hFRoR,
                 vkAlgRatAt_to_ro (fperm% hmF : (VkAlgRatAt (ratsPtr + 64#64) _ ⋆ _) mF)⟩)
              (fun rcE stE mE hRcE hNeE hWfE hExtE hmE =>
                hExitErr hRcE hNeE hWfE
                  (vkAlgArenaExtends_trans hExtL (vkAlgArenaExtends_trans hExtL3 hExtE))
                  (fperm% hmE))
            intro st4 pvCs m4 hWf4 hExt34 _ hm4
            have hExtL4 := vkAlgArenaExtends_trans hExtL3 hExt34
            obtain ⟨mPv, pvPad, hPvM4, hPvIn4, hPvRo4, hm4Fr⟩ := vk_vs_poly1_freeze
              (fperm% hm4 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33
                st4 pvCs ⋆ _) m4)
            apply vk_vs_call_sqf_chk hSqf (limbsPtr := limbsPtr) (tmpPtr := tmpPtr)
              (outCPtr := numsPtr + BitVec.ofNat 64 (32 * 2621)) (numsPtr := numsPtr)
              (polysPtr := polysPtr) (bivsPtr := bivsPtr) (ratsPtr := ratsPtr) (outCap := 33)
              (poly := ⟨pvCs, 33, pvPad⟩) hWf4 hPvIn4 (fperm% hm4Fr)
              (fun mF hmF =>
                ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mPv) mF) hPvRo4,
                 vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hScrR⟩)
              (fun rcE stE mE hRcE hNeE hWfE hExtE hmE => by
                have hUnP := vkAlg_sep_eq_to_pred hPvM4 (fperm% hmE : (_ ⋆ Eq mPv) mE)
                have hSlP := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnP :
                  (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st4 pvCs ⋆ _) mE)
                exact hExitErr hRcE hNeE hWfE
                  (vkAlgArenaExtends_trans hExtL (vkAlgArenaExtends_trans hExtL4 hExtE))
                  (fperm% hSlP))
            intro st5 sfvCs m5 hWf5 hExt45 _ hm5
            have hExtL5 := vkAlgArenaExtends_trans hExtL4 hExt45
            obtain ⟨_, hSfvRo5⟩ := vkAlgPoly1BufAt_to_ro (fperm% hm5 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 st5 sfvCs ⋆ _) m5)
            rcases hSfvRo5 with ⟨_, _, _, _, _, hLdSfvLen5, _, _, _⟩
            have hUnP5 := vkAlg_sep_eq_to_pred hPvM4 (fperm% hm5 : (_ ⋆ Eq mPv) m5)
            have hSlP5 := vkAlgPoly1BufAt_to_slot_sep (fperm% hUnP5 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 19)) _ 33 st4 pvCs ⋆ _) m5)
            have hSlS5 := vkAlgPoly1BufAt_to_slot_sep (fperm% hSlP5 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 20)) _ 33 st5 sfvCs ⋆ _) m5)
            have hSlS5H : VkAlgHide _ := ⟨hSlS5⟩; clear hm5 hUnP5 hSlP5 hSlS5
            apply wp_join_group (ts := [i64]) (P := fun _ mD => m5 = mD)
            · rintro _Jd ⟨dN, ⟨⟩⟩ _ rfl
              sym => fsteps_nogrp; ftactic =>
              exact ⟨st5, hWf5, vkAlgArenaExtends_trans hExtL hExtL5, fperm% hSlS5H.val⟩
            intro Jd hJd
            sym => fsteps_nogrp; ftactic =>
            apply vkAlg_wp_load64 hLdSfvLen5; sym =>
              fsteps_nogrp
              · ftactic =>
                apply vkAlg_wp_load64 hLdSfvLen5; sym => fsteps_nogrp; ftactic => rfl
              · ftactic => rfl
          · ftactic => exact ⟨st3, hWf3, vkAlgArenaExtends_trans hExtL hExtL3, fperm% hm3H.val⟩
      · ftactic => rfl
      · ftactic => rfl

#assert_std3 brep_vkalg_poly2_vsf_sample_wp

end LeanQbe.T.Examples.BRep.Proofs
