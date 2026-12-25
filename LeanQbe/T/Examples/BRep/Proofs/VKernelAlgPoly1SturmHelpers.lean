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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgPolyMath
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import Init.Grind
import Init.Grind.Ordered.Rat
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Exact Sturm Real-Root Count WP (`BRep/Proofs/VKernelAlgPoly1SturmCountWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proof
of `brep_vkalg_poly1_sturm_count_wp` (exact Sturm distinct real-root count `V(a) - V(b)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Src.VKernelAlg

/-! ## 1. Stack Slot, `Poly1Buf`, Scratch-Band, & Call-Check Helpers -/

private theorem vk_sc_stack8_enter {p : BitVec 64} {bs : List UInt8}
    {P : Mem 64 → Prop} {m m_all : Mem 64}
    (hBs : bs.length = 8) (hm : P m) (hAll : (Eq m ⋆ bytes p bs) m_all) :
    ∃ v0 : BitVec 64, (cell64 p v0 ⋆ P) m_all := by
  obtain ⟨m1, m2, hu, hdj, rfl, hB⟩ := sep_iff.mp hAll
  obtain ⟨xs, hxsLen, hArr⟩ := region_to_array64 1 (by decide)
    (by have h := bytes_to_region hB; rw [hBs] at h; exact h)
  match xs, hxsLen with
  | [v0], _ =>
    rw [array64_cons, array64_nil, sep_emp] at hArr
    exact ⟨v0, fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hArr⟩)⟩

public theorem vk_sc_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp (fperm% hm : (P ⋆ cell64 p v) m_out)
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp) (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

public theorem vk_sc_stack8_of_eq_bytes0 {p : BitVec 64} {P : Mem 64 → Prop} {m m' : Mem 64}
    (hm : P m) (hEq : (Eq m ⋆ bytes p (Int.toBytes 8 (0#64).toInt)) m') :
    (cell64 p 0#64 ⋆ P) m' := by
  obtain ⟨m1, m2, hu, hdj, rfl, hbs⟩ := sep_iff.mp hEq
  have hc : cell64 p 0#64 m2 := by rw [cell64_eq_cell]; exact hbs
  exact fperm% (sep_iff.mpr ⟨m, m2, hu, hdj, hm, hc⟩)

private theorem vk_sc_stack8_zero {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {ts : List Ty}
    {body : BitVec 64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    {P : Mem 64 → Prop} {m : Mem 64} (hm : P m)
    (hBody : ∀ (p : BitVec 64) (m1 : Mem 64) (done : Cont ts),
      (∀ res m_out, (∃ m', (Eq m' ⋆ region p 8) m_out ∧ wp Γ Q X (k res) m') → done res m_out) →
      (cell64 p 0#64 ⋆ P) m1 →
      wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p 8) m_out) (body p done) m1) :
    wp Γ Q X (Expr.stackalloc 8 8
      (fun p d => Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p) (body p d)) k) m := by
  apply wp_stackalloc (hok := checkStackAllocOk_iff.mp rfl)
  intro p bs _ hBs m_all hmAll done hDone
  obtain ⟨v0, hm0⟩ := vk_sc_stack8_enter hBs hm hmAll
  obtain ⟨ok0, hm1⟩ := store_cell64 0#64 hm0
  exact vkAlg_wp_store64_imm ok0 (hBody p _ done hDone hm1)

public theorem vk_sc_wf_of_prefix12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) : st.Wf := by
  unfold VkAlgArenaPrefixAt at hm
  exact (vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)).1

public theorem vk_sc_poly1BufAt_ro {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt hdrPtr bufPtr cap st cs ⋆ R) m) :
    cs.length ≤ cap ∧ cap ≤ vkAlgMaxPoly1Len ∧ (∀ n ∈ cs, VkAlgNumInArena st n) ∧
    (∀ hp : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
    loadVal m i64 hdrPtr = some bufPtr ∧
    loadVal m i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 cs.length) ∧
    (∀ i (hi : i < cs.length), VkAlgNumRoAt (bufPtr + BitVec.ofNat 64 (32 * i)) (cs[i]'hi) m) ∧
    ∃ pad : Nat, pad < 2 ^ 64 ∧ VkAlgPoly1RoAt hdrPtr ⟨cs, cap, pad⟩ m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hLenLe, hCapLe, hIn, hNorm, padBv, hB⟩, hR⟩ := sep_iff.mp hm
  have hmB : (array64 hdrPtr [bufPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, padBv] ⋆
      VkAlgNumArrayAt bufPtr cs ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length)) ⋆
      R) m := fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hLdC : loadVal m i64 hdrPtr = some bufPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdLen : loadVal m i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 cs.length) := by
    simpa using loadVal_array64 (i := 1) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdCap : loadVal m i64 (hdrPtr + 16#64) = some (BitVec.ofNat 64 cap) := by
    simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hLdPad : loadVal m i64 (hdrPtr + 24#64) = some (BitVec.ofNat 64 padBv.toNat) := by
    rw [BitVec.ofNat_toNat]
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hArr := (vkAlgNumArrayAt_to_ro (by omega)
    (fperm% hmB : (VkAlgNumArrayAt bufPtr cs ⋆ _) m)).2
  exact ⟨hLenLe, hCapLe, hIn, hNorm, hLdC, hLdLen, hArr, padBv.toNat, padBv.isLt,
    bufPtr, hLenLe, hCapLe, padBv.isLt, hLdC, hLdLen, hLdCap, hLdPad, by dsimp; omega, hArr⟩

private theorem vk_sc_buf_slot_open {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ R) m) :
    cap ≤ vkAlgMaxPoly1Len ∧
    ∃ oldLen pad : BitVec 64,
      (array64 hdrPtr [bufPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆
       VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m := by
  obtain ⟨mL, mR, hu, hdj, ⟨hCapLe, oldLen, pad, hB⟩, hR⟩ := sep_iff.mp hm
  exact ⟨hCapLe, oldLen, pad, fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)⟩

private theorem vk_sc_split_slot {base : BitVec 64} {cap len : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hLt : len < cap)
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * len)) (4 * (cap - len)) ⋆ F) m) :
    (VkAlgNumSlot (base + BitVec.ofNat 64 (32 * len)) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (len + 1))) (4 * (cap - (len + 1))) ⋆ F) m := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (cap - len)) 4 (by omega) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * len + 8 * 4 = 32 * (len + 1) by omega,
    show 4 * (cap - len) - 4 = 4 * (cap - (len + 1)) by omega] at hSp
  unfold VkAlgNumSlot; exact hSp

private theorem vk_sc_nil_buf (base : BitVec 64) (cap : Nat) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * cap) ⋆ F) m) :
    (VkAlgNumArrayAt base [] ⋆
      VkAlgWordSlots (base + BitVec.ofNat 64 (32 * ([] : List VkAlgNumModel).length))
        (4 * (cap - ([] : List VkAlgNumModel).length)) ⋆ F) m := by
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, vkAlgNumArrayAt_nil, BitVec.add_zero]
  exact fperm% hm

private theorem vk_sc_store_len_pack {hdrPtr bufPtr oldLen pad : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {done : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hCapLe : cap ≤ vkAlgMaxPoly1Len) (hLenLe : done.length ≤ cap)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n)
    (hNorm : ∀ hp : 0 < done.length, 0 < (done[done.length - 1]'(by omega)).len)
    (hm : (array64 hdrPtr [bufPtr, oldLen, BitVec.ofNat 64 cap, pad] ⋆
      VkAlgNumArrayAt bufPtr done ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * done.length)) (4 * (cap - done.length)) ⋆
      R) m) :
    storeOk m i64 (hdrPtr + 8#64) ∧
    (VkAlgPoly1BufAt hdrPtr bufPtr cap st done ⋆ R)
      (storeMem m i64 (hdrPtr + 8#64) (BitVec.ofNat 64 done.length)) := by
  obtain ⟨okL, hmL⟩ := store_array64 (BitVec.ofNat 64 done.length) (i := 1) (by simp)
    (fperm% hm : (array64 hdrPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmL
  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := done) (dlen := done.length)
    hCapLe (Nat.le_refl _) hLenLe (by simpa using hDoneIn) (by simpa using hNorm) (fperm% hmL)
  rw [List.take_length] at hPack
  exact ⟨okL, fperm% hPack⟩

private theorem vk_sc_snoc_in_arena {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {v : VkAlgNumModel} (hIn : ∀ n ∈ xs, VkAlgNumInArena st n) (hv : VkAlgNumInArena st v) :
    ∀ n ∈ xs ++ [v], VkAlgNumInArena st n := fun n hn => by
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with h | rfl
  · exact hIn n h
  · exact hv

private theorem vk_sc_snoc_lens {done src : List VkAlgNumModel} {i : Nat} {v : VkAlgNumModel}
    (hLen : done.length = i) (hLt : i < src.length) (hvLen : v.len = (src[i]'hLt).len)
    (hOld : ∀ k (hk : k < done.length) (hks : k < src.length),
      (done[k]'hk).len = (src[k]'hks).len) :
    ∀ k (hk : k < (done ++ [v]).length) (hks : k < src.length),
      ((done ++ [v])[k]'hk).len = (src[k]'hks).len := by
  intro k hk hks
  by_cases hkLt : k < done.length
  · rw [List.getElem_append_left hkLt]; exact hOld k hkLt hks
  · have hkEq : k = done.length := by simp at hk; omega
    subst hkEq; subst hLen; simpa using hvLen

private theorem vk_sc_scr_split {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots (numsPtr + 8448#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 9504#64) (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 10560#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 11616#64) (4 * 33) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆
     VkAlgWordSlots (polysPtr + 256#64) 4 ⋆ VkAlgWordSlots (polysPtr + 288#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 320#64) 4 ⋆ VkAlgWordSlots (polysPtr + 352#64) 4 ⋆ R) m := by
  have n1 := vkAlgWordSlots_split_sep (n := 4 * 396) (4 * 264) (by decide)
    (fperm% hm : (VkAlgWordSlots numsPtr (4 * 396) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 264)) = 8448#64 from rfl,
    show 4 * 396 - 4 * 264 = 4 * 132 by decide] at n1
  have n2 := vkAlgWordSlots_split_sep (n := 4 * 132) (4 * 33) (by decide)
    (fperm% n1 : (VkAlgWordSlots (numsPtr + 8448#64) (4 * 132) ⋆ _) m)
  rw [BitVec.add_assoc, show 8448#64 + BitVec.ofNat 64 (8 * (4 * 33)) = 9504#64 from rfl,
    show 4 * 132 - 4 * 33 = 4 * 99 by decide] at n2
  have n3 := vkAlgWordSlots_split_sep (n := 4 * 99) (4 * 33) (by decide)
    (fperm% n2 : (VkAlgWordSlots (numsPtr + 9504#64) (4 * 99) ⋆ _) m)
  rw [BitVec.add_assoc, show 9504#64 + BitVec.ofNat 64 (8 * (4 * 33)) = 10560#64 from rfl,
    show 4 * 99 - 4 * 33 = 4 * 66 by decide] at n3
  have n4 := vkAlgWordSlots_split_sep (n := 4 * 66) (4 * 33) (by decide)
    (fperm% n3 : (VkAlgWordSlots (numsPtr + 10560#64) (4 * 66) ⋆ _) m)
  rw [BitVec.add_assoc, show 10560#64 + BitVec.ofNat 64 (8 * (4 * 33)) = 11616#64 from rfl,
    show 4 * 66 - 4 * 33 = 4 * 33 by decide] at n4
  have p1 := vkAlgWordSlots_split_sep (n := 4 * 12) (4 * 8) (by decide)
    (fperm% n4 : (VkAlgWordSlots polysPtr (4 * 12) ⋆ _) m)
  rw [show BitVec.ofNat 64 (8 * (4 * 8)) = 256#64 from rfl,
    show 4 * 12 - 4 * 8 = 16 by decide] at p1
  have p2 := vkAlgWordSlots_split_sep (n := 16) 4 (by decide)
    (fperm% p1 : (VkAlgWordSlots (polysPtr + 256#64) 16 ⋆ _) m)
  rw [BitVec.add_assoc, show 256#64 + BitVec.ofNat 64 (8 * 4) = 288#64 from rfl,
    show 16 - 4 = 12 by decide] at p2
  have p3 := vkAlgWordSlots_split_sep (n := 12) 4 (by decide)
    (fperm% p2 : (VkAlgWordSlots (polysPtr + 288#64) 12 ⋆ _) m)
  rw [BitVec.add_assoc, show 288#64 + BitVec.ofNat 64 (8 * 4) = 320#64 from rfl,
    show 12 - 4 = 8 by decide] at p3
  have p4 := vkAlgWordSlots_split_sep (n := 8) 4 (by decide)
    (fperm% p3 : (VkAlgWordSlots (polysPtr + 320#64) 8 ⋆ _) m)
  rw [BitVec.add_assoc, show 320#64 + BitVec.ofNat 64 (8 * 4) = 352#64 from rfl,
    show 8 - 4 = 4 by decide] at p4
  exact fperm% p4

private theorem vk_sc_scr_join {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots (numsPtr + 8448#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 9504#64) (4 * 33) ⋆ VkAlgWordSlots (numsPtr + 10560#64) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + 11616#64) (4 * 33) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆
     VkAlgWordSlots (polysPtr + 256#64) 4 ⋆ VkAlgWordSlots (polysPtr + 288#64) 4 ⋆
     VkAlgWordSlots (polysPtr + 320#64) 4 ⋆ VkAlgWordSlots (polysPtr + 352#64) 4 ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m := by
  have p4 := vkAlgWordSlots_join_sep (base := polysPtr + 320#64) (n := 8) 4 (by decide)
    (by rw [show polysPtr + 320#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 352#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% hm)
  have p3 := vkAlgWordSlots_join_sep (base := polysPtr + 288#64) (n := 12) 4 (by decide)
    (by rw [show polysPtr + 288#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 320#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% p4)
  have p2 := vkAlgWordSlots_join_sep (base := polysPtr + 256#64) (n := 16) 4 (by decide)
    (by rw [show polysPtr + 256#64 + BitVec.ofNat 64 (8 * 4) = polysPtr + 288#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% p3)
  have p1 := vkAlgWordSlots_join_sep (base := polysPtr) (n := 4 * 12) (4 * 8) (by decide)
    (by rw [show BitVec.ofNat 64 (8 * (4 * 8)) = 256#64 from rfl]; exact fperm% p2)
  have n4 := vkAlgWordSlots_join_sep (base := numsPtr + 10560#64) (n := 4 * 66) (4 * 33) (by decide)
    (by rw [show numsPtr + 10560#64 + BitVec.ofNat 64 (8 * (4 * 33)) = numsPtr + 11616#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% p1)
  have n3 := vkAlgWordSlots_join_sep (base := numsPtr + 9504#64) (n := 4 * 99) (4 * 33) (by decide)
    (by rw [show numsPtr + 9504#64 + BitVec.ofNat 64 (8 * (4 * 33)) = numsPtr + 10560#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% n4)
  have n2 := vkAlgWordSlots_join_sep (base := numsPtr + 8448#64) (n := 4 * 132) (4 * 33) (by decide)
    (by rw [show numsPtr + 8448#64 + BitVec.ofNat 64 (8 * (4 * 33)) = numsPtr + 9504#64 by
          rw [BitVec.add_assoc]; rfl]; exact fperm% n3)
  have n1 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 396) (4 * 264) (by decide)
    (by rw [show BitVec.ofNat 64 (8 * (4 * 264)) = 8448#64 from rfl]; exact fperm% n2)
  exact fperm% n1

public theorem vk_sc_close_4slots {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot (polysPtr + 256#64) (numsPtr + 8448#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 288#64) (numsPtr + 9504#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 320#64) (numsPtr + 10560#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 352#64) (numsPtr + 11616#64) 33 ⋆
     VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ R) m) :
    (VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m := by
  have w1 := vkAlgPoly1BufSlot_to_words
    (fperm% hm : (VkAlgPoly1BufSlot (polysPtr + 256#64) _ _ ⋆ _) m)
  have w2 := vkAlgPoly1BufSlot_to_words
    (fperm% w1 : (VkAlgPoly1BufSlot (polysPtr + 288#64) _ _ ⋆ _) m)
  have w3 := vkAlgPoly1BufSlot_to_words
    (fperm% w2 : (VkAlgPoly1BufSlot (polysPtr + 320#64) _ _ ⋆ _) m)
  have w4 := vkAlgPoly1BufSlot_to_words
    (fperm% w3 : (VkAlgPoly1BufSlot (polysPtr + 352#64) _ _ ⋆ _) m)
  exact vk_sc_scr_join (fperm% w4)

private theorem vk_sc_neg_elem_store {hdrPtr bufPtr : BitVec 64} {j : Nat}
    {st : VkAlgArenaState} {snCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hJLt : j < snCs.length) (hPos : 0 < (snCs[j]'hJLt).len)
    (hm : (VkAlgPoly1BufAt hdrPtr bufPtr 33 st snCs ⋆ R) m) :
    let el := snCs[j]'hJLt
    let negN := (BitVec.ofNat 64 el.neg ^^^ 1#64).toNat
    let nv : VkAlgNumModel := { el with neg := negN }
    loadVal m i64 hdrPtr = some bufPtr ∧
    loadVal m i64 (bufPtr + BitVec.ofNat 64 (32 * j) + 16#64) = some (BitVec.ofNat 64 el.neg) ∧
    storeOk m i64 (bufPtr + BitVec.ofNat 64 (32 * j) + 16#64) ∧
    (VkAlgPoly1BufAt hdrPtr bufPtr 33 st (snCs.set j nv) ⋆ R)
      (storeMem m i64 (bufPtr + BitVec.ofNat 64 (32 * j) + 16#64)
        (BitVec.ofNat 64 el.neg ^^^ 1#64)) := by
  obtain ⟨mL, mR, hu, hdj, ⟨hLenLe, hCapLe, hIn, hNorm, padBv, hB⟩, hR⟩ := sep_iff.mp hm
  have hmB : (array64 hdrPtr [bufPtr, BitVec.ofNat 64 snCs.length, BitVec.ofNat 64 33, padBv] ⋆
      VkAlgNumArrayAt bufPtr snCs ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * snCs.length)) (4 * (33 - snCs.length)) ⋆
      R) m := fperm% (sep_iff.mpr ⟨mL, mR, hu, hdj, hB, hR⟩)
  have hLdC : loadVal m i64 hdrPtr = some bufPtr := by
    simpa using loadVal_array64 (i := 0) (by simp) (fperm% hmB : (array64 hdrPtr _ ⋆ _) m)
  have hSp := vkAlgNumArrayAt_split_elem hJLt (fperm% hmB : (VkAlgNumArrayAt bufPtr snCs ⋆ _) m)
  obtain ⟨mE, mF, huE, hdjE, ⟨ho, hl, hn, hp, hArrE⟩, hF⟩ := sep_iff.mp
    (fperm% hSp : (VkAlgNumAt (bufPtr + BitVec.ofNat 64 (32 * j)) (snCs[j]'hJLt) ⋆ _) m)
  have hM0 : (array64 (bufPtr + BitVec.ofNat 64 (32 * j)) (vkAlgNumWords (snCs[j]'hJLt)) ⋆
      Eq mF) m := sep_iff.mpr ⟨mE, mF, huE, hdjE, hArrE, rfl⟩
  unfold vkAlgNumWords at hM0
  have hLdNeg : loadVal m i64 (bufPtr + BitVec.ofNat 64 (32 * j) + 16#64) =
      some (BitVec.ofNat 64 (snCs[j]'hJLt).neg) := by
    simpa using loadVal_array64 (i := 2) (by simp) hM0
  let el := snCs[j]'hJLt
  let negN := (BitVec.ofNat 64 el.neg ^^^ 1#64).toNat
  obtain ⟨oNeg, hM1⟩ := store_array64 (BitVec.ofNat 64 el.neg ^^^ 1#64) (i := 2) (by simp) hM0
  simp only [List.set_cons_succ, List.set_cons_zero] at oNeg hM1
  obtain ⟨mE1, _, hu1, hdj1, hArr1, rfl⟩ := sep_iff.mp hM1
  have hAt1 : VkAlgNumAt (bufPtr + BitVec.ofNat 64 (32 * j)) { el with neg := negN } mE1 :=
    ⟨ho, hl, BitVec.isLt _, hp, by
      unfold vkAlgNumWords; dsimp only [negN]
      rwa [show BitVec.ofNat 64 (BitVec.ofNat 64 el.neg ^^^ 1#64).toNat =
        BitVec.ofNat 64 el.neg ^^^ 1#64 from
        BitVec.eq_of_toNat_eq (vkAlg_bv64_ofNat_toNat (BitVec.isLt _))]⟩
  have hJoin := vkAlgNumArrayAt_join_elem hJLt (x := { el with neg := negN })
    (fperm% (sep_iff.mpr ⟨mE1, mF, hu1, hdj1, hAt1, hF⟩))
  have hElIn := hIn el (List.getElem_mem hJLt)
  have hNvIn : VkAlgNumInArena st { el with neg := negN } := by
    have hNegLe := hElIn.2.2.2.1
    have hXLe : negN ≤ 1 := by
      have h1 : el.neg = 0 ∨ el.neg = 1 := by omega
      rcases h1 with h1 | h1 <;> simp [negN, h1]
    exact ⟨hElIn.1, vkAlgNumWf_mk hElIn.2.1 hElIn.2.2.1 hXLe
      (fun hz => by dsimp only [el] at hz; omega) hElIn.2.2.2.2.2.1 hElIn.2.2.2.2.2.2⟩
  have hIn' : ∀ n ∈ snCs.set j { el with neg := negN }, VkAlgNumInArena st n := fun n hn => by
    rcases List.mem_or_eq_of_mem_set hn with h | rfl
    · exact hIn n h
    · exact hNvIn
  have hNorm' : ∀ hp : 0 < (snCs.set j { el with neg := negN }).length,
      0 < ((snCs.set j { el with neg := negN })[(snCs.set j { el with neg := negN }).length - 1]'
        (by omega)).len := by
    intro hp
    let sn' := snCs.set j { el with neg := negN }
    have hEqL : sn'.length = snCs.length := List.length_set
    have hLast : (sn'[sn'.length - 1]'(by omega)).len = (sn'[snCs.length - 1]'(by omega)).len := by
      simp only [sn', List.length_set]
    change 0 < (sn'[sn'.length - 1]'(by omega)).len
    rw [hLast]
    by_cases hEq : snCs.length - 1 = j
    · subst hEq; simp only [sn', List.getElem_set_self]; exact hPos
    · simp only [sn']; rw [List.getElem_set_ne (Ne.symm hEq)]; exact hNorm (by omega)
  obtain ⟨mB1, mR1, huB1, hdjB1, hB1, hR1⟩ := sep_iff.mp
    (fperm% hJoin : ((array64 hdrPtr _ ⋆
      VkAlgNumArrayAt bufPtr (snCs.set j { el with neg := negN }) ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * snCs.length)) (4 * (33 - snCs.length))) ⋆ R) _)
  rw [← List.length_set (a := { el with neg := negN }) (i := j) (as := snCs)] at hB1
  exact ⟨hLdC, hLdNeg, oNeg, sep_iff.mpr ⟨mB1, mR1, huB1, hdjB1,
    ⟨by rw [List.length_set]; exact hLenLe, hCapLe, hIn', hNorm', padBv, hB1⟩, hR1⟩⟩

public theorem vk_sc_norm_of_buf {st : VkAlgArenaState} {cs : List VkAlgNumModel}
    (hIn : ∀ n ∈ cs, VkAlgNumInArena st n)
    (hNorm : ∀ hp : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) :
    vkAlgPoly1Norm (cs.map (vkAlgNumVal st.limbs)) = cs.map (vkAlgNumVal st.limbs) := by
  by_cases h0 : cs.length = 0
  · have hnil := List.eq_nil_of_length_eq_zero h0; subst hnil; rfl
  · have hPos : 0 < cs.length := by omega
    have hTop := hNorm hPos
    have hNe : (cs.map (vkAlgNumVal st.limbs)).getD
        ((cs.map (vkAlgNumVal st.limbs)).length - 1) 0 ≠ 0 := by
      rw [List.length_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
      intro hz
      have hmem : cs[cs.length - 1]'(by omega) ∈ cs := List.getElem_mem (by omega)
      have := (vkAlgNumVal_eq_zero_iff (hIn _ hmem).2).mp hz; omega
    have htake := vkAlgPoly1Norm_take_trailing (p := cs.map (vkAlgNumVal st.limbs))
      (dlen := (cs.map (vkAlgNumVal st.limbs)).length) (Nat.le_refl _) (Or.inr hNe)
      (fun _ h1 h2 => by omega)
    rw [List.take_length] at htake; exact htake.symm

@[expose] public def vk_sc_sign (s : Int) : Prop := s = -1 ∨ s = 0 ∨ s = 1

public theorem vk_sc_intSign_sign (z : Int) : vk_sc_sign (vkAlgIntSign z) := by
  unfold vk_sc_sign vkAlgIntSign; split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

public theorem vk_sc_realSign_sign (x : CReal) : vk_sc_sign (vkAlgRealSign x) := by
  unfold vk_sc_sign vkAlgRealSign; split
  · exact Or.inr (Or.inr rfl)
  · split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem vk_sc_bv_ofInt_inj {a b : Int} (ha : vk_sc_sign a) (hb : vk_sc_sign b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

@[expose] public def vk_sc_last (xs : List Int) : Int :=
  xs.foldl (fun l s => if s = 0 then l else s) 0

public theorem vk_sc_last_sign (xs : List Int) (hAll : ∀ s ∈ xs, vk_sc_sign s) :
    vk_sc_sign (vk_sc_last xs) := by
  have haux : ∀ (ys : List Int) (l : Int), vk_sc_sign l → (∀ s ∈ ys, vk_sc_sign s) →
      vk_sc_sign (ys.foldl (fun a s => if s = 0 then a else s) l) := by
    intro ys; induction ys with
    | nil => intro l hl _; exact hl
    | cons y rest ih =>
      intro l hl hall
      simp only [List.foldl_cons]
      apply ih _ (by
        by_cases hy : y = 0
        · simpa [hy] using hl
        · simpa [hy] using hall y (List.mem_cons_self ..))
        (fun z hz => hall z (List.mem_cons_of_mem _ hz))
  exact haux xs 0 (Or.inr (Or.inl rfl)) hAll

private theorem vk_sc_last_snoc (xs : List Int) (s : Int) :
    vk_sc_last (xs ++ [s]) = if s = 0 then vk_sc_last xs else s := by
  unfold vk_sc_last; rw [List.foldl_append]; rfl

private theorem vk_sc_signVar_snoc (xs : List Int) (s : Int)
    (hAll : ∀ x ∈ xs, vk_sc_sign x) (hs : vk_sc_sign s) :
    vkAlgSignVar (xs ++ [s]) =
      vkAlgSignVar xs + (if s ≠ 0 ∧ vk_sc_last xs ≠ 0 ∧ vk_sc_last xs ≠ s then 1 else 0) := by
  have haux : ∀ (ys : List Int) (l : Int), vk_sc_sign l → (∀ x ∈ ys, vk_sc_sign x) →
      vkAlgSignVarAux l (ys ++ [s]) =
        vkAlgSignVarAux l ys +
          let lf := ys.foldl (fun a x => if x = 0 then a else x) l
          if s ≠ 0 ∧ lf ≠ 0 ∧ lf ≠ s then 1 else 0 := by
    intro ys; induction ys with
    | nil =>
      intro l hl _
      simp only [List.nil_append, List.foldl_nil, vkAlgSignVarAux, Nat.zero_add]
      by_cases hs0 : s = 0
      · simp [hs0]
      · simp only [hs0, ↓reduceIte, ne_eq, not_false_eq_true, true_and, Nat.add_zero]
        have hiff : (l ≠ 0 ∧ l * s < 0) ↔ (l ≠ 0 ∧ l ≠ s) := by
          rcases hl with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> simp at hs0 ⊢
        by_cases h1 : l ≠ 0 ∧ l ≠ s
        · simp [h1, hiff.mpr h1]
        · simp [h1, show ¬ (l ≠ 0 ∧ l * s < 0) from fun h => h1 (hiff.mp h)]
    | cons y rest ih =>
      intro l hl hall
      simp only [List.cons_append, List.foldl_cons, vkAlgSignVarAux]
      by_cases hy : y = 0
      · simp only [hy, ↓reduceIte]
        exact ih l hl (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      · simp only [hy, ↓reduceIte]
        rw [ih y (hall y (List.mem_cons_self ..))
          (fun z hz => hall z (List.mem_cons_of_mem _ hz)), Nat.add_assoc]
  exact haux xs 0 (Or.inr (Or.inl rfl)) hAll

public theorem vk_sc_signVar_le_len (xs : List Int) : vkAlgSignVar xs ≤ xs.length := by
  have haux : ∀ (ys : List Int) (l : Int), vkAlgSignVarAux l ys ≤ ys.length := by
    intro ys; induction ys with
    | nil => intro _; exact Nat.zero_le _
    | cons y rest ih =>
      intro l; simp only [vkAlgSignVarAux, List.length_cons]
      split
      · exact Nat.le_trans (ih l) (Nat.le_succ _)
      · have := ih y; split <;> omega
  exact haux xs 0

private theorem vk_sc_rat_valid_of_den {limbs : List Nat} {r : VkAlgRatModel}
    (hWf : VkAlgNumWf limbs r.den) (hPos : 0 < r.den.len) (hNeg : r.den.neg = 0) :
    (r.toRat limbs).Valid := by
  unfold VkAlgRatModel.toRat VkAlgRat.Valid vkAlgNumVal
  simp only [hNeg, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  have hMag := vkAlgNumVal_mag_pos hWf hPos; omega

section VkScCRealMath

private noncomputable def vkScPowNC (x : CReal) : Nat → CReal
  | 0 => (1 : CReal)
  | n + 1 => x * vkScPowNC x n

private noncomputable def vkScZPowNC (x : CReal) : Int → CReal
  | .ofNat n => vkScPowNC x n
  | .negSucc n => (vkScPowNC x (n + 1))⁻¹

private noncomputable local instance : Pow CReal Nat := ⟨vkScPowNC⟩
private noncomputable local instance : Pow CReal Int := ⟨vkScZPowNC⟩

private theorem vkSc_zpow_neg (a : CReal) (n : Int) :
    vkScZPowNC a (-n) = (vkScZPowNC a n)⁻¹ := by
  cases n with
  | ofNat k => cases k with | zero => exact vkAlg_inv_one.symm | succ _ => rfl
  | negSucc j => exact (vkAlg_inv_inv (vkScPowNC a (j + 1))).symm

private noncomputable local instance : Lean.Grind.Field CReal where
  nsmul := ⟨fun (n : Nat) (a : CReal) => (n : CReal) * a⟩
  zsmul := ⟨fun (i : Int) (a : CReal) => (i : CReal) * a⟩
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  add_zero := CReal.add_zero
  neg_add_cancel := CReal.neg_add_cancel
  sub_eq_add_neg := CReal.sub_eq_add_neg
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  mul_one := CReal.mul_one
  one_mul := CReal.one_mul
  left_distrib := CReal.mul_add
  right_distrib := CReal.add_mul
  zero_mul := CReal.zero_mul
  mul_zero := CReal.mul_zero
  pow_zero _ := rfl
  pow_succ a n := CReal.mul_comm a (vkScPowNC a n)
  ofNat_succ n := by
    change CReal.ofRat ((n + 1 : Nat) : Rat) = CReal.ofRat (n : Rat) + CReal.ofRat 1
    rw [Rat.natCast_add, CReal.ofRat_add]; rfl
  intCast_neg i := by
    change CReal.ofRat ((-i : Int) : Rat) = -CReal.ofRat (i : Rat)
    rw [Rat.intCast_neg, CReal.ofRat_neg]
  neg_zsmul i a := by
    change CReal.ofRat ((-i : Int) : Rat) * a = -(CReal.ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, CReal.ofRat_neg, CReal.neg_mul]
  div_eq_mul_inv := CReal.div_eq_mul_inv
  zero_ne_one := CReal.one_ne_zero.symm
  inv_zero := CReal.inv_zero
  mul_inv_cancel := CReal.mul_inv_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by rw [← Int.natCast_add_one]; exact CReal.mul_comm a (vkScPowNC a n)
  zpow_neg := vkSc_zpow_neg

private local instance : Std.IsLinearOrder CReal where
  le_refl := CReal.le_refl
  le_trans _ _ _ := CReal.le_trans
  le_antisymm _ _ := CReal.le_antisymm
  le_total := CReal.le_total

private local instance : Std.LawfulOrderLT CReal where
  lt_iff := vkAlg_lt_iff

private local instance : Lean.Grind.OrderedAdd CReal where
  add_le_left_iff {a b} c := ⟨CReal.add_le_add_right c, fun h => by
    have h' := CReal.add_le_add_right (-c) h
    rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero,
      CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h'⟩

private theorem vk_sc_ratCmp_real {ra rb : VkAlgRat} (ha : ra.Valid) (hb : rb.Valid) :
    (vkAlgRatCmp ra rb = 0 → vkAlgRatToReal ra = vkAlgRatToReal rb) ∧
    (vkAlgRatCmp ra rb < 0 → vkAlgRatToReal ra < vkAlgRatToReal rb) := by
  have hda : (0 : CReal) < CReal.ofRat (ra.den : Rat) := vkAlg_ofInt_pos ha
  have hdb : (0 : CReal) < CReal.ofRat (rb.den : Rat) := vkAlg_ofInt_pos hb
  have hdaNe : CReal.ofRat (ra.den : Rat) ≠ 0 := hda.2.symm
  have hdbNe : CReal.ofRat (rb.den : Rat) ≠ 0 := hdb.2.symm
  unfold vkAlgRatCmp vkAlgIntSign
  constructor
  · intro h0
    have hz : ra.num * rb.den - rb.num * ra.den = 0 := by
      split at h0; · omega
      · split at h0; · omega
        · omega
    have hcr : CReal.ofRat (ra.num : Rat) * CReal.ofRat (rb.den : Rat) =
        CReal.ofRat (rb.num : Rat) * CReal.ofRat (ra.den : Rat) := by
      have h1 : ra.num * rb.den = rb.num * ra.den := by omega
      have h2 := congrArg (fun z : Int => CReal.ofRat (z : Rat)) h1
      rwa [vkAlg_ofInt_mul, vkAlg_ofInt_mul] at h2
    unfold vkAlgRatToReal
    grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hdaNe, CReal.mul_inv_cancel hdbNe]
  · intro hlt
    have hneg : ra.num * rb.den - rb.num * ra.den < 0 := by
      split at hlt; · assumption
      · split at hlt; · omega
        · omega
    have hpos : (0 : Int) < rb.num * ra.den - ra.num * rb.den := by omega
    have hdiff : (0 : CReal) < CReal.ofRat (rb.num : Rat) * CReal.ofRat (ra.den : Rat) -
        CReal.ofRat (ra.num : Rat) * CReal.ofRat (rb.den : Rat) := by
      have h1 := vkAlg_ofInt_pos hpos
      rw [vkAlg_ofInt_sub, vkAlg_ofInt_mul, vkAlg_ofInt_mul] at h1; exact h1
    have hinvP : (0 : CReal) < (CReal.ofRat (ra.den : Rat))⁻¹ * (CReal.ofRat (rb.den : Rat))⁻¹ := by
      have := vkAlg_mul_lt_of_pos_right (vkAlg_inv_pos hda) (vkAlg_inv_pos hdb)
      rwa [CReal.zero_mul] at this
    have hmul := vkAlg_mul_lt_of_pos_right hdiff hinvP
    rw [CReal.zero_mul] at hmul
    have hmulEq : (CReal.ofRat (rb.num : Rat) * CReal.ofRat (ra.den : Rat) -
        CReal.ofRat (ra.num : Rat) * CReal.ofRat (rb.den : Rat)) *
        ((CReal.ofRat (ra.den : Rat))⁻¹ * (CReal.ofRat (rb.den : Rat))⁻¹) =
        vkAlgRatToReal rb - vkAlgRatToReal ra := by
      unfold vkAlgRatToReal
      grind [CReal.div_eq_mul_inv, CReal.mul_inv_cancel hdaNe, CReal.mul_inv_cancel hdbNe]
    rw [hmulEq] at hmul; grind

private theorem vk_sc_roots_eq_zero (p : List Int) (x : CReal) : vkAlgRealRootsIn p x x 0 :=
  ⟨fun _ => rfl, fun _ => ⟨[], List.Pairwise.nil, rfl, fun r => by
    simp only [List.not_mem_nil, false_iff]; rintro ⟨h1, h2, _⟩
    exact h1.2 (CReal.le_antisymm h1.1 h2)⟩⟩

public theorem vk_sc_roots_of_sf_le1 {p sf : List Int} (hsf : vkAlgPoly1IsSquarefreeOf p sf)
    (hNorm : vkAlgPoly1Norm sf = sf) (hLe1 : sf.length ≤ 1) :
    vkAlgRealRootsAll p 0 ∧ ∀ a b : CReal, vkAlgRealRootsIn p a b 0 := by
  by_cases h0 : sf = []
  · have hp0 : vkAlgPoly1Norm p = [] := hsf.1.mpr h0
    exact ⟨⟨fun _ => rfl, fun h => absurd hp0 h⟩, fun _ _ => ⟨fun _ => rfl, fun h => absurd hp0 h⟩⟩
  · have hpNe : vkAlgPoly1Norm p ≠ [] := fun h => h0 (hsf.1.mp h)
    have hNoRoot : ∀ r : CReal, vkAlgEvalPoly1Real p r ≠ 0 := by
      intro r hr0
      have hsr := (hsf.2.2.2.1 r).mpr hr0
      have hlastNe : sf.getLast h0 ≠ 0 := by
        have h1 := vkAlgPoly1Norm_last_ne (p := sf) (by rw [hNorm]; exact h0)
        simpa [hNorm] using h1
      match sf, hLe1, h0, hlastNe, hsr with
      | [c0], _, _, hc0, h1 =>
        simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.add_zero] at h1
        exact vkAlg_ofInt_ne_zero hc0 h1
    exact ⟨⟨fun h => absurd h hpNe, fun _ => ⟨[], List.Pairwise.nil, rfl, fun r => by
        simp [hNoRoot r]⟩⟩,
      fun _ _ => ⟨fun h => absurd h hpNe, fun _ => ⟨[], List.Pairwise.nil, rfl, fun r => by
        simp [hNoRoot r]⟩⟩⟩

private theorem vk_sc_deriv_prim_ne_nil {s0 : List Int} (hNorm : vkAlgPoly1Norm s0 = s0)
    (hGe2 : 2 ≤ s0.length) : vkAlgPoly1PrimPart (vkAlgPoly1Deriv s0) ≠ [] := by
  have hne : s0 ≠ [] := by intro h0; subst h0; simp at hGe2
  have hlastNe : s0.getLast hne ≠ 0 := by
    have h1 := vkAlgPoly1Norm_last_ne (p := s0) (by rw [hNorm]; exact hne)
    simpa [hNorm] using h1
  have hdNe : vkAlgPoly1Norm (vkAlgPoly1Deriv s0) ≠ [] := by
    intro h0
    have hget := congrArg (fun l : List Int => l.getD (s0.length - 2) 0) h0
    rw [vkAlgPoly1Norm_getD, List.getD_nil] at hget
    have haux : ∀ (idx : Nat) (l : List Int) (k : Nat),
        (vkAlgPoly1DerivAux idx l).getD k 0 = ((idx + k : Nat) : Int) * l.getD k 0 := by
      intro idx l; induction l generalizing idx with
      | nil => intro k; simp [vkAlgPoly1DerivAux]
      | cons c rest ih =>
        intro k; cases k with
        | zero => simp [vkAlgPoly1DerivAux]
        | succ k' =>
          simp only [vkAlgPoly1DerivAux, List.getD_cons_succ]
          rw [ih (idx + 1) k', show idx + 1 + k' = idx + (k' + 1) by omega]
    cases s0 with
    | nil => simp at hGe2
    | cons a rest =>
      simp only [vkAlgPoly1Deriv, List.length_cons, vkAlgPoly1Norm_getD] at hget hGe2
      rw [show rest.length + 1 - 2 = rest.length - 1 by omega,
        haux 1 rest (rest.length - 1)] at hget
      have hrne : rest ≠ [] := by intro h; subst h; simp at hGe2
      have hlastR : rest.getD (rest.length - 1) 0 = (a :: rest).getLast hne := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getLast_cons hrne, List.getLast_eq_getElem]
      rw [hlastR] at hget
      have hnz : ((1 + (rest.length - 1) : Nat) : Int) ≠ 0 := by omega
      exact (Int.mul_eq_zero.mp hget).elim hnz hlastNe
  intro hpp0
  have hc0 : vkAlgPoly1Content (vkAlgPoly1Deriv s0) = 0 := by
    by_cases hg : vkAlgPoly1Content (vkAlgPoly1Deriv s0) = 0
    · exact hg
    · exfalso
      obtain ⟨c, _, heq⟩ := vkAlgPoly1PrimPart_scale (vkAlgPoly1Deriv s0)
      rw [hpp0] at heq; exact hdNe (by rw [← heq]; rfl)
  exact hdNe ((vkAlgPoly1Content_eq_zero_iff_norm _).mp hc0)

private theorem vk_sc_neg_num_val {st : VkAlgArenaState} {el : VkAlgNumModel}
    (hIn : VkAlgNumInArena st el) (_hPos : 0 < el.len) :
    vkAlgNumVal st.limbs { el with neg := (BitVec.ofNat 64 el.neg ^^^ 1#64).toNat } =
      -vkAlgNumVal st.limbs el := by
  have hNegLe := hIn.2.2.2.1; unfold vkAlgNumVal vkAlgNumSlice
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hNegLe with h0 | h1 <;> simp [*]

private theorem vk_sc_sturm_step_rel {s0 s1 sp sn0 sn : List Int} {c : Int} {q : List Int}
    (hc : 0 < c)
    (hRem : vkAlgPoly1Eq (vkAlgPoly1Scale c s0) (vkAlgPoly1Add (vkAlgPoly1Mul q s1) sp))
    (hPrim : sn0 = vkAlgPoly1PrimPart sp) (hNeg : sn = vkAlgPoly1Neg sn0) :
    (∃ (c' d' : Int) (q' : List Int), 0 < c' ∧ 0 < d' ∧
      vkAlgPoly1Eq (vkAlgPoly1Scale c' s0)
        (vkAlgPoly1Sub (vkAlgPoly1Mul q' s1) (vkAlgPoly1Scale d' sn))) ∧
    (sn = [] → vkAlgPoly1DividesQ s1 s0) := by
  obtain ⟨d, hd, hsp⟩ := vkAlgPoly1PrimPart_scale sp
  rw [← hPrim] at hsp
  have hnegEv : ∀ x : CReal, vkAlgEvalPoly1Real sn x = -vkAlgEvalPoly1Real sn0 x := by
    intro x; rw [hNeg]; unfold vkAlgPoly1Neg
    have haux : ∀ l : List Int,
        vkAlgEvalPoly1Real (l.map fun z => -z) x = -vkAlgEvalPoly1Real l x := by
      intro l; induction l with
      | nil => simp only [List.map_nil, vkAlgEvalPoly1Real]; grind
      | cons a rest ih =>
        simp only [List.map_cons, vkAlgEvalPoly1Real, ih]
        have h1 : CReal.ofRat ((-a : Int) : Rat) = -CReal.ofRat (a : Rat) := by
          have := vkAlg_ofInt_sub 0 a; simp only [Int.zero_sub] at this
          rw [this]; change (0 : CReal) - _ = _; grind
        rw [h1]; grind
    exact haux sn0
  have hrel : vkAlgPoly1Eq (vkAlgPoly1Scale c s0)
      (vkAlgPoly1Sub (vkAlgPoly1Mul q s1) (vkAlgPoly1Scale d sn)) := by
    rw [vkAlgPoly1Eq_iff_evalReal]; intro x
    have h1 := vkAlgPoly1Eq_evalReal hRem x
    have h2 := vkAlgPoly1Eq_evalReal hsp x
    rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_add, vkAlgEvalPoly1Real_mul] at h1
    rw [vkAlgEvalPoly1Real_scale] at h2
    rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_sub, vkAlgEvalPoly1Real_mul,
      vkAlgEvalPoly1Real_scale, hnegEv x]
    grind
  refine ⟨⟨c, d, q, hc, hd, hrel⟩, fun hsn0 => ⟨c, q, by omega, ?_⟩⟩
  rw [vkAlgPoly1Eq_iff_evalReal]; intro x
  have h1 := vkAlgPoly1Eq_evalReal hrel x
  rw [hsn0] at h1
  rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_sub, vkAlgEvalPoly1Real_mul,
    vkAlgEvalPoly1Real_scale] at h1
  simp only [vkAlgEvalPoly1Real, CReal.mul_zero, CReal.sub_zero] at h1
  rw [vkAlgEvalPoly1Real_scale, vkAlgEvalPoly1Real_mul]; exact h1

end VkScCRealMath

public theorem vk_sc_call_prim_part_buf_ret {Γ : Env}
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    {arenaPtr pPtr pCPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64} {pCap outCap : Nat}
    {st : VkAlgArenaState} {pCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R) m)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      outCs.map (vkAlgNumVal st'.limbs) = vkAlgPoly1PrimPart (pCs.map (vkAlgNumVal st.limbs)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_prim_part"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_sc_wf_of_prefix12 (fperm% hm)
  obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
    (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap) ⋆ (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R)) m)
  obtain ⟨_, _, hPIn, _, _, _, _, pad, _, hPRo⟩ := vk_sc_poly1BufAt_ro hRest
  apply wp_call_of_spec; apply hPrim; dsimp only [vals, Arg.val, brepVkAlgPoly1PrimPartSpec]
  refine ⟨limbsPtr, tmpPtr, outCPtr, st, ⟨pCs, pCap, pad⟩, outCap, Eq mRest, hPIn,
    fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
    fun mF hmF => by subst hmF; exact hPRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
      exact hErr rc st' m' hRc hNe hWf' hExt'
        (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨outCs, hVal, hm'⟩ := h1Ok h1
      have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
      rw [h1]; exact hOk st' outCs m' hWf' hExt' hVal
        (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))

public theorem vk_sc_call_deriv_buf_ret {Γ : Env}
    (hDeriv : Γ.Has "brep_vkalg_poly1_deriv" brepVkAlgPoly1DerivSpec)
    {arenaPtr pPtr pCPtr outPtr limbsPtr tmpPtr outCPtr : BitVec 64} {pCap outCap : Nat}
    {st : VkAlgArenaState} {pCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R) m)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      outCs.map (vkAlgNumVal st'.limbs) = vkAlgPoly1Deriv (pCs.map (vkAlgNumVal st.limbs)) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_deriv"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_sc_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hDeriv; dsimp only [vals, Arg.val, brepVkAlgPoly1DerivSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ outPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hOP : outPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr h))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap) ⋆ (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R)) m)
    obtain ⟨_, _, hPIn, _, _, _, _, pad, _, hPRo⟩ := vk_sc_poly1BufAt_ro hRest
    refine ⟨hAP, hPP, hOP, limbsPtr, tmpPtr, outCPtr, st, ⟨pCs, pCap, pad⟩, outCap, Eq mRest,
      hPIn, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact hPRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨dp, hDVal, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' dp m' hWf' hExt' hDVal
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))

public theorem vk_sc_call_pseudo_rem_buf_ret {Γ : Env}
    (hPrem : Γ.Has "brep_vkalg_poly1_pseudo_rem" brepVkAlgPoly1PseudoRemSpec)
    {arenaPtr aPtr aCPtr bPtr bCPtr outPtr outCPtr scrPtr limbsPtr tmpPtr
      numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {aCap bCap outCap nCap pCap bCapS rCap : Nat}
    {st : VkAlgArenaState} {aCs bCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
      VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ R) m)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCapS rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
       VkAlgPoly1BufAt aPtr aCPtr aCap st' aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st' bCs ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (outCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (∃ (c : Int) (q : List Int), 0 < c ∧
        vkAlgPoly1Eq (vkAlgPoly1Scale c (aCs.map (vkAlgNumVal st.limbs)))
          (vkAlgPoly1Add (vkAlgPoly1Mul q (bCs.map (vkAlgNumVal st.limbs)))
            (outCs.map (vkAlgNumVal st'.limbs)))) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
       VkAlgPoly1BufAt aPtr aCPtr aCap st' aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st' bCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_pseudo_rem"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_sc_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hPrem; dsimp only [vals, Arg.val, brepVkAlgPoly1PseudoRemSpec]
  by_cases hN : arenaPtr = 0#64 ∨ aPtr = 0#64 ∨ bPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hApP : aPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hBP : bPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hOP : outPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hSP : scrPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr (Or.inr h))))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
        VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33)) ⋆
        (VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ R)) m)
    obtain ⟨_, _, hAIn, _, _, _, _, padA, _, hARo⟩ := vk_sc_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆ _) mRest)
    obtain ⟨_, _, hBIn, _, _, _, _, padB, _, hBRo⟩ := vk_sc_poly1BufAt_ro
      (fperm% hRest : (VkAlgPoly1BufAt bPtr bCPtr bCap st bCs ⋆ _) mRest)
    obtain ⟨mAB, mR, huR, hdjR, hAB, hRm⟩ := sep_iff.mp
      (fperm% hRest : ((VkAlgPoly1BufAt aPtr aCPtr aCap st aCs ⋆
        VkAlgPoly1BufAt bPtr bCPtr bCap st bCs) ⋆ R) mRest)
    have hSRoRest := vkAlgScratchHdrRoAt_lift
      (sep_iff.mpr ⟨mAB, mR, huR, hdjR, hAB, rfl⟩) (hSRo mR hRm)
    refine ⟨hAP, hApP, hBP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr,
      ratsPtr, nCap, pCap, bCapS, rCap, outCap, st, ⟨aCs, aCap, padA⟩, ⟨bCs, bCap, padB⟩,
      Eq mRest, hAIn, hBIn, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact ⟨hARo, hBRo, hSRoRest⟩, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        have hm2 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm1 : (VkAlgPoly1BufAt aPtr _ _ _ _ ⋆ _) m')
        have hm3 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm2 : (VkAlgPoly1BufAt bPtr _ _ _ _ ⋆ _) m')
        exact hErr rc st' m' hRc hNe hWf' hExt' (fperm% hm3)
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨outCs, _, _, _, hRemId, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        have hm2 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm1 : (VkAlgPoly1BufAt aPtr _ _ _ _ ⋆ _) m')
        have hm3 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm2 : (VkAlgPoly1BufAt bPtr _ _ _ _ ⋆ _) m')
        rw [h1]; exact hOk st' outCs m' hWf' hExt' hRemId (fperm% hm3)

public theorem vk_sc_call_squarefree_ret {Γ : Env}
    (hSf : Γ.Has "brep_vkalg_poly1_squarefree" brepVkAlgPoly1SquarefreeSpec)
    {arenaPtr pPtr outPtr outCPtr scrPtr limbsPtr tmpPtr
      numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {outCap nCap pCap bCap rCap : Nat} {st : VkAlgArenaState} {poly : VkAlgPoly1Model}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hIn : ∀ n ∈ poly.coeffs, VkAlgNumInArena st n)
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
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_squarefree"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_sc_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hSf; dsimp only [vals, Arg.val, brepVkAlgPoly1SquarefreeSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ outPtr = 0#64 ∨ scrPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hOP : outPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hSP : scrPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr h)))
    refine ⟨hAP, hPP, hOP, hSP, limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, outCap, st, poly, R, hIn, hm, hRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨outCs, hSfVal, hm'⟩ := h1Ok h1
        rw [h1]; exact hOk st' outCs m' hWf' hExt' hSfVal hm'

private theorem vk_sc_call_eval_rat_sgn_buf_ret {Γ : Env}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr pPtr pCPtr xPtr sgnPtr limbsPtr tmpPtr oldSgn : BitVec 64} {pCap : Nat}
    {st : VkAlgArenaState} {pCs : List VkAlgNumModel} {qx : VkAlgRatModel}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInXN : VkAlgNumInArena st qx.num) (hInXD : VkAlgNumInArena st qx.den)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 sgnPtr oldSgn ⋆
      VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R) m)
    (hXRo : ∀ mR, R mR → VkAlgRatRoAt xPtr qx mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnPtr oldSgn ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' → Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       cell64 sgnPtr (BitVec.ofInt 64 (vkAlgIntSign (vkAlgEvalPoly1Hom
         (pCs.map (vkAlgNumVal st.limbs)) (vkAlgNumVal st.limbs qx.num)
         (vkAlgNumVal st.limbs qx.den)))) ⋆
       VkAlgPoly1BufAt pPtr pCPtr pCap st' pCs ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_eval_rat_sgn"
      (Arg.var arenaPtr, Arg.var pPtr, Arg.var xPtr, Arg.var sgnPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  have hWf := vk_sc_wf_of_prefix12 (fperm% hm)
  apply wp_call_of_spec; apply hEval; dsimp only [vals, Arg.val, brepVkAlgPoly1EvalRatSgnSpec]
  by_cases hN : arenaPtr = 0#64 ∨ pPtr = 0#64 ∨ xPtr = 0#64 ∨ sgnPtr = 0#64
  · left; refine ⟨hN, ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
        exact hErr 3#64 st m vkAlg_statusOk_3 (by decide) hWf (vkAlgArenaExtends_refl st) hm
  · right
    have hAP : arenaPtr ≠ 0#64 := fun h => hN (Or.inl h)
    have hPP : pPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inl h))
    have hXP : xPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inl h)))
    have hSP : sgnPtr ≠ 0#64 := fun h => hN (Or.inr (Or.inr (Or.inr h)))
    obtain ⟨mL, mRest, hu, hdj, hOwn, hRest⟩ := sep_iff.mp
      (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 sgnPtr oldSgn) ⋆
        (VkAlgPoly1BufAt pPtr pCPtr pCap st pCs ⋆ R)) m)
    obtain ⟨_, _, hPIn, _, _, _, _, padP, _, hPRo⟩ := vk_sc_poly1BufAt_ro hRest
    obtain ⟨mP, mR, huR, hdjR, hP, hRm⟩ := sep_iff.mp hRest
    have hXRoRest := vkAlgRatRoAt_lift (sep_iff.mpr ⟨mP, mR, huR, hdjR, hP, rfl⟩) (hXRo mR hRm)
    refine ⟨hAP, hPP, hXP, hSP, limbsPtr, tmpPtr, st, ⟨pCs, pCap, padP⟩, qx, oldSgn, Eq mRest,
      hPIn, hInXN, hInXD, fperm% (sep_iff.mpr ⟨mL, mRest, hu, hdj, hOwn, rfl⟩),
      fun mF hmF => by subst hmF; exact ⟨hPRo, hXRoRest⟩, ?_⟩
    intro rc st' m' hRc hWf' hExt' h1Ok h1Err
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% (h1Err hNe) : (_ ⋆ Eq mRest) m')
        exact hErr rc st' m' (vkAlg_statusOk_of_1356 hRc) hNe hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))
      · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨_, _, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' m' hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))

private theorem vk_sc_call_rat_cmp_ret {Γ : Env}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr aPtr bPtr cmpPtr limbsPtr tmpPtr oldCmp : BitVec 64}
    {st : VkAlgArenaState} {qa qb : VkAlgRatModel} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInAN : VkAlgNumInArena st qa.num) (hInAD : VkAlgNumInArena st qa.den)
    (hInBN : VkAlgNumInArena st qb.num) (hInBD : VkAlgNumInArena st qb.den)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cmpPtr oldCmp ⋆ R) m)
    (hRo : ∀ mR, R mR → VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cmpPtr oldCmp ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      0 < qa.den.len → qa.den.neg = 0 → 0 < qb.den.len → qb.den.neg = 0 →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       cell64 cmpPtr (BitVec.ofInt 64 (vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs))) ⋆
       R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var cmpPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hRatCmp; dsimp only [vals, Arg.val, brepVkAlgRatCmpSpec]
  refine ⟨limbsPtr, tmpPtr, st, qa, qb, oldCmp, R, hInAN, hInAD, hInBN, hInBD, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : rc ≠ 1#64 := by assumption
      exact hErr rc st' m' (vkAlg_statusOk_of_135 hRc) hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
      have h1 : rc = 1#64 := by assumption
      obtain ⟨hADPos, hADNeg, hBDPos, hBDNeg, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' m' hWf' hExt' hADPos hADNeg hBDPos hBDNeg hm'

private theorem vk_sc_copy_snoc {dstBuf : BitVec 64} {st : VkAlgArenaState}
    {srcCs done : List VkAlgNumModel} {j : BitVec 64} {F : Mem 64 → Prop} {m2 : Mem 64}
    (hJLt : j.toNat < srcCs.length) (hJ1 : (j + 1).toNat = j.toNat + 1)
    (hDoneLen : done.length = j.toNat)
    (hDoneLens : ∀ k (hk : k < done.length) (hs : k < srcCs.length),
      (done[k]'hk).len = (srcCs[k]'hs).len)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n)
    (hSrcIn : ∀ n ∈ srcCs, VkAlgNumInArena st n)
    (hm2 : (VkAlgNumArrayAt dstBuf done ⋆
      VkAlgNumAt (dstBuf + BitVec.ofNat 64 (32 * done.length))
        { srcCs[j.toNat]'hJLt with pad := 0 } ⋆
      VkAlgWordSlots (dstBuf + BitVec.ofNat 64 (32 * (done.length + 1)))
        (4 * (33 - (done.length + 1))) ⋆ F) m2) :
    (j + 1).toNat ≤ srcCs.length ∧
    ∃ done' : List VkAlgNumModel, done'.length = (j + 1).toNat ∧
      (∀ k (hk : k < done'.length) (hs : k < srcCs.length),
        (done'[k]'hk).len = (srcCs[k]'hs).len) ∧
      (∀ n ∈ done', VkAlgNumInArena st n) ∧
      (VkAlgNumArrayAt dstBuf done' ⋆
       VkAlgWordSlots (dstBuf + BitVec.ofNat 64 (32 * done'.length))
         (4 * (33 - done'.length)) ⋆ F) m2 := by
  have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := { srcCs[j.toNat]'hJLt with pad := 0 })
    (fperm% hm2 : (VkAlgNumArrayAt dstBuf done ⋆
      VkAlgNumAt (dstBuf + BitVec.ofNat 64 (32 * done.length)) _ ⋆ _) m2)
  exact ⟨by rw [hJ1]; omega, done ++ [{ srcCs[j.toNat]'hJLt with pad := 0 }],
    by rw [hJ1]; simp [hDoneLen], vk_sc_snoc_lens hDoneLen hJLt rfl hDoneLens,
    vk_sc_snoc_in_arena hDoneIn
      (vkAlgNumInArena_zeroPad (hSrcIn (srcCs[j.toNat]'hJLt) (List.getElem_mem hJLt))),
    by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩

@[expose] public def VkScLoopHeap
    (arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt : BitVec 64)
    (st : VkAlgArenaState) (s0 s1 : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
  VkAlgPoly1BufAt (polysPtr + 256#64) (numsPtr + 8448#64) 33 st s0 ⋆
  VkAlgPoly1BufAt (polysPtr + 288#64) (numsPtr + 9504#64) 33 st s1 ⋆
  VkAlgPoly1BufSlot (polysPtr + 320#64) (numsPtr + 10560#64) 33 ⋆
  VkAlgPoly1BufSlot (polysPtr + 352#64) (numsPtr + 11616#64) 33 ⋆
  VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ Eq mR

public theorem vk_sc_loop_heap_close {arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr
    oldCnt : BitVec 64} {st : VkAlgArenaState} {s0 s1 : List VkAlgNumModel}
    {mR m : Mem 64} {R : Mem 64 → Prop} (hRm : R mR)
    (hm : VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt st s0 s1 mR m) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
     VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m := by
  unfold VkScLoopHeap at hm
  have s0S := vkAlgPoly1BufAt_to_slot_sep
    (fperm% hm : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m)
  have s1S := vkAlgPoly1BufAt_to_slot_sep
    (fperm% s0S : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m)
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sc_close_4slots (fperm% s1S))))

public theorem vk_sc_init4_prep {arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr bivsPtr
    ratsPtr scrPtr oldCnt : BitVec 64} {nCap pCap bCap rCap : Nat}
    {stA : VkAlgArenaState} {mR mA : Mem 64}
    (hSRoR : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hmA : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ Eq mR) mA) :
    let m0 := storeMem (storeMem (storeMem (storeMem mA i64 (polysPtr + 256#64) (numsPtr + 8448#64))
      i64 (polysPtr + 256#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 256#64 + 8#64) 0#64)
      i64 (polysPtr + 256#64 + 24#64) 0#64
    let m1 := storeMem (storeMem (storeMem (storeMem m0 i64 (polysPtr + 288#64) (numsPtr + 9504#64))
      i64 (polysPtr + 288#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 288#64 + 8#64) 0#64)
      i64 (polysPtr + 288#64 + 24#64) 0#64
    let m2 := storeMem (storeMem (storeMem (storeMem m1 i64 (polysPtr + 320#64)
      (numsPtr + 10560#64)) i64 (polysPtr + 320#64 + 16#64) (BitVec.ofNat 64 33))
      i64 (polysPtr + 320#64 + 8#64) 0#64) i64 (polysPtr + 320#64 + 24#64) 0#64
    let m3 := storeMem (storeMem (storeMem (storeMem m2 i64 (polysPtr + 352#64)
      (numsPtr + 11616#64)) i64 (polysPtr + 352#64 + 16#64) (BitVec.ofNat 64 33))
      i64 (polysPtr + 352#64 + 8#64) 0#64) i64 (polysPtr + 352#64 + 24#64) 0#64
    loadVal mA i64 (scrPtr + 16#64) = some polysPtr ∧ loadVal mA i64 scrPtr = some numsPtr ∧
    loadVal m0 i64 scrPtr = some numsPtr ∧ loadVal m1 i64 scrPtr = some numsPtr ∧
    loadVal m2 i64 scrPtr = some numsPtr ∧
    storeOk mA i64 (polysPtr + 256#64) ∧
    storeOk (storeMem mA i64 (polysPtr + 256#64) (numsPtr + 8448#64))
      i64 (polysPtr + 256#64 + 16#64) ∧
    storeOk (storeMem (storeMem mA i64 (polysPtr + 256#64) (numsPtr + 8448#64))
      i64 (polysPtr + 256#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 256#64 + 8#64) ∧
    storeOk (storeMem (storeMem (storeMem mA i64 (polysPtr + 256#64) (numsPtr + 8448#64))
      i64 (polysPtr + 256#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 256#64 + 8#64) 0#64)
      i64 (polysPtr + 256#64 + 24#64) ∧
    storeOk m0 i64 (polysPtr + 288#64) ∧
    storeOk (storeMem m0 i64 (polysPtr + 288#64) (numsPtr + 9504#64))
      i64 (polysPtr + 288#64 + 16#64) ∧
    storeOk (storeMem (storeMem m0 i64 (polysPtr + 288#64) (numsPtr + 9504#64))
      i64 (polysPtr + 288#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 288#64 + 8#64) ∧
    storeOk (storeMem (storeMem (storeMem m0 i64 (polysPtr + 288#64) (numsPtr + 9504#64))
      i64 (polysPtr + 288#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 288#64 + 8#64) 0#64)
      i64 (polysPtr + 288#64 + 24#64) ∧
    storeOk m1 i64 (polysPtr + 320#64) ∧
    storeOk (storeMem m1 i64 (polysPtr + 320#64) (numsPtr + 10560#64))
      i64 (polysPtr + 320#64 + 16#64) ∧
    storeOk (storeMem (storeMem m1 i64 (polysPtr + 320#64) (numsPtr + 10560#64))
      i64 (polysPtr + 320#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 320#64 + 8#64) ∧
    storeOk (storeMem (storeMem (storeMem m1 i64 (polysPtr + 320#64) (numsPtr + 10560#64))
      i64 (polysPtr + 320#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 320#64 + 8#64) 0#64)
      i64 (polysPtr + 320#64 + 24#64) ∧
    storeOk m2 i64 (polysPtr + 352#64) ∧
    storeOk (storeMem m2 i64 (polysPtr + 352#64) (numsPtr + 11616#64))
      i64 (polysPtr + 352#64 + 16#64) ∧
    storeOk (storeMem (storeMem m2 i64 (polysPtr + 352#64) (numsPtr + 11616#64))
      i64 (polysPtr + 352#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 352#64 + 8#64) ∧
    storeOk (storeMem (storeMem (storeMem m2 i64 (polysPtr + 352#64) (numsPtr + 11616#64))
      i64 (polysPtr + 352#64 + 16#64) (BitVec.ofNat 64 33)) i64 (polysPtr + 352#64 + 8#64) 0#64)
      i64 (polysPtr + 352#64 + 24#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆ cell64 cntOutPtr oldCnt ⋆
     VkAlgPoly1BufSlot (polysPtr + 256#64) (numsPtr + 8448#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 288#64) (numsPtr + 9504#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 320#64) (numsPtr + 10560#64) 33 ⋆
     VkAlgPoly1BufSlot (polysPtr + 352#64) (numsPtr + 11616#64) 33 ⋆
     VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ Eq mR) m3 := by
  have hSp := vk_sc_scr_split (fperm% hmA)
  obtain ⟨o00, o01, o02, o03, hS0⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
    (fperm% hSp : (VkAlgWordSlots (polysPtr + 256#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 8448#64) (4 * 33) ⋆ _) mA)
  obtain ⟨o10, o11, o12, o13, hS1⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
    (fperm% hS0 : (VkAlgWordSlots (polysPtr + 288#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 9504#64) (4 * 33) ⋆ _) _)
  obtain ⟨o20, o21, o22, o23, hS2⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
    (fperm% hS1 : (VkAlgWordSlots (polysPtr + 320#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 10560#64) (4 * 33) ⋆ _) _)
  obtain ⟨o30, o31, o32, o33, hS3⟩ := vkAlgPoly1BufSlot_init4_steps (cap := 33) (by decide)
    (fperm% hS2 : (VkAlgWordSlots (polysPtr + 352#64) 4 ⋆
      VkAlgWordSlots (numsPtr + 11616#64) (4 * 33) ⋆ _) _)
  exact ⟨(vkAlgScratchHdrRoAt_lift (fperm% hmA : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.2.2.1,
    (vkAlgScratchHdrRoAt_lift (fperm% hmA : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.1,
    (vkAlgScratchHdrRoAt_lift (fperm% hS0 : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.1,
    (vkAlgScratchHdrRoAt_lift (fperm% hS1 : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.1,
    (vkAlgScratchHdrRoAt_lift (fperm% hS2 : (_ ⋆ Eq mR) _) hSRoR).2.2.2.2.2.2.2.2.1,
    o00, o01, o02, o03, o10, o11, o12, o13, o20, o21, o22, o23, o30, o31, o32, o33, fperm% hS3⟩

public theorem vk_sc_neg_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {snHdr snBuf : BitVec 64} {st : VkAlgArenaState} {sn0 : List VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} {kExit : Expr Val Cont rs} {hc1 hc2 : _}
    (hm : (VkAlgPoly1BufAt snHdr snBuf 33 st sn0 ⋆ R) m)
    (hCont : ∀ (snF : List VkAlgNumModel) (m' : Mem 64),
      snF.map (vkAlgNumVal st.limbs) = vkAlgPoly1Neg (sn0.map (vkAlgNumVal st.limbs)) →
      (VkAlgPoly1BufAt snHdr snBuf 33 st snF ⋆ R) m' → wp Γ Q X kExit m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var snHdr) (Arg.imm 8)) fun p1 =>
        Expr.load i64 (Arg.var p1.fst) fun ld =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc1) (Arg.var p.fst) (Arg.var ld))
          fun p2 =>
        Expr.jnz (Arg.var p2.fst)
          (Expr.group (sig := [[]]) (fun _Js1 => Blocks.cons (fun _ =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1)) fun p1 =>
            Expr.jump Js.fst (Arg.var p1.fst, ())) Blocks.nil)
            fun Js1 =>
              Expr.load i64 (Arg.var snHdr) fun ld =>
              Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p3 =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p3.fst)) fun p4 =>
              Expr.let_ (op2 (OpCode.add i64) (Arg.var p4.fst) (Arg.imm 8)) fun p5 =>
              Expr.load i64 (Arg.var p5.fst) fun ld =>
              Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc2) (Arg.var ld) (Arg.imm 0))
                fun p6 =>
              Expr.jnz (Arg.var p6.fst)
                (Expr.load i64 (Arg.var snHdr) fun ld1 =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p7 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var ld1) (Arg.var p7.fst)) fun p8 =>
                 Expr.load i64 (Arg.var snHdr) fun ld2 =>
                 Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p9 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var ld2) (Arg.var p9.fst)) fun p10 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var p10.fst) (Arg.imm 16)) fun p11 =>
                 Expr.load i64 (Arg.var p11.fst) fun ld3 =>
                 Expr.let_ (op2 (OpCode.xor i64) (Arg.var ld3) (Arg.imm 1)) fun p12 =>
                 Expr.let_ (op2 (OpCode.add i64) (Arg.var p8.fst) (Arg.imm 16)) fun p13 =>
                 Expr.store (t := i64) (Arg.var p12.fst) (Arg.var p13.fst)
                   (Expr.jump Js1.fst ()))
                (Expr.jump Js1.fst ()))
          kExit) Blocks.nil) (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  have hmH : VkAlgHide _ := ⟨hm⟩; clear hm
  floop_inv
    (inv := fun (j, ()) mlN => j.toNat ≤ sn0.length ∧
      ∃ snL : List VkAlgNumModel, snL.length = sn0.length ∧
        (∀ idx, idx < sn0.length →
          vkAlgNumVal st.limbs (snL.getD idx default) =
            if idx < j.toNat then -vkAlgNumVal st.limbs (sn0.getD idx default)
            else vkAlgNumVal st.limbs (sn0.getD idx default)) ∧
        (VkAlgPoly1BufAt snHdr snBuf 33 st snL ⋆ R) mlN)
    (μ := fun (j, ()) => sn0.length - j.toNat)
  · fjump; exact ⟨Nat.zero_le _, sn0, rfl, fun _ _ => by simp, hmH.val⟩
  rename_i mlN ihN hJLe snL hSnLen hSnVal hmN
  have hmNHide : VkAlgHide _ := ⟨hmN⟩; have hSnValH : VkAlgHide _ := ⟨hSnVal⟩
  clear hmN hSnVal
  obtain ⟨hSnLe, _, hSnIn, _, hLdSnC, hLdSnLen, hSnArr, _⟩ := vk_sc_poly1BufAt_ro hmNHide.val
  sym =>
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdSnLen
  fsteps_nogrp
  · ftactic =>
      have hJLt : j.toNat < snL.length := by
        have hM := Nat.mod_eq_of_lt (a := snL.length) (b := 2 ^ 64) (by omega); omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := by
        change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := j) (by omega)
      apply wp_join_group (ts := []) (P := fun () mlN' =>
        ∃ snL' : List VkAlgNumModel, snL'.length = sn0.length ∧
          (∀ idx, idx < sn0.length →
            vkAlgNumVal st.limbs (snL'.getD idx default) =
              if idx < j.toNat + 1 then -vkAlgNumVal st.limbs (sn0.getD idx default)
              else vkAlgNumVal st.limbs (sn0.getD idx default)) ∧
          (VkAlgPoly1BufAt snHdr snBuf 33 st snL' ⋆ R) mlN')
      · rintro _Jn ⟨⟩ mlN' ⟨snL', hL', hV', hmN'⟩
        have hV'H : VkAlgHide _ := ⟨hV'⟩; clear hV'
        sym =>
        fsteps_nogrp
        · ftactic => rw [hJ1]; omega
        · ftactic => exact ⟨by rw [hJ1]; omega, snL', hL', by rw [hJ1]; exact hV'H.val, hmN'⟩
      intro Jn hJn; apply vkAlg_wp_load64 hLdSnC
    fsteps_nogrp; ftactic =>
      rw [vkAlg_bv64_mul32]; apply vkAlg_wp_load64 (hSnArr j.toNat hJLt).2.2.2.2.2.1
    fsteps_nogrp
    · ftactic =>
        have hPos : 0 < (snL[j.toNat]'hJLt).len := by
          have : (0 : BitVec 64).toNat = 0 := rfl
          have hM := Nat.mod_eq_of_lt (a := (snL[j.toNat]'hJLt).len) (b := 2 ^ 64)
            (hSnArr j.toNat hJLt).2.1; omega
        obtain ⟨hLdC1, hLdNeg1, oNeg, hmNeg⟩ := vk_sc_neg_elem_store
          (j := j.toNat) hJLt hPos hmNHide.val
        have hmNegHide : VkAlgHide _ := ⟨hmNeg⟩; clear hmNeg hmNHide
        apply vkAlg_wp_load64 hLdC1
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdC1
      fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32]; apply vkAlg_wp_load64 hLdNeg1
      fsteps_nogrp; ftactic =>
        apply vkAlg_wp_store64 oNeg; rw [wp_jump]
        refine hJn _ _ ⟨_, by simp [hSnLen], fun idx hidx => ?_, fperm% hmNegHide.val⟩
        by_cases heq : idx = j.toNat
        · subst heq
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, List.getElem_set_self,
            vk_sc_neg_num_val (hSnIn _ (List.getElem_mem hJLt)) hPos,
            ite_eq_left (by omega : j.toNat < j.toNat + 1)]
          have h1 := hSnValH.val j.toNat (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJLt, Option.getD_some,
            ite_eq_right (by omega : ¬ j.toNat < j.toNat)] at h1
          rw [h1]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, List.getElem_set_ne (Ne.symm heq)]
          have h1 := hSnValH.val idx hidx
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some] at h1
          rw [h1]
          by_cases hlt : idx < j.toNat
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    · ftactic =>
        have hLen0 : (snL[j.toNat]'hJLt).len = 0 := by
          have : (0 : BitVec 64).toNat = 0 := rfl
          have hM := Nat.mod_eq_of_lt (a := (snL[j.toNat]'hJLt).len) (b := 2 ^ 64)
            (hSnArr j.toNat hJLt).2.1; omega
        have hVal0 : vkAlgNumVal st.limbs (snL[j.toNat]'hJLt) = 0 :=
          (vkAlgNumVal_eq_zero_iff (hSnIn _ (List.getElem_mem hJLt)).2).mpr hLen0
        refine ⟨snL, hSnLen, fun idx hidx => ?_, hmNHide.val⟩
        have h1 := hSnValH.val idx hidx
        by_cases heq : idx = j.toNat
        · subst heq
          rw [List.getD_eq_getElem?_getD (l := snL), List.getElem?_eq_getElem hJLt,
            Option.getD_some, ite_eq_right (by omega : ¬ j.toNat < j.toNat)] at h1
          rw [List.getD_eq_getElem?_getD (l := snL), List.getElem?_eq_getElem hJLt,
            Option.getD_some, ite_eq_left (by omega : j.toNat < j.toNat + 1), ← h1, hVal0]; rfl
        · rw [h1]
          by_cases hlt : idx < j.toNat
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  ftactic =>
    have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
    have hJFull : j.toNat = sn0.length := by
      have hM := Nat.mod_eq_of_lt (a := snL.length) (b := 2 ^ 64) (by omega); omega
    have hNegEq : snL.map (vkAlgNumVal st.limbs) =
        vkAlgPoly1Neg (sn0.map (vkAlgNumVal st.limbs)) := by
      unfold vkAlgPoly1Neg
      apply List.ext_getElem (by simp [hSnLen])
      intro idx h1 h2
      have hIdx : idx < sn0.length := by simpa [vkAlgPoly1Neg] using h2
      simp only [List.getElem_map]
      have hV := hSnValH.val idx hIdx
      rw [hJFull, ite_eq_left hIdx,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some] at hV
      exact hV
    exact hCont snL mlN hNegEq hmNHide.val

public theorem vk_sc_copy_buf_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dstHdr dstBuf srcHdr srcBuf : BitVec 64} {st : VkAlgArenaState}
    {srcCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {kExit : Expr Val Cont rs}
    {hc : _}
    (hm : (VkAlgPoly1BufSlot dstHdr dstBuf 33 ⋆ VkAlgPoly1BufAt srcHdr srcBuf 33 st srcCs ⋆ R) m)
    (hCont : ∀ (done : List VkAlgNumModel) (m' : Mem 64),
      done.length = srcCs.length →
      done.map (vkAlgNumVal st.limbs) = srcCs.map (vkAlgNumVal st.limbs) →
      loadVal m' i64 (srcHdr + 8#64) = some (BitVec.ofNat 64 srcCs.length) →
      storeOk m' i64 (dstHdr + 8#64) →
      (VkAlgPoly1BufAt dstHdr dstBuf 33 st done ⋆
       VkAlgPoly1BufAt srcHdr srcBuf 33 st srcCs ⋆ R)
        (storeMem m' i64 (dstHdr + 8#64) (BitVec.ofNat 64 done.length)) →
      wp Γ Q X kExit m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var srcHdr) (Arg.imm 8)) fun p1 =>
        Expr.load i64 (Arg.var p1.fst) fun ld =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var p.fst) (Arg.var ld)) fun p2 =>
        Expr.jnz (Arg.var p2.fst)
          (Expr.load i64 (Arg.var dstHdr) fun d0 =>
           Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p3 =>
           Expr.let_ (op2 (OpCode.add i64) (Arg.var d0) (Arg.var p3.fst)) fun p4 =>
           Expr.load i64 (Arg.var srcHdr) fun s0 =>
           Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p5 =>
           Expr.let_ (op2 (OpCode.add i64) (Arg.var s0) (Arg.var p5.fst)) fun p6 =>
           Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
             (Arg.var p4.fst, Arg.var p6.fst, ()) fun _ =>
           Expr.let_ (op2 (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1)) fun p7 =>
           Expr.jump Js.fst (Arg.var p7.fst, ()))
          kExit) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  obtain ⟨hSrcLe, _, hSrcIn, hSrcNorm, _, _, _, _⟩ := vk_sc_poly1BufAt_ro
    (fperm% hm : (VkAlgPoly1BufAt srcHdr srcBuf 33 st srcCs ⋆ _) m)
  obtain ⟨_, old0, pad0, hOp⟩ := vk_sc_buf_slot_open
    (fperm% hm : (VkAlgPoly1BufSlot dstHdr dstBuf 33 ⋆ _) m)
  have hOpHide : VkAlgHide _ := ⟨hOp⟩; clear hOp
  floop_inv
    (inv := fun (j, ()) mlC => j.toNat ≤ srcCs.length ∧
      ∃ done : List VkAlgNumModel, done.length = j.toNat ∧
        (∀ k (hk : k < done.length) (hs : k < srcCs.length), (done[k]'hk).len = (srcCs[k]'hs).len) ∧
        done.map (vkAlgNumVal st.limbs) = (srcCs.take j.toNat).map (vkAlgNumVal st.limbs) ∧
        (∀ n ∈ done, VkAlgNumInArena st n) ∧
        (array64 dstHdr [dstBuf, old0, BitVec.ofNat 64 33, pad0] ⋆
         VkAlgNumArrayAt dstBuf done ⋆
         VkAlgWordSlots (dstBuf + BitVec.ofNat 64 (32 * done.length)) (4 * (33 - done.length)) ⋆
         VkAlgPoly1BufAt srcHdr srcBuf 33 st srcCs ⋆ R) mlC)
    (μ := fun (j, ()) => srcCs.length - j.toNat)
  · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h _ => by simp at h, rfl, fun _ h => by simp at h,
      fperm% (vk_sc_nil_buf dstBuf 33 (fperm% hOpHide.val))⟩
  rename_i mlC ihC hJLe done hDLen hDLens hDVal hDIn hmC
  have hmCHide : VkAlgHide _ := ⟨hmC⟩; clear hmC
  obtain ⟨_, _, _, _, hLdSrcC, hLdSrcLen, _, _⟩ := vk_sc_poly1BufAt_ro
    (fperm% hmCHide.val : (VkAlgPoly1BufAt srcHdr srcBuf 33 st srcCs ⋆ _) mlC)
  sym =>
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdSrcLen
  fsteps_nogrp
  · ftactic =>
      have hJLt : j.toNat < srcCs.length := by
        have hM := Nat.mod_eq_of_lt (a := srcCs.length) (b := 2 ^ 64) (by omega); omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := by
        change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := j) (by omega)
      have hLdDstC : loadVal mlC i64 dstHdr = some dstBuf := by
        simpa using loadVal_array64 (i := 0) (by simp)
          (fperm% hmCHide.val : (array64 dstHdr _ ⋆ _) mlC)
      apply vkAlg_wp_load64 hLdDstC
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdSrcC
    fsteps_nogrp; ftactic =>
      have hSp := vk_sc_split_slot (cap := 33) (by omega)
        (fperm% hmCHide.val : (VkAlgWordSlots _ (4 * (33 - done.length)) ⋆ _) mlC)
      rw [vkAlg_bv64_mul32, ← hDLen]
      apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
      refine ⟨srcCs[j.toNat]'hJLt, _, fperm% hSp, fun mF hmF => by
        rw [vkAlg_bv64_mul32]
        exact (vk_sc_poly1BufAt_ro (fperm% hmF :
          (VkAlgPoly1BufAt srcHdr srcBuf 33 st srcCs ⋆ _) mF)).2.2.2.2.2.2.1 j.toNat hJLt, ?_⟩
      intro m2 hm2
    fsteps_nogrp
    · ftactic => rw [hJ1]; omega
    · ftactic =>
      have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := { srcCs[j.toNat]'hJLt with pad := 0 })
        (fperm% hm2 : (VkAlgNumArrayAt dstBuf done ⋆
          VkAlgNumAt (dstBuf + BitVec.ofNat 64 (32 * done.length)) _ ⋆ _) m2)
      have hVSnoc : (done ++ [{ srcCs[j.toNat]'hJLt with pad := 0 }]).map (vkAlgNumVal st.limbs) =
          (srcCs.take (j + 1).toNat).map (vkAlgNumVal st.limbs) := by
        rw [List.map_append, List.map_singleton, hDVal, hJ1, vkAlgNumVal_zeroPad,
          List.take_succ_eq_append_getElem hJLt, List.map_append, List.map_singleton]
      exact ⟨by rw [hJ1]; omega, done ++ [{ srcCs[j.toNat]'hJLt with pad := 0 }],
        by rw [hJ1]; simp [hDLen], vk_sc_snoc_lens hDLen hJLt rfl hDLens, hVSnoc,
        vk_sc_snoc_in_arena hDIn
          (vkAlgNumInArena_zeroPad (hSrcIn (srcCs[j.toNat]'hJLt) (List.getElem_mem hJLt))),
        by rw [List.length_append, List.length_singleton]; exact fperm% hSnoc⟩
  ftactic =>
    have hDFull : done.length = srcCs.length := by
      have hM := Nat.mod_eq_of_lt (a := srcCs.length) (b := 2 ^ 64) (by omega); omega
    have hDFullVal : done.map (vkAlgNumVal st.limbs) = srcCs.map (vkAlgNumVal st.limbs) := by
      rw [hDVal, List.take_of_length_le (by omega)]
    obtain ⟨okLen, hmPack⟩ := vk_sc_store_len_pack (by decide) (by omega) hDIn
      (fun hp => by
        rw [hDLens (done.length - 1) (by omega) (by omega)]
        have hN := hSrcNorm (by omega); simpa [hDFull] using hN)
      (fperm% hmCHide.val)
    exact hCont done mlC hDFull hDFullVal hLdSrcLen okLen (fperm% hmPack)

public theorem vk_sc_all_r_else_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr aPtr bPtr cntOutPtr limbsPtr tmpPtr numsPtr polysPtr oldCnt : BitVec 64}
    {st : VkAlgArenaState} {poly : VkAlgPoly1Model} {qa qb : VkAlgRatModel}
    {R : Mem 64 → Prop} {mR m : Mem 64} {Ja : Cont [i64]} {hc1 hc2 hc3 hc4 hc5 : _}
    (hWf : st.Wf) (hRm : R mR)
    (hRatRoR : aPtr ≠ 0#64 → bPtr ≠ 0#64 →
      VkAlgNumInArena st qa.num ∧ VkAlgNumInArena st qa.den ∧
      VkAlgNumInArena st qb.num ∧ VkAlgNumInArena st qb.den ∧
      VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ Eq mR) m)
    (hQ : ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → cnt < 2 ^ 64 ∧
        ((aPtr = 0#64 ∧ bPtr = 0#64) ∨ (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64)) ∧
        (aPtr = 0#64 → bPtr = 0#64 → vkAlgRealRootsAll (poly.toIntList st.limbs) cnt) ∧
        (aPtr ≠ 0#64 → bPtr ≠ 0#64 →
          (qa.toRat st.limbs).Valid ∧ (qb.toRat st.limbs).Valid ∧
          vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) ∧
          vkAlgRealRootsIn (poly.toIntList st.limbs)
            (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs)) cnt) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         cell64 cntOutPtr (BitVec.ofNat 64 cnt) ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntOutPtr oldCnt ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      Q (rc, ()) m')
    (hJa : ∀ stA : VkAlgArenaState, ∀ mA : Mem 64,
      stA.Wf → st.Extends stA → aPtr ≠ 0#64 → bPtr ≠ 0#64 →
      (qa.toRat st.limbs).Valid → (qb.toRat st.limbs).Valid →
      vkAlgRatToReal (qa.toRat st.limbs) < vkAlgRatToReal (qb.toRat st.limbs) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆ cell64 cntOutPtr oldCnt ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ Eq mR) mA →
      Ja (0#64, ()) mA) :
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc1) (Arg.var aPtr) (Arg.imm 0)) fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var bPtr) (Arg.imm 0)) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 3, ()))
            (Expr.stackalloc (ts := []) 8 8
              (fun cmpPtr done =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var cmpPtr)
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_rat_cmp"
                    (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.var cmpPtr, ()) fun rc =>
                    Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3) (Arg.var rc.fst)
                      (Arg.imm 1)) fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ()))
                        (Expr.load i64 (Arg.var cmpPtr) fun ld1 =>
                         Expr.let_ (op2 (OpCode.cmp CmpOp.sgt i64 Ty.bool hc4) (Arg.var ld1)
                           (Arg.imm 0)) fun p => Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 3, ()))
                             (Expr.load i64 (Arg.var cmpPtr) fun ld2 =>
                              Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc5) (Arg.var ld2)
                                (Arg.imm 0)) fun p => Expr.jnz (Arg.var p.fst)
                                  (Expr.store (t := i64) (Arg.imm 0) (Arg.var cntOutPtr)
                                    (Expr.ret (Arg.imm 1, ())))
                                  (Expr.jump done ())))))
              fun _ => Expr.jump Ja (Arg.imm 0, ())))) m := by
  have hRet3 : Q (3#64, ()) m := hQ 3#64 0 st m vkAlg_statusOk_3 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide))
    (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm : (_ ⋆ Eq mR) m)))
  have hmHide : VkAlgHide _ := ⟨hm⟩; clear hm
  sym =>
  fsteps_nogrp
  · ftactic => exact hRet3
  · ftactic => exact hRet3
  · ftactic =>
      rename_i cmpPtr _bsC _hAlC _hBsC _mAllC _hAllC doneC hDoneC mC hEqC
      have hANe : aPtr ≠ 0#64 := by assumption
      have hBNe : bPtr ≠ 0#64 := by assumption
      obtain ⟨hInAN, hInAD, hInBN, hInBD, hARo, hBRo⟩ := hRatRoR hANe hBNe
      have hmC := vk_sc_stack8_of_eq_bytes0 hmHide.val hEqC
      clear hEqC _hAllC
      apply vk_sc_call_rat_cmp_ret (hRatCmp := hRatCmp)
        (hInAN := hInAN) (hInAD := hInAD) (hInBN := hInBN) (hInBD := hInBD)
      · exact fperm% hmC
      · exact fun mF hmF =>
          ⟨vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hARo,
           vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hBRo⟩
      · intro rcC stC mC' hRcC hNeC hWfC hExtC hmCE
        exact vk_sc_stack8_exit (fperm% hmCE) fun m' hm' =>
          hQ rcC 0 stC m' hRcC hWfC hExtC (fun h => absurd h hNeC)
            (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m')))
      intro stC mC' hWfC hExtC hADPos hADNeg hBDPos hBDNeg hmC'
      let cInt := vkAlgRatCmp (qa.toRat st.limbs) (qb.toRat st.limbs)
      have hcSign : vk_sc_sign cInt := vk_sc_intSign_sign _
      have haV := vk_sc_rat_valid_of_den hInAD.2 hADPos hADNeg
      have hbV := vk_sc_rat_valid_of_den hInBD.2 hBDPos hBDNeg
      have hLdC : loadVal mC' i64 cmpPtr = some (BitVec.ofInt 64 cInt) :=
        loadVal_cell64 (fperm% hmC' : (cell64 cmpPtr _ ⋆ _) mC')
      have hmC'Hide : VkAlgHide _ := ⟨hmC'⟩; clear hmC' hmC
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdC
    fsteps_nogrp
    · ftactic =>
        exact vk_sc_stack8_exit (fperm% hmC'Hide.val) fun m' hm' =>
          hQ 3#64 0 stC m' vkAlg_statusOk_3 hWfC hExtC (fun h => absurd h (by decide))
            (fun _ => fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m')))
    ftactic => apply vkAlg_wp_load64 hLdC
    fsteps_nogrp
    · ftactic =>
        have hcEq0 : cInt = 0 :=
          (vk_sc_bv_ofInt_inj hcSign (Or.inr (Or.inl rfl))).mp (by assumption)
        have hEqR := (vk_sc_ratCmp_real haV hbV).1 hcEq0
        obtain ⟨okC0, hmC0⟩ := store_cell64 0#64
          (fperm% hmC'Hide.val : (cell64 cntOutPtr _ ⋆ _) mC')
        apply vkAlg_wp_store64_imm okC0
        exact vk_sc_stack8_exit (fperm% hmC0) fun m' hm' =>
          hQ 1#64 0 stC m' vkAlg_statusOk_1 hWfC hExtC
            (fun _ => ⟨by decide, Or.inr ⟨hANe, hBNe⟩, fun h => absurd h hANe,
              fun _ _ => ⟨haV, hbV, hEqR ▸ CReal.le_refl _,
                hEqR ▸ vk_sc_roots_eq_zero _ _⟩,
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m'))⟩)
            (fun h => absurd rfl h)
    ftactic =>
      have hcLt0 : cInt < 0 := by
        have hNe0 : cInt ≠ 0 := fun h0 =>
          (by assumption : BitVec.ofInt 64 cInt ≠ 0#64) (by rw [h0]; rfl)
        rcases hcSign with h | h | h
        · omega
        · exact absurd h hNe0
        · exfalso
          have hNotGt : BitVec.slt 0 (BitVec.ofInt 64 cInt) = false := by assumption
          rw [h] at hNotGt; exact absurd hNotGt (by decide)
      exact vk_sc_stack8_exit (fperm% hmC'Hide.val) fun m' hm' => by
        rw [wp_jump]
        exact hJa stC m' hWfC hExtC hANe hBNe haV hbV ((vk_sc_ratCmp_real haV hbV).2 hcLt0)
          (fperm% hm')

public theorem vk_sc_exit_cnt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arenaPtr aPtr bPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt va vb : BitVec 64}
    {st stE : VkAlgArenaState} {poly : VkAlgPoly1Model} {qa qb : VkAlgRatModel}
    {R : Mem 64 → Prop} {mEnd : Mem 64} {hc : _}
    (hWfE : stE.Wf) (hExtE : st.Extends stE)
    (hVbLeVa : vb.toNat ≤ va.toNat)
    (hPtrs : (aPtr = 0#64 ∧ bPtr = 0#64) ∨ (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64))
    (hAll : aPtr = 0#64 → bPtr = 0#64 →
      vkAlgRealRootsAll (poly.toIntList st.limbs) (va.toNat - vb.toNat))
    (hBnd : aPtr ≠ 0#64 → bPtr ≠ 0#64 →
      (qa.toRat st.limbs).Valid ∧ (qb.toRat st.limbs).Valid ∧
      vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) ∧
      vkAlgRealRootsIn (poly.toIntList st.limbs)
        (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs))
        (va.toNat - vb.toNat))
    (hmCl : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) mEnd)
    (hQ : ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → cnt < 2 ^ 64 ∧
        ((aPtr = 0#64 ∧ bPtr = 0#64) ∨ (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64)) ∧
        (aPtr = 0#64 → bPtr = 0#64 → vkAlgRealRootsAll (poly.toIntList st.limbs) cnt) ∧
        (aPtr ≠ 0#64 → bPtr ≠ 0#64 →
          (qa.toRat st.limbs).Valid ∧ (qb.toRat st.limbs).Valid ∧
          vkAlgRatToReal (qa.toRat st.limbs) ≤ vkAlgRatToReal (qb.toRat st.limbs) ∧
          vkAlgRealRootsIn (poly.toIntList st.limbs)
            (vkAlgRatToReal (qa.toRat st.limbs)) (vkAlgRatToReal (qb.toRat st.limbs)) cnt) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         cell64 cntOutPtr (BitVec.ofNat 64 cnt) ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntOutPtr oldCnt ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      Q (rc, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 1, ())) Blocks.nil)
        fun Js =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.uge i64 Ty.bool hc) (Arg.var va) (Arg.var vb)) fun p1 =>
          Expr.jnz (Arg.var p1.fst)
            (Expr.let_ (op2 (OpCode.sub i64) (Arg.var va) (Arg.var vb)) fun p =>
              Expr.store (t := i64) (Arg.var p.fst) (Arg.var cntOutPtr) (Expr.jump Js.fst ()))
            (Expr.store (t := i64) (Arg.imm 0) (Arg.var cntOutPtr) (Expr.jump Js.fst ())))
      mEnd := by
  have hmClHide : VkAlgHide _ := ⟨hmCl⟩; clear hmCl
  sym =>
  ftactic =>
    apply wp_join_group (ts := []) (P := fun () mF =>
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
       cell64 cntOutPtr (BitVec.ofNat 64 (va.toNat - vb.toNat)) ⋆
       VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) mF)
    · rintro _Jc ⟨⟩ mF hmF
      sym => fsteps_nogrp; ftactic =>
        exact hQ 1#64 (va.toNat - vb.toNat) stE mF vkAlg_statusOk_1 hWfE hExtE
          (fun _ => ⟨by omega, hPtrs, hAll, hBnd, hmF⟩) (fun h => absurd rfl h)
    intro Jc hJc
  fsteps_nogrp
  · ftactic =>
      have hSub : va - vb = BitVec.ofNat 64 (va.toNat - vb.toNat) :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hVbLeVa),
            vkAlg_bv64_ofNat_toNat (by omega)])
      obtain ⟨okC, hmC⟩ := store_cell64 (va - vb)
        (fperm% hmClHide.val : (cell64 cntOutPtr _ ⋆ _) mEnd)
      apply vkAlg_wp_store64 okC; rw [wp_jump]
      exact hJc () _ (by rw [← hSub]; exact fperm% hmC)

public theorem vk_sc_eval_both_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr aPtr bPtr cntOutPtr limbsPtr tmpPtr numsPtr polysPtr oldCnt saPtr sbPtr : BitVec 64}
    {st stL : VkAlgArenaState} {s0L s1L : List VkAlgNumModel} {qa qb : VkAlgRatModel}
    {mR mSb : Mem 64} {Jm : Cont [i64]} {hc1 hc2 : _}
    (hWf : st.Wf) (hWfL : stL.Wf) (hExtL : st.Extends stL)
    (hInAN : VkAlgNumInArena st qa.num) (hInAD : VkAlgNumInArena st qa.den)
    (hInBN : VkAlgNumInArena st qb.num) (hInBD : VkAlgNumInArena st qb.den)
    (haV : (qa.toRat st.limbs).Valid) (hbV : (qb.toRat st.limbs).Valid)
    (hARo : VkAlgRatRoAt aPtr qa mR) (hBRo : VkAlgRatRoAt bPtr qb mR)
    (hmSb : (cell64 sbPtr 0#64 ⋆ cell64 saPtr 0#64 ⋆
      VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
        stL s0L s1L mR) mSb)
    (hExitRet : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {saV sbV : BitVec 64}
        {s0E s1E : List VkAlgNumModel} {mE : Mem 64},
        vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
        (cell64 sbPtr sbV ⋆ cell64 saPtr saV ⋆
         VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
           stE s0E s1E mR) mE → Q (rcE, ()) mE)
    (hJm : ∀ (rcM : BitVec 64) (stM : VkAlgArenaState) (mM : Mem 64),
      stM.Wf → stL.Extends stM →
      let saI := vkAlgRealSign (vkAlgEvalPoly1Real (s0L.map (vkAlgNumVal stL.limbs))
        (vkAlgRatToReal (qa.toRat st.limbs)))
      let sbI := vkAlgRealSign (vkAlgEvalPoly1Real (s0L.map (vkAlgNumVal stL.limbs))
        (vkAlgRatToReal (qb.toRat st.limbs)))
      (cell64 sbPtr (BitVec.ofInt 64 sbI) ⋆ cell64 saPtr (BitVec.ofInt 64 saI) ⋆
       VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
         stM s0L s1L mR) mM → Jm (rcM, ()) mM) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_eval_rat_sgn"
        (Arg.var arenaPtr, Arg.var (polysPtr + 256#64), Arg.var aPtr, Arg.var saPtr, ()) fun rc1 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var rc1.fst) (Arg.imm 1))
          fun c1 =>
        Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.var rc1.fst, ()))
          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_poly1_eval_rat_sgn"
            (Arg.var arenaPtr, Arg.var (polysPtr + 256#64), Arg.var bPtr, Arg.var sbPtr, ())
            fun rc2 =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var rc2.fst) (Arg.imm 1))
              fun c2 => Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.var rc2.fst, ()))
                (Expr.jump Jm (Arg.var rc2.fst, ())))) mSb := by
  have hSignEq : ∀ (p : List Int) (q : VkAlgRat), q.Valid →
      vkAlgIntSign (vkAlgEvalPoly1Hom p q.num q.den) =
        vkAlgRealSign (vkAlgEvalPoly1Real p (vkAlgRatToReal q)) := by
    intro p q hq
    rcases vkAlg_poly1_eval_rat_sgn_exact p q hq with ⟨hs, hp⟩ | ⟨hs, hn⟩ | ⟨hs, hz⟩
    · rw [hs]; unfold vkAlgRealSign; simp [hp]
    · rw [hs]; unfold vkAlgRealSign
      have hng : ¬ ((0 : CReal) < vkAlgEvalPoly1Real p (vkAlgRatToReal q)) := fun h =>
        hn.2 (CReal.le_antisymm hn.1 h.1)
      simp [hng, hn]
    · rw [hs]; unfold vkAlgRealSign; rw [hz]
      simp [show ¬ ((0 : CReal) < 0) by intro h; exact h.2 rfl]
  obtain ⟨hInANL, hValANL⟩ := vkAlgNumInArena_extends hWf hWfL hExtL hInAN
  obtain ⟨hInADL, hValADL⟩ := vkAlgNumInArena_extends hWf hWfL hExtL hInAD
  have hmSbU := hmSb; unfold VkScLoopHeap at hmSbU
  have hS0InL := (vk_sc_poly1BufAt_ro
    (fperm% hmSbU : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) mSb)).2.2.1
  apply vk_sc_call_eval_rat_sgn_buf_ret (hEval := hEval) (hInXN := hInANL) (hInXD := hInADL)
  · exact fperm% hmSbU
  · exact fun mF hmF => vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hARo
  · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
    have hmE' := vkAlgPoly1BufAt_extends hWfL hWfE hExtE
      (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) mE)
    exact hExitRet hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtL hExtE)
      (by unfold VkScLoopHeap; exact fperm% hmE')
  intro stE1 mE1 hWfE1 hExtE1 hmE1; clear hmSbU hmSb
  have hSaEq : vkAlgIntSign (vkAlgEvalPoly1Hom (s0L.map (vkAlgNumVal stL.limbs))
      (vkAlgNumVal stL.limbs qa.num) (vkAlgNumVal stL.limbs qa.den)) =
      vkAlgRealSign (vkAlgEvalPoly1Real (s0L.map (vkAlgNumVal stL.limbs))
        (vkAlgRatToReal (qa.toRat st.limbs))) := by
    rw [hValANL, hValADL]; exact hSignEq _ (qa.toRat st.limbs) haV
  rw [hSaEq] at hmE1
  have hmE1' := vkAlgPoly1BufAt_extends hWfL hWfE1 hExtE1
    (fperm% hmE1 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) mE1)
  have hmE1Hide : VkAlgHide _ := ⟨hmE1'⟩; clear hmE1 hmE1'
  have hExt0E1 := vkAlgArenaExtends_trans hExtL hExtE1
  obtain ⟨hInBNE1, hValBNE1⟩ := vkAlgNumInArena_extends hWf hWfE1 hExt0E1 hInBN
  obtain ⟨hInBDE1, hValBDE1⟩ := vkAlgNumInArena_extends hWf hWfE1 hExt0E1 hInBD
  apply vk_sc_call_eval_rat_sgn_buf_ret (hEval := hEval) (hInXN := hInBNE1) (hInXD := hInBDE1)
  · exact fperm% hmE1Hide.val
  · exact fun mF hmF => vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hBRo
  · intro rcE2 stE2 mE2 hRcE2 hNeE2 hWfE2 hExtE2 hmE2
    have hmE2' := vkAlgPoly1BufAt_extends hWfE1 hWfE2 hExtE2
      (fperm% hmE2 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) mE2)
    exact hExitRet hRcE2 hNeE2 hWfE2 (vkAlgArenaExtends_trans hExt0E1 hExtE2)
      (by unfold VkScLoopHeap; exact fperm% hmE2')
  intro stE2 mE2 hWfE2 hExtE2 hmE2; clear hmE1Hide
  have hSbEq : vkAlgIntSign (vkAlgEvalPoly1Hom (s0L.map (vkAlgNumVal stE1.limbs))
      (vkAlgNumVal stE1.limbs qb.num) (vkAlgNumVal stE1.limbs qb.den)) =
      vkAlgRealSign (vkAlgEvalPoly1Real (s0L.map (vkAlgNumVal stL.limbs))
        (vkAlgRatToReal (qb.toRat st.limbs))) := by
    rw [vkAlgNumVal_map_extends hWfL hWfE1 hExtE1 hS0InL, hValBNE1, hValBDE1]
    exact hSignEq _ (qb.toRat st.limbs) hbV
  rw [hSbEq] at hmE2
  have hmE2' := vkAlgPoly1BufAt_extends hWfE1 hWfE2 hExtE2
    (fperm% hmE2 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) mE2)
  rw [wp_jump]; exact hJm 1#64 stE2 mE2 hWfE2 (vkAlgArenaExtends_trans hExtE1 hExtE2)
    (by unfold VkScLoopHeap; exact fperm% hmE2')

public theorem vk_sc_sign_var_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sPtr : BitVec 64} {sInt lInt : Int} {vNat : Nat} {m : Mem 64} {J : Cont [i64, i64]}
    {hc1 hc2 hc3 : _}
    (hs : vk_sc_sign sInt) (hl : vk_sc_sign lInt) (hvLt : vNat + 1 < 2 ^ 64)
    (hLd : loadVal m i64 sPtr = some (BitVec.ofInt 64 sInt))
    (hJ : J (BitVec.ofInt 64 (if sInt = 0 then lInt else sInt),
      BitVec.ofNat 64 (vNat + if sInt ≠ 0 ∧ lInt ≠ 0 ∧ lInt ≠ sInt then 1 else 0), ()) m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var sPtr) fun ld =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var ld) (Arg.imm 0)) fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.group (sig := [[i64]])
           (fun _Js => Blocks.cons (fun p1 =>
             Expr.load i64 (Arg.var sPtr) fun ld2 =>
             Expr.jump J (Arg.var ld2, Arg.var p1.fst, ())) Blocks.nil)
           fun Js =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2)
               (Arg.var (BitVec.ofInt 64 lInt)) (Arg.imm 0)) fun p =>
             Expr.jnz (Arg.var p.fst)
               (Expr.load i64 (Arg.var sPtr) fun ld3 =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3)
                  (Arg.var (BitVec.ofInt 64 lInt)) (Arg.var ld3)) fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var (BitVec.ofNat 64 vNat)) (Arg.imm 1))
                    fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                  (Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 vNat), ())))
               (Expr.jump Js.fst (Arg.var (BitVec.ofNat 64 vNat), ())))
         (Expr.jump J (Arg.var (BitVec.ofInt 64 lInt), Arg.var (BitVec.ofNat 64 vNat), ()))) m := by
  sym =>
  ftactic => apply vkAlg_wp_load64 hLd
  fsteps_nogrp
  · ftactic =>
      have hsNe0 : sInt ≠ 0 := fun h0 =>
        (by assumption : BitVec.ofInt 64 sInt ≠ 0#64) (by rw [h0]; rfl)
      apply wp_join_group (ts := [i64]) (P := fun (v', ()) m' =>
        m' = m ∧ v' = BitVec.ofNat 64 (vNat + if sInt ≠ 0 ∧ lInt ≠ 0 ∧ lInt ≠ sInt then 1 else 0))
      · rintro _Jv ⟨v', ⟨⟩⟩ m' ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLd
        fsteps_nogrp; ftactic => simpa [hsNe0] using hJ
      intro Jv hJv
    fsteps_nogrp
    · ftactic =>
        have hlNe0 : lInt ≠ 0 := fun h0 =>
          (by assumption : BitVec.ofInt 64 lInt ≠ 0#64) (by rw [h0]; rfl)
        apply vkAlg_wp_load64 hLd
      fsteps_nogrp
      · ftactic =>
          have hlNeS : lInt ≠ sInt := fun h =>
            (by assumption : BitVec.ofInt 64 lInt ≠ BitVec.ofInt 64 sInt) (by rw [h])
          refine ⟨rfl, ?_⟩
          rw [ite_eq_left (⟨hsNe0, hlNe0, hlNeS⟩ : sInt ≠ 0 ∧ lInt ≠ 0 ∧ lInt ≠ sInt)]
          exact BitVec.eq_of_toNat_eq (by
            change (BitVec.ofNat 64 vNat + 1#64).toNat = _
            rw [vkAlg_bv64_add1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
              vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat hvLt])
      · ftactic =>
          have hlEqS : lInt = sInt := (vk_sc_bv_ofInt_inj hl hs).mp (by assumption)
          refine ⟨rfl, ?_⟩
          rw [ite_eq_right (by omega : ¬ (sInt ≠ 0 ∧ lInt ≠ 0 ∧ lInt ≠ sInt)), Nat.add_zero]
    · ftactic =>
        have hlEq0 : lInt = 0 :=
          (vk_sc_bv_ofInt_inj hl (Or.inr (Or.inl rfl))).mp (by assumption)
        refine ⟨rfl, ?_⟩
        rw [ite_eq_right (by omega : ¬ (sInt ≠ 0 ∧ lInt ≠ 0 ∧ lInt ≠ sInt)), Nat.add_zero]
  · ftactic =>
      have hsEq0 : sInt = 0 :=
        (vk_sc_bv_ofInt_inj hs (Or.inr (Or.inl rfl))).mp (by assumption)
      simpa [hsEq0] using hJ

public theorem vk_sc_all_r_inf_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt saPtr sbPtr rcV : BitVec 64}
    {stL : VkAlgArenaState} {s0L s1L : List VkAlgNumModel} {mR mSb : Mem 64}
    {Jm : Cont [i64]} {hc1 hc2 : _}
    (hS0Pos : 0 < s0L.length)
    (hmSb : (cell64 sbPtr 0#64 ⋆ cell64 saPtr 0#64 ⋆
      VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
        stL s0L s1L mR) mSb)
    (hJm : ∀ (mM : Mem 64),
      let lcs := vkAlgIntSign (vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs)))
      let saI := if (s0L.length - 1) % 2 = 1 then -lcs else lcs
      (cell64 sbPtr (BitVec.ofInt 64 lcs) ⋆ cell64 saPtr (BitVec.ofInt 64 saI) ⋆
       VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
         stL s0L s1L mR) mM → Jm (rcV, ()) mM) :
    wp Γ Q X
      (Expr.load i64 (Arg.var (polysPtr + 256#64 + 8)) fun ld =>
       Expr.let_ (op2 (OpCode.sub i64) (Arg.var ld) (Arg.imm 1)) fun p =>
       Expr.group (sig := [[i64]])
         (fun _ => Blocks.cons (fun p1 =>
           Expr.store (t := i64) (Arg.var p1.fst) (Arg.var sbPtr)
             (Expr.group (sig := [[]])
               (fun _ => Blocks.cons (fun _ => Expr.jump Jm (Arg.var rcV, ())) Blocks.nil)
               fun Js =>
                 Expr.let_ (op2 (OpCode.and i64) (Arg.var p.fst) (Arg.imm 1)) fun p2 =>
                 Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc1) (Arg.var p2.fst)
                   (Arg.imm 1)) fun p3 =>
                 Expr.jnz (Arg.var p3.fst)
                   (Expr.let_ (op2 (OpCode.sub i64) (Arg.imm 0) (Arg.var p1.fst)) fun p4 =>
                     Expr.store (t := i64) (Arg.var p4.fst) (Arg.var saPtr) (Expr.jump Js.fst ()))
                   (Expr.store (t := i64) (Arg.var p1.fst) (Arg.var saPtr) (Expr.jump Js.fst ()))))
           Blocks.nil)
         fun Js =>
           Expr.load i64 (Arg.var (polysPtr + 256#64)) fun ld1 =>
           Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p2 =>
           Expr.let_ (op2 (OpCode.add i64) (Arg.var ld1) (Arg.var p2.fst)) fun p3 =>
           Expr.let_ (op2 (OpCode.add i64) (Arg.var p3.fst) (Arg.imm 16)) fun p4 =>
           Expr.load i64 (Arg.var p4.fst) fun ld2 =>
           Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool hc2) (Arg.var ld2) (Arg.imm 1)) fun p5 =>
           Expr.jnz (Arg.var p5.fst)
             (Expr.let_ (op2 (OpCode.sub i64) (Arg.imm 0) (Arg.imm 1)) fun p6 =>
               Expr.jump Js.fst (Arg.var p6.fst, ()))
             (Expr.jump Js.fst (Arg.imm 1, ()))) mSb := by
  have hmSbHide : VkAlgHide _ := ⟨hmSb⟩; clear hmSb
  have hmSbU := hmSbHide.val; unfold VkScLoopHeap at hmSbU
  obtain ⟨hS0Le, _, hS0In, hS0Norm, hLdS0CSb, hLdS0LenSb, hS0ArrSb, _⟩ := vk_sc_poly1BufAt_ro
    (fperm% hmSbU : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) mSb)
  clear hmSbU
  have hS0m1 : (BitVec.ofNat 64 s0L.length - 1).toNat = s0L.length - 1 := by
    have hL64 := vkAlg_bv64_ofNat_toNat (n := s0L.length) (by omega)
    change (BitVec.ofNat 64 s0L.length - 1#64).toNat = _
    rw [vkAlg_bv64_sub1_toNat (by omega), hL64]
  have hS0m1Bv : BitVec.ofNat 64 s0L.length - 1#64 = BitVec.ofNat 64 (s0L.length - 1) :=
    BitVec.eq_of_toNat_eq (by
      change (BitVec.ofNat 64 s0L.length - 1).toNat = _
      rw [hS0m1, vkAlg_bv64_ofNat_toNat (by omega)])
  have hOddIff :
      ((BitVec.ofNat 64 s0L.length - 1#64) &&& 1#64 = 1#64) ↔ (s0L.length - 1) % 2 = 1 := by
    rw [hS0m1Bv]
    have h1 : (BitVec.ofNat 64 (s0L.length - 1) &&& 1#64).toNat = (s0L.length - 1) % 2 := by
      rw [BitVec.toNat_and, vkAlg_bv64_ofNat_toNat (by omega)]
      exact Nat.and_one_is_mod (s0L.length - 1)
    constructor
    · intro h; rw [← h1, h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h1, h]; rfl)
  let top := s0L[s0L.length - 1]'(by omega)
  have hTopMag := vkAlgNumVal_mag_pos (hS0In top (List.getElem_mem (by omega))).2 (hS0Norm hS0Pos)
  have hLcsVal : vkAlgIntSign (vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs))) =
      if top.neg = 1 then -1 else 1 := by
    have hne : s0L.map (vkAlgNumVal stL.limbs) ≠ [] := by
      intro h0; have := congrArg List.length h0
      simp only [List.length_map, List.length_nil] at this
      omega
    have hlc : vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs)) = vkAlgNumVal stL.limbs top := by
      unfold vkAlgPoly1Lc
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
        List.getLast_eq_getElem]
      simp only [List.length_map, List.getElem_map]; rfl
    rw [hlc]; unfold vkAlgNumVal vkAlgIntSign
    by_cases hN1 : top.neg = 1
    · simp only [hN1, ↓reduceIte,
        show -(vkAlgLimbsVal (vkAlgNumSlice stL.limbs top) : Int) < 0 by omega]
    · simp only [hN1, ↓reduceIte,
        show ¬ ((vkAlgLimbsVal (vkAlgNumSlice stL.limbs top) : Int) < 0) by omega,
        show (0 : Int) < (vkAlgLimbsVal (vkAlgNumSlice stL.limbs top) : Int) by omega]
  sym =>
  ftactic => apply vkAlg_wp_load64 hLdS0LenSb
  fsteps_nogrp; ftactic =>
    let lcsI := vkAlgIntSign (vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs)))
    apply wp_join_group (ts := [i64]) (P := fun (lcs, ()) mLcs =>
      mLcs = mSb ∧ lcs = BitVec.ofInt 64 lcsI)
    · rintro _Jl ⟨lcs, ⟨⟩⟩ mLcs ⟨rfl, rfl⟩
      obtain ⟨oSb, hmSb1⟩ := store_cell64 (BitVec.ofInt 64 lcsI)
        (fperm% hmSbHide.val : (cell64 sbPtr 0#64 ⋆ _) mLcs)
      have hmSb1Hide : VkAlgHide _ := ⟨hmSb1⟩; clear hmSb1
      sym =>
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64 oSb
      fsteps_nogrp; ftactic =>
        let saI := if (s0L.length - 1) % 2 = 1 then -lcsI else lcsI
        apply wp_join_group (ts := []) (P := fun () mSa =>
          (cell64 sbPtr (BitVec.ofInt 64 lcsI) ⋆ cell64 saPtr (BitVec.ofInt 64 saI) ⋆
           VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
             stL s0L s1L mR) mSa)
        · rintro _Js ⟨⟩ mSa hmSa
          sym => fsteps_nogrp; ftactic => exact fperm% hmSa
        intro Js hJs
      fsteps_nogrp
      · ftactic =>
          have hOdd : (s0L.length - 1) % 2 = 1 := hOddIff.mp (by assumption)
          have hNegBv : 0#64 - BitVec.ofInt 64 lcsI = BitVec.ofInt 64 (-lcsI) := by
            rcases vk_sc_intSign_sign (vkAlgPoly1Lc (s0L.map (vkAlgNumVal stL.limbs))) with
              h | h | h <;> simp [lcsI, h]
          obtain ⟨oSa, hmSa1⟩ := store_cell64 (0#64 - BitVec.ofInt 64 lcsI)
            (fperm% hmSb1Hide.val : (cell64 saPtr 0#64 ⋆ _) _)
          apply vkAlg_wp_store64 oSa; rw [wp_jump]
          exact hJs () _ (by simp only [saI, hOdd, ↓reduceIte, ← hNegBv]; exact fperm% hmSa1)
      · ftactic =>
          have hEven : (s0L.length - 1) % 2 ≠ 1 := fun h =>
            (by assumption : (BitVec.ofNat 64 s0L.length - 1#64) &&& 1#64 ≠ 1#64) (hOddIff.mpr h)
          obtain ⟨oSa, hmSa1⟩ := store_cell64 (BitVec.ofInt 64 lcsI)
            (fperm% hmSb1Hide.val : (cell64 saPtr 0#64 ⋆ _) _)
          apply vkAlg_wp_store64 oSa; rw [wp_jump]
          exact hJs () _ (by simp only [saI, hEven, ↓reduceIte]; exact fperm% hmSa1)
    intro Jl hJl; apply vkAlg_wp_load64 hLdS0CSb
  fsteps_nogrp; ftactic =>
    rw [vkAlg_bv64_mul32, hS0m1]
    apply vkAlg_wp_load64 (hS0ArrSb (s0L.length - 1) (by omega)).2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic =>
      have hNeg1 : top.neg = 1 := vkAlg_bv64_eq1_nat (hS0ArrSb (s0L.length - 1) (by omega)).2.2.1
        (by assumption : BitVec.ofNat 64 top.neg = 1)
      exact ⟨rfl, by simp [lcsI, hLcsVal, hNeg1]⟩
  · ftactic =>
      have hNegNe1 : top.neg ≠ 1 := fun h1 =>
        (by assumption : BitVec.ofNat 64 top.neg ≠ 1) (by rw [h1]; rfl)
      exact ⟨rfl, by simp [lcsI, hLcsVal, hNegNe1]⟩

/-! ## 2. Sturm Chain Invariant & Function 14: `brep_vkalg_poly1_sturm_count_wp` -/

@[expose] public noncomputable def vk_sc_saList (all_r : BitVec 64) (aR : CReal)
    (chain : List (List Int)) : List Int :=
  if all_r = 1#64 then
    chain.map fun q =>
      let lcs := vkAlgIntSign (vkAlgPoly1Lc q)
      if (q.length - 1) % 2 = 1 then -lcs else lcs
  else chain.map fun q => vkAlgRealSign (vkAlgEvalPoly1Real q aR)

@[expose] public noncomputable def vk_sc_sbList (all_r : BitVec 64) (bR : CReal)
    (chain : List (List Int)) : List Int :=
  if all_r = 1#64 then chain.map fun q => vkAlgIntSign (vkAlgPoly1Lc q)
  else chain.map fun q => vkAlgRealSign (vkAlgEvalPoly1Real q bR)

public theorem vk_sc_saList_sign (all_r : BitVec 64) (aR : CReal) (chain : List (List Int)) :
    ∀ s ∈ vk_sc_saList all_r aR chain, vk_sc_sign s := by
  intro s hs; unfold vk_sc_saList at hs
  split at hs
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
    split
    · rcases vk_sc_intSign_sign (vkAlgPoly1Lc q) with h | h | h <;> simp [vk_sc_sign, h]
    · exact vk_sc_intSign_sign _
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs; exact vk_sc_realSign_sign _

public theorem vk_sc_sbList_sign (all_r : BitVec 64) (bR : CReal) (chain : List (List Int)) :
    ∀ s ∈ vk_sc_sbList all_r bR chain, vk_sc_sign s := by
  intro s hs; unfold vk_sc_sbList at hs
  split at hs
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs; exact vk_sc_intSign_sign _
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs; exact vk_sc_realSign_sign _

@[expose] public def VkScChainInv (p : List Int) (all_r : BitVec 64) (aR bR : CReal)
    (chain : List (List Int)) (s0 s1 : List Int)
    (la lb va vb : BitVec 64) (step : Nat) : Prop :=
  chain.length = step ∧
  (∀ q ∈ chain, q ≠ [] ∧ vkAlgPoly1Norm q = q) ∧
  (s0 ≠ [] ∧ vkAlgPoly1Norm s0 = s0) ∧ vkAlgPoly1Norm s1 = s1 ∧
  (let full := chain ++ [s0, s1]
   vkAlgPoly1IsSquarefreeOf p (full.getD 0 []) ∧
   full.getD 0 [] ≠ [] ∧ 2 ≤ (full.getD 0 []).length ∧
   full.getD 1 [] = vkAlgPoly1PrimPart (vkAlgPoly1Deriv (full.getD 0 [])) ∧
   (∀ k, k + 2 < chain.length + 2 →
     ∃ (c d : Int) (q : List Int), 0 < c ∧ 0 < d ∧
       vkAlgPoly1Eq (vkAlgPoly1Scale c (full.getD k []))
         (vkAlgPoly1Sub (vkAlgPoly1Mul q (full.getD (k + 1) []))
           (vkAlgPoly1Scale d (full.getD (k + 2) [])))) ∧
   (s1 = [] → vkAlgPoly1DividesQ s0 (chain.getLastD []))) ∧
  la = BitVec.ofInt 64 (vk_sc_last (vk_sc_saList all_r aR chain)) ∧
  lb = BitVec.ofInt 64 (vk_sc_last (vk_sc_sbList all_r bR chain)) ∧
  va = BitVec.ofNat 64 (vkAlgSignVar (vk_sc_saList all_r aR chain)) ∧
  vb = BitVec.ofNat 64 (vkAlgSignVar (vk_sc_sbList all_r bR chain))

public theorem vk_sc_inv_init {p s0 s1 : List Int} {all_r : BitVec 64} {aR bR : CReal}
    (hsf : vkAlgPoly1IsSquarefreeOf p s0) (hNorm0 : vkAlgPoly1Norm s0 = s0)
    (hGe2 : 2 ≤ s0.length) (hs1 : s1 = vkAlgPoly1PrimPart (vkAlgPoly1Deriv s0))
    (hNorm1 : vkAlgPoly1Norm s1 = s1) :
    VkScChainInv p all_r aR bR [] s0 s1 0#64 0#64 0#64 0#64 0 := by
  have hs0Ne : s0 ≠ [] := by intro h0; subst h0; simp at hGe2
  have hs1Ne : s1 ≠ [] := hs1 ▸ vk_sc_deriv_prim_ne_nil hNorm0 hGe2
  refine ⟨rfl, fun _ h => by simp at h, ⟨hs0Ne, hNorm0⟩, hNorm1,
    ⟨hsf, hs0Ne, hGe2, hs1, fun _ hk => by simp only [List.length_nil] at hk; omega,
      fun h => absurd h hs1Ne⟩, ?_, ?_, ?_, ?_⟩
  · unfold vk_sc_saList; split <;> rfl
  · unfold vk_sc_sbList; split <;> rfl
  · unfold vk_sc_saList; split <;> rfl
  · unfold vk_sc_sbList; split <;> rfl

public theorem vk_sc_inv_step {p s0 s1 sp sn0 sn : List Int} {chain : List (List Int)}
    {all_r la lb va vb : BitVec 64} {aR bR : CReal} {step : Nat} {c : Int} {q : List Int}
    (hInv : VkScChainInv p all_r aR bR chain s0 s1 la lb va vb step)
    (hS1Ne : s1 ≠ []) (hNormSn : vkAlgPoly1Norm sn = sn) (hc : 0 < c)
    (hRem : vkAlgPoly1Eq (vkAlgPoly1Scale c s0) (vkAlgPoly1Add (vkAlgPoly1Mul q s1) sp))
    (hPrim : sn0 = vkAlgPoly1PrimPart sp) (hNeg : sn = vkAlgPoly1Neg sn0) :
    let saI := if all_r = 1#64 then
        let lcs := vkAlgIntSign (vkAlgPoly1Lc s0)
        if (s0.length - 1) % 2 = 1 then -lcs else lcs
      else vkAlgRealSign (vkAlgEvalPoly1Real s0 aR)
    let sbI := if all_r = 1#64 then vkAlgIntSign (vkAlgPoly1Lc s0)
      else vkAlgRealSign (vkAlgEvalPoly1Real s0 bR)
    let la' := BitVec.ofInt 64 (if saI = 0 then vk_sc_last (vk_sc_saList all_r aR chain) else saI)
    let lb' := BitVec.ofInt 64 (if sbI = 0 then vk_sc_last (vk_sc_sbList all_r bR chain) else sbI)
    let va' := BitVec.ofNat 64 (vkAlgSignVar (vk_sc_saList all_r aR chain) +
      if saI ≠ 0 ∧ vk_sc_last (vk_sc_saList all_r aR chain) ≠ 0 ∧
        vk_sc_last (vk_sc_saList all_r aR chain) ≠ saI then 1 else 0)
    let vb' := BitVec.ofNat 64 (vkAlgSignVar (vk_sc_sbList all_r bR chain) +
      if sbI ≠ 0 ∧ vk_sc_last (vk_sc_sbList all_r bR chain) ≠ 0 ∧
        vk_sc_last (vk_sc_sbList all_r bR chain) ≠ sbI then 1 else 0)
    VkScChainInv p all_r aR bR (chain ++ [s0]) s1 sn la' lb' va' vb' (step + 1) := by
  intro saI sbI la' lb' va' vb'
  rcases hInv with ⟨hLen, hAll, ⟨hS0Ne, hNorm0⟩, hNorm1, ⟨hSf, hF0Ne, hF0Ge2, hF1, hStep, _⟩,
    _, _, _, _⟩
  obtain ⟨hRel, hDiv⟩ := vk_sc_sturm_step_rel hc hRem hPrim hNeg
  have hSaSnoc : vk_sc_saList all_r aR (chain ++ [s0]) = vk_sc_saList all_r aR chain ++ [saI] := by
    unfold vk_sc_saList; dsimp only [saI]; split <;> simp
  have hSbSnoc : vk_sc_sbList all_r bR (chain ++ [s0]) = vk_sc_sbList all_r bR chain ++ [sbI] := by
    unfold vk_sc_sbList; dsimp only [sbI]; split <;> simp
  have hSaSign : vk_sc_sign saI := by
    dsimp only [saI]; split
    · split
      · rcases vk_sc_intSign_sign (vkAlgPoly1Lc s0) with h | h | h <;> simp [vk_sc_sign, h]
      · exact vk_sc_intSign_sign _
    · exact vk_sc_realSign_sign _
  have hSbSign : vk_sc_sign sbI := by
    dsimp only [sbI]; split
    · exact vk_sc_intSign_sign _
    · exact vk_sc_realSign_sign _
  have hPref : ∀ k, k < chain.length + 2 →
      ((chain ++ [s0]) ++ [s1, sn]).getD k [] = (chain ++ [s0, s1]).getD k [] := by
    intro k hk
    have hAssoc : (chain ++ [s0]) ++ [s1, sn] = (chain ++ [s0, s1]) ++ [sn] := by
      simp [List.append_assoc]
    rw [hAssoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD]
  refine ⟨by simp [hLen],
    fun r hr => (List.mem_append.mp hr).elim (hAll r)
      (fun h => (List.mem_singleton.mp h) ▸ ⟨hS0Ne, hNorm0⟩),
    ⟨hS1Ne, hNorm1⟩, hNormSn, ⟨by rw [hPref 0 (by omega)]; exact hSf,
    by rw [hPref 0 (by omega)]; exact hF0Ne, by rw [hPref 0 (by omega)]; exact hF0Ge2,
    by rw [hPref 0 (by omega), hPref 1 (by omega)]; exact hF1, fun k hk => ?_, fun hsn0 => ?_⟩,
    by rw [hSaSnoc, vk_sc_last_snoc], by rw [hSbSnoc, vk_sc_last_snoc],
    by rw [hSaSnoc, vk_sc_signVar_snoc _ _ (vk_sc_saList_sign _ _ _) hSaSign],
    by rw [hSbSnoc, vk_sc_signVar_snoc _ _ (vk_sc_sbList_sign _ _ _) hSbSign]⟩
  · by_cases hlt : k + 2 < chain.length + 2
    · rw [hPref k (by omega), hPref (k + 1) (by omega), hPref (k + 2) (by omega)]
      exact hStep k hlt
    · have hkEq : k = chain.length := by simp at hk; omega
      subst hkEq
      have h0 : ((chain ++ [s0]) ++ [s1, sn]).getD chain.length [] = s0 := by
        rw [List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have h1 : ((chain ++ [s0]) ++ [s1, sn]).getD (chain.length + 1) [] = s1 := by
        rw [List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
      have h2 : ((chain ++ [s0]) ++ [s1, sn]).getD (chain.length + 2) [] = sn := by
        rw [List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
      rw [h0, h1, h2]; exact hRel
  · have hLast : (chain ++ [s0]).getLastD [] = s0 := by simp
    rw [hLast]; exact hDiv hsn0

public theorem vk_sc_inv_finish {p s0 s1 : List Int} {chain : List (List Int)}
    {aPtr bPtr all_r la lb va vb : BitVec 64} {qa qb : VkAlgRat} {step : Nat}
    (hStepLe : step ≤ 64)
    (hInv : VkScChainInv p all_r (vkAlgRatToReal qa) (vkAlgRatToReal qb) chain s0 s1
      la lb va vb step)
    (hTerm : s0.length ≤ 1 ∨ s1 = [])
    (hMode : (all_r = 1#64 ∧ aPtr = 0#64 ∧ bPtr = 0#64) ∨
      (all_r = 0#64 ∧ aPtr ≠ 0#64 ∧ bPtr ≠ 0#64 ∧ qa.Valid ∧ qb.Valid ∧
        vkAlgRatToReal qa < vkAlgRatToReal qb)) :
    let saI := if all_r = 1#64 then
        let lcs := vkAlgIntSign (vkAlgPoly1Lc s0)
        if (s0.length - 1) % 2 = 1 then -lcs else lcs
      else vkAlgRealSign (vkAlgEvalPoly1Real s0 (vkAlgRatToReal qa))
    let sbI := if all_r = 1#64 then vkAlgIntSign (vkAlgPoly1Lc s0)
      else vkAlgRealSign (vkAlgEvalPoly1Real s0 (vkAlgRatToReal qb))
    let va' := BitVec.ofNat 64 (vkAlgSignVar (vk_sc_saList all_r (vkAlgRatToReal qa) chain) +
      if saI ≠ 0 ∧ vk_sc_last (vk_sc_saList all_r (vkAlgRatToReal qa) chain) ≠ 0 ∧
        vk_sc_last (vk_sc_saList all_r (vkAlgRatToReal qa) chain) ≠ saI then 1 else 0)
    let vb' := BitVec.ofNat 64 (vkAlgSignVar (vk_sc_sbList all_r (vkAlgRatToReal qb) chain) +
      if sbI ≠ 0 ∧ vk_sc_last (vk_sc_sbList all_r (vkAlgRatToReal qb) chain) ≠ 0 ∧
        vk_sc_last (vk_sc_sbList all_r (vkAlgRatToReal qb) chain) ≠ sbI then 1 else 0)
    vb'.toNat ≤ va'.toNat ∧
    ((aPtr = 0#64 ∧ bPtr = 0#64) ∨ (aPtr ≠ 0#64 ∧ bPtr ≠ 0#64)) ∧
    (aPtr = 0#64 → bPtr = 0#64 → vkAlgRealRootsAll p (va'.toNat - vb'.toNat)) ∧
    (aPtr ≠ 0#64 → bPtr ≠ 0#64 → qa.Valid ∧ qb.Valid ∧
      vkAlgRatToReal qa ≤ vkAlgRatToReal qb ∧
      vkAlgRealRootsIn p (vkAlgRatToReal qa) (vkAlgRatToReal qb) (va'.toNat - vb'.toNat)) := by
  intro saI sbI va' vb'
  rcases hInv with ⟨hLen, hAll, ⟨hS0Ne, hNorm0⟩, _, ⟨hSf, hF0Ne, hF0Ge2, hF1, hStep, hS1Div⟩,
    _, _, _, _⟩
  let ch' := chain ++ [s0]
  have hChNe : chain ≠ [] := by
    intro h0; subst h0
    rcases hTerm with hle1 | hs1nil
    · simp at hF0Ge2; omega
    · simp only [List.nil_append, List.getD_cons_zero, List.getD_cons_succ] at hF0Ge2 hF1
      have hne1 := vk_sc_deriv_prim_ne_nil hNorm0 hF0Ge2
      exact hne1 (hF1.symm.trans hs1nil)
  have hChLen2 : ch'.length ≥ 2 := by
    cases chain with
    | nil => exact absurd rfl hChNe
    | cons _ _ => simp [ch']
  have hPref : ∀ k, k < ch'.length → ch'.getD k [] = (chain ++ [s0, s1]).getD k [] := by
    intro k hk
    have hAssoc : chain ++ [s0, s1] = ch' ++ [s1] := by simp [ch', List.append_assoc]
    rw [hAssoc, List.getD_eq_getElem?_getD (l := ch'),
      List.getD_eq_getElem?_getD (l := ch' ++ [s1]), List.getElem?_append_left hk]
  have hAll' : ∀ q ∈ ch', q ≠ [] ∧ vkAlgPoly1Norm q = q := fun q hq =>
    (List.mem_append.mp hq).elim (hAll q) (fun h => (List.mem_singleton.mp h) ▸ ⟨hS0Ne, hNorm0⟩)
  have hTerm' : ((ch'.getLastD []).length = 1 ∧ (ch'.getLastD []).getLastD 0 ≠ 0) ∨
      vkAlgPoly1DividesQ (ch'.getLastD []) (ch'.getD (ch'.length - 2) []) := by
    have hLast : ch'.getLastD [] = s0 := by simp [ch']
    rw [hLast]
    rcases hTerm with hle1 | hs1nil
    · left
      have hLen1 : s0.length = 1 := by
        cases s0 with
        | nil => exact absurd rfl hS0Ne
        | cons _ rest => cases rest with | nil => rfl | cons _ _ => simp at hle1
      refine ⟨hLen1, ?_⟩
      have hlastNe : s0.getLast hS0Ne ≠ 0 := by
        have h1 := vkAlgPoly1Norm_last_ne (p := s0) (by rw [hNorm0]; exact hS0Ne)
        simpa [hNorm0] using h1
      rwa [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hS0Ne, Option.getD_some]
    · right
      have hPrev : ch'.getD (ch'.length - 2) [] = chain.getLastD [] := by
        have hCL : ch'.length = chain.length + 1 := by simp [ch']
        have hChPos : 0 < chain.length := List.length_pos_iff.mpr hChNe
        rw [hCL, show chain.length + 1 - 2 = chain.length - 1 by omega,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), Option.getD_some,
          List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hChNe, Option.getD_some,
          List.getLast_eq_getElem]
      rw [hPrev]; exact hS1Div hs1nil
  have hValid : ∀ a b : CReal, vkAlgSturmChainValidOn ch' a b :=
    vkAlg_sturm_chain_valid_of_loop hChLen2 (by rw [hPref 0 (by omega)]; exact hSf)
      (by rw [hPref 0 (by omega)]; exact hF0Ne)
      (by rw [hPref 0 (by omega), hPref 1 (by omega)]; exact hF1)
      (fun k hk => by
        rw [hPref k (by omega), hPref (k + 1) (by omega), hPref (k + 2) (by omega)]
        exact hStep k (by simp [ch'] at hk; omega))
      hTerm'
  have hSaSnoc : vk_sc_saList all_r (vkAlgRatToReal qa) ch' =
      vk_sc_saList all_r (vkAlgRatToReal qa) chain ++ [saI] := by
    unfold vk_sc_saList; dsimp only [ch', saI]; split <;> simp
  have hSbSnoc : vk_sc_sbList all_r (vkAlgRatToReal qb) ch' =
      vk_sc_sbList all_r (vkAlgRatToReal qb) chain ++ [sbI] := by
    unfold vk_sc_sbList; dsimp only [ch', sbI]; split <;> simp
  have hSaSign : vk_sc_sign saI := by
    dsimp only [saI]; split
    · split
      · rcases vk_sc_intSign_sign (vkAlgPoly1Lc s0) with h | h | h <;> simp [vk_sc_sign, h]
      · exact vk_sc_intSign_sign _
    · exact vk_sc_realSign_sign _
  have hSbSign : vk_sc_sign sbI := by
    dsimp only [sbI]; split
    · exact vk_sc_intSign_sign _
    · exact vk_sc_realSign_sign _
  have hVaNat : va'.toNat = vkAlgSignVar (vk_sc_saList all_r (vkAlgRatToReal qa) ch') := by
    dsimp only [va']
    rw [hSaSnoc, vk_sc_signVar_snoc _ _ (vk_sc_saList_sign _ _ _) hSaSign,
      vkAlg_bv64_ofNat_toNat (by
        have := vk_sc_signVar_le_len (vk_sc_saList all_r (vkAlgRatToReal qa) chain)
        have hL : (vk_sc_saList all_r (vkAlgRatToReal qa) chain).length = step := by
          unfold vk_sc_saList; split <;> simp [hLen]
        split <;> omega)]
  have hVbNat : vb'.toNat = vkAlgSignVar (vk_sc_sbList all_r (vkAlgRatToReal qb) ch') := by
    dsimp only [vb']
    rw [hSbSnoc, vk_sc_signVar_snoc _ _ (vk_sc_sbList_sign _ _ _) hSbSign,
      vkAlg_bv64_ofNat_toNat (by
        have := vk_sc_signVar_le_len (vk_sc_sbList all_r (vkAlgRatToReal qb) chain)
        have hL : (vk_sc_sbList all_r (vkAlgRatToReal qb) chain).length = step := by
          unfold vk_sc_sbList; split <;> simp [hLen]
        split <;> omega)]
  rcases hMode with ⟨rfl, hA0, hB0⟩ | ⟨rfl, hANe, hBNe, haV, hbV, hLtR⟩
  · have ⟨hle, hall⟩ := vkAlg_sturm_all_reals_exact (p := p) hChLen2
      (by rw [hPref 0 (by omega)]; exact hSf) (by rw [hPref 0 (by omega)]; exact hF0Ne)
      hAll' hValid
    rw [hVaNat, hVbNat]
    simp only [vk_sc_saList, vk_sc_sbList, ↓reduceIte]
    refine ⟨hle, Or.inl ⟨hA0, hB0⟩, fun _ _ => hall, fun h => absurd hA0 h⟩
  · have ⟨hle, hroots⟩ :=
      vkAlg_sturm_exact_count hLtR (hValid (vkAlgRatToReal qa) (vkAlgRatToReal qb))
    have hEqA : vkAlgSignVar (vk_sc_saList 0#64 (vkAlgRatToReal qa) ch') =
        vkAlgChainVarReal ch' (vkAlgRatToReal qa) := by
      unfold vk_sc_saList vkAlgChainVarReal; simp
    have hEqB : vkAlgSignVar (vk_sc_sbList 0#64 (vkAlgRatToReal qb) ch') =
        vkAlgChainVarReal ch' (vkAlgRatToReal qb) := by
      unfold vk_sc_sbList vkAlgChainVarReal; simp
    rw [hVaNat, hVbNat, hEqA, hEqB]
    have hSf0 : vkAlgPoly1IsSquarefreeOf p (ch'.getD 0 []) := by rw [hPref 0 (by omega)]; exact hSf
    have hF0Ne' : ch'.getD 0 [] ≠ [] := by rw [hPref 0 (by omega)]; exact hF0Ne
    have hPNe : vkAlgPoly1Norm p ≠ [] := fun h0 => hF0Ne' (hSf0.1.mp h0)
    have h0Mem : ch'.getD 0 [] ∈ ch' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    have hF0Norm : vkAlgPoly1Norm (ch'.getD 0 []) = ch'.getD 0 [] := (hAll' _ h0Mem).2
    obtain ⟨rs, hpw, hrsLen, hrsIff⟩ := hroots.2 (by rw [hF0Norm]; exact hF0Ne')
    refine ⟨hle, Or.inr ⟨hANe, hBNe⟩, fun h => absurd h hANe, fun _ _ =>
      ⟨haV, hbV, hLtR.1, fun h0 => absurd h0 hPNe, fun _ =>
        ⟨rs, hpw, hrsLen, fun r => by rw [hrsIff r, hSf0.2.2.2.1 r]⟩⟩⟩


#assert_std3 vk_sc_stack8_of_eq_bytes0
#assert_std3 vk_sc_stack8_exit
#assert_std3 vk_sc_wf_of_prefix12
#assert_std3 vk_sc_poly1BufAt_ro
#assert_std3 vk_sc_close_4slots
#assert_std3 vk_sc_norm_of_buf
#assert_std3 vk_sc_intSign_sign
#assert_std3 vk_sc_realSign_sign
#assert_std3 vk_sc_last_sign
#assert_std3 vk_sc_signVar_le_len
#assert_std3 vk_sc_roots_of_sf_le1
#assert_std3 vk_sc_call_prim_part_buf_ret
#assert_std3 vk_sc_call_deriv_buf_ret
#assert_std3 vk_sc_call_pseudo_rem_buf_ret
#assert_std3 vk_sc_call_squarefree_ret
#assert_std3 vk_sc_loop_heap_close
#assert_std3 vk_sc_init4_prep
#assert_std3 vk_sc_neg_loop_wp
#assert_std3 vk_sc_copy_buf_loop_wp
#assert_std3 vk_sc_all_r_else_wp
#assert_std3 vk_sc_exit_cnt_wp
#assert_std3 vk_sc_eval_both_wp
#assert_std3 vk_sc_sign_var_wp
#assert_std3 vk_sc_all_r_inf_wp
#assert_std3 vk_sc_saList_sign
#assert_std3 vk_sc_sbList_sign
#assert_std3 vk_sc_inv_init
#assert_std3 vk_sc_inv_step
#assert_std3 vk_sc_inv_finish

end LeanQbe.T.Examples.BRep.Proofs
