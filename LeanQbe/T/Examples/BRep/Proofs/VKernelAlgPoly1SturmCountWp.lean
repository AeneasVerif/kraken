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

private theorem vk_sc_stack8_exit {p v : BitVec 64} {P Q : Mem 64 → Prop}
    {m_out : Mem 64} (hm : (cell64 p v ⋆ P) m_out) (hQ : ∀ m', P m' → Q m') :
    ∃ m', (Eq m' ⋆ region p 8) m_out ∧ Q m' := by
  obtain ⟨m1, m2, hu, hdj, hP, hc⟩ := sep_iff.mp (fperm% hm : (P ⋆ cell64 p v) m_out)
  have hreg : region p 8 m2 :=
    array64_to_region (xs := [v]) (by simp) (by rw [array64_cons, array64_nil, sep_emp]; exact hc)
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hreg⟩, hQ m1 hP⟩

private theorem vk_sc_stack8_of_eq_bytes0 {p : BitVec 64} {P : Mem 64 → Prop} {m m' : Mem 64}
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

private theorem vk_sc_wf_of_prefix12 {arenaPtr limbsPtr tmpPtr : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ R) m) : st.Wf := by
  unfold VkAlgArenaPrefixAt at hm
  exact (vkAlgArenaLimbsAt_open
    (fperm% hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)).1

private theorem vk_sc_poly1BufAt_ro {hdrPtr bufPtr : BitVec 64} {cap : Nat}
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

private theorem vk_sc_close_4slots {numsPtr polysPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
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

private theorem vk_sc_call_prim_part_buf_ret {Γ : Env}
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
      obtain ⟨outCs, hm'⟩ := h1Ok h1
      have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
      rw [h1]; exact hOk st' outCs m' hWf' hExt'
        (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))

private theorem vk_sc_call_deriv_buf_ret {Γ : Env}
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
        obtain ⟨dp, _, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        rw [h1]; exact hOk st' dp m' hWf' hExt'
          (fperm% (vkAlgPoly1BufAt_extends hWf hWf' hExt' (fperm% hm1)))

private theorem vk_sc_call_pseudo_rem_buf_ret {Γ : Env}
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
        obtain ⟨outCs, _, hm'⟩ := h1Ok h1
        have hm1 := vkAlg_sep_eq_to_pred hRest (fperm% hm' : (_ ⋆ Eq mRest) m')
        have hm2 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm1 : (VkAlgPoly1BufAt aPtr _ _ _ _ ⋆ _) m')
        have hm3 := vkAlgPoly1BufAt_extends hWf hWf' hExt'
          (fperm% hm2 : (VkAlgPoly1BufAt bPtr _ _ _ _ ⋆ _) m')
        rw [h1]; exact hOk st' outCs m' hWf' hExt' (fperm% hm3)

private theorem vk_sc_call_squarefree_ret {Γ : Env}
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
        obtain ⟨outCs, hm'⟩ := h1Ok h1
        rw [h1]; exact hOk st' outCs m' hWf' hExt' hm'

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
    (hOk : ∀ (st' : VkAlgArenaState) (s : BitVec 64) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 sgnPtr s ⋆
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
        rw [h1]; exact hOk st' _ m' hWf' hExt'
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
    (hOk : ∀ (st' : VkAlgArenaState) (c : BitVec 64) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cmpPtr c ⋆ R) m' →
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
      obtain ⟨_, _, _, _, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' _ m' hWf' hExt' hm'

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

private def VkScLoopHeap (arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt : BitVec 64)
    (st : VkAlgArenaState) (s0 s1 : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
  VkAlgPoly1BufAt (polysPtr + 256#64) (numsPtr + 8448#64) 33 st s0 ⋆
  VkAlgPoly1BufAt (polysPtr + 288#64) (numsPtr + 9504#64) 33 st s1 ⋆
  VkAlgPoly1BufSlot (polysPtr + 320#64) (numsPtr + 10560#64) 33 ⋆
  VkAlgPoly1BufSlot (polysPtr + 352#64) (numsPtr + 11616#64) 33 ⋆
  VkAlgWordSlots numsPtr (4 * 264) ⋆ VkAlgWordSlots polysPtr (4 * 8) ⋆ Eq mR

private theorem vk_sc_loop_heap_close {arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr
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

private theorem vk_sc_init4_prep {arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr bivsPtr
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

private theorem vk_sc_neg_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {snHdr snBuf : BitVec 64} {st : VkAlgArenaState} {sn0 : List VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} {kExit : Expr Val Cont rs} {hc1 hc2 : _}
    (hm : (VkAlgPoly1BufAt snHdr snBuf 33 st sn0 ⋆ R) m)
    (hCont : ∀ (snF : List VkAlgNumModel) (m' : Mem 64),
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
        (VkAlgPoly1BufAt snHdr snBuf 33 st snL ⋆ R) mlN)
    (μ := fun (j, ()) => sn0.length - j.toNat)
  · fjump; exact ⟨Nat.zero_le _, sn0, rfl, hmH.val⟩
  rename_i mlN ihN hJLe snL hSnLen hmN
  have hmNHide : VkAlgHide _ := ⟨hmN⟩; clear hmN
  obtain ⟨hSnLe, _, _, _, hLdSnC, hLdSnLen, hSnArr, _⟩ := vk_sc_poly1BufAt_ro hmNHide.val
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
          (VkAlgPoly1BufAt snHdr snBuf 33 st snL' ⋆ R) mlN')
      · rintro _Jn ⟨⟩ mlN' ⟨snL', hL', hmN'⟩
        sym =>
        fsteps_nogrp
        · ftactic => rw [hJ1]; omega
        · ftactic => exact ⟨by rw [hJ1]; omega, snL', hL', hmN'⟩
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
        exact hJn _ _ ⟨_, by simp [hSnLen], fperm% hmNegHide.val⟩
    · ftactic => exact ⟨snL, hSnLen, hmNHide.val⟩
  ftactic => exact hCont snL mlN hmNHide.val

private theorem vk_sc_copy_buf_loop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dstHdr dstBuf srcHdr srcBuf : BitVec 64} {st : VkAlgArenaState}
    {srcCs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64} {kExit : Expr Val Cont rs}
    {hc : _}
    (hm : (VkAlgPoly1BufSlot dstHdr dstBuf 33 ⋆ VkAlgPoly1BufAt srcHdr srcBuf 33 st srcCs ⋆ R) m)
    (hCont : ∀ (done : List VkAlgNumModel) (m' : Mem 64),
      done.length = srcCs.length →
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
        (∀ n ∈ done, VkAlgNumInArena st n) ∧
        (array64 dstHdr [dstBuf, old0, BitVec.ofNat 64 33, pad0] ⋆
         VkAlgNumArrayAt dstBuf done ⋆
         VkAlgWordSlots (dstBuf + BitVec.ofNat 64 (32 * done.length)) (4 * (33 - done.length)) ⋆
         VkAlgPoly1BufAt srcHdr srcBuf 33 st srcCs ⋆ R) mlC)
    (μ := fun (j, ()) => srcCs.length - j.toNat)
  · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h _ => by simp at h, fun _ h => by simp at h,
      fperm% (vk_sc_nil_buf dstBuf 33 (fperm% hOpHide.val))⟩
  rename_i mlC ihC hJLe done hDLen hDLens hDIn hmC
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
      obtain ⟨h1, d', h2, h3, h4, h5⟩ := vk_sc_copy_snoc hJLt hJ1 hDLen hDLens hDIn hSrcIn
        (fperm% hm2)
      exact ⟨h1, d', h2, h3, h4, fperm% h5⟩
  ftactic =>
    have hDFull : done.length = srcCs.length := by
      have hM := Nat.mod_eq_of_lt (a := srcCs.length) (b := 2 ^ 64) (by omega); omega
    obtain ⟨okLen, hmPack⟩ := vk_sc_store_len_pack (by decide) (by omega) hDIn
      (fun hp => by
        rw [hDLens (done.length - 1) (by omega) (by omega)]
        have hN := hSrcNorm (by omega); simpa [hDFull] using hN)
      (fperm% hmCHide.val)
    exact hCont done mlC hDFull hLdSrcLen okLen (fperm% hmPack)

private theorem vk_sc_all_r_else_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    {arenaPtr aPtr bPtr cntOutPtr limbsPtr tmpPtr numsPtr polysPtr oldCnt : BitVec 64}
    {st : VkAlgArenaState} {R : Mem 64 → Prop} {mR m : Mem 64} {Ja : Cont [i64]}
    {hc1 hc2 hc3 hc4 hc5 : _}
    (hWf : st.Wf) (hRm : R mR)
    (hRatRoR : aPtr ≠ 0#64 → bPtr ≠ 0#64 →
      ∃ qa qb : VkAlgRatModel,
        VkAlgNumInArena st qa.num ∧ VkAlgNumInArena st qa.den ∧
        VkAlgNumInArena st qb.num ∧ VkAlgNumInArena st qb.den ∧
        VkAlgRatRoAt aPtr qa mR ∧ VkAlgRatRoAt bPtr qb mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ Eq mR) m)
    (hQ : ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → cnt < 2 ^ 64 ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         cell64 cntOutPtr (BitVec.ofNat 64 cnt) ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆ cell64 cntOutPtr oldCnt ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) m') →
      Q (rc, ()) m')
    (hJa : ∀ stA : VkAlgArenaState, ∀ mA : Mem 64,
      stA.Wf → st.Extends stA → aPtr ≠ 0#64 → bPtr ≠ 0#64 →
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
      obtain ⟨qa, qb, hInAN, hInAD, hInBN, hInBD, hARo, hBRo⟩ := hRatRoR hANe hBNe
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
      intro stC cVal mC' hWfC hExtC hmC'
      have hLdC : loadVal mC' i64 cmpPtr = some cVal :=
        loadVal_cell64 (fperm% hmC' : (cell64 cmpPtr cVal ⋆ _) mC')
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
        obtain ⟨okC0, hmC0⟩ := store_cell64 0#64
          (fperm% hmC'Hide.val : (cell64 cntOutPtr _ ⋆ _) mC')
        apply vkAlg_wp_store64_imm okC0
        exact vk_sc_stack8_exit (fperm% hmC0) fun m' hm' =>
          hQ 1#64 0 stC m' vkAlg_statusOk_1 hWfC hExtC
            (fun _ => ⟨by decide,
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hm' : (_ ⋆ Eq mR) m'))⟩)
            (fun h => absurd rfl h)
    ftactic =>
      exact vk_sc_stack8_exit (fperm% hmC'Hide.val) fun m' hm' => by
        rw [wp_jump]; exact hJa stC m' hWfC hExtC hANe hBNe (fperm% hm')

private theorem vk_sc_exit_cnt_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt va vb : BitVec 64}
    {st stE : VkAlgArenaState} {R : Mem 64 → Prop} {mEnd : Mem 64} {hc : _}
    (hWfE : stE.Wf) (hExtE : st.Extends stE)
    (hmCl : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) mEnd)
    (hQ : ∀ (rc : BitVec 64) (cnt : Nat) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → cnt < 2 ^ 64 ∧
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
      ∃ cnt : Nat, cnt < 2 ^ 64 ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stE 12 ⋆
         cell64 cntOutPtr (BitVec.ofNat 64 cnt) ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ R) mF)
    · rintro _Jc ⟨⟩ mF ⟨cnt, hCnt, hmF⟩
      sym => fsteps_nogrp; ftactic =>
        exact hQ 1#64 cnt stE mF vkAlg_statusOk_1 hWfE hExtE
          (fun _ => ⟨hCnt, hmF⟩) (fun h => absurd rfl h)
    intro Jc hJc
  fsteps_nogrp
  · ftactic =>
      obtain ⟨okC, hmC⟩ := store_cell64 (va - vb)
        (fperm% hmClHide.val : (cell64 cntOutPtr _ ⋆ _) mEnd)
      apply vkAlg_wp_store64 okC; rw [wp_jump]
      exact hJc () _ ⟨(va - vb).toNat, BitVec.isLt _, by rw [BitVec.ofNat_toNat]; exact fperm% hmC⟩
  · ftactic =>
      obtain ⟨okC, hmC⟩ := store_cell64 0#64 (fperm% hmClHide.val : (cell64 cntOutPtr _ ⋆ _) mEnd)
      apply vkAlg_wp_store64_imm okC; rw [wp_jump]
      exact hJc () _ ⟨0, by decide, fperm% hmC⟩

private theorem vk_sc_eval_both_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    {arenaPtr aPtr bPtr cntOutPtr limbsPtr tmpPtr numsPtr polysPtr oldCnt saPtr sbPtr : BitVec 64}
    {st stL : VkAlgArenaState} {s0L s1L : List VkAlgNumModel} {qa qb : VkAlgRatModel}
    {mR mSb : Mem 64} {Jm : Cont [i64]} {hc1 hc2 : _}
    (hWf : st.Wf) (hWfL : stL.Wf) (hExtL : st.Extends stL)
    (hInAN : VkAlgNumInArena st qa.num) (hInAD : VkAlgNumInArena st qa.den)
    (hInBN : VkAlgNumInArena st qb.num) (hInBD : VkAlgNumInArena st qb.den)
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
    (hJm : ∀ (rcM : BitVec 64) (stM : VkAlgArenaState) (saV sbV : BitVec 64) (mM : Mem 64),
      stM.Wf → stL.Extends stM →
      (cell64 sbPtr sbV ⋆ cell64 saPtr saV ⋆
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
  have hInANL := (vkAlgNumInArena_extends hWf hWfL hExtL hInAN).1
  have hInADL := (vkAlgNumInArena_extends hWf hWfL hExtL hInAD).1
  have hmSbU := hmSb; unfold VkScLoopHeap at hmSbU
  apply vk_sc_call_eval_rat_sgn_buf_ret (hEval := hEval) (hInXN := hInANL) (hInXD := hInADL)
  · exact fperm% hmSbU
  · exact fun mF hmF => vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hARo
  · intro rcE stE mE hRcE hNeE hWfE hExtE hmE
    have hmE' := vkAlgPoly1BufAt_extends hWfL hWfE hExtE
      (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) mE)
    exact hExitRet hRcE hNeE hWfE (vkAlgArenaExtends_trans hExtL hExtE)
      (by unfold VkScLoopHeap; exact fperm% hmE')
  intro stE1 saV mE1 hWfE1 hExtE1 hmE1; clear hmSbU hmSb
  have hmE1' := vkAlgPoly1BufAt_extends hWfL hWfE1 hExtE1
    (fperm% hmE1 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) mE1)
  have hmE1Hide : VkAlgHide _ := ⟨hmE1'⟩; clear hmE1 hmE1'
  have hExt0E1 := vkAlgArenaExtends_trans hExtL hExtE1
  have hInBNE1 := (vkAlgNumInArena_extends hWf hWfE1 hExt0E1 hInBN).1
  have hInBDE1 := (vkAlgNumInArena_extends hWf hWfE1 hExt0E1 hInBD).1
  apply vk_sc_call_eval_rat_sgn_buf_ret (hEval := hEval) (hInXN := hInBNE1) (hInXD := hInBDE1)
  · exact fperm% hmE1Hide.val
  · exact fun mF hmF => vkAlgRatRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hBRo
  · intro rcE2 stE2 mE2 hRcE2 hNeE2 hWfE2 hExtE2 hmE2
    have hmE2' := vkAlgPoly1BufAt_extends hWfE1 hWfE2 hExtE2
      (fperm% hmE2 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) mE2)
    exact hExitRet hRcE2 hNeE2 hWfE2 (vkAlgArenaExtends_trans hExt0E1 hExtE2)
      (by unfold VkScLoopHeap; exact fperm% hmE2')
  intro stE2 sbV mE2 hWfE2 hExtE2 hmE2; clear hmE1Hide
  have hmE2' := vkAlgPoly1BufAt_extends hWfE1 hWfE2 hExtE2
    (fperm% hmE2 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) mE2)
  rw [wp_jump]; exact hJm 1#64 stE2 saV sbV mE2 hWfE2 (vkAlgArenaExtends_trans hExtE1 hExtE2)
    (by unfold VkScLoopHeap; exact fperm% hmE2')

private theorem vk_sc_sign_var_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sPtr sVal lastV vV : BitVec 64} {m : Mem 64} {J : Cont [i64, i64]}
    {hc1 hc2 hc3 : _}
    (hLd : loadVal m i64 sPtr = some sVal)
    (hJ : ∀ l v, J (l, v, ()) m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var sPtr) fun ld =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc1) (Arg.var ld) (Arg.imm 0)) fun p =>
       Expr.jnz (Arg.var p.fst)
         (Expr.group (sig := [[i64]])
           (fun _Js => Blocks.cons (fun p1 =>
             Expr.load i64 (Arg.var sPtr) fun ld2 =>
             Expr.jump J (Arg.var ld2, Arg.var p1.fst, ())) Blocks.nil)
           fun Js =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc2) (Arg.var lastV) (Arg.imm 0))
               fun p =>
             Expr.jnz (Arg.var p.fst)
               (Expr.load i64 (Arg.var sPtr) fun ld3 =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc3) (Arg.var lastV) (Arg.var ld3))
                  fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var vV) (Arg.imm 1)) fun p =>
                    Expr.jump Js.fst (Arg.var p.fst, ()))
                  (Expr.jump Js.fst (Arg.var vV, ())))
               (Expr.jump Js.fst (Arg.var vV, ())))
         (Expr.jump J (Arg.var lastV, Arg.var vV, ()))) m := by
  sym =>
  ftactic => apply vkAlg_wp_load64 hLd
  fsteps_nogrp
  · ftactic =>
      apply wp_join_group (ts := [i64]) (P := fun (_v', ()) m' => m' = m)
      · rintro _Jv ⟨_, ⟨⟩⟩ m' rfl
        sym =>
        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLd
        fsteps_nogrp
      intro Jv hJv
    fsteps_nogrp
    · ftactic => apply vkAlg_wp_load64 hLd
      fsteps_nogrp
      · ftactic => exact rfl
      · ftactic => exact rfl
    · ftactic => exact rfl

private theorem vk_sc_all_r_inf_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt saPtr sbPtr rcV : BitVec 64}
    {stL : VkAlgArenaState} {s0L s1L : List VkAlgNumModel} {mR mSb : Mem 64}
    {Jm : Cont [i64]} {hc1 hc2 : _}
    (hS0Pos : 0 < s0L.length)
    (hmSb : (cell64 sbPtr 0#64 ⋆ cell64 saPtr 0#64 ⋆
      VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
        stL s0L s1L mR) mSb)
    (hJm : ∀ (saV sbV : BitVec 64) (mM : Mem 64),
      (cell64 sbPtr sbV ⋆ cell64 saPtr saV ⋆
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
  obtain ⟨hS0Le, _, _, _, hLdS0CSb, hLdS0LenSb, hS0ArrSb, _⟩ := vk_sc_poly1BufAt_ro
    (fperm% hmSbU : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) mSb)
  clear hmSbU
  have hS0m1 : (BitVec.ofNat 64 s0L.length - 1).toNat = s0L.length - 1 := by
    have hL64 := vkAlg_bv64_ofNat_toNat (n := s0L.length) (by omega)
    change (BitVec.ofNat 64 s0L.length - 1#64).toNat = _
    rw [vkAlg_bv64_sub1_toNat (by omega), hL64]
  sym =>
  ftactic => apply vkAlg_wp_load64 hLdS0LenSb
  fsteps_nogrp; ftactic =>
    apply wp_join_group (ts := [i64]) (P := fun (lcs, ()) mLcs => mLcs = mSb)
    · rintro _Jl ⟨lcs, ⟨⟩⟩ mLcs rfl
      obtain ⟨oSb, hmSb1⟩ := store_cell64 lcs
        (fperm% hmSbHide.val : (cell64 sbPtr 0#64 ⋆ _) mLcs)
      have hmSb1Hide : VkAlgHide _ := ⟨hmSb1⟩; clear hmSb1
      sym =>
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64 oSb
      fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := []) (P := fun () mSa =>
          ∃ saV : BitVec 64, (cell64 sbPtr lcs ⋆ cell64 saPtr saV ⋆
            VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
              stL s0L s1L mR) mSa)
        · rintro _Js ⟨⟩ mSa ⟨saV, hmSa⟩
          sym => fsteps_nogrp; ftactic => exact hJm saV lcs mSa (fperm% hmSa)
        intro Js hJs
      fsteps_nogrp
      · ftactic =>
          obtain ⟨oSa, hmSa1⟩ := store_cell64 (0#64 - lcs)
            (fperm% hmSb1Hide.val : (cell64 saPtr 0#64 ⋆ _) _)
          apply vkAlg_wp_store64 oSa; rw [wp_jump]; exact hJs () _ ⟨0#64 - lcs, fperm% hmSa1⟩
      · ftactic =>
          obtain ⟨oSa, hmSa1⟩ := store_cell64 lcs
            (fperm% hmSb1Hide.val : (cell64 saPtr 0#64 ⋆ _) _)
          apply vkAlg_wp_store64 oSa; rw [wp_jump]; exact hJs () _ ⟨lcs, fperm% hmSa1⟩
    intro Jl hJl; apply vkAlg_wp_load64 hLdS0CSb
  fsteps_nogrp; ftactic =>
    rw [vkAlg_bv64_mul32, hS0m1]
    apply vkAlg_wp_load64 (hS0ArrSb (s0L.length - 1) (by omega)).2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact rfl
  · ftactic => exact rfl

/-! ## 2. Function 14: `brep_vkalg_poly1_sturm_count_wp` -/

public theorem brep_vkalg_poly1_sturm_count_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hRatCmp : Γ.Has "brep_vkalg_rat_cmp" brepVkAlgRatCmpSpec)
    (hEval : Γ.Has "brep_vkalg_poly1_eval_rat_sgn" brepVkAlgPoly1EvalRatSgnSpec)
    (hDeriv : Γ.Has "brep_vkalg_poly1_deriv" brepVkAlgPoly1DerivSpec)
    (hPrim : Γ.Has "brep_vkalg_poly1_prim_part" brepVkAlgPoly1PrimPartSpec)
    (hPrem : Γ.Has "brep_vkalg_poly1_pseudo_rem" brepVkAlgPoly1PseudoRemSpec)
    (hSf : Γ.Has "brep_vkalg_poly1_squarefree" brepVkAlgPoly1SquarefreeSpec) :
    ∀ xs m Q X, brepVkAlgPoly1SturmCountSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_sturm_count.body xs m Q X := by
  dsimp [brep_vkalg_poly1_sturm_count]
  rintro ⟨arenaPtr, pPtr, aPtr, bPtr, cntOutPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly1_sturm_count_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hPP, hCP, hSP, limbsPtr, tmpPtr, numsPtr, polysPtr,
      bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, st, poly, oldCnt, R, hPIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  have hWf := vk_sc_wf_of_prefix12 (fperm% hm0)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ cell64 cntOutPtr oldCnt ⋆
      VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨hPRoR, hSRoR, hRatRoR⟩ := hRoR mR hRm
  have hSRo := vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hSRoR
  have hRet5 : Q (5#64, ()) m := hQ 5#64 0 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hmHide0 : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0
  sym =>
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic =>
    apply wp_join_group (ts := [i64]) (P := fun (all_r, ()) mA =>
      ∃ stA : VkAlgArenaState, stA.Wf ∧ st.Extends stA ∧
        (all_r = 1#64 ∨ (all_r = 0#64 ∧ aPtr ≠ 0#64 ∧ bPtr ≠ 0#64)) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stA 12 ⋆ cell64 cntOutPtr oldCnt ⋆
         VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆ Eq mR) mA)
    · rintro _Ja ⟨all_r, ⟨⟩⟩ mA ⟨stA, hWfA, hExtA, hAllR, hmA⟩
      obtain ⟨hLdP, hLdN0, hLdN1, hLdN2, hLdN3, o00, o01, o02, o03, o10, o11, o12, o13,
        o20, o21, o22, o23, o30, o31, o32, o33, hS3⟩ := vk_sc_init4_prep hSRoR hmA
      have hS3Hide : VkAlgHide _ := ⟨hS3⟩; clear hS3 hmA
      sym =>
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdP
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN0
      fsteps_nogrp; ftactic =>
        (try dsimp only)
        rw [vkAlg_bv64_idx32_k (k := 8#64) (c := 256#64),
          vkAlg_bv64_idx32_k (k := 9#64) (c := 288#64),
          vkAlg_bv64_idx32_k (k := 10#64) (c := 320#64),
          vkAlg_bv64_idx32_k (k := 11#64) (c := 352#64),
          vkAlg_bv64_idx32_k (k := 264#64) (c := 8448#64)]
        apply vkAlg_wp_store64 o00
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o01
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o02
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o03
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN1
      fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_idx32_k (k := 297#64) (c := 9504#64)]
        apply vkAlg_wp_store64 o10
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o11
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o12
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o13
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN2
      fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_idx32_k (k := 330#64) (c := 10560#64)]
        apply vkAlg_wp_store64 o20
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o21
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o22
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o23
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdN3
      fsteps_nogrp; ftactic =>
        (try dsimp only); rw [vkAlg_bv64_idx32_k (k := 363#64) (c := 11616#64)]
        apply vkAlg_wp_store64 o30
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o31
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o32
      fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm o33
      fsteps_nogrp; ftactic =>
        obtain ⟨hPInA, _⟩ := vkAlgListNumInArena_extends hWf hWfA hExtA hPIn
        apply vk_sc_call_squarefree_ret (hSf := hSf) (poly := poly) (hIn := hPInA)
        · exact fperm% hS3Hide.val
        · exact fun mF hmF =>
            ⟨vkAlgPoly1RoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hPRoR,
             vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR⟩
        · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hmE
          exact hQ rc1 0 st1 m1 hRc1 hWf1 (vkAlgArenaExtends_trans hExtA hExt1)
            (fun h => absurd h hNe1) (fun _ =>
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sc_close_4slots (fperm% hmE)))))
        intro st1 s0Cs0 m1 hWf1 hExt1 hm1; clear hS3Hide
        have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
        obtain ⟨_, _, _, _, _, hLdS0Len1, _, _⟩ := vk_sc_poly1BufAt_ro
          (fperm% hm1Hide.val : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m1)
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdS0Len1
      fsteps_nogrp
      · ftactic =>
          obtain ⟨okC0, hmC0⟩ := store_cell64 0#64
            (fperm% hm1Hide.val : (cell64 cntOutPtr _ ⋆ _) m1)
          have s0S := vkAlgPoly1BufAt_to_slot_sep
            (fperm% hmC0 : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) _)
          apply vkAlg_wp_store64_imm okC0
          exact hQ 1#64 0 st1 _ vkAlg_statusOk_1 hWf1 (vkAlgArenaExtends_trans hExtA hExt1)
            (fun _ => ⟨by decide,
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sc_close_4slots (fperm% s0S))))⟩)
            (fun h => absurd rfl h)
      ftactic =>
        apply vk_sc_call_deriv_buf_ret (hDeriv := hDeriv)
        · exact fperm% hm1Hide.val
        · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hmE
          have s0S := vkAlgPoly1BufAt_to_slot_sep
            (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m2)
          exact hQ rc2 0 st2 m2 hRc2 hWf2
            (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtA hExt1) hExt2)
            (fun h => absurd h hNe2) (fun _ =>
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sc_close_4slots (fperm% s0S)))))
        intro st2 spCs m2 hWf2 hExt2 hm2; clear hm1Hide
        have hm2Hide : VkAlgHide _ := ⟨hm2⟩; clear hm2
      fsteps_nogrp; ftactic =>
        apply vk_sc_call_prim_part_buf_ret (hPrim := hPrim)
        · exact fperm% hm2Hide.val
        · intro rc3 st3 m3 hRc3 hNe3 hWf3 hExt3 hmE
          have s0S := vkAlgPoly1BufAt_to_slot_sep
            (fperm% hmE : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m3)
          have sPS := vkAlgPoly1BufAt_to_slot_sep
            (fperm% s0S : (VkAlgPoly1BufAt (polysPtr + 352#64) _ _ _ _ ⋆ _) m3)
          exact hQ rc3 0 st3 m3 hRc3 hWf3
            (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans
              (vkAlgArenaExtends_trans hExtA hExt1) hExt2) hExt3)
            (fun h => absurd h hNe3) (fun _ =>
              fperm% (vkAlg_sep_eq_to_pred hRm (fperm% (vk_sc_close_4slots (fperm% sPS)))))
        intro st3 s1Cs0 m3 hWf3 hExt3 hm3; clear hm2Hide
        have sPS := vkAlgPoly1BufAt_to_slot_sep
          (fperm% hm3 : (VkAlgPoly1BufAt (polysPtr + 352#64) _ _ _ _ ⋆ _) m3)
        have hm3S0 := vkAlgPoly1BufAt_extends hWf2 hWf3 hExt3
          (fperm% sPS : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m3)
        have hExt03 := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans
          (vkAlgArenaExtends_trans hExtA hExt1) hExt2) hExt3
        have hm3H : VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
            st3 s0Cs0 s1Cs0 mR m3 := by unfold VkScLoopHeap; exact fperm% hm3S0
        have hm3Hide : VkAlgHide _ := ⟨hm3H⟩; clear hm3 sPS hm3S0 hm3H
      fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
          (P := fun (_rc, _la, _lb, va, vb, _step, ()) mEnd =>
            ∃ (stE : VkAlgArenaState) (s0E s1E : List VkAlgNumModel),
              stE.Wf ∧ st.Extends stE ∧
              VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
                stE s0E s1E mR mEnd)
        · rintro _Jb ⟨_rc, _la, _lb, va, vb, _step, ⟨⟩⟩ mEnd ⟨stE, s0E, s1E, hWfE, hExtE, hmE⟩
          exact vk_sc_exit_cnt_wp hWfE hExtE (vk_sc_loop_heap_close hRm hmE) hQ
        intro Jb hJb
        floop_inv
          (inv := fun (_rc, _la, _lb, _va, _vb, step, ()) ml => step.toNat ≤ 64 ∧
            ∃ (stL : VkAlgArenaState) (s0L s1L : List VkAlgNumModel),
              stL.Wf ∧ st.Extends stL ∧
              VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
                stL s0L s1L mR ml)
          (μ := fun (_, _, _, _, _, step, ()) => 64 - step.toNat)
        · fjump; exact ⟨Nat.zero_le _, st3, s0Cs0, s1Cs0, hWf3, hExt03, hm3Hide.val⟩
        rename_i ml ihL hStLe stL s0L s1L hWfL hExtL hmL
        have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
        have hmLU := hmLHide.val; unfold VkScLoopHeap at hmLU
        obtain ⟨hS0Le, _, _, _, hLdS0C, hLdS0Len, hS0Arr, _⟩ := vk_sc_poly1BufAt_ro
          (fperm% hmLU : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) ml)
        clear hmLU; apply vkAlg_wp_load64 hLdS0Len
      fsteps_nogrp
      · ftactic =>
          exact hQ 2#64 0 stL ml vkAlg_statusOk_2 hWfL hExtL (fun h => absurd h (by decide))
            (fun _ => vk_sc_loop_heap_close hRm hmLHide.val)
      · ftactic =>
          rename_i saPtr _bsA _hAlA _hBsA _mAllA _hAllA doneA hDoneA mSa hEqSa
            sbPtr _bsB _hAlB _hBsB _mAllB _hAllB doneB hDoneB mSb hEqSb
          have hS0Pos : 0 < s0L.length := by
            have : (0 : BitVec 64).toNat = 0 := rfl
            have hM := Nat.mod_eq_of_lt (a := s0L.length) (b := 2 ^ 64) (by omega); omega
          have hStLt : step.toNat < 64 := by
            have : BitVec.toNat (64 : BitVec 64) = 64 := rfl; omega
          have hSt1 : (step + 1).toNat = step.toNat + 1 := by
            change (step + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := step) (by omega)
          have hmSa := vk_sc_stack8_of_eq_bytes0 hmLHide.val hEqSa
          have hmSb := vk_sc_stack8_of_eq_bytes0 hmSa hEqSb
          clear hEqSa hEqSb _hAllA _hAllB
          have hExitRet : ∀ {rcE : BitVec 64} {stE : VkAlgArenaState} {saV sbV : BitVec 64}
              {s0E s1E : List VkAlgNumModel} {mE : Mem 64},
              vkAlgStatusOk rcE → rcE ≠ 1#64 → stE.Wf → st.Extends stE →
              (cell64 sbPtr sbV ⋆ cell64 saPtr saV ⋆
               VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
                 stE s0E s1E mR) mE →
              ∃ m1, (Eq m1 ⋆ region sbPtr 8) mE ∧ ∃ m2, (Eq m2 ⋆ region saPtr 8) m1 ∧
                Q (rcE, ()) m2 := fun {rcE stE _ _ _ _ _} hRcE hNeE hWfE hExtE hmE =>
            vk_sc_stack8_exit (fperm% hmE : (cell64 sbPtr _ ⋆ _) _) fun m1 hm1 =>
              vk_sc_stack8_exit (fperm% hm1 : (cell64 saPtr _ ⋆ _) _) fun m2 hm2 =>
                hQ rcE 0 stE m2 hRcE hWfE hExtE (fun h => absurd h hNeE)
                  (fun _ => vk_sc_loop_heap_close hRm hm2)
          have hmSbHide : VkAlgHide _ := ⟨hmSb⟩; clear hmSb hmSa hmLHide
          sym =>
          ftactic =>
            apply wp_join_group (ts := [i64]) (P := fun (_rcM, ()) mM =>
              ∃ (stM : VkAlgArenaState) (saV sbV : BitVec 64), stM.Wf ∧ stL.Extends stM ∧
                (cell64 sbPtr sbV ⋆ cell64 saPtr saV ⋆
                 VkScLoopHeap arenaPtr limbsPtr tmpPtr cntOutPtr numsPtr polysPtr oldCnt
                   stM s0L s1L mR) mM)
            · rintro _Jm ⟨_rcM, ⟨⟩⟩ mM ⟨stM, saV, sbV, hWfM, hExtM, hmM⟩
              have hmMHide : VkAlgHide _ := ⟨hmM⟩; clear hmM
              have hLdSa : loadVal mM i64 saPtr = some saV :=
                loadVal_cell64 (fperm% hmMHide.val : (cell64 saPtr saV ⋆ _) mM)
              have hLdSb : loadVal mM i64 sbPtr = some sbV :=
                loadVal_cell64 (fperm% hmMHide.val : (cell64 sbPtr sbV ⋆ _) mM)
              have hExt0M := vkAlgArenaExtends_trans hExtL hExtM
              sym =>
              ftactic =>
                apply wp_join_group (ts := [i64, i64]) (P := fun (_la', _va', ()) m1 => m1 = mM)
                · rintro _Jva ⟨_la', _va', ⟨⟩⟩ m1 rfl
                  sym =>
                  ftactic =>
                    apply wp_join_group (ts := [i64, i64]) (P := fun (_lb', _vb', ()) m2 => m2 = m1)
                    · rintro _Jvb ⟨_lb', _vb', ⟨⟩⟩ m2 rfl
                      have hmMU := hmMHide.val; unfold VkScLoopHeap at hmMU
                      obtain ⟨_, _, _, _, _, hLdS0LenM, _, _⟩ := vk_sc_poly1BufAt_ro
                        (fperm% hmMU : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m2)
                      obtain ⟨_, _, _, _, _, hLdS1LenM, _, _⟩ := vk_sc_poly1BufAt_ro
                        (fperm% hmMU : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m2)
                      sym =>
                      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdS0LenM
                      fsteps_nogrp
                      · ftactic =>
                          exact vk_sc_stack8_exit (fperm% hmMHide.val : (cell64 sbPtr _ ⋆ _) _)
                            fun m1 hm1 => by
                              sym => fsteps_nogrp; ftactic =>
                              exact vk_sc_stack8_exit (fperm% hm1 : (cell64 saPtr _ ⋆ _) _)
                                fun m2 hm2 => by
                                  sym => fsteps_nogrp; ftactic =>
                                  exact ⟨stM, s0L, s1L, hWfM, hExt0M, hm2⟩
                      ftactic => apply vkAlg_wp_load64 hLdS1LenM
                      fsteps_nogrp
                      · ftactic =>
                          exact vk_sc_stack8_exit (fperm% hmMHide.val : (cell64 sbPtr _ ⋆ _) _)
                            fun m1 hm1 => by
                              sym => fsteps_nogrp; ftactic =>
                              exact vk_sc_stack8_exit (fperm% hm1 : (cell64 saPtr _ ⋆ _) _)
                                fun m2 hm2 => by
                                  sym => fsteps_nogrp; ftactic =>
                                  exact ⟨stM, s0L, s1L, hWfM, hExt0M, hm2⟩
                      ftactic =>
                        have hSpN := vkAlgWordSlots_split_sep (n := 4 * 264) (4 * 33) (by decide)
                          (fperm% hmMU : (VkAlgWordSlots numsPtr (4 * 264) ⋆ _) m2)
                        clear hmMU hmMHide
                        apply vk_sc_call_pseudo_rem_buf_ret (hPrem := hPrem) (numsPtr := numsPtr)
                        · exact fperm% hSpN
                        · exact fun mF hmF =>
                            vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRoR
                        · intro rc4 st4 m4 hRc4 hNe4 hWf4 hExt4 hmE
                          have hJn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 264)
                            (4 * 33) (by decide) (fperm% hmE)
                          exact hExitRet hRc4 hNe4 hWf4 (vkAlgArenaExtends_trans hExt0M hExt4)
                            (by unfold VkScLoopHeap; exact fperm% hJn)
                        intro st4 spL m4 hWf4 hExt4 hm4
                        have hJn := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 264)
                          (4 * 33) (by decide) (fperm% hm4)
                        have hm4Hide : VkAlgHide _ := ⟨hJn⟩; clear hm4 hJn
                      fsteps_nogrp; ftactic =>
                        apply vk_sc_call_prim_part_buf_ret (hPrim := hPrim)
                        · exact fperm% hm4Hide.val
                        · intro rc5 st5 m5 hRc5 hNe5 hWf5 hExt5 hmE
                          have sPS := vkAlgPoly1BufAt_to_slot_sep (fperm% hmE :
                            (VkAlgPoly1BufAt (polysPtr + 352#64) _ _ _ _ ⋆ _) m5)
                          have hm50 := vkAlgPoly1BufAt_extends hWf4 hWf5 hExt5
                            (fperm% sPS : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m5)
                          have hm51 := vkAlgPoly1BufAt_extends hWf4 hWf5 hExt5
                            (fperm% hm50 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m5)
                          exact hExitRet hRc5 hNe5 hWf5
                            (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt0M hExt4) hExt5)
                            (by unfold VkScLoopHeap; exact fperm% hm51)
                        intro st5 snL0 m5 hWf5 hExt5 hm5; clear hm4Hide
                        have sPS := vkAlgPoly1BufAt_to_slot_sep (fperm% hm5 :
                          (VkAlgPoly1BufAt (polysPtr + 352#64) _ _ _ _ ⋆ _) m5)
                        have hm50 := vkAlgPoly1BufAt_extends hWf4 hWf5 hExt5
                          (fperm% sPS : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) m5)
                        have hm51 := vkAlgPoly1BufAt_extends hWf4 hWf5 hExt5
                          (fperm% hm50 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) m5)
                        have hExt05 := vkAlgArenaExtends_trans
                          (vkAlgArenaExtends_trans hExt0M hExt4) hExt5
                        have hm5Hide : VkAlgHide _ := ⟨hm51⟩; clear hm5 sPS hm50 hm51
                      fsteps_nogrp; ftactic =>
                        apply vk_sc_neg_loop_wp
                        · exact fperm% hm5Hide.val
                        intro snL mlN hmN
                        have s0S := vkAlgPoly1BufAt_to_slot_sep
                          (fperm% hmN : (VkAlgPoly1BufAt (polysPtr + 256#64) _ _ _ _ ⋆ _) mlN)
                        apply vk_sc_copy_buf_loop_wp hCopy
                        · exact fperm% s0S
                        intro done1 mlC1 hD1Full hLdS1L ok0L hmC1
                        have s1S := vkAlgPoly1BufAt_to_slot_sep
                          (fperm% hmC1 : (VkAlgPoly1BufAt (polysPtr + 288#64) _ _ _ _ ⋆ _) _)
                        have s1SHide : VkAlgHide _ := ⟨s1S⟩; clear hmC1 s1S
                        sym =>
                        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdS1L
                        fsteps_nogrp; ftactic => rw [← hD1Full]; apply vkAlg_wp_store64 ok0L
                        fsteps_nogrp; ftactic =>
                          apply vk_sc_copy_buf_loop_wp hCopy
                          · exact fperm% s1SHide.val
                          intro done2 mlC2 hD2Full hLdSnL ok1L hmC2
                          have snS := vkAlgPoly1BufAt_to_slot_sep
                            (fperm% hmC2 : (VkAlgPoly1BufAt (polysPtr + 320#64) _ _ _ _ ⋆ _) _)
                          have snSHide : VkAlgHide _ := ⟨snS⟩; clear hmC2 snS hm5Hide s1SHide
                        fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdSnL
                        fsteps_nogrp; ftactic => rw [← hD2Full]; apply vkAlg_wp_store64 ok1L
                        fsteps_nogrp; ftactic =>
                          exact vk_sc_stack8_exit (fperm% snSHide.val : (cell64 sbPtr _ ⋆ _) _)
                            fun m1 hm1 => by
                              sym => fsteps_nogrp; ftactic =>
                              exact vk_sc_stack8_exit (fperm% hm1 : (cell64 saPtr _ ⋆ _) _)
                                fun m2 hm2 => by
                                  sym =>
                                  fsteps_nogrp
                                  · ftactic => rw [hSt1]; omega
                                  · ftactic =>
                                    exact ⟨by rw [hSt1]; omega, st5, done1, done2, hWf5, hExt05,
                                      by unfold VkScLoopHeap; exact fperm% hm2⟩
                    intro Jvb hJvb
                    exact vk_sc_sign_var_wp hLdSb (fun l v => hJvb (l, v, ()) m1 rfl)
                intro Jva hJva
                exact vk_sc_sign_var_wp hLdSa (fun l v => hJva (l, v, ()) mM rfl)
            intro Jm hJm
          fsteps_nogrp
          · ftactic =>
              exact vk_sc_all_r_inf_wp hS0Pos (fperm% hmSbHide.val) (fun saV sbV mM hmM =>
                hJm _ mM ⟨stL, saV, sbV, hWfL, vkAlgArenaExtends_refl stL, hmM⟩)
          · ftactic =>
              rcases hAllR with hEq1 | ⟨_, hANe, hBNe⟩
              · exact absurd hEq1 (by assumption)
              obtain ⟨qa, qb, hInAN, hInAD, hInBN, hInBD, hARo, hBRo⟩ := hRatRoR hANe hBNe
              exact vk_sc_eval_both_wp hEval hWf hWfL hExtL hInAN hInAD hInBN hInBD hARo hBRo
                (fperm% hmSbHide.val)
                (fun hRcE hNeE hWfE hExtE hmE => hExitRet hRcE hNeE hWfE hExtE hmE)
                (fun rcM stM saV sbV mM hWfM hExtM hmM =>
                  hJm (rcM, ()) mM ⟨stM, saV, sbV, hWfM, hExtM, hmM⟩)
      ftactic => exact ⟨stL, s0L, s1L, hWfL, hExtL, hmLHide.val⟩
    intro Ja hJa
    apply wp_join_group (ts := []) (P := fun () mE => mE = m)
    · rintro _Je ⟨⟩ mE rfl
      exact vk_sc_all_r_else_wp hRatCmp hWf hRm hRatRoR hmHide0.val hQ
        (fun stA mA hWfA hExtA hANe hBNe hmA =>
          hJa _ _ ⟨stA, hWfA, hExtA, Or.inr ⟨rfl, hANe, hBNe⟩, hmA⟩)
    intro Je hJe
  fsteps_nogrp
  · ftactic => exact ⟨st, hWf, vkAlgArenaExtends_refl st, Or.inl rfl, hmHide0.val⟩
  · ftactic => exact rfl
  · ftactic => exact rfl

#assert_std3 brep_vkalg_poly1_sturm_count_wp

end LeanQbe.T.Examples.BRep.Proofs
