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
# Univariate Polynomial Pseudo-Remainder WP (`BRep/Proofs/VKernelAlgPoly1RemWp.lean`)

FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`, `0 sorry`) WP proof
of `brep_vkalg_poly1_pseudo_rem_wp` (positive-multiplier exact integer pseudo-remainder in `Z[x]`).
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

/-! ## 1. Compact Heap Abstractions & Non-WP Helpers -/

private def VkPrOuterHeap (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (oldOutLen outPad : BitVec 64) (st : VkAlgArenaState)
    (lcB : VkAlgNumModel) (rem : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
  VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ VkAlgNumSlot (tmpPtr + 160#64) ⋆
  VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
  VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
  array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
  VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆ Eq mR

private def VkPrInnerHeap (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64)
    (outCap : Nat) (oldOutLen outPad : BitVec 64) (st : VkAlgArenaState)
    (lcB t5N : VkAlgNumModel) (rem : List VkAlgNumModel) (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
  VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ VkAlgNumAt (tmpPtr + 160#64) t5N ⋆
  VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
  VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
  array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
  VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆ Eq mR

public theorem vkAlg_p1rem_split_slot {base : BitVec 64} {cap len : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hLt : len < cap)
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * len)) (4 * (cap - len)) ⋆ F) m) :
    (VkAlgNumSlot (base + BitVec.ofNat 64 (32 * len)) ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (len + 1))) (4 * (cap - (len + 1))) ⋆ F) m := by
  have hSp := vkAlgWordSlots_split_sep (n := 4 * (cap - len)) 4 (by omega) hm
  rw [vkAlg_bv64_add_ofNat, show 32 * len + 8 * 4 = 32 * (len + 1) by omega,
    show 4 * (cap - len) - 4 = 4 * (cap - (len + 1)) by omega] at hSp
  unfold VkAlgNumSlot; exact hSp

public theorem vkAlg_p1rem_join_slot {base : BitVec 64} {cap len : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hLt : len < cap)
    (hm : (VkAlgNumSlot (base + BitVec.ofNat 64 (32 * len)) ⋆
           VkAlgWordSlots (base + BitVec.ofNat 64 (32 * (len + 1))) (4 * (cap - (len + 1))) ⋆
           F) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (32 * len)) (4 * (cap - len)) ⋆ F) m := by
  unfold VkAlgNumSlot at hm
  rw [show 32 * (len + 1) = 32 * len + 8 * 4 by omega, ← vkAlg_bv64_add_ofNat,
    show 4 * (cap - (len + 1)) = 4 * (cap - len) - 4 by omega] at hm
  exact vkAlgWordSlots_join_sep (base := base + BitVec.ofNat 64 (32 * len))
    (n := 4 * (cap - len)) 4 (by omega) hm

public theorem vkAlg_p1rem_to_words {numsPtr : BitVec 64} {rem : List VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} (hLe : rem.length ≤ 33)
    (hm : (VkAlgNumArrayAt numsPtr rem ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
      F) m) : (VkAlgWordSlots numsPtr (4 * 33) ⋆ F) m := by
  have hW := vkAlgNumArrayAt_to_wordSlots_sep (fperm% hm : (VkAlgNumArrayAt numsPtr rem ⋆ _) m)
  exact vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 33) (4 * rem.length) (by omega)
    (by rw [show 8 * (4 * rem.length) = 32 * rem.length by omega,
          show 4 * 33 - 4 * rem.length = 4 * (33 - rem.length) by omega]; exact fperm% hW)

public theorem vkAlg_p1rem_open {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {st : VkAlgArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m) :
    ∃ (mR : Mem 64) (oldOutLen outPad : BitVec 64),
      R mR ∧ outCap ≤ vkAlgMaxPoly1Len ∧ st.Wf ∧
      loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) ∧
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
       array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
       VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) m := by
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hm : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33)) ⋆ R) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  obtain ⟨mB, mRestB, huB, hdjB, ⟨hOutCapLe, oldOutLen, outPad, hOutSep⟩, hRestB⟩ := sep_iff.mp
    (fperm% hmEq0 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) m)
  have hmOpen0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mB, mRestB, huB, hdjB, hOutSep, hRestB⟩)
  obtain ⟨hWf, _⟩ := vkAlgArenaLimbsAt_open
    (fperm% (vkAlg_prefix12_open_limbs (fperm% hmOpen0 : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) m)) :
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) m)
  exact ⟨mR, oldOutLen, outPad, hRm, hOutCapLe, hWf,
    by simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOpen0 : (array64 outPtr _ ⋆ _) m),
    hmOpen0⟩

public theorem vkAlg_p1rem_trim_pack {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap dlen : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {done : List VkAlgNumModel} {mR ml : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hDLe : dlen ≤ done.length) (hDoneLe : done.length ≤ outCap)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n)
    (hTop : ∀ hp : 0 < dlen, 0 < (done[dlen - 1]'(by omega)).len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length)) (4 * (outCap - done.length)) ⋆
      VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) ml) :
    storeOk ml i64 (outPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st (done.take dlen) ⋆
     VkAlgWordSlots numsPtr (4 * 33) ⋆ R)
      (storeMem ml i64 (outPtr + 8#64) (BitVec.ofNat 64 dlen)) := by
  obtain ⟨okLen, hmLen⟩ := store_array64 (BitVec.ofNat 64 dlen) (i := 1) (by simp)
    (fperm% hm : (array64 outPtr _ ⋆ _) ml)
  simp only [List.set_cons_succ, List.set_cons_zero] at hmLen
  have hPack := vkAlgPoly1BufSlot_pack (st := st) (xs := done) (dlen := dlen)
    hOutCapLe hDLe hDoneLe (fun n hn => hDoneIn n (List.mem_of_mem_take hn))
    (fun hp => by simpa [List.getElem_take] using hTop hp) (fperm% hmLen)
  exact ⟨okLen, fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hPack : (_ ⋆ Eq mR) _))⟩

private theorem vk_pr_num_set_zero {st : VkAlgArenaState} {n : VkAlgNumModel}
    (hIn : VkAlgNumInArena st n) : VkAlgNumInArena st { n with len := 0, neg := 0 } :=
  ⟨by dsimp; have := hIn.1; omega,
   vkAlgNumWf_mk hIn.2.1 (by omega) (by omega) (fun _ => rfl)
     (fun _ hk => by omega) (fun hp => by omega)⟩

private theorem vk_pr_num_xor_neg {st : VkAlgArenaState} {n : VkAlgNumModel}
    {bNeg : Nat} (hIn : VkAlgNumInArena st n) (hPos : 0 < n.len) (hbLe : bNeg ≤ 1) :
    VkAlgNumInArena st
      ⟨n.off, n.len, (BitVec.ofNat 64 n.neg ^^^ BitVec.ofNat 64 bNeg).toNat, 0⟩ := by
  have hNLe := hIn.2.2.2.1
  have hXorLe : (BitVec.ofNat 64 n.neg ^^^ BitVec.ofNat 64 bNeg).toNat ≤ 1 := by
    have h1 : n.neg = 0 ∨ n.neg = 1 := by omega
    have h2 : bNeg = 0 ∨ bNeg = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  exact ⟨hIn.1, vkAlgNumWf_mk hIn.2.1 hIn.2.2.1 hXorLe (fun h0 => by omega)
    hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2⟩

private theorem vk_pr_num_nonneg {st : VkAlgArenaState} {n : VkAlgNumModel}
    (hIn : VkAlgNumInArena st n) : VkAlgNumInArena st ⟨n.off, n.len, 0, 0⟩ :=
  ⟨hIn.1, vkAlgNumWf_mk hIn.2.1 hIn.2.2.1 (by omega) (fun _ => rfl)
    hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2⟩

private theorem vk_pr_err_close {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {rem : List VkAlgNumModel} {mR mE : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hRemLe : rem.length ≤ 33)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
      Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) mE := by
  have hNW := vkAlg_p1rem_to_words hRemLe (fperm% hm)
  obtain ⟨mA, mB', hu, hdj, hA, hB'⟩ := sep_iff.mp
    (fperm% hNW : ((array64 outPtr _ ⋆ VkAlgWordSlots outCPtr (4 * outCap)) ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
        Eq mR)) mE)
  have hS : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
        Eq mR)) mE := sep_iff.mpr ⟨mA, mB', hu, hdj, ⟨hOutCapLe, oldOutLen, outPad, hA⟩, hB'⟩
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hS : (_ ⋆ Eq mR) mE))

private theorem vk_pr_outer_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {lcB : VkAlgNumModel} {rem : List VkAlgNumModel} {mR mE : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hRemLe : rem.length ≤ 33)
    (hm : VkPrOuterHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st lcB rem mR mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) mE := by
  unfold VkPrOuterHeap at hm
  have s0 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ _) mE)
  exact vk_pr_err_close hRm hOutCapLe hRemLe (fperm% (vkAlg_prefix12_close_limbs (fperm% s0)))

private theorem vk_pr_inner_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {lcB t5N : VkAlgNumModel} {rem : List VkAlgNumModel} {mR mE : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hRemLe : rem.length ≤ 33)
    (hm : VkPrInnerHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st lcB t5N rem mR mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) mE := by
  unfold VkPrInnerHeap at hm
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 160#64) t5N ⋆ _) mE)
  exact vk_pr_outer_err hRm hOutCapLe hRemLe (by unfold VkPrOuterHeap; exact fperm% s1)

private theorem vk_pr_split_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap j : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {lcB t5N t6 t7 : VkAlgNumModel} {rem : List VkAlgNumModel} {mR mE : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hRemLe : rem.length ≤ 33)
    (hj : j < rem.length)
    (hm : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ VkAlgNumAt (tmpPtr + 160#64) t5N ⋆
      VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ VkAlgNumAt (tmpPtr + 224#64) t7 ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr (rem.take j) ⋆
      VkAlgNumSlot (numsPtr + BitVec.ofNat 64 (32 * j)) ⋆
      VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (j + 1))) (rem.drop (j + 1)) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
      Eq mR) mE) :
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) mE := by
  have s0 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ _) mE)
  have s1 := vkAlgNumAt_to_slot_sep (fperm% s0 : (VkAlgNumAt (tmpPtr + 160#64) t5N ⋆ _) mE)
  have s2 := vkAlgNumAt_to_slot_sep (fperm% s1 : (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) mE)
  have s3 := vkAlgNumAt_to_slot_sep (fperm% s2 : (VkAlgNumAt (tmpPtr + 224#64) t7 ⋆ _) mE)
  have h12 := vkAlg_prefix12_close_limbs (fperm% s3)
  have hT := vkAlgNumArrayAt_to_wordSlots_sep
    (fperm% h12 : (VkAlgNumArrayAt numsPtr (rem.take j) ⋆ _) mE)
  have hD := vkAlgNumArrayAt_to_wordSlots_sep
    (fperm% hT : (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (j + 1)))
      (rem.drop (j + 1)) ⋆ _) mE)
  rw [List.length_take_of_le (by omega), List.length_drop] at hD
  have hJ1 := vkAlgWordSlots_join_sep
    (base := numsPtr + BitVec.ofNat 64 (32 * (j + 1))) (n := 4 * (33 - (j + 1)))
    (4 * (rem.length - (j + 1))) (by omega)
    (by rw [vkAlg_bv64_add_ofNat,
          show 32 * (j + 1) + 8 * (4 * (rem.length - (j + 1))) = 32 * rem.length by omega,
          show 4 * (33 - (j + 1)) - 4 * (rem.length - (j + 1)) = 4 * (33 - rem.length) by omega]
        exact fperm% hD)
  have hJ2 := vkAlg_p1rem_join_slot (cap := 33) (by omega) (fperm% hJ1)
  have hJ3 := vkAlgWordSlots_join_sep (base := numsPtr) (n := 4 * 33) (4 * j) (by omega)
    (by rw [show 8 * (4 * j) = 32 * j by omega, show 4 * 33 - 4 * j = 4 * (33 - j) by omega]
        exact fperm% hJ2)
  obtain ⟨mA, mB', hu, hdj, hA, hB'⟩ := sep_iff.mp
    (fperm% hJ3 : ((array64 outPtr _ ⋆ VkAlgWordSlots outCPtr (4 * outCap)) ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
        Eq mR)) mE)
  have hS : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆
        Eq mR)) mE := sep_iff.mpr ⟨mA, mB', hu, hdj, ⟨hOutCapLe, oldOutLen, outPad, hA⟩, hB'⟩
  exact fperm% (vkAlg_sep_eq_to_pred hRm (fperm% hS : (_ ⋆ Eq mR) mE))

private theorem vk_pr_set_zero_stores {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap idx : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {lcB t5N : VkAlgNumModel} {rem : List VkAlgNumModel} {mR m : Mem 64} (hIdx : idx < rem.length)
    (hm : VkPrInnerHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st lcB t5N rem mR m) :
    let e := rem[idx]'hIdx
    let base := numsPtr + BitVec.ofNat 64 (32 * idx)
    let m1 := storeMem m i64 (base + 8#64) 0#64
    let m2 := storeMem m1 i64 (base + 16#64) 0#64
    storeOk m i64 (base + 8#64) ∧ storeOk m1 i64 (base + 16#64) ∧
    VkPrOuterHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st lcB (rem.set idx { e with len := 0, neg := 0 }) mR m2 := by
  unfold VkPrInnerHeap at hm
  have s1 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 160#64) t5N ⋆ _) m)
  have hSp := vkAlgNumArrayAt_split_elem hIdx (fperm% s1 : (VkAlgNumArrayAt numsPtr rem ⋆ _) m)
  obtain ⟨mL, mF, hu, hdj, ⟨ho, _, _, hp, hArr⟩, hF⟩ := sep_iff.mp
    (fperm% hSp : (VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * idx)) (rem[idx]'hIdx) ⋆ _) m)
  have hM0 : (array64 (numsPtr + BitVec.ofNat 64 (32 * idx)) (vkAlgNumWords (rem[idx]'hIdx)) ⋆
      Eq mF) m := sep_iff.mpr ⟨mL, mF, hu, hdj, hArr, rfl⟩
  unfold vkAlgNumWords at hM0
  obtain ⟨o1, hM1⟩ := store_array64 0#64 (i := 1) (by simp) hM0
  simp only [List.set_cons_succ, List.set_cons_zero] at o1 hM1
  obtain ⟨o2, hM2⟩ := store_array64 0#64 (i := 2) (by simp) hM1
  simp only [List.set_cons_succ, List.set_cons_zero] at o2 hM2
  obtain ⟨mL2, _, hu2, hdj2, hArr2, rfl⟩ := sep_iff.mp hM2
  have hAt2 : VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * idx))
      { (rem[idx]'hIdx) with len := 0, neg := 0 } mL2 :=
    ⟨ho, by dsimp; decide, by dsimp; decide, hp, hArr2⟩
  have hJoin := vkAlgNumArrayAt_join_elem hIdx (R :=
      VkAlgNumSlot (tmpPtr + 160#64) ⋆ VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      VkAlgWordSlots tmpPtr 16 ⋆ VkAlgNumAt (tmpPtr + 128#64) lcB ⋆
      VkAlgNumSlot (tmpPtr + 192#64) ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆ Eq mR)
    (x := { (rem[idx]'hIdx) with len := 0, neg := 0 })
    (fperm% (sep_iff.mpr ⟨mL2, mF, hu2, hdj2, hAt2, hF⟩))
  refine ⟨o1, o2, ?_⟩
  unfold VkPrOuterHeap; rw [List.length_set]; exact fperm% hJoin

private theorem vk_pr_lcb_store_prep {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr bPtr :
    BitVec 64} {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {pb : VkAlgPoly1Model} {rem : List VkAlgNumModel} {mR ml : Mem 64}
    (hBLenPos : 0 < pb.coeffs.length) (hBRoR : VkAlgPoly1RoAt bPtr pb mR)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
      Eq mR) ml) :
    let bTop := pb.coeffs[pb.coeffs.length - 1]'(by omega)
    let lcB : VkAlgNumModel := ⟨bTop.off, bTop.len, 0, 0⟩
    let m1 := storeMem ml i64 (tmpPtr + 128#64) (BitVec.ofNat 64 bTop.off)
    let m2 := storeMem m1 i64 (tmpPtr + 128#64 + 8#64) (BitVec.ofNat 64 bTop.len)
    let m3 := storeMem m2 i64 (tmpPtr + 128#64 + 16#64) 0#64
    let m4 := storeMem m3 i64 (tmpPtr + 128#64 + 24#64) 0#64
    ∃ bC0 bC1 bC4 : BitVec 64,
      loadVal ml i64 (arenaPtr + 24#64) = some tmpPtr ∧
      loadVal ml i64 bPtr = some bC0 ∧
      loadVal ml i64 (bC0 + (BitVec.ofNat 64 pb.coeffs.length - 1) * (32 : BitVec 64)) =
        some (BitVec.ofNat 64 bTop.off) ∧ storeOk ml i64 (tmpPtr + 128#64) ∧
      loadVal m1 i64 bPtr = some bC1 ∧
      loadVal m1 i64 (bC1 + (BitVec.ofNat 64 pb.coeffs.length - 1) * (32 : BitVec 64) + 8#64) =
        some (BitVec.ofNat 64 bTop.len) ∧ storeOk m1 i64 (tmpPtr + 128#64 + 8#64) ∧
      storeOk m2 i64 (tmpPtr + 128#64 + 16#64) ∧ storeOk m3 i64 (tmpPtr + 128#64 + 24#64) ∧
      loadVal m4 i64 bPtr = some bC4 ∧
      loadVal m4 i64 (bC4 + (BitVec.ofNat 64 pb.coeffs.length - 1) * (32 : BitVec 64) + 16#64) =
        some (BitVec.ofNat 64 bTop.neg) ∧
      VkPrOuterHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
        st lcB rem mR m4 := by
  have hP4 := vkAlg_prefix12_open_limbs (fperm% hm : (VkAlgArenaPrefixAt _ _ _ _ 12 ⋆ _) ml)
  obtain ⟨_, hmArL⟩ := vkAlgArenaLimbsAt_open
    (fperm% hP4 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆ _) ml)
  have hLdTmpL : loadVal ml i64 (arenaPtr + 24#64) = some tmpPtr := by
    simpa using loadVal_array64 (i := 3) (by simp) (fperm% hmArL : (array64 arenaPtr _ ⋆ _) ml)
  have hBRo0 := vkAlgPoly1RoAt_lift (fperm% hm : (_ ⋆ Eq mR) ml) hBRoR
  rcases hBRo0 with ⟨bC0, hBLenLe, hBCapLe, _, hLdBC0, _, _, _, _, hBArr0⟩
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hBLen64 := vkAlg_bv64_ofNat_toNat (n := pb.coeffs.length) (by omega)
  have hBM1 : (BitVec.ofNat 64 pb.coeffs.length - 1).toNat = pb.coeffs.length - 1 := by
    change (BitVec.ofNat 64 pb.coeffs.length - 1#64).toNat = _
    rw [vkAlg_bv64_sub1_toNat (by omega), hBLen64]
  let bTop := pb.coeffs[pb.coeffs.length - 1]'(by omega)
  let lcB : VkAlgNumModel := ⟨bTop.off, bTop.len, 0, 0⟩
  have hTop0 := hBArr0 (pb.coeffs.length - 1) (by omega)
  obtain ⟨ot0, ot1, ot2, ot3, ⟨_, hM1⟩, _, _, hmLc⟩ := vkAlgNumSlot_store_steps lcB
    hTop0.1 hTop0.2.1 (by dsimp [lcB]; decide) (by dsimp [lcB]; decide)
    (fperm% hP4 : (VkAlgNumSlot (tmpPtr + 128#64) ⋆ _) ml)
  have hBRo1 := vkAlgPoly1RoAt_lift (fperm% hM1 : (_ ⋆ Eq mR) _) hBRoR
  rcases hBRo1 with ⟨bC1, _, _, _, hLdBC1, _, _, _, _, hBArr1⟩
  have hBRo4 := vkAlgPoly1RoAt_lift (fperm% hmLc : (_ ⋆ Eq mR) _) hBRoR
  rcases hBRo4 with ⟨bC4, _, _, _, hLdBC4, _, _, _, _, hBArr4⟩
  refine ⟨bC0, bC1, bC4, hLdTmpL, hLdBC0, by rw [vkAlg_bv64_mul32, hBM1]; exact hTop0.2.2.2.2.1,
    ot0, hLdBC1, by rw [vkAlg_bv64_mul32, hBM1]; exact (hBArr1 _ (by omega)).2.2.2.2.2.1,
    ot1, ot2, ot3, hLdBC4,
    by rw [vkAlg_bv64_mul32, hBM1]; exact (hBArr4 _ (by omega)).2.2.2.2.2.2.1, ?_⟩
  unfold VkPrOuterHeap; exact fperm% hmLc

private theorem vk_pr_t5_store_prep {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap bNeg : Nat} {oldOutLen outPad rlen : BitVec 64} {st : VkAlgArenaState}
    {lcB : VkAlgNumModel} {remO : List VkAlgNumModel} {mR mlO : Mem 64}
    (hRPos : 0 < rlen.toNat) (hRLe : rlen.toNat ≤ remO.length) (hRemLe : remO.length ≤ 33)
    (hmO : VkPrOuterHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st lcB remO mR mlO) :
    let topN := remO[rlen.toNat - 1]'(by omega)
    let t5N : VkAlgNumModel :=
      ⟨topN.off, topN.len, (BitVec.ofNat 64 topN.neg ^^^ BitVec.ofNat 64 bNeg).toNat, 0⟩
    let m1 := storeMem mlO i64 (tmpPtr + 160#64) (BitVec.ofNat 64 topN.off)
    let m2 := storeMem m1 i64 (tmpPtr + 160#64 + 8#64) (BitVec.ofNat 64 topN.len)
    let m3 := storeMem m2 i64 (tmpPtr + 160#64 + 16#64) (BitVec.ofNat 64 t5N.neg)
    let m4 := storeMem m3 i64 (tmpPtr + 160#64 + 24#64) 0#64
    loadVal mlO i64 (numsPtr + (rlen - 1) * (32 : BitVec 64)) = some (BitVec.ofNat 64 topN.off) ∧
    storeOk mlO i64 (tmpPtr + 160#64) ∧
    loadVal m1 i64 (numsPtr + (rlen - 1) * (32 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 64 topN.len) ∧ storeOk m1 i64 (tmpPtr + 160#64 + 8#64) ∧
    loadVal m2 i64 (numsPtr + (rlen - 1) * (32 : BitVec 64) + 16#64) =
      some (BitVec.ofNat 64 topN.neg) ∧ storeOk m2 i64 (tmpPtr + 160#64 + 16#64) ∧
    storeOk m3 i64 (tmpPtr + 160#64 + 24#64) ∧
    BitVec.ofNat 64 t5N.neg = BitVec.ofNat 64 topN.neg ^^^ BitVec.ofNat 64 bNeg ∧
    VkPrInnerHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st lcB t5N remO mR m4 := by
  unfold VkPrOuterHeap at hmO
  have hTopIdx : (rlen - 1).toNat = rlen.toNat - 1 := by
    change (rlen - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat hRPos
  have hTopRo := (vkAlgNumArrayAt_to_ro (by omega)
    (fperm% hmO : (VkAlgNumArrayAt numsPtr remO ⋆ _) mlO)).2 (rlen.toNat - 1) (by omega)
  let topN := remO[rlen.toNat - 1]'(by omega)
  let t5N : VkAlgNumModel :=
    ⟨topN.off, topN.len, (BitVec.ofNat 64 topN.neg ^^^ BitVec.ofNat 64 bNeg).toNat, 0⟩
  obtain ⟨o50, o51, o52, o53, ⟨_, hM51⟩, ⟨_, hM52⟩, _, hmT5⟩ := vkAlgNumSlot_store_steps t5N
    hTopRo.1 hTopRo.2.1 (BitVec.isLt _) (by dsimp [t5N]; decide)
    (fperm% hmO : (VkAlgNumSlot (tmpPtr + 160#64) ⋆ _) mlO)
  have hRo1 := (vkAlgNumArrayAt_to_ro (by omega)
    (fperm% hM51 : (VkAlgNumArrayAt numsPtr remO ⋆ _) _)).2 (rlen.toNat - 1) (by omega)
  have hRo2 := (vkAlgNumArrayAt_to_ro (by omega)
    (fperm% hM52 : (VkAlgNumArrayAt numsPtr remO ⋆ _) _)).2 (rlen.toNat - 1) (by omega)
  refine ⟨by rw [vkAlg_bv64_mul32, hTopIdx]; exact hTopRo.2.2.2.2.1, o50,
    by rw [vkAlg_bv64_mul32, hTopIdx]; exact hRo1.2.2.2.2.2.1, o51,
    by rw [vkAlg_bv64_mul32, hTopIdx]; exact hRo2.2.2.2.2.2.2.1, o52, o53,
    BitVec.eq_of_toNat_eq (vkAlg_bv64_ofNat_toNat (BitVec.isLt _)), ?_⟩
  unfold VkPrInnerHeap; exact fperm% hmT5

private theorem vk_pr_sub1_mod_lt {j rlen : BitVec 64} (hRPos : 0 < rlen.toNat)
    (hLt : j.toNat < (2 ^ 64 - (1 : BitVec 64).toNat + rlen.toNat) % 2 ^ 64) :
    j.toNat < rlen.toNat - 1 := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hSub : (2 ^ 64 - (1 : BitVec 64).toNat + rlen.toNat) % 2 ^ 64 = rlen.toNat - 1 := by
    rw [h1, show 2 ^ 64 - 1 + rlen.toNat = (rlen.toNat - 1) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem vk_pr_set_in_arena {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {j : Nat} {v : VkAlgNumModel} (hIn : ∀ n ∈ xs, VkAlgNumInArena st n)
    (hv : VkAlgNumInArena st v) : ∀ n ∈ xs.set j v, VkAlgNumInArena st n := fun n hn => by
  rcases List.mem_or_eq_of_mem_set hn with h | rfl
  · exact hIn n h
  · exact hv

private theorem vk_pr_snoc_in_arena {st : VkAlgArenaState} {xs : List VkAlgNumModel}
    {v : VkAlgNumModel} (hIn : ∀ n ∈ xs, VkAlgNumInArena st n)
    (hv : VkAlgNumInArena st v) : ∀ n ∈ xs ++ [v], VkAlgNumInArena st n := fun n hn => by
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with h | rfl
  · exact hIn n h
  · exact hv

private theorem vk_pr_outer_to_close12 {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad : BitVec 64} {st : VkAlgArenaState}
    {lcB : VkAlgNumModel} {rem : List VkAlgNumModel} {mR mlO : Mem 64}
    (hm : VkPrOuterHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st lcB rem mR mlO) :
    loadVal mlO i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
     VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
     Eq mR) mlO := by
  unfold VkPrOuterHeap at hm
  have hLd : loadVal mlO i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
    simpa using loadVal_array64 (i := 2) (by simp) (fperm% hm : (array64 outPtr _ ⋆ _) mlO)
  have s0 := vkAlgNumAt_to_slot_sep (fperm% hm : (VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ _) mlO)
  exact ⟨hLd, fperm% (vkAlg_prefix12_close_limbs (fperm% s0))⟩

private theorem vk_pr_inner_add_pack {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap j lenA : Nat} {oldOutLen outPad : BitVec 64} {stJ st1 st2 st3 : VkAlgArenaState}
    {lcB t5N t6 t7 nv : VkAlgNumModel} {remJ : List VkAlgNumModel} {mR m3 : Mem 64}
    (hWfJ : stJ.Wf) (hWf3 : st3.Wf) (hExt1 : stJ.Extends st1) (hExt2 : st1.Extends st2)
    (hExt3 : st2.Extends st3) (hRemJLen : remJ.length = lenA) (hJLt : j < remJ.length)
    (hRemJIn : ∀ n ∈ remJ, VkAlgNumInArena stJ n) (hInNv : VkAlgNumInArena st3 nv)
    (hm3 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st3 ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ VkAlgNumAt (tmpPtr + 160#64) t5N ⋆
      VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ VkAlgNumAt (tmpPtr + 224#64) t7 ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr (remJ.take j) ⋆
      VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * j)) nv ⋆
      VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (j + 1))) (remJ.drop (j + 1)) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * remJ.length)) (4 * (33 - remJ.length)) ⋆
      Eq mR) m3) :
    st1.Extends st3 ∧ (remJ.set j nv).length = lenA ∧
    (∀ n ∈ remJ.set j nv, VkAlgNumInArena st3 n) ∧
    VkPrInnerHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st3 lcB t5N (remJ.set j nv) mR m3 := by
  have s2 := vkAlgNumAt_to_slot_sep (fperm% hm3 : (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) m3)
  have s3 := vkAlgNumAt_to_slot_sep (fperm% s2 : (VkAlgNumAt (tmpPtr + 224#64) t7 ⋆ _) m3)
  have hJoin := vkAlgNumArrayAt_join_elem (i := j) hJLt (x := nv) (fperm% s3)
  have hExtJ3 := vkAlgArenaExtends_trans hExt1 (vkAlgArenaExtends_trans hExt2 hExt3)
  obtain ⟨hRem3, _⟩ := vkAlgListNumInArena_extends hWfJ hWf3 hExtJ3 hRemJIn
  refine ⟨vkAlgArenaExtends_trans hExt2 hExt3, by simp [hRemJLen],
    vk_pr_set_in_arena hRem3 hInNv, ?_⟩
  unfold VkPrInnerHeap; rw [List.length_set]; exact fperm% hJoin

private theorem vk_pr_inner_copy_pack {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap j lenA : Nat} {oldOutLen outPad : BitVec 64} {stJ st1 : VkAlgArenaState}
    {lcB t5N t6 : VkAlgNumModel} {remJ : List VkAlgNumModel} {mR m2 : Mem 64}
    (hWfJ : stJ.Wf) (hWf1 : st1.Wf) (hExt1 : stJ.Extends st1) (hRemJLen : remJ.length = lenA)
    (hJLt : j < remJ.length) (hRemJIn : ∀ n ∈ remJ, VkAlgNumInArena stJ n)
    (hInT6 : VkAlgNumInArena st1 t6)
    (hm2 : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st1 ⋆ VkAlgWordSlots tmpPtr 16 ⋆
      VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ VkAlgNumAt (tmpPtr + 160#64) t5N ⋆
      VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ VkAlgNumSlot (tmpPtr + 224#64) ⋆
      VkAlgWordSlots (tmpPtr + 256#64) 16 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr (remJ.take j) ⋆
      VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * j)) { t6 with pad := 0 } ⋆
      VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (j + 1))) (remJ.drop (j + 1)) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * remJ.length)) (4 * (33 - remJ.length)) ⋆
      Eq mR) m2) :
    (remJ.set j { t6 with pad := 0 }).length = lenA ∧
    (∀ n ∈ remJ.set j { t6 with pad := 0 }, VkAlgNumInArena st1 n) ∧
    VkPrInnerHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      st1 lcB t5N (remJ.set j { t6 with pad := 0 }) mR m2 := by
  have s2 := vkAlgNumAt_to_slot_sep (fperm% hm2 : (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) m2)
  have hJoin := vkAlgNumArrayAt_join_elem (i := j) hJLt (x := { t6 with pad := 0 }) (fperm% s2)
  obtain ⟨hRem1, _⟩ := vkAlgListNumInArena_extends hWfJ hWf1 hExt1 hRemJIn
  refine ⟨by simp [hRemJLen], vk_pr_set_in_arena hRem1 (vkAlgNumInArena_zeroPad hInT6), ?_⟩
  unfold VkPrInnerHeap; rw [List.length_set]; exact fperm% hJoin

private theorem vk_pr_done_lens_snoc {done remO : List VkAlgNumModel} {i : Nat}
    (hLen : done.length = i) (hLt : i < remO.length)
    (hOld : ∀ k (hk : k < done.length) (hkr : k < remO.length),
      (done[k]'hk).len = (remO[k]'hkr).len) :
    ∀ k (hk : k < (done ++ [{ remO[i]'hLt with pad := 0 }]).length) (hkr : k < remO.length),
      ((done ++ [{ remO[i]'hLt with pad := 0 }])[k]'hk).len = (remO[k]'hkr).len := by
  intro k hk hkr
  by_cases hkLt : k < done.length
  · rw [List.getElem_append_left hkLt]; exact hOld k hkLt hkr
  · have hkEq : k = done.length := by simp at hk; omega
    subst hkEq; subst hLen; simp

private theorem vk_pr_copy_snoc {dst : BitVec 64} {st : VkAlgArenaState}
    {done : List VkAlgNumModel} {x : VkAlgNumModel} {i : BitVec 64}
    {F : Mem 64 → Prop} {m2 : Mem 64}
    (hLen : done.length = i.toNat) (hI1 : (i + 1).toNat = i.toNat + 1)
    (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n) (hXIn : VkAlgNumInArena st x)
    (hm2 : (VkAlgNumArrayAt dst done ⋆
      VkAlgNumAt (dst + BitVec.ofNat 64 (32 * done.length)) { x with pad := 0 } ⋆ F) m2) :
    (done ++ [{ x with pad := 0 }]).length = (i + 1).toNat ∧
    (∀ n ∈ done ++ [{ x with pad := 0 }], VkAlgNumInArena st n) ∧
    (VkAlgNumArrayAt dst (done ++ [{ x with pad := 0 }]) ⋆ F) m2 := by
  have hSnoc := vkAlgNumArrayAt_snoc (xs := done) (x := { x with pad := 0 }) hm2
  exact ⟨by rw [hI1]; simp [hLen],
    vk_pr_snoc_in_arena hDoneIn (vkAlgNumInArena_zeroPad hXIn), hSnoc⟩

private theorem vk_pr_sub1_load_len {base rl : BitVec 64} {xs : List VkAlgNumModel}
    {F : Mem 64 → Prop} {m : Mem 64} (hPos : 0 < rl.toNat) (hLe : rl.toNat ≤ xs.length)
    (hCap : xs.length ≤ 33) (hm : (VkAlgNumArrayAt base xs ⋆ F) m) :
    (rl - 1).toNat = rl.toNat - 1 ∧
    loadVal m i64 (base + (rl - 1) * (32 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 64 (xs[rl.toNat - 1]'(by omega)).len) := by
  have hDm1 : (rl - 1).toNat = rl.toNat - 1 := by
    change (rl - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat hPos
  have hElRo := (vkAlgNumArrayAt_to_ro (by omega) hm).2 (rl.toNat - 1) (by omega)
  exact ⟨hDm1, by rw [vkAlg_bv64_mul32, hDm1]; exact hElRo.2.2.2.2.2.1⟩

private theorem vk_pr_call_mul_ret {Γ : Env}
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
      obtain ⟨res, hInRes, hResVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hResVal hm'

private theorem vk_pr_call_add0_ret {Γ : Env}
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec)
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
      vkAlgNumVal st'.limbs res = vkAlgNumVal st.limbs a - vkAlgNumVal st.limbs b →
      (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st' ⋆ VkAlgNumAt outPtr res ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_bi_add_sub"
      (Arg.var arenaPtr, Arg.var aPtr, Arg.var bPtr, Arg.imm 1#64, Arg.var outPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1#64))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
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
      obtain ⟨res, hInRes, hResVal, hm'⟩ := h1Ok h1
      rw [h1]; exact hOk st' res m' hWf' hExt' hInRes hResVal hm'

private def VkPrIdInv (st stO : VkAlgArenaState) (pa pb : VkAlgPoly1Model)
    (remO : List VkAlgNumModel) : Prop :=
  ∃ (c : Int) (q : List Int), 0 < c ∧
    vkAlgPoly1Eq (vkAlgPoly1Scale c (pa.toIntList st.limbs))
      (vkAlgPoly1Add (vkAlgPoly1Mul q (pb.toIntList st.limbs))
        (remO.map (vkAlgNumVal stO.limbs)))

private def VkPrZeroHi (st : VkAlgArenaState) (xs : List VkAlgNumModel) (dlen : Nat) : Prop :=
  ∀ i, dlen ≤ i → i < xs.length → vkAlgNumVal st.limbs (xs.getD i default) = 0

private def VkPrInnerVal (st stO stJ : VkAlgArenaState) (pb : VkAlgPoly1Model)
    (bTop topN : VkAlgNumModel) (remO remJ : List VkAlgNumModel) (rlen j : Nat) : Prop :=
  ∀ idx, idx < remO.length →
    (idx < j → vkAlgNumVal stJ.limbs (remJ.getD idx default) =
      ((vkAlgNumVal st.limbs bTop).natAbs : Int) *
        vkAlgNumVal stO.limbs (remO.getD idx default) -
      (if rlen - pb.coeffs.length ≤ idx then
        (vkAlgIntSign (vkAlgNumVal st.limbs bTop) * vkAlgNumVal stO.limbs topN) *
          vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (rlen - pb.coeffs.length)) default)
       else 0)) ∧
    (j ≤ idx → vkAlgNumVal stJ.limbs (remJ.getD idx default) =
      vkAlgNumVal stO.limbs (remO.getD idx default))

private theorem vk_pr_bv0_nat {n : Nat} (hlt : n < 2 ^ 64) (h0 : BitVec.ofNat 64 n = 0) :
    n = 0 := by
  have hB : (BitVec.ofNat 64 n).toNat = 0 := by rw [h0]; rfl
  rwa [vkAlg_bv64_ofNat_toNat hlt] at hB

private theorem vk_pr_zeroHi_step {st : VkAlgArenaState} {xs : List VkAlgNumModel} {p : Nat}
    (hPos : 0 < p) (hLe : p ≤ xs.length) (hIn : ∀ n ∈ xs, VkAlgNumInArena st n)
    (hEl0 : (xs[p - 1]'(by omega)).len = 0) (hPrev : VkPrZeroHi st xs p) :
    VkPrZeroHi st xs (p - 1) := by
  intro i hi1 hi2
  by_cases heq : i = p - 1
  · subst heq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact (vkAlgNumVal_eq_zero_iff (hIn _ (List.getElem_mem (by omega))).2).mpr hEl0
  · exact hPrev i (by omega) hi2

private theorem vk_pr_copy_val_snoc {st : VkAlgArenaState} {pa : VkAlgPoly1Model}
    {done : List VkAlgNumModel} {i : BitVec 64} (hILt : i.toNat < pa.coeffs.length)
    (hI1 : (i + 1).toNat = i.toNat + 1)
    (hPrev : done.map (vkAlgNumVal st.limbs) = (pa.toIntList st.limbs).take i.toNat) :
    (done ++ [{ pa.coeffs[i.toNat]'hILt with pad := 0 }]).map (vkAlgNumVal st.limbs) =
      (pa.toIntList st.limbs).take (i + 1).toNat := by
  rw [List.map_append, List.map_singleton, hPrev, hI1, vkAlgNumVal_zeroPad,
    List.take_succ_eq_append_getElem (by simp [VkAlgPoly1Model.toIntList]; exact hILt)]
  simp [VkAlgPoly1Model.toIntList]

private theorem vk_pr_lc_ne_zero {st : VkAlgArenaState} {pb : VkAlgPoly1Model}
    (hPbIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hBLenPos : 0 < pb.coeffs.length)
    (hTopPos : 0 < (pb.coeffs[pb.coeffs.length - 1]'(by omega)).len) :
    vkAlgPoly1Lc (pb.toIntList st.limbs) ≠ 0 := by
  have hne : pb.toIntList st.limbs ≠ [] := by
    intro h0; have := congrArg List.length h0
    simp only [VkAlgPoly1Model.toIntList, List.length_map, List.length_nil] at this; omega
  unfold vkAlgPoly1Lc
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
    List.getLast_eq_getElem]
  simp only [VkAlgPoly1Model.toIntList, List.length_map, List.getElem_map]
  intro hz
  have hmem : pb.coeffs[pb.coeffs.length - 1]'(by omega) ∈ pb.coeffs :=
    List.getElem_mem (by omega)
  have h0 := (vkAlgNumVal_eq_zero_iff (hPbIn _ hmem).2).mp hz
  omega

private theorem vk_pr_lcb_val {limbs : List Nat} {bTop : VkAlgNumModel} :
    vkAlgNumVal limbs ⟨bTop.off, bTop.len, 0, 0⟩ = ((vkAlgNumVal limbs bTop).natAbs : Int) := by
  unfold vkAlgNumVal vkAlgNumSlice
  simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  split <;> simp

private theorem vk_pr_t5_val {limbs : List Nat} {topN bTop : VkAlgNumModel}
    (hTopWf : VkAlgNumWf limbs topN) (hBWf : VkAlgNumWf limbs bTop) (hBPos : 0 < bTop.len) :
    vkAlgNumVal limbs ⟨topN.off, topN.len,
      (BitVec.ofNat 64 topN.neg ^^^ BitVec.ofNat 64 bTop.neg).toNat, 0⟩ =
      vkAlgIntSign (vkAlgNumVal limbs bTop) * vkAlgNumVal limbs topN := by
  have hTN := hTopWf.2.2.1; have hBN := hBWf.2.2.1
  have hBMag : 0 < vkAlgLimbsVal (vkAlgNumSlice limbs bTop) := vkAlgNumVal_mag_pos hBWf hBPos
  unfold vkAlgNumSlice at hBMag
  unfold vkAlgNumVal vkAlgNumSlice vkAlgIntSign
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hBN with hB | hB <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hTN with hT | hT <;>
    (simp [hB, hT]; try (split <;> omega))

private theorem vk_pr_eq_scale1_of_trim {pa : VkAlgPoly1Model} {st : VkAlgArenaState}
    {done : List VkAlgNumModel} {dlen : Nat}
    (hDoneVal : done.map (vkAlgNumVal st.limbs) = pa.toIntList st.limbs)
    (hDLe : dlen ≤ done.length) (hZeroHi : VkPrZeroHi st done dlen) (pb : VkAlgPoly1Model) :
    VkPrIdInv st st pa pb (done.take dlen) := by
  refine ⟨1, [], by omega, ?_⟩
  rw [vkAlgPoly1Eq_iff_getD]; intro k
  rw [vkAlgPoly1Scale_getD, Int.one_mul, vkAlgPoly1Add_getD]
  have hmul0 : (vkAlgPoly1Mul [] (pb.toIntList st.limbs)).getD k 0 = 0 := rfl
  rw [hmul0, Int.zero_add, ← hDoneVal]
  by_cases hk : k < dlen
  · rw [List.getD_eq_getElem?_getD (l := done.map _), List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD (l := (done.take dlen).map _),
      List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map,
      List.getElem_take]
  · rw [List.getD_eq_getElem?_getD (l := (done.take dlen).map _),
      List.getElem?_eq_none (by simp; omega), Option.getD_none]
    by_cases hk2 : k < done.length
    · rw [List.getD_eq_getElem?_getD (l := done.map _), List.getElem?_eq_getElem (by simp [hk2]),
        Option.getD_some, List.getElem_map]
      have h := hZeroHi k (by omega) hk2
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] at h
    · rw [List.getD_eq_getElem?_getD (l := done.map _), List.getElem?_eq_none (by simp; omega)]; rfl

private theorem vk_pr_take_eq_of_zeroHi {st : VkAlgArenaState} {remO : List VkAlgNumModel}
    {rlen : Nat} (hRLe : rlen ≤ remO.length) (hZeroHi : VkPrZeroHi st remO rlen) :
    vkAlgPoly1Eq ((remO.take rlen).map (vkAlgNumVal st.limbs))
      (remO.map (vkAlgNumVal st.limbs)) := by
  rw [vkAlgPoly1Eq_iff_getD]; intro k
  by_cases hk : k < rlen
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_map, List.getElem_take, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    by_cases hk2 : k < remO.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk2]), Option.getD_some,
        List.getElem_map]
      have h := hZeroHi k (by omega) hk2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some] at h
      exact h.symm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private theorem vk_pr_mod_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : a % 2 ^ 64 < b % 2 ^ 64) : a < b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; exact h

private theorem vk_pr_mod_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ¬b % 2 ^ 64 < a % 2 ^ 64) : a ≤ b := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega

private theorem vk_pr_bv_lt_nat {i : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : i.toNat < n % 2 ^ 64) : i.toNat < n := by rw [Nat.mod_eq_of_lt hn] at h; exact h

private theorem vk_pr_bv_ge_nat {i : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : ¬i.toNat < n % 2 ^ 64) : n ≤ i.toNat := by rw [Nat.mod_eq_of_lt hn] at h; omega

private theorem vk_pr_add1 {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (x := x) h

private theorem vk_pr_sub1 {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = _; exact vkAlg_bv64_sub1_toNat h

private theorem vk_pr_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0) : 0 < x.toNat := by
  have hne : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0); omega

private theorem vk_pr_eq0_of_eq {x : BitVec 64} (h : x = 0) : x.toNat = 0 := by rw [h]; rfl

private theorem vk_pr_nil_buf (base : BitVec 64) (cap : Nat) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots base (4 * cap) ⋆ F) m) :
    (VkAlgNumArrayAt base [] ⋆
      VkAlgWordSlots (base + BitVec.ofNat 64 (32 * ([] : List VkAlgNumModel).length))
        (4 * (cap - ([] : List VkAlgNumModel).length)) ⋆ F) m := by
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, vkAlgNumArrayAt_nil, BitVec.add_zero]
  exact fperm% hm

private theorem vk_pr_copy_loop_post {dst : BitVec 64} {cap lim : Nat} {i : BitVec 64}
    {st : VkAlgArenaState} {done : List VkAlgNumModel} {x : VkAlgNumModel}
    {F : Mem 64 → Prop} {m2 : Mem 64} (hILt : i.toNat < lim) (hI1 : (i + 1).toNat = i.toNat + 1)
    (hLen : done.length = i.toNat) (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n)
    (hXIn : VkAlgNumInArena st x)
    (hm2 : (VkAlgNumArrayAt dst done ⋆
      VkAlgNumAt (dst + BitVec.ofNat 64 (32 * done.length)) { x with pad := 0 } ⋆
      VkAlgWordSlots (dst + BitVec.ofNat 64 (32 * (done.length + 1)))
        (4 * (cap - (done.length + 1))) ⋆ F) m2) :
    (i + 1).toNat ≤ lim ∧ (done ++ [{ x with pad := 0 }]).length = (i + 1).toNat ∧
    (∀ n ∈ done ++ [{ x with pad := 0 }], VkAlgNumInArena st n) ∧
    (VkAlgNumArrayAt dst (done ++ [{ x with pad := 0 }]) ⋆
     VkAlgWordSlots (dst + BitVec.ofNat 64 (32 * (done ++ [{ x with pad := 0 }]).length))
       (4 * (cap - (done ++ [{ x with pad := 0 }]).length)) ⋆ F) m2 := by
  obtain ⟨hL', hIn', hArr'⟩ := vk_pr_copy_snoc hLen hI1 hDoneIn hXIn (fperm% hm2)
  exact ⟨by rw [hI1]; omega, hL', hIn',
    by rw [List.length_append, List.length_singleton]; exact fperm% hArr'⟩

private theorem vk_pr_trim_finish {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr : BitVec 64}
    {outCap : Nat} {oldOutLen outPad al2 : BitVec 64} {st : VkAlgArenaState}
    {done : List VkAlgNumModel} {mR ml : Mem 64} {R : Mem 64 → Prop}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len) (hALe : al2.toNat ≤ done.length)
    (hDoneLe : done.length ≤ outCap) (hDoneIn : ∀ n ∈ done, VkAlgNumInArena st n)
    (hTop : ∀ hp : 0 < al2.toNat, 0 < (done[al2.toNat - 1]'(by omega)).len)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
      VkAlgNumArrayAt outCPtr done ⋆
      VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length)) (4 * (outCap - done.length)) ⋆
      VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) ml) :
    storeOk ml i64 (outPtr + 8#64) ∧
    (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
     VkAlgPoly1BufAt outPtr outCPtr outCap st (done.take al2.toNat) ⋆
     VkAlgWordSlots numsPtr (4 * 33) ⋆ R) (storeMem ml i64 (outPtr + 8#64) al2) := by
  have hABv : al2 = BitVec.ofNat 64 al2.toNat :=
    BitVec.eq_of_toNat_eq (by rw [vkAlg_bv64_ofNat_toNat (by omega)])
  have h := vkAlg_p1rem_trim_pack hRm hOutCapLe hALe hDoneLe hDoneIn hTop hm
  rwa [← hABv] at h

private theorem vk_pr_copy_a_step {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dst aPtr aCL : BitVec 64} {cap : Nat} {i : BitVec 64}
    {pa : VkAlgPoly1Model} {done : List VkAlgNumModel} {F : Mem 64 → Prop} {mR ml : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hILt : i.toNat < pa.coeffs.length) (hDoneLen : done.length = i.toNat)
    (hCap : done.length < cap)
    (hARoR : VkAlgPoly1RoAt aPtr pa mR) (hLdACL : loadVal ml i64 aPtr = some aCL)
    (hm : (VkAlgWordSlots (dst + BitVec.ofNat 64 (32 * done.length)) (4 * (cap - done.length)) ⋆
      F ⋆ Eq mR) ml)
    (hk : ∀ m2, (VkAlgNumAt (dst + BitVec.ofNat 64 (32 * done.length))
      { (pa.coeffs[i.toNat]'hILt) with pad := 0 } ⋆
      VkAlgWordSlots (dst + BitVec.ofNat 64 (32 * (done.length + 1)))
        (4 * (cap - (done.length + 1))) ⋆ F ⋆ Eq mR) m2 → wp Γ Q X (k (1#64, ())) m2) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
      (Arg.var (dst + i * 32), Arg.var (aCL + i * 32), ()) k) ml := by
  have hSp := vkAlg_p1rem_split_slot hCap (fperm% hm)
  rw [vkAlg_bv64_mul32, ← hDoneLen]
  apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
  refine ⟨pa.coeffs[i.toNat]'hILt, _, fperm% hSp, fun mF hmF => by
    rw [vkAlg_bv64_mul32]
    exact vkAlg_poly1Ro_elem_at hILt hARoR (fperm% hm) hLdACL (fperm% hmF),
    fun m2 hm2 => hk m2 (fperm% hm2)⟩

private theorem vk_pr_btop_prep {bCPtr : BitVec 64} {pb : VkAlgPoly1Model} {m : Mem 64}
    (hBLenLe : pb.coeffs.length ≤ pb.cap) (hBCapLe : pb.cap ≤ vkAlgMaxPoly1Len)
    (hBLenPos : 0 < pb.coeffs.length)
    (hBArr : ∀ i (hi : i < pb.coeffs.length),
      VkAlgNumRoAt (bCPtr + BitVec.ofNat 64 (32 * i)) (pb.coeffs[i]'hi) m) :
    (BitVec.ofNat 64 pb.coeffs.length).toNat = pb.coeffs.length ∧
    (BitVec.ofNat 64 pb.coeffs.length - 1).toNat = pb.coeffs.length - 1 ∧
    loadVal m i64 (bCPtr + (BitVec.ofNat 64 pb.coeffs.length - 1) * (32 : BitVec 64) + 8#64) =
      some (BitVec.ofNat 64 (pb.coeffs[pb.coeffs.length - 1]'(by omega)).len) := by
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hBLen64 := vkAlg_bv64_ofNat_toNat (n := pb.coeffs.length) (by omega)
  have hBM1 : (BitVec.ofNat 64 pb.coeffs.length - 1).toNat = pb.coeffs.length - 1 := by
    rw [vk_pr_sub1 (by omega), hBLen64]
  exact ⟨hBLen64, hBM1, by
    rw [vkAlg_bv64_mul32, hBM1]; exact (hBArr (pb.coeffs.length - 1) (by omega)).2.2.2.2.2.1⟩

private theorem vk_pr_j_true_prep {bPtr : BitVec 64} {st stO stJ st1 : VkAlgArenaState}
    {pb : VkAlgPoly1Model} {t5N : VkAlgNumModel} {rlen j : BitVec 64}
    {F : Mem 64 → Prop} {mR m1 : Mem 64}
    (hWf : st.Wf) (hWfO : stO.Wf) (hWf1 : st1.Wf) (hExtO : st.Extends stO) (hExtJ : stO.Extends stJ)
    (hExt1 : stJ.Extends st1) (hRGeB : pb.coeffs.length ≤ rlen.toNat)
    (hJLt : j.toNat < rlen.toNat - 1)
    (hShNat : (rlen - BitVec.ofNat 64 pb.coeffs.length).toNat = rlen.toNat - pb.coeffs.length)
    (hJGeSh : rlen.toNat - pb.coeffs.length ≤ j.toNat)
    (hT5In : VkAlgNumInArena stO t5N) (hPbIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hBRoR : VkAlgPoly1RoAt bPtr pb mR) (hm1 : (F ⋆ Eq mR) m1) :
    let bIdx := j.toNat - (rlen.toNat - pb.coeffs.length)
    ∃ (hBIdx : bIdx < pb.coeffs.length) (bC1 : BitVec 64),
      (j - (rlen - BitVec.ofNat 64 pb.coeffs.length)).toNat = bIdx ∧
      loadVal m1 i64 bPtr = some bC1 ∧
      VkAlgNumInArena st1 t5N ∧ VkAlgNumInArena st1 (pb.coeffs[bIdx]'hBIdx) := by
  have hSubB : (j - (rlen - BitVec.ofNat 64 pb.coeffs.length)).toNat =
      j.toNat - (rlen.toNat - pb.coeffs.length) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hShNat]; exact hJGeSh), hShNat]
  have hBIdx : j.toNat - (rlen.toNat - pb.coeffs.length) < pb.coeffs.length := by omega
  rcases vkAlgPoly1RoAt_lift hm1 hBRoR with ⟨bC1, _, _, _, hLdBC1, _, _, _, _, _⟩
  have hExt01 := vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExtO hExtJ) hExt1
  exact ⟨hBIdx, bC1, hSubB, hLdBC1,
    (vkAlgNumInArena_extends hWfO hWf1 (vkAlgArenaExtends_trans hExtJ hExt1) hT5In).1,
    (vkAlgNumInArena_extends hWf hWf1 hExt01 (hPbIn _ (List.getElem_mem hBIdx))).1⟩

private theorem vk_pr_copy_out_tail_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr oldOutLen outPad rlen : BitVec 64}
    {outCap aLen bLen : Nat} {st stO : VkAlgArenaState} {lcB : VkAlgNumModel}
    {remO : List VkAlgNumModel} {pa pb : VkAlgPoly1Model} {R : Mem 64 → Prop} {mR mlO : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hRm : R mR) (hOutCapLe : outCap ≤ vkAlgMaxPoly1Len)
    (hALenLe : aLen ≤ vkAlgMaxPoly1Len) (hBLeA : bLen ≤ aLen)
    (hRLe : rlen.toNat ≤ aLen) (hRLtB : rlen.toNat < bLen)
    (hWfO : stO.Wf) (hExtO : st.Extends stO) (hRemOLen : remO.length = aLen)
    (hRemOIn : ∀ n ∈ remO, VkAlgNumInArena stO n)
    (hRemONorm : rlen.toNat < aLen → 0 < rlen.toNat →
      ∀ hlt : rlen.toNat - 1 < remO.length, 0 < (remO[rlen.toNat - 1]'hlt).len)
    (hBLenPos : 0 < bLen) (hBLcNe : vkAlgPoly1Lc (pb.toIntList st.limbs) ≠ 0)
    (hRemId : VkPrIdInv st stO pa pb remO)
    (hZeroHi : VkPrZeroHi stO remO rlen.toNat)
    (hmO : VkPrOuterHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
      stO lcB remO mR mlO)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ outCs, outCs.length < bLen ∧ 0 < bLen ∧
        vkAlgPoly1Lc (pb.toIntList st.limbs) ≠ 0 ∧
        (∃ (c : Int) (q : List Int), 0 < c ∧
          vkAlgPoly1Eq (vkAlgPoly1Scale c (pa.toIntList st.limbs))
            (vkAlgPoly1Add (vkAlgPoly1Mul q (pb.toIntList st.limbs))
              (outCs.map (vkAlgNumVal st'.limbs)))) ∧
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly1BufAt outPtr outCPtr outCap st' outCs ⋆
         VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
         VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
         VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m') → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var (outPtr + 16#64)) fun ld =>
       Expr.let_ (op2 (OpCode.cmp .ugt i64 .bool rfl) (Arg.var rlen) (Arg.var ld)) fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 5, ()))
         (Expr.group (sig := [[i64]])
           (fun Js =>
             Blocks.cons
               (fun (p : Tup Val [i64]) =>
                 Expr.let_ (op2 (OpCode.cmp .ult i64 .bool rfl) (Arg.var p.fst) (Arg.var rlen))
                   fun p_1 =>
                 Expr.jnz (Arg.var p_1.fst)
                   (Expr.load i64 (Arg.var outPtr) fun ld =>
                     Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p_2 =>
                     Expr.let_ (op2 (OpCode.add i64) (Arg.var ld) (Arg.var p_2.fst)) fun p_3 =>
                     Expr.let_ (op2 (OpCode.mul i64) (Arg.var p.fst) (Arg.imm 32)) fun p_4 =>
                     Expr.let_ (op2 (OpCode.add i64) (Arg.var numsPtr) (Arg.var p_4.fst)) fun p_5 =>
                     Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                       (Arg.var p_3.fst, Arg.var p_5.fst, ()) fun _ =>
                     Expr.let_ (op2 (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1)) fun p =>
                     Expr.jump Js.fst (Arg.var p.fst, ()))
                   (Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 8)) fun p =>
                    Expr.store (t := i64) (Arg.var rlen) (Arg.var p.fst)
                      (Expr.ret (Arg.imm 1, ()))))
               Blocks.nil)
           fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) mlO := by
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  obtain ⟨hLdOCapO, h12⟩ := vk_pr_outer_to_close12 hmO
  have h12Hide : VkAlgHide _ := ⟨h12⟩; clear h12; apply vkAlg_wp_load64 hLdOCapO
  sym =>
  fsteps_nogrp
  · ftactic =>
    exact hQ 5#64 stO mlO vkAlg_statusOk_5 hWfO hExtO (fun h => absurd h (by decide))
      (fun _ => vk_pr_outer_err hRm hOutCapLe (by omega) hmO)
  ftactic =>
    have hRLeOut : rlen.toNat ≤ outCap := by
      have hM := Nat.mod_eq_of_lt (a := outCap) (b := 2 ^ 64) (by omega); omega
    floop_inv
      (inv := fun (i, ()) mlC => i.toNat ≤ rlen.toNat ∧
        ∃ done : List VkAlgNumModel, done.length = i.toNat ∧
          (∀ j (hj : j < done.length) (hjr : j < remO.length),
            (done[j]'hj).len = (remO[j]'hjr).len) ∧
          done.map (vkAlgNumVal stO.limbs) = (remO.take i.toNat).map (vkAlgNumVal stO.limbs) ∧
          (∀ n ∈ done, VkAlgNumInArena stO n) ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stO 12 ⋆
           array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
           VkAlgNumArrayAt outCPtr done ⋆
           VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
             (4 * (outCap - done.length)) ⋆ VkAlgNumArrayAt numsPtr remO ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * remO.length))
             (4 * (33 - remO.length)) ⋆ Eq mR) mlC)
      (μ := fun (i, ()) => rlen.toNat - i.toNat)
    · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h _ => by simp at h, rfl, fun _ h => by simp at h,
        fperm% (vk_pr_nil_buf outCPtr outCap (fperm% h12Hide.val))⟩
    rename_i mlC ihC2 hILe2 done hDoneLen hDoneLens hDoneVal hDoneIn hmC
    have hmCHide : VkAlgHide _ := ⟨hmC⟩; clear hmC
  fsteps_nogrp
  · ftactic =>
      have hILt : i.toNat < rlen.toNat := by omega
      have hI1 := vk_pr_add1 (x := i) (by omega)
      have hLdOC : loadVal mlC i64 outPtr = some outCPtr := by
        simpa using loadVal_array64 (i := 0) (by simp)
          (fperm% hmCHide.val : (array64 outPtr _ ⋆ _) mlC)
      let ri := remO[i.toNat]'(by omega); apply vkAlg_wp_load64 hLdOC
    fsteps_nogrp; ftactic =>
      have hSp := vkAlg_p1rem_split_slot (by omega)
        (fperm% hmCHide.val : (VkAlgWordSlots _ (4 * (outCap - done.length)) ⋆ _) mlC)
      rw [vkAlg_bv64_mul32, ← hDoneLen]
      apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
      refine ⟨ri, _, fperm% hSp, fun mF hmF => by
        rw [vkAlg_bv64_mul32]
        exact (vkAlgNumArrayAt_to_ro (by omega) (fperm% hmF :
          (VkAlgNumArrayAt numsPtr remO ⋆ _) mF)).2 i.toNat (by omega), ?_⟩
      intro m2 hm2
    fsteps_nogrp
    · ftactic => rw [hI1]; omega
    · ftactic =>
      obtain ⟨hL', hIn', hArr'⟩ := vk_pr_copy_snoc hDoneLen hI1 hDoneIn
        (hRemOIn ri (List.getElem_mem (by omega))) (fperm% hm2)
      have hVal' : (done ++ [{ ri with pad := 0 }]).map (vkAlgNumVal stO.limbs) =
          (remO.take (i + 1).toNat).map (vkAlgNumVal stO.limbs) := by
        rw [List.map_append, List.map_singleton, hDoneVal, hI1, vkAlgNumVal_zeroPad,
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton]
      exact ⟨by rw [hI1]; omega, done ++ [{ ri with pad := 0 }], hL',
        vk_pr_done_lens_snoc hDoneLen (by omega) hDoneLens, hVal', hIn',
        by rw [List.length_append, List.length_singleton]; exact fperm% hArr'⟩
  ftactic =>
    have hIFull : i.toNat = rlen.toNat := by omega
    obtain ⟨okLen, hmFin⟩ := vk_pr_trim_finish (al2 := rlen) hRm hOutCapLe (by omega) (by omega)
      hDoneIn (fun hp => by
        rw [hDoneLens (rlen.toNat - 1) (by omega) (by omega)]
        exact hRemONorm (by omega) (by omega) (by omega))
      (fperm% (vkAlg_p1rem_to_words (by omega) (fperm% hmCHide.val)))
    have hTakeEq : (done.take rlen.toNat).map (vkAlgNumVal stO.limbs) =
        (remO.take rlen.toNat).map (vkAlgNumVal stO.limbs) := by
      rw [List.take_of_length_le (by omega), hDoneVal, hIFull]
    have hOutId : ∃ (c : Int) (q : List Int), 0 < c ∧
        vkAlgPoly1Eq (vkAlgPoly1Scale c (pa.toIntList st.limbs))
          (vkAlgPoly1Add (vkAlgPoly1Mul q (pb.toIntList st.limbs))
            ((done.take rlen.toNat).map (vkAlgNumVal stO.limbs))) := by
      obtain ⟨c, q, hc, hid⟩ := hRemId
      refine ⟨c, q, hc, ?_⟩
      rw [vkAlgPoly1Eq_iff_evalReal] at hid ⊢; intro x
      have h1 := hid x
      rw [vkAlgEvalPoly1Real_add, hTakeEq,
        vkAlgPoly1Eq_evalReal (vk_pr_take_eq_of_zeroHi (by omega) hZeroHi) x]
      rw [vkAlgEvalPoly1Real_add] at h1; exact h1
    apply vkAlg_wp_store64 okLen
    exact hQ 1#64 stO _ vkAlg_statusOk_1 hWfO hExtO
      (fun _ => ⟨done.take rlen.toNat, by simp [List.length_take]; omega, hBLenPos, hBLcNe,
        hOutId, fperm% hmFin⟩)
      (fun h => absurd rfl h)

private theorem vk_pr_outer_step_id {st stO stJ : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {remO remJ : List VkAlgNumModel} {rlen : Nat}
    (hBLenPos : 0 < pb.coeffs.length) (hRGeB : pb.coeffs.length ≤ rlen)
    (hRLe : rlen ≤ pa.coeffs.length)
    (hRemOLen : remO.length = pa.coeffs.length) (hRemJLen : remJ.length = pa.coeffs.length)
    (hBTopPos : 0 < (pb.coeffs[pb.coeffs.length - 1]'(by omega)).len)
    (hPbIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hRemOZeroHi : VkPrZeroHi stO remO rlen) (hRemId : VkPrIdInv st stO pa pb remO)
    (hStep : ∀ j, j < rlen - 1 →
      vkAlgNumVal stJ.limbs (remJ.getD j default) =
        ((vkAlgNumVal st.limbs (pb.coeffs[pb.coeffs.length - 1]'(by omega))).natAbs : Int) *
          vkAlgNumVal stO.limbs (remO.getD j default) -
        (if rlen - pb.coeffs.length ≤ j then
          (vkAlgIntSign (vkAlgNumVal st.limbs (pb.coeffs[pb.coeffs.length - 1]'(by omega))) *
            vkAlgNumVal stO.limbs (remO[rlen - 1]'(by omega))) *
            vkAlgNumVal st.limbs (pb.coeffs.getD (j - (rlen - pb.coeffs.length)) default)
         else 0))
    (hSet0 : VkPrZeroHi stJ remJ (rlen - 1)) : VkPrIdInv st stJ pa pb remJ := by
  obtain ⟨c, q, hc, hid⟩ := hRemId
  have hBTopGet : (pb.toIntList st.limbs).getD (pb.coeffs.length - 1) 0 =
      vkAlgNumVal st.limbs (pb.coeffs[pb.coeffs.length - 1]'(by omega)) := by
    unfold VkAlgPoly1Model.toIntList
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, List.getElem_map]
  have hBTopNe : (pb.toIntList st.limbs).getD (pb.coeffs.length - 1) 0 ≠ 0 := by
    rw [hBTopGet]; intro hz
    have hmem : pb.coeffs[pb.coeffs.length - 1]'(by omega) ∈ pb.coeffs :=
      List.getElem_mem (by omega)
    have h0 := (vkAlgNumVal_eq_zero_iff (hPbIn _ hmem).2).mp hz; omega
  apply vkAlg_pseudo_rem_step_poly1Eq (c := c) (q := q) (rlen := rlen) (blen := pb.coeffs.length)
    hc hRGeB hBLenPos hBTopNe
  · intro i hi; rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp [VkAlgPoly1Model.toIntList]; omega)]; rfl
  · intro i hi
    by_cases hlt : i < remO.length
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt),
        Option.getD_some, List.getElem_map]
      have h := hRemOZeroHi i hi hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  · exact hid
  · intro j hj
    have hJ : (remJ.map (vkAlgNumVal stJ.limbs)).getD j 0 =
        vkAlgNumVal stJ.limbs (remJ.getD j default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hRemJLen]; omega),
        Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hO : (remO.map (vkAlgNumVal stO.limbs)).getD j 0 =
        vkAlgNumVal stO.limbs (remO.getD j default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hRemOLen]; omega),
        Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hOTop : (remO.map (vkAlgNumVal stO.limbs)).getD (rlen - 1) 0 =
        vkAlgNumVal stO.limbs (remO[rlen - 1]'(by omega)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hRemOLen]; omega),
        Option.getD_some, List.getElem_map]
    rw [hJ, hO, hOTop, hBTopGet, hStep j hj]
    by_cases hsh : rlen - pb.coeffs.length ≤ j
    · simp only [hsh]
      have hbi : j - (rlen - pb.coeffs.length) < pb.coeffs.length := by omega
      have hB : (pb.toIntList st.limbs).getD (j - (rlen - pb.coeffs.length)) 0 =
          vkAlgNumVal st.limbs (pb.coeffs.getD (j - (rlen - pb.coeffs.length)) default) := by
        unfold VkAlgPoly1Model.toIntList
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hbi]),
          Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hbi, Option.getD_some]
      rw [hB]
    · simp only [hsh, ↓reduceIte]
  · intro j hj
    by_cases hlt : j < remJ.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
        List.getElem_map]
      have h := hSet0 j hj hlt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private theorem vk_pr_inner_set_val {st stO stJ stN : VkAlgArenaState} {pb : VkAlgPoly1Model}
    {bTop topN nv : VkAlgNumModel} {remO remJ : List VkAlgNumModel} {rlen j : Nat}
    (hWfJ : stJ.Wf) (hWfN : stN.Wf) (hExtJN : stJ.Extends stN)
    (hRemJLen : remJ.length = remO.length) (_hJLt : j < rlen - 1) (_hRLe : rlen ≤ remO.length)
    (hRemJIn : ∀ n ∈ remJ, VkAlgNumInArena stJ n)
    (hPrev : VkPrInnerVal st stO stJ pb bTop topN remO remJ rlen j)
    (hNew : vkAlgNumVal stN.limbs nv =
      ((vkAlgNumVal st.limbs bTop).natAbs : Int) *
        vkAlgNumVal stO.limbs (remO.getD j default) -
      (if rlen - pb.coeffs.length ≤ j then
        (vkAlgIntSign (vkAlgNumVal st.limbs bTop) * vkAlgNumVal stO.limbs topN) *
          vkAlgNumVal st.limbs (pb.coeffs.getD (j - (rlen - pb.coeffs.length)) default)
       else 0)) :
    VkPrInnerVal st stO stN pb bTop topN remO (remJ.set j nv) rlen (j + 1) := by
  intro idx hidx
  by_cases heq : idx = j
  · subst idx
    have hget : (remJ.set j nv).getD j default = nv := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, List.getElem_set_self]
    rw [hget]; exact ⟨fun _ => hNew, fun h => by omega⟩
  · have hget : (remJ.set j nv).getD idx default = remJ.getD idx default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
        List.getElem_set_ne (Ne.symm heq), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hI := hRemJIn (remJ[idx]'(by omega)) (List.getElem_mem (by omega))
    have hExtV : vkAlgNumVal stN.limbs (remJ.getD idx default) =
        vkAlgNumVal stJ.limbs (remJ.getD idx default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact (vkAlgNumVal_extends hWfJ hWfN hExtJN hI.1 hI.2).2.2
    rw [hget, hExtV]
    exact ⟨fun h => (hPrev idx hidx).1 (by omega), fun h => (hPrev idx hidx).2 (by omega)⟩

private theorem vk_pr_outer_jfull_post {st stO stJ : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {remO remJ : List VkAlgNumModel} {rlen : Nat}
    (hBLenPos : 0 < pb.coeffs.length) (hRGeB : pb.coeffs.length ≤ rlen)
    (hRLe : rlen ≤ pa.coeffs.length)
    (hRemOLen : remO.length = pa.coeffs.length) (hRemJLen : remJ.length = pa.coeffs.length)
    (hBTopPos : 0 < (pb.coeffs[pb.coeffs.length - 1]'(by omega)).len)
    (hPbIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hRemJIn : ∀ n ∈ remJ, VkAlgNumInArena stJ n)
    (hRemZeroHi : VkPrZeroHi stO remO rlen) (hRemId : VkPrIdInv st stO pa pb remO)
    (hRemJVal : VkPrInnerVal st stO stJ pb (pb.coeffs[pb.coeffs.length - 1]'(by omega))
      (remO[rlen - 1]'(by omega)) remO remJ rlen (rlen - 1)) :
    let remS := remJ.set (rlen - 1)
      { (remJ[rlen - 1]'(by omega)) with len := 0, neg := 0 }
    remS.length = pa.coeffs.length ∧ (∀ n ∈ remS, VkAlgNumInArena stJ n) ∧
    VkPrIdInv st stJ pa pb remS ∧ VkPrZeroHi stJ remS (rlen - 1) := by
  intro remS
  have hSIn : ∀ n ∈ remS, VkAlgNumInArena stJ n :=
    vk_pr_set_in_arena hRemJIn (vk_pr_num_set_zero (hRemJIn _ (List.getElem_mem (by omega))))
  have hSet0 : VkPrZeroHi stJ remS (rlen - 1) := by
    intro idx hi1 hi2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    by_cases heq : idx = rlen - 1
    · subst heq; dsimp only [remS]; rw [List.getElem_set_self]
      unfold vkAlgNumVal vkAlgNumSlice; simp [vkAlgLimbsVal]
    · dsimp only [remS]; rw [List.getElem_set_ne (Ne.symm heq)]
      have hIdxL : idx < remJ.length := by simp [remS] at hi2; exact hi2
      have h1 := (hRemJVal idx (by omega)).2 (by omega)
      rw [List.getD_eq_getElem?_getD (l := remJ), List.getElem?_eq_getElem hIdxL,
        Option.getD_some] at h1
      rw [h1]; exact hRemZeroHi idx (by omega) (by omega)
  have hStepS : ∀ idx, idx < rlen - 1 →
      vkAlgNumVal stJ.limbs (remS.getD idx default) =
        ((vkAlgNumVal st.limbs (pb.coeffs[pb.coeffs.length - 1]'(by omega))).natAbs : Int) *
          vkAlgNumVal stO.limbs (remO.getD idx default) -
        (if rlen - pb.coeffs.length ≤ idx then
          (vkAlgIntSign (vkAlgNumVal st.limbs (pb.coeffs[pb.coeffs.length - 1]'(by omega))) *
            vkAlgNumVal stO.limbs (remO[rlen - 1]'(by omega))) *
            vkAlgNumVal st.limbs (pb.coeffs.getD (idx - (rlen - pb.coeffs.length)) default)
         else 0) := by
    intro idx hidx
    have hget : remS.getD idx default = remJ.getD idx default := by
      dsimp only [remS]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hRemJLen]; omega),
        Option.getD_some, List.getElem_set_ne (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hget]; exact (hRemJVal idx (by omega)).1 hidx
  exact ⟨by simp [remS, hRemJLen], hSIn,
    vk_pr_outer_step_id hBLenPos hRGeB hRLe hRemOLen (by simp [remS, hRemJLen]) hBTopPos hPbIn
      hRemZeroHi hRemId hStepS hSet0, hSet0⟩

private theorem vk_pr_inner_add_eq {st stO st1 st2 st3 : VkAlgArenaState}
    {pb : VkAlgPoly1Model} {bTop topN t5N t6 t7 nv : VkAlgNumModel}
    {remO : List VkAlgNumModel} {rlen j : Nat} (hJGeSh : rlen - pb.coeffs.length ≤ j)
    (hBIdx : j - (rlen - pb.coeffs.length) < pb.coeffs.length)
    (hWf : st.Wf) (hWfO : stO.Wf) (hWf1 : st1.Wf)
    (hExt01 : st.Extends st1) (hExtO1 : stO.Extends st1)
    (hT5In : VkAlgNumInArena stO t5N) (hPbIn : ∀ n ∈ pb.coeffs, VkAlgNumInArena st n)
    (hT5Val : vkAlgNumVal stO.limbs t5N =
      vkAlgIntSign (vkAlgNumVal st.limbs bTop) * vkAlgNumVal stO.limbs topN)
    (hT6Eq : vkAlgNumVal st1.limbs t6 =
      ((vkAlgNumVal st.limbs bTop).natAbs : Int) * vkAlgNumVal stO.limbs (remO.getD j default))
    (hValT62 : vkAlgNumVal st2.limbs t6 = vkAlgNumVal st1.limbs t6)
    (hT7Val : vkAlgNumVal st2.limbs t7 =
      vkAlgNumVal st1.limbs t5N *
        vkAlgNumVal st1.limbs (pb.coeffs[j - (rlen - pb.coeffs.length)]'hBIdx))
    (hNvVal : vkAlgNumVal st3.limbs nv = vkAlgNumVal st2.limbs t6 - vkAlgNumVal st2.limbs t7) :
    vkAlgNumVal st3.limbs nv =
      ((vkAlgNumVal st.limbs bTop).natAbs : Int) * vkAlgNumVal stO.limbs (remO.getD j default) -
      (if rlen - pb.coeffs.length ≤ j then
        (vkAlgIntSign (vkAlgNumVal st.limbs bTop) * vkAlgNumVal stO.limbs topN) *
          vkAlgNumVal st.limbs (pb.coeffs.getD (j - (rlen - pb.coeffs.length)) default)
       else 0) := by
  have hT5E := (vkAlgNumInArena_extends hWfO hWf1 hExtO1 hT5In).2
  have hBE := (vkAlgNumInArena_extends hWf hWf1 hExt01 (hPbIn _ (List.getElem_mem hBIdx))).2
  simp only [hJGeSh, ↓reduceIte]
  rw [hNvVal, hValT62, hT6Eq, hT7Val, hT5E, hT5Val, hBE,
    List.getD_eq_getElem?_getD (l := pb.coeffs), List.getElem?_eq_getElem hBIdx, Option.getD_some]

private theorem vk_pr_inner_copy_eq {st stO st1 : VkAlgArenaState} {pb : VkAlgPoly1Model}
    {bTop topN t6 : VkAlgNumModel} {remO : List VkAlgNumModel} {rlen j : Nat}
    (hJLtSh : ¬ (rlen - pb.coeffs.length ≤ j))
    (hT6Eq : vkAlgNumVal st1.limbs t6 =
      ((vkAlgNumVal st.limbs bTop).natAbs : Int) * vkAlgNumVal stO.limbs (remO.getD j default)) :
    vkAlgNumVal st1.limbs { t6 with pad := 0 } =
      ((vkAlgNumVal st.limbs bTop).natAbs : Int) * vkAlgNumVal stO.limbs (remO.getD j default) -
      (if rlen - pb.coeffs.length ≤ j then
        (vkAlgIntSign (vkAlgNumVal st.limbs bTop) * vkAlgNumVal stO.limbs topN) *
          vkAlgNumVal st.limbs (pb.coeffs.getD (j - (rlen - pb.coeffs.length)) default)
       else 0) := by
  simp only [hJLtSh, ↓reduceIte, Int.sub_zero, vkAlgNumVal_zeroPad, hT6Eq]

private theorem vk_pr_jfull_eq {j rlen : BitVec 64} (hRPos : 0 < rlen.toNat)
    (_hRLt : rlen.toNat < 2 ^ 64) (hLe : j.toNat ≤ rlen.toNat - 1)
    (hNotLt : ¬ j.toNat < (2 ^ 64 - (1 : BitVec 64).toNat + rlen.toNat) % 2 ^ 64) :
    j.toNat = rlen.toNat - 1 := by
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have hSub : (2 ^ 64 - (1 : BitVec 64).toNat + rlen.toNat) % 2 ^ 64 = rlen.toNat - 1 := by
    rw [h1, show 2 ^ 64 - 1 + rlen.toNat = (rlen.toNat - 1) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem vk_pr_t6_eq {st stO stJ st1 : VkAlgArenaState} {pb : VkAlgPoly1Model}
    {bTop topN lcB t6 : VkAlgNumModel} {remO remJ : List VkAlgNumModel} {rlen j : Nat}
    (hJLt : j < remO.length) (hRemJLen : remJ.length = remO.length)
    (hLcB : lcB = ⟨bTop.off, bTop.len, 0, 0⟩)
    (hValLcJ : vkAlgNumVal stJ.limbs lcB = vkAlgNumVal st.limbs lcB)
    (hT6Val : vkAlgNumVal st1.limbs t6 =
      vkAlgNumVal stJ.limbs lcB * vkAlgNumVal stJ.limbs (remJ[j]'(by omega)))
    (hRemJVal : VkPrInnerVal st stO stJ pb bTop topN remO remJ rlen j) :
    vkAlgNumVal st1.limbs t6 =
      ((vkAlgNumVal st.limbs bTop).natAbs : Int) * vkAlgNumVal stO.limbs (remO.getD j default) := by
  rw [hT6Val, hValLcJ, hLcB, vk_pr_lcb_val]
  have h1 := (hRemJVal j hJLt).2 (Nat.le_refl _)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
  rw [h1]

private theorem vk_pr_id_init {st : VkAlgArenaState} {pa pb : VkAlgPoly1Model}
    {rem : List VkAlgNumModel} (hRem : rem.map (vkAlgNumVal st.limbs) = pa.toIntList st.limbs) :
    VkPrIdInv st st pa pb rem :=
  ⟨1, [], by omega, by
    rw [vkAlgPoly1Eq_iff_getD]; intro k
    rw [vkAlgPoly1Scale_getD, Int.one_mul, vkAlgPoly1Add_getD, hRem]
    simp only [vkAlgPoly1Mul, List.getD_nil, Int.zero_add]⟩

/-! ## 2. Function 11: `brep_vkalg_poly1_pseudo_rem_wp` -/

public theorem brep_vkalg_poly1_pseudo_rem_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hMul : Γ.Has "brep_vkalg_bi_mul" brepVkAlgBiMulSpec)
    (hAdd : Γ.Has "brep_vkalg_bi_add_sub" brepVkAlgBiAddSubSpec) :
    ∀ xs m Q X, brepVkAlgPoly1PseudoRemSpec xs m Q X →
      Func.wp Γ brep_vkalg_poly1_pseudo_rem.body xs m Q X := by
  dsimp [brep_vkalg_poly1_pseudo_rem]
  rintro ⟨arenaPtr, aPtr, bPtr, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_poly1_pseudo_rem_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hAP, hApP, hBP, hOP, hSP, limbsPtr, tmpPtr, outCPtr,
      numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, outCap, st, pa, pb, R,
      hPaIn, hPbIn, hm0, hRoR, hQ⟩
  · sym => fsteps_nogrp <;> (ftactic => exact hQ3)
  obtain ⟨mR, oldOutLen, outPad, hRm, hOutCapLe, hWf, hLdOCap, hmOpen0⟩ := vkAlg_p1rem_open hm0
  obtain ⟨hARoR, hBRoR, hSRoR⟩ := hRoR mR hRm
  rcases vkAlgPoly1RoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hARoR with
    ⟨aCPtr, hALenLe, hACapLe, _, hLdAC, hLdALen, hLdACap, _, _, _⟩
  rcases vkAlgPoly1RoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hBRoR with
    ⟨bCPtr, hBLenLe, hBCapLe, _, hLdBC, hLdBLen, hLdBCap, _, _, hBArr⟩
  have hSRo := vkAlgScratchHdrRoAt_lift (fperm% hmOpen0 : (_ ⋆ Eq mR) m) hSRoR
  have hMaxP : vkAlgMaxPoly1Len = 33 := rfl
  have hRet3 : Q (3#64, ()) m := hQ 3#64 st m vkAlg_statusOk_3 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hRet5 : Q (5#64, ()) m := hQ 5#64 st m vkAlg_statusOk_5 hWf (vkAlgArenaExtends_refl st)
    (fun h => absurd h (by decide)) (fun _ => hm0)
  have hI4 := vkAlg_bv64_idx32_k (k := 4#64) (c := 128#64)
  have hI5 := vkAlg_bv64_idx32_k (k := 5#64) (c := 160#64)
  have hI6 := vkAlg_bv64_idx32_k (k := 6#64) (c := 192#64)
  have hI7 := vkAlg_bv64_idx32_k (k := 7#64) (c := 224#64)
  have hmOpenHide : VkAlgHide _ := ⟨hmOpen0⟩; clear hmOpen0 hm0
  sym =>
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.2.1
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic => apply vkAlg_wp_load64 hLdALen
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBLen
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdACap
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBCap
  fsteps_nogrp
  · ftactic => exact hRet3
  ftactic =>
    have hBLenPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 pb.coeffs.length ≠ 0)
    have hALen64 := vkAlg_bv64_ofNat_toNat (n := pa.coeffs.length) (by omega)
    obtain ⟨hBLen64, hBM1, hLdBTopLen⟩ := vk_pr_btop_prep hBLenLe hBCapLe hBLenPos hBArr
    let bTop := pb.coeffs[pb.coeffs.length - 1]'(by omega)
    have hBTopIn := hPbIn bTop (List.getElem_mem (by omega)); apply vkAlg_wp_load64 hLdBC
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBTopLen
  fsteps_nogrp
  · ftactic => exact hRet3
  · ftactic =>
      have hBTopPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 bTop.len ≠ 0)
      have hBLcNe := vk_pr_lc_ne_zero hPbIn hBLenPos hBTopPos
      have hALtB := vk_pr_mod_lt (a := pa.coeffs.length) (b := pb.coeffs.length)
        (by omega) (by omega) (by assumption)
      apply vkAlg_wp_load64 hLdOCap
    fsteps_nogrp
    · ftactic => exact hRet5
    ftactic =>
      have hALeOut := vk_pr_mod_le (a := pa.coeffs.length) (b := outCap)
        (by omega) (by omega) (by assumption)
      floop_inv
        (inv := fun (i, ()) ml => i.toNat ≤ pa.coeffs.length ∧
          ∃ done : List VkAlgNumModel, done.length = i.toNat ∧ (∀ n ∈ done, VkAlgNumInArena st n) ∧
            done.map (vkAlgNumVal st.limbs) = (pa.toIntList st.limbs).take i.toNat ∧
            (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
             array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
             VkAlgNumArrayAt outCPtr done ⋆
             VkAlgWordSlots (outCPtr + BitVec.ofNat 64 (32 * done.length))
               (4 * (outCap - done.length)) ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mR) ml)
        (μ := fun (i, ()) => pa.coeffs.length - i.toNat)
      · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, rfl,
          fperm% (vk_pr_nil_buf outCPtr outCap (fperm% hmOpenHide.val))⟩
      rename_i ml ihF hILe done hDoneLen hDoneIn hDoneVal hmL
      have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
    fsteps_nogrp
    · ftactic =>
        have hILt := vk_pr_bv_lt_nat (i := i) (n := pa.coeffs.length) (by omega) (by assumption)
        have hI1 := vk_pr_add1 (x := i) (by omega)
        have hLdOC : loadVal ml i64 outPtr = some outCPtr := by
          simpa using loadVal_array64 (i := 0) (by simp)
            (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
        rcases vkAlgPoly1RoAt_lift (fperm% hmLHide.val : (_ ⋆ Eq mR) ml) hARoR with
          ⟨aCL, _, _, _, hLdACL, _, _, _, _, _⟩
        apply vkAlg_wp_load64 hLdOC
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdACL
      fsteps_nogrp; ftactic =>
        apply vk_pr_copy_a_step (hCopy := hCopy) (cap := outCap) (done := done) (hILt := hILt)
          (hDoneLen := hDoneLen) (hCap := by omega) (hARoR := hARoR) (hLdACL := hLdACL)
        · exact fperm% hmLHide.val
        intro m2 hm2
      fsteps_nogrp
      · ftactic => rw [hI1]; omega
      · ftactic =>
        obtain ⟨h1, h2, h3, h4⟩ := vk_pr_copy_loop_post (cap := outCap) hILt hI1 hDoneLen
          hDoneIn (hPaIn _ (List.getElem_mem hILt)) (fperm% hm2)
        exact ⟨h1, _, h2, h3, vk_pr_copy_val_snoc hILt hI1 hDoneVal, fperm% h4⟩
    ftactic =>
      have hDoneFull : done.length = pa.coeffs.length := by
        have := vk_pr_bv_ge_nat (i := i) (n := pa.coeffs.length) (by omega) (by assumption); omega
      have hDoneFullVal : done.map (vkAlgNumVal st.limbs) = pa.toIntList st.limbs := by
        rw [hDoneVal, List.take_of_length_le (by simp [VkAlgPoly1Model.toIntList]; omega)]
      floop_inv (inv := fun (al2, ()) mlT => ml = mlT ∧ al2.toNat ≤ done.length ∧
          VkPrZeroHi st done al2.toNat) (μ := fun (al2, ()) => al2.toNat)
      · fjump; exact ⟨rfl, by rw [hALen64]; omega, fun _ h1 h2 => by rw [hALen64] at h1; omega⟩
      rename_i ihT hALeT hZeroT
      apply wp_join_group (ts := []) (P := fun () mF =>
        ml = mF ∧ (∀ hp : 0 < al2.toNat, 0 < (done[al2.toNat - 1]'(by omega)).len))
      · rintro _Jt ⟨⟩ mF ⟨rfl, hTop⟩; sym => fsteps_nogrp; ftactic =>
        obtain ⟨okLen, hmFin⟩ := vk_pr_trim_finish hRm hOutCapLe hALeT (by omega) hDoneIn hTop
          (fperm% hmLHide.val)
        apply vkAlg_wp_store64 okLen
        exact hQ 1#64 st _ vkAlg_statusOk_1 hWf (vkAlgArenaExtends_refl st)
          (fun _ => ⟨done.take al2.toNat, by simp [List.length_take]; omega, hBLenPos, hBLcNe,
            vk_pr_eq_scale1_of_trim hDoneFullVal hALeT hZeroT pb, fperm% hmFin⟩)
          (fun h => absurd rfl h)
      intro Jt hJt
    fsteps_nogrp
    · ftactic =>
        have hDPos : 0 < al2.toNat := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
        have hLdOC : loadVal ml i64 outPtr = some outCPtr := by
          simpa using loadVal_array64 (i := 0) (by simp)
            (fperm% hmLHide.val : (array64 outPtr _ ⋆ _) ml)
        obtain ⟨hDm1, hLdElLen⟩ := vk_pr_sub1_load_len hDPos hALeT (by omega)
          (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr done ⋆ _) ml)
        apply vkAlg_wp_load64 hLdOC
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdElLen
      fsteps_nogrp
      · ftactic => rw [hDm1]; omega
      · ftactic =>
        have hElRo := (vkAlgNumArrayAt_to_ro (by omega)
          (fperm% hmLHide.val : (VkAlgNumArrayAt outCPtr done ⋆ _) ml)).2 (al2.toNat - 1) (by omega)
        have hEl0 := vk_pr_bv0_nat hElRo.2.1 (by assumption)
        exact ⟨rfl, by rw [hDm1]; omega, by
          rw [hDm1]; exact vk_pr_zeroHi_step hDPos hALeT hDoneIn hEl0 hZeroT⟩
      · ftactic => exact ⟨rfl, fun _ => vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0)⟩
    · ftactic => exact ⟨rfl, fun hp => by have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩
  ftactic =>
    have hBTopPos := vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 bTop.len ≠ 0)
    have hBLcNe := vk_pr_lc_ne_zero hPbIn hBLenPos hBTopPos
    have hBLeA := vk_pr_mod_le (a := pb.coeffs.length) (b := pa.coeffs.length)
      (by omega) (by omega) (by assumption)
    apply vkAlg_wp_load64 hSRo.2.2.2.2.2.2.2.2.1
  fsteps_nogrp; ftactic =>
    (try dsimp only); rw [vkAlg_bv64_idx32_0]
    floop_inv
      (inv := fun (i, ()) ml => i.toNat ≤ pa.coeffs.length ∧
        ∃ rem : List VkAlgNumModel, rem.length = i.toNat ∧ (∀ n ∈ rem, VkAlgNumInArena st n) ∧
          rem.map (vkAlgNumVal st.limbs) = (pa.toIntList st.limbs).take i.toNat ∧
          (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
           array64 outPtr [outCPtr, oldOutLen, BitVec.ofNat 64 outCap, outPad] ⋆
           VkAlgWordSlots outCPtr (4 * outCap) ⋆ VkAlgNumArrayAt numsPtr rem ⋆
           VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * rem.length)) (4 * (33 - rem.length)) ⋆
           Eq mR) ml)
      (μ := fun (i, ()) => pa.coeffs.length - i.toNat)
    · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h => by simp at h, rfl,
        fperm% (vk_pr_nil_buf numsPtr 33 (fperm% hmOpenHide.val))⟩
    rename_i ml ihC hILe rem hRemLen hRemIn hRemVal hmL
    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_nogrp
  · ftactic =>
      have hILt := vk_pr_bv_lt_nat (i := i) (n := pa.coeffs.length) (by omega) (by assumption)
      have hI1 := vk_pr_add1 (x := i) (by omega)
      rcases vkAlgPoly1RoAt_lift (fperm% hmLHide.val : (_ ⋆ Eq mR) ml) hARoR with
        ⟨aCL, _, _, _, hLdACL, _, _, _, _, _⟩
      apply vkAlg_wp_load64 hLdACL
    fsteps_nogrp; ftactic =>
      apply vk_pr_copy_a_step (hCopy := hCopy) (cap := 33) (done := rem) (hILt := hILt)
        (hDoneLen := hRemLen) (hCap := by omega) (hARoR := hARoR) (hLdACL := hLdACL)
      · exact fperm% hmLHide.val
      intro m2 hm2
    fsteps_nogrp
    · ftactic => rw [hI1]; omega
    · ftactic =>
      obtain ⟨h1, h2, h3, h4⟩ := vk_pr_copy_loop_post (cap := 33) hILt hI1 hRemLen
        hRemIn (hPaIn _ (List.getElem_mem hILt)) (fperm% hm2)
      exact ⟨h1, _, h2, h3, vk_pr_copy_val_snoc hILt hI1 hRemVal, fperm% h4⟩
  ftactic =>
    have hRemFull : rem.length = pa.coeffs.length := by
      have := vk_pr_bv_ge_nat (i := i) (n := pa.coeffs.length) (by omega) (by assumption); omega
    have hRemFullVal : rem.map (vkAlgNumVal st.limbs) = pa.toIntList st.limbs := by
      rw [hRemVal, List.take_of_length_le (by simp [VkAlgPoly1Model.toIntList]; omega)]
    let lcB : VkAlgNumModel := ⟨bTop.off, bTop.len, 0, 0⟩
    obtain ⟨bC0, bC1, bC4, hLdTmpL, hLdB0, hLdBO0, ot0, hLdB1, hLdBL1, ot1, ot2, ot3, hLdB4,
      hLdBN4, hmLc⟩ := vk_pr_lcb_store_prep hBLenPos hBRoR (fperm% hmLHide.val)
    have hmLcHide : VkAlgHide _ := ⟨hmLc⟩; clear hmLc hmLHide; apply vkAlg_wp_load64 hLdTmpL
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdB0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBO0
  fsteps_nogrp; ftactic => (try dsimp only); rw [hI4]; apply vkAlg_wp_store64 ot0
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdB1
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBL1
  fsteps_nogrp; ftactic => (try dsimp only); rw [hI4]; apply vkAlg_wp_store64 ot1
  fsteps_nogrp; ftactic => (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot2
  fsteps_nogrp; ftactic => (try dsimp only); rw [hI4]; apply vkAlg_wp_store64_imm ot3
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdB4
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdBN4
  fsteps_nogrp; ftactic =>
    floop_inv
      (inv := fun (rlen, ()) mlO => rlen.toNat ≤ pa.coeffs.length ∧
        ∃ (stO : VkAlgArenaState) (remO : List VkAlgNumModel),
          stO.Wf ∧ st.Extends stO ∧ remO.length = pa.coeffs.length ∧
          (∀ n ∈ remO, VkAlgNumInArena stO n) ∧
          (rlen.toNat < pa.coeffs.length → ∀ hp : 0 < rlen.toNat,
            ∀ hlt : rlen.toNat - 1 < remO.length, 0 < (remO[rlen.toNat - 1]'hlt).len) ∧
          VkPrIdInv st stO pa pb remO ∧ VkPrZeroHi stO remO rlen.toNat ∧
          VkPrOuterHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
            stO lcB remO mR mlO)
      (μ := fun (rlen, ()) => rlen.toNat)
    · fjump; exact ⟨by rw [hALen64]; omega, st, rem, hWf, vkAlgArenaExtends_refl st, hRemFull,
        hRemIn, fun hlt => by rw [hALen64] at hlt; omega, vk_pr_id_init hRemFullVal,
        fun _ h1 h2 => by rw [hALen64] at h1; omega, hmLcHide.val⟩
    rename_i mlO ihO hRLe stO remO hWfO hExtO hRemOLen hRemOIn hRemONorm hRemId hRemZeroHi hmO
    have hmOHide : VkAlgHide _ := ⟨hmO⟩; have hRemIdH : VkAlgHide _ := ⟨hRemId⟩
    have hRemZeroHiH : VkAlgHide _ := ⟨hRemZeroHi⟩; clear hmO hRemId hRemZeroHi
  fsteps_nogrp
  · ftactic =>
      have hRGeB : pb.coeffs.length ≤ rlen.toNat := by
        have hM := Nat.mod_eq_of_lt (a := pb.coeffs.length) (b := 2 ^ 64) (by omega); omega
      have hmOU := hmOHide.val; unfold VkPrOuterHeap at hmOU
      obtain ⟨hTopIdx, hLdTopLen⟩ := vk_pr_sub1_load_len (rl := rlen) (by omega) (by omega)
        (by omega) (fperm% hmOU : (VkAlgNumArrayAt numsPtr remO ⋆ _) mlO)
      have hTopRo := (vkAlgNumArrayAt_to_ro (by omega)
        (fperm% hmOU : (VkAlgNumArrayAt numsPtr remO ⋆ _) mlO)).2 (rlen.toNat - 1) (by omega)
      clear hmOU; let topN := remO[rlen.toNat - 1]'(by omega)
      apply wp_join_group (ts := []) (P := fun () mStep =>
        ∃ (stS : VkAlgArenaState) (remS : List VkAlgNumModel),
          stS.Wf ∧ stO.Extends stS ∧ remS.length = pa.coeffs.length ∧
          (∀ n ∈ remS, VkAlgNumInArena stS n) ∧ VkPrIdInv st stS pa pb remS ∧
          VkPrZeroHi stS remS (rlen.toNat - 1) ∧
          VkPrOuterHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
            stS lcB remS mR mStep)
      · rintro _Jst ⟨⟩ mStep ⟨stS, remS, hWfS, hExtS, hRSLen, hRSIn, hRSId, hRSZero, hmS⟩
        have hmSHide : VkAlgHide _ := ⟨hmS⟩; have hRSIdH : VkAlgHide _ := ⟨hRSId⟩
        have hRSZeroH : VkAlgHide _ := ⟨hRSZero⟩; clear hmS hRSId hRSZero
        sym =>
        fsteps_nogrp; ftactic =>
          floop_inv (inv := fun (rl2, ()) mlT => mStep = mlT ∧ rl2.toNat ≤ rlen.toNat - 1 ∧
              VkPrZeroHi stS remS rl2.toNat) (μ := fun (rl2, ()) => rl2.toNat)
          · fjump; exact ⟨rfl, by rw [hTopIdx]; omega, by rw [hTopIdx]; exact hRSZeroH.val⟩
          rename_i ihT hRl2Le hRl2Z; have hRl2ZH : VkAlgHide _ := ⟨hRl2Z⟩; clear hRl2Z
        fsteps_nogrp
        · ftactic =>
            have hDPos : 0 < rl2.toNat := by have : (0 : BitVec 64).toNat = 0 := rfl; omega
            have hmSU := hmSHide.val; unfold VkPrOuterHeap at hmSU
            obtain ⟨hDm1, hLdElLen⟩ := vk_pr_sub1_load_len hDPos (by omega) (by omega)
              (fperm% hmSU : (VkAlgNumArrayAt numsPtr remS ⋆ _) mStep)
            clear hmSU; apply vkAlg_wp_load64 hLdElLen
          fsteps_nogrp
          · ftactic => rw [hDm1]; omega
          · ftactic =>
            have hmSU := hmSHide.val; unfold VkPrOuterHeap at hmSU
            have hElRo := (vkAlgNumArrayAt_to_ro (by omega)
              (fperm% hmSU : (VkAlgNumArrayAt numsPtr remS ⋆ _) mStep)).2 (rl2.toNat - 1) (by omega)
            have hEl0 := vk_pr_bv0_nat hElRo.2.1 (by assumption)
            exact ⟨rfl, by rw [hDm1]; omega,
              by rw [hDm1]; exact vk_pr_zeroHi_step hDPos (by omega) hRSIn hEl0 hRl2ZH.val⟩
          · ftactic => omega
          · ftactic =>
            exact ⟨by omega, stS, remS, hWfS, vkAlgArenaExtends_trans hExtO hExtS, hRSLen, hRSIn,
              fun _ _ _ => vkAlg_bv64_ne0_pos (by assumption : BitVec.ofNat 64 _ ≠ 0), hRSIdH.val,
              hRl2ZH.val, hmSHide.val⟩
        · ftactic => omega
        · ftactic => exact ⟨by omega, stS, remS, hWfS, vkAlgArenaExtends_trans hExtO hExtS, hRSLen,
            hRSIn, fun _ hp _ => by have : (0 : BitVec 64).toNat = 0 := rfl; omega,
            hRSIdH.val, hRl2ZH.val, hmSHide.val⟩
      intro Jst hJst; apply vkAlg_wp_load64 hLdTopLen
    fsteps_nogrp
    · ftactic =>
        have hTopPos : 0 < topN.len := by
          have : (0 : BitVec 64).toNat = 0 := rfl
          have hM := Nat.mod_eq_of_lt (a := topN.len) (b := 2 ^ 64) hTopRo.2.1
          dsimp only [topN] at hM ⊢; omega
        have hShNat : (rlen - BitVec.ofNat 64 pb.coeffs.length).toNat =
            rlen.toNat - pb.coeffs.length := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hBLen64]; exact hRGeB), hBLen64]
        let t5N : VkAlgNumModel :=
          ⟨topN.off, topN.len, (BitVec.ofNat 64 topN.neg ^^^ BitVec.ofNat 64 bTop.neg).toNat, 0⟩
        have hT5In := vk_pr_num_xor_neg (hRemOIn topN (List.getElem_mem (by omega))) hTopPos
          hBTopIn.2.2.2.1
        have hT5Val : vkAlgNumVal stO.limbs t5N =
            vkAlgIntSign (vkAlgNumVal st.limbs bTop) * vkAlgNumVal stO.limbs topN := by
          have hBTExt := vkAlgNumInArena_extends hWf hWfO hExtO hBTopIn
          rw [← hBTExt.2]; exact vk_pr_t5_val (hRemOIn topN (List.getElem_mem (by omega))).2
            hBTExt.1.2 hBTopPos
        obtain ⟨hLdTO0, o50, hLdTL1, o51, hLdTN2, o52, o53, hXorBv, hmT5⟩ :=
          vk_pr_t5_store_prep (rlen := rlen) (bNeg := bTop.neg) (by omega) (by omega) (by omega)
            hmOHide.val
        have hmT5Hide : VkAlgHide _ := ⟨hmT5⟩; clear hmT5 hmOHide; apply vkAlg_wp_load64 hLdTO0
      fsteps_nogrp; ftactic => (try dsimp only); rw [hI5]; apply vkAlg_wp_store64 o50
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdTL1
      fsteps_nogrp; ftactic => (try dsimp only); rw [hI5]; apply vkAlg_wp_store64 o51
      fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdTN2
      fsteps_nogrp; ftactic => (try dsimp only); rw [hI5, ← hXorBv]; apply vkAlg_wp_store64 o52
      fsteps_nogrp; ftactic => (try dsimp only); rw [hI5]; apply vkAlg_wp_store64_imm o53
      fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (j, ()) mlJ => j.toNat ≤ rlen.toNat - 1 ∧
            ∃ (stJ : VkAlgArenaState) (remJ : List VkAlgNumModel),
              stJ.Wf ∧ stO.Extends stJ ∧ remJ.length = pa.coeffs.length ∧
              (∀ n ∈ remJ, VkAlgNumInArena stJ n) ∧
              VkPrInnerVal st stO stJ pb bTop topN remO remJ rlen.toNat j.toNat ∧
              VkPrInnerHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
                stJ lcB t5N remJ mR mlJ)
          (μ := fun (j, ()) => rlen.toNat - 1 - j.toNat)
        · fjump; exact ⟨Nat.zero_le _, stO, remO, hWfO, vkAlgArenaExtends_refl stO, hRemOLen,
            hRemOIn, fun _ _ => ⟨fun h => by simp at h, fun _ => rfl⟩, hmT5Hide.val⟩
        rename_i mlJ ihJ hJLe stJ remJ hWfJ hExtJ hRemJLen hRemJIn hRemJVal hmJ
        have hmJHide : VkAlgHide _ := ⟨hmJ⟩; have hRemJValH : VkAlgHide _ := ⟨hRemJVal⟩
        clear hmJ hRemJVal
      fsteps_nogrp
      · ftactic =>
          have hJLt := vk_pr_sub1_mod_lt (j := j) (rlen := rlen) (by omega) (by assumption)
          have hJ1 := vk_pr_add1 (x := j) (by omega)
          have hExt0J := vkAlgArenaExtends_trans hExtO hExtJ
          obtain ⟨hInLcJ, hValLcJ⟩ :=
            vkAlgNumInArena_extends hWf hWfJ hExt0J (vk_pr_num_nonneg hBTopIn)
          have hRemJEl := hRemJIn (remJ[j.toNat]'(by omega)) (List.getElem_mem (by omega))
          have hmJU := hmJHide.val; unfold VkPrInnerHeap at hmJU
          (try dsimp only); rw [hI4, hI6, vkAlg_bv64_mul32]
          apply vk_pr_call_mul_ret (hMul := hMul) (hInA := hInLcJ) (hInB := hRemJEl)
          · exact fperm% hmJU
          · intro mF hmF
            exact ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 128#64) lcB ⋆ _) mF),
              (vkAlgNumArrayAt_to_ro (by omega)
                (fperm% hmF : (VkAlgNumArrayAt numsPtr remJ ⋆ _) mF)).2 j.toNat (by omega)⟩
          · intro st1 m1 hWf1 hExt1 hm1E
            exact hQ 5#64 st1 m1 vkAlg_statusOk_5 hWf1 (vkAlgArenaExtends_trans hExt0J hExt1)
              (fun h => absurd h (by decide))
              (fun _ => vk_pr_inner_err (rem := remJ) hRm hOutCapLe (by omega)
                (by unfold VkPrInnerHeap; exact fperm% hm1E))
          intro st1 t6 m1 hWf1 hExt1 hInT6 hT6Val hm1; clear hmJU
          have hT6EqH : VkAlgHide _ := ⟨vk_pr_t6_eq (pb := pb) (bTop := bTop) (topN := topN)
            (rlen := rlen.toNat) (by omega) (by omega) rfl hValLcJ hT6Val hRemJValH.val⟩
          have hm1Hide : VkAlgHide _ := ⟨hm1⟩; clear hm1
          apply wp_join_group (ts := [i64]) (P := fun (_rcOut, ()) mNext =>
            ∃ (stN : VkAlgArenaState) (remN : List VkAlgNumModel),
              stN.Wf ∧ st1.Extends stN ∧ remN.length = pa.coeffs.length ∧
              (∀ n ∈ remN, VkAlgNumInArena stN n) ∧
              VkPrInnerVal st stO stN pb bTop topN remO remN rlen.toNat (j.toNat + 1) ∧
              VkPrInnerHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr outCap oldOutLen outPad
                stN lcB t5N remN mR mNext)
          · rintro _Jn ⟨_rcOut, ⟨⟩⟩ mNext ⟨stN, remN, hWfN, hExtN, hRNLen, hRNIn, hRNVal, hmN⟩
            have hRNValH : VkAlgHide _ := ⟨hRNVal⟩; clear hRNVal
            sym =>
            fsteps_nogrp
            · ftactic => rw [hJ1]; omega
            · ftactic =>
              exact ⟨by rw [hJ1]; omega, stN, remN, hWfN,
                vkAlgArenaExtends_trans hExtJ (vkAlgArenaExtends_trans hExt1 hExtN),
                hRNLen, hRNIn, by rw [hJ1]; exact hRNValH.val, hmN⟩
          intro Jn hJn
        fsteps_nogrp
        · ftactic =>
            have hJGeSh : rlen.toNat - pb.coeffs.length ≤ j.toNat := by rw [hShNat] at *; omega
            obtain ⟨hBIdx, bC1, hSubB, hLdBC1, hInT51, hInB1⟩ := vk_pr_j_true_prep
              hWf hWfO hWf1 hExtO hExtJ hExt1 hRGeB hJLt hShNat hJGeSh
              hT5In hPbIn hBRoR (fperm% hm1Hide.val)
            have hExt01 := vkAlgArenaExtends_trans hExt0J hExt1
            apply vkAlg_wp_load64 hLdBC1
          fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI5, hI7, vkAlg_bv64_mul32, hSubB]
            apply vk_pr_call_mul_ret (hMul := hMul) (hInA := hInT51) (hInB := hInB1)
            · exact fperm% hm1Hide.val
            · intro mF hmF
              exact ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 160#64) t5N ⋆ _) mF),
                vkAlg_poly1Ro_elem_at hBIdx hBRoR (fperm% hm1Hide.val) hLdBC1 (fperm% hmF)⟩
            · intro st2 m2 hWf2 hExt2 hm2E
              have s2 := vkAlgNumAt_to_slot_sep
                (fperm% hm2E : (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) m2)
              exact hQ 5#64 st2 m2 vkAlg_statusOk_5 hWf2 (vkAlgArenaExtends_trans hExt01 hExt2)
                (fun h => absurd h (by decide))
                (fun _ => vk_pr_inner_err (rem := remJ) hRm hOutCapLe (by omega)
                  (by unfold VkPrInnerHeap; exact fperm% s2))
            intro st2 t7 m2 hWf2 hExt2 hInT7 hT7Val hm2
            have hSpR := vkAlgNumArrayAt_split_elem (i := j.toNat) (by omega)
              (fperm% hm2 : (VkAlgNumArrayAt numsPtr remJ ⋆ _) m2)
            have hSpR' := vkAlgNumAt_to_slot_sep (fperm% hSpR :
              (VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * j.toNat)) _ ⋆ _) m2)
            obtain ⟨hInT62, hValT62⟩ := vkAlgNumInArena_extends hWf1 hWf2 hExt2 hInT6
          fsteps_nogrp; ftactic =>
            (try dsimp only); rw [hI6, hI7, vkAlg_bv64_mul32]
            apply vk_pr_call_add0_ret (hAdd := hAdd) (hInA := hInT62) (hInB := hInT7)
            · exact fperm% hSpR'
            · intro mF hmF
              exact ⟨vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) mF),
                vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 224#64) t7 ⋆ _) mF)⟩
            · intro st3 m3 hWf3 hExt3 hm3E
              exact hQ 5#64 st3 m3 vkAlg_statusOk_5 hWf3
                (vkAlgArenaExtends_trans (vkAlgArenaExtends_trans hExt01 hExt2) hExt3)
                (fun h => absurd h (by decide))
                (fun _ => vk_pr_split_err hRm hOutCapLe (by omega) (by omega) (fperm% hm3E))
            intro st3 nv m3 hWf3 hExt3 hInNv hNvVal hm3
          fsteps_nogrp; ftactic =>
            obtain ⟨hExt13, hRNLen, hRNIn, hmN⟩ := vk_pr_inner_add_pack hWfJ hWf3 hExt1 hExt2 hExt3
              hRemJLen (by omega) hRemJIn hInNv (fperm% hm3)
            have hNvEq := vk_pr_inner_add_eq hJGeSh hBIdx hWf hWfO hWf1 hExt01
              (vkAlgArenaExtends_trans hExtJ hExt1) hT5In hPbIn hT5Val hT6EqH.val hValT62
              hT7Val hNvVal
            exact ⟨st3, remJ.set j.toNat nv, hWf3, hExt13, hRNLen, hRNIn,
              vk_pr_inner_set_val hWfJ hWf3 (vkAlgArenaExtends_trans hExt1 hExt13) (by omega)
                hJLt (by omega) hRemJIn hRemJValH.val hNvEq, hmN⟩
        · ftactic =>
            have hJLtSh : ¬ (rlen.toNat - pb.coeffs.length ≤ j.toNat) := by rw [hShNat] at *; omega
            have hSpR := vkAlgNumArrayAt_split_elem (i := j.toNat) (by omega)
              (fperm% hm1Hide.val : (VkAlgNumArrayAt numsPtr remJ ⋆ _) m1)
            have hSpR' := vkAlgNumAt_to_slot_sep (fperm% hSpR :
              (VkAlgNumAt (numsPtr + BitVec.ofNat 64 (32 * j.toNat)) _ ⋆ _) m1)
            (try dsimp only); rw [hI6, vkAlg_bv64_mul32]
            apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
            refine ⟨t6, _, fperm% hSpR', fun mF hmF =>
              vkAlgNumAt_to_ro (fperm% hmF : (VkAlgNumAt (tmpPtr + 192#64) t6 ⋆ _) mF), ?_⟩
            intro m2 hm2
          fsteps_nogrp; ftactic =>
            obtain ⟨hRNLen, hRNIn, hmN⟩ := vk_pr_inner_copy_pack hWfJ hWf1 hExt1 hRemJLen
              (by omega) hRemJIn hInT6 (fperm% hm2)
            exact ⟨st1, remJ.set j.toNat { t6 with pad := 0 }, hWf1, vkAlgArenaExtends_refl st1,
              hRNLen, hRNIn, vk_pr_inner_set_val hWfJ hWf1 hExt1 (by omega) hJLt (by omega)
                hRemJIn hRemJValH.val (vk_pr_inner_copy_eq hJLtSh hT6EqH.val), hmN⟩
      · ftactic =>
          have hJFull := vk_pr_jfull_eq (by omega) (by omega) hJLe (by assumption)
          obtain ⟨oz1, oz2, hmZ⟩ := vk_pr_set_zero_stores
            (idx := rlen.toNat - 1) (by omega) hmJHide.val
          have hmZHide : VkAlgHide _ := ⟨hmZ⟩; clear hmZ hmJHide
          rw [vkAlg_bv64_mul32, hTopIdx]; apply vkAlg_wp_store64_imm oz1
        fsteps_nogrp; ftactic => rw [vkAlg_bv64_mul32, hTopIdx]; apply vkAlg_wp_store64_imm oz2
        fsteps_nogrp; ftactic =>
          have hJV :
              VkPrInnerVal st stO stJ pb bTop topN remO remJ rlen.toNat (rlen.toNat - 1) := by
            rw [← hJFull]; exact hRemJValH.val
          obtain ⟨hSLen, hSIn, hSId, hSZero⟩ := vk_pr_outer_jfull_post hBLenPos hRGeB hRLe
            hRemOLen hRemJLen hBTopPos hPbIn hRemJIn hRemZeroHiH.val hRemIdH.val hJV
          exact ⟨stJ, _, hWfJ, hExtJ, hSLen, hSIn, hSId, hSZero, hmZHide.val⟩
    · ftactic =>
        have hTop0 : topN.len = 0 := by
          have : (0 : BitVec 64).toNat = 0 := rfl
          have hM := Nat.mod_eq_of_lt (a := topN.len) (b := 2 ^ 64) hTopRo.2.1
          dsimp only [topN] at hM ⊢; omega
        exact ⟨stO, remO, hWfO, vkAlgArenaExtends_refl stO, hRemOLen, hRemOIn, hRemIdH.val,
          vk_pr_zeroHi_step (by omega) (by omega) hRemOIn hTop0 hRemZeroHiH.val, hmOHide.val⟩
  ftactic =>
    have hRLtB : rlen.toNat < pb.coeffs.length := by
      have hM := Nat.mod_eq_of_lt (a := pb.coeffs.length) (b := 2 ^ 64) (by omega); omega
    exact vk_pr_copy_out_tail_wp hCopy hRm hOutCapLe (by omega) hBLeA hRLe hRLtB hWfO hExtO
      hRemOLen hRemOIn hRemONorm hBLenPos hBLcNe hRemIdH.val hRemZeroHiH.val hmOHide.val hQ

#assert_std3 vkAlg_p1rem_split_slot
#assert_std3 vkAlg_p1rem_join_slot
#assert_std3 vkAlg_p1rem_to_words
#assert_std3 vkAlg_p1rem_open
#assert_std3 vkAlg_p1rem_trim_pack
#assert_std3 brep_vkalg_poly1_pseudo_rem_wp

end LeanQbe.T.Examples.BRep.Proofs
