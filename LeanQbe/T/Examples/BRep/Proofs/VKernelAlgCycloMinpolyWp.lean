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
import LeanQbe.T.Examples.BRep.Proofs.VKernelAlgCycloMath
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
# Stage V2 Cyclotomic Minpoly WP Proof (`VKernelAlgCycloMinpolyWp.lean`)

Arch-free FrameCalc V2.10 `Func.wp` proof for the top-level exact cyclotomic entry point:
1. `brep_vkalg_cyclotomic_cos_minpoly_wp` (`Q(cos 2pi/n)` minimal polynomial `Psi_n` +
   Sturm/sqrt isolating dyadic brackets for `cos(2pi/n)` and `sin(2pi/n)`).

All proofs are `<= std3` (`#assert_std3` on the public declaration, `0` ISA imports).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAlg
open LeanQbe.T.Examples.BRep.Spec

/-! ## 1. General & Scratch Partition Helpers -/

private theorem vk_cm_with_mem {Γ : Env} {Q : Post [i64]} {X : XPost} {e : Expr Val Cont [i64]}
    {m : Mem 64} {P : Mem 64 → Prop} (hP : P m)
    (hk : ∀ m' : Mem 64, P m' → wp Γ Q X e m') : wp Γ Q X e m :=
  hk m hP

private theorem vk_cm_arena_open {arenaPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgArenaAt arenaPtr st ⋆ R) m) :
    ∃ limbsPtr tmpPtr : BitVec 64,
      st.Wf ∧ (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, ⟨limbsPtr, tmpPtr, hP⟩, hR⟩ := sep_iff.mp hm
  have hm' : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m :=
    sep_iff.mpr ⟨mA, mR, hu, hdj, hP, hR⟩
  have hL : (VkAlgArenaLimbsAt arenaPtr limbsPtr tmpPtr st ⋆
      (VkAlgWordSlots tmpPtr (4 * 16) ⋆ R)) m := by
    unfold VkAlgArenaPrefixAt at hm'; exact fperm% hm'
  exact ⟨limbsPtr, tmpPtr, (vkAlgArenaLimbsAt_open hL).1, hm'⟩

private theorem vk_cm_arena_close {arenaPtr limbsPtr tmpPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ R) m) :
    (VkAlgArenaAt arenaPtr st ⋆ R) m := by
  obtain ⟨mA, mR, hu, hdj, hP, hR⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨mA, mR, hu, hdj, ⟨limbsPtr, tmpPtr, hP⟩, hR⟩

private theorem vk_cm_frame_slot_open {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆ R) m) :
    (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆ R) m := by
  unfold VkAlgCycloFrameSlot at hm; exact fperm% hm

private theorem vk_cm_frame_slot_close {outPtr outCPtr : BitVec 64} {outCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆ R) m) :
    (VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆ R) m := by
  unfold VkAlgCycloFrameSlot; exact fperm% hm

private theorem vk_cm_ws_split_off {base : BitVec 64} (off k n : Nat) (h : k ≤ n)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (8 * off)) n ⋆ R) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (8 * off)) k ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (8 * (off + k))) (n - k) ⋆ R) m := by
  have h1 := vkAlgWordSlots_split_sep (n := n) k h hm
  have hA : base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (8 * (off + k)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add]
  rw [hA] at h1; exact h1

private theorem vk_cm_ws_join_off {base : BitVec 64} (off k n : Nat) (h : k ≤ n)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (base + BitVec.ofNat 64 (8 * off)) k ⋆
     VkAlgWordSlots (base + BitVec.ofNat 64 (8 * (off + k))) (n - k) ⋆ R) m) :
    (VkAlgWordSlots (base + BitVec.ofNat 64 (8 * off)) n ⋆ R) m := by
  have hA : base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (8 * (off + k)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_add]
  rw [← hA] at hm; exact vkAlgWordSlots_join_sep (n := n) k h hm

/-! ## 2. Saved Divisor Table (`poly_nums[2951..3215]` + `div_meta[0..7]`) -/

private def VkCmOneDivAt (numsPtr : BitVec 64) (st : VkAlgArenaState)
    (k : Nat) (entry : Option (Nat × List VkAlgNumModel)) : Mem 64 → Prop :=
  let bufPtr := numsPtr + BitVec.ofNat 64 (32 * (2951 + k * 33))
  let metaPtr := numsPtr + BitVec.ofNat 64 (32 * (3240 + k))
  match entry with
  | none =>
    VkAlgWordSlots bufPtr (4 * 33) ⋆ VkAlgWordSlots metaPtr 4
  | some (dk, cs) =>
    fun m =>
      3 ≤ dk ∧ dk ≤ vkAlgMaxCycN ∧ cs.length ≤ 33 ∧
      (∀ c ∈ cs, VkAlgNumInArena st c) ∧
      ∃ wNeg wPad : BitVec 64,
        (VkAlgNumArrayAt bufPtr cs ⋆
         VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (33 - cs.length)) ⋆
         array64 metaPtr [BitVec.ofNat 64 dk, BitVec.ofNat 64 cs.length, wNeg, wPad]) m

private def VkCmDivsAt (numsPtr : BitVec 64) (st : VkAlgArenaState)
    (divs : List (Nat × List VkAlgNumModel)) : Nat → Nat → Mem 64 → Prop
  | _, 0 => emp
  | k, n + 1 => VkCmOneDivAt numsPtr st k (divs[k]?) ⋆ VkCmDivsAt numsPtr st divs (k + 1) n

private theorem vk_cm_oneDiv_to_words {numsPtr : BitVec 64} {st : VkAlgArenaState}
    {k : Nat} {e : Option (Nat × List VkAlgNumModel)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCmOneDivAt numsPtr st k e ⋆ R) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + k * 33))) (4 * 33) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + k))) 4 ⋆ R) m := by
  cases e with
  | none => unfold VkCmOneDivAt at hm; exact fperm% hm
  | some p =>
    rcases p with ⟨dk, cs⟩
    obtain ⟨mD, mR, hu, hdj, ⟨_, _, hLen, _, wN, wP, hD⟩, hR⟩ := sep_iff.mp hm
    have hAll : (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (2951 + k * 33))) cs ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + k * 33)) +
          BitVec.ofNat 64 (32 * cs.length)) (4 * (33 - cs.length)) ⋆
        array64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + k)))
          [BitVec.ofNat 64 dk, BitVec.ofNat 64 cs.length, wN, wP] ⋆ R) m :=
      fperm% (sep_iff.mpr ⟨mD, mR, hu, hdj, hD, hR⟩)
    have hW1 := vkAlgNumArrayAt_to_wordSlots_sep (R :=
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + k * 33)) +
          BitVec.ofNat 64 (32 * cs.length)) (4 * (33 - cs.length)) ⋆
        array64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + k)))
          [BitVec.ofNat 64 dk, BitVec.ofNat 64 cs.length, wN, wP] ⋆ R)
      (fperm% hAll)
    have hBuf := vkAlgWordSlots_join_sep (base := numsPtr + BitVec.ofNat 64 (32 * (2951 + k * 33)))
      (n := 4 * 33) (4 * cs.length) (by omega)
      (by
        rw [show 8 * (4 * cs.length) = 32 * cs.length by omega,
          show 4 * 33 - 4 * cs.length = 4 * (33 - cs.length) by omega]
        exact fperm% hW1)
    obtain ⟨mM, mRest, huM, hdjM, hArr, hRest⟩ := sep_iff.mp
      (fperm% hBuf : (array64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + k))) _ ⋆ _) m)
    have hMet : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + k))) 4 ⋆ _) m :=
      sep_iff.mpr ⟨mM, mRest, huM, hdjM, ⟨_, rfl, hArr⟩, hRest⟩
    exact fperm% hMet

private theorem vk_cm_divs_open_rec {numsPtr : BitVec 64} {st : VkAlgArenaState}
    (k n : Nat) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + k * 33))) (4 * (n * 33)) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + k))) (4 * n) ⋆ R) m) :
    (VkCmDivsAt numsPtr st [] k n ⋆ R) m := by
  induction n generalizing k R m with
  | zero =>
    simp only [Nat.zero_mul, Nat.mul_zero, vkAlgWordSlots_zero, emp_sep] at hm
    unfold VkCmDivsAt; rw [emp_sep]; exact hm
  | succ n ih =>
    have hB0 : 32 * (2951 + k * 33) = 8 * (4 * (2951 + k * 33)) := by omega
    have hB1 : 32 * (2951 + (k + 1) * 33) = 8 * (4 * (2951 + k * 33) + 4 * 33) := by omega
    have hM0 : 32 * (3240 + k) = 8 * (4 * (3240 + k)) := by omega
    have hM1 : 32 * (3240 + (k + 1)) = 8 * (4 * (3240 + k) + 4) := by omega
    rw [hB0, hM0] at hm
    have hSpB := vk_cm_ws_split_off (4 * (2951 + k * 33)) (4 * 33) (4 * ((n + 1) * 33))
      (by omega) (fperm% hm : (VkAlgWordSlots _ (4 * ((n + 1) * 33)) ⋆ _) m)
    have hSpM := vk_cm_ws_split_off (4 * (3240 + k)) 4 (4 * (n + 1))
      (by omega) (fperm% hSpB : (VkAlgWordSlots _ (4 * (n + 1)) ⋆ _) m)
    rw [← hB0, ← hB1, ← hM0, ← hM1,
      show 4 * ((n + 1) * 33) - 4 * 33 = 4 * (n * 33) by omega,
      show 4 * (n + 1) - 4 = 4 * n by omega] at hSpM
    have hTail := ih (k + 1) (fperm% hSpM :
      (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + (k + 1) * 33))) (4 * (n * 33)) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + (k + 1)))) (4 * n) ⋆ _) m)
    unfold VkCmDivsAt; simp only [List.getElem?_nil, VkCmOneDivAt]
    exact fperm% hTail

private theorem vk_cm_divs_close_rec {numsPtr : BitVec 64} {st : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} (k n : Nat) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkCmDivsAt numsPtr st divs k n ⋆ R) m) :
    (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + k * 33))) (4 * (n * 33)) ⋆
     VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + k))) (4 * n) ⋆ R) m := by
  induction n generalizing k R m with
  | zero =>
    unfold VkCmDivsAt at hm; rw [emp_sep] at hm
    simp only [Nat.zero_mul, Nat.mul_zero, vkAlgWordSlots_zero, emp_sep]; exact fperm% hm
  | succ n ih =>
    unfold VkCmDivsAt at hm
    have hHd := vk_cm_oneDiv_to_words (fperm% hm : (VkCmOneDivAt numsPtr st k _ ⋆ _) m)
    have hTl := ih (k + 1) (fperm% hHd : (VkCmDivsAt numsPtr st divs (k + 1) n ⋆ _) m)
    have hB0 : 32 * (2951 + k * 33) = 8 * (4 * (2951 + k * 33)) := by omega
    have hB1 : 32 * (2951 + (k + 1) * 33) = 8 * (4 * (2951 + k * 33) + 4 * 33) := by omega
    have hM0 : 32 * (3240 + k) = 8 * (4 * (3240 + k)) := by omega
    have hM1 : 32 * (3240 + (k + 1)) = 8 * (4 * (3240 + k) + 4) := by omega
    rw [hB0, hB1, hM0, hM1,
      show 4 * (n * 33) = 4 * ((n + 1) * 33) - 4 * 33 by omega,
      show 4 * n = 4 * (n + 1) - 4 by omega] at hTl
    have hJB := vk_cm_ws_join_off (4 * (2951 + k * 33)) (4 * 33) (4 * ((n + 1) * 33))
      (by omega) (fperm% hTl :
        (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * (2951 + k * 33)))) (4 * 33) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * (2951 + k * 33) + 4 * 33)))
           (4 * ((n + 1) * 33) - 4 * 33) ⋆ _) m)
    have hJM := vk_cm_ws_join_off (4 * (3240 + k)) 4 (4 * (n + 1))
      (by omega) (fperm% hJB :
        (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * (3240 + k)))) 4 ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * (3240 + k) + 4)))
           (4 * (n + 1) - 4) ⋆ _) m)
    rw [← hB0, ← hM0] at hJM; exact fperm% hJM

private theorem vk_cm_divs_extends {numsPtr : BitVec 64} {st1 st2 : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} (k n : Nat)
    (hwf1 : st1.Wf) (hwf2 : st2.Wf) (hext : st1.Extends st2)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCmDivsAt numsPtr st1 divs k n ⋆ R) m) :
    (VkCmDivsAt numsPtr st2 divs k n ⋆ R) m := by
  induction n generalizing k R m with
  | zero => exact hm
  | succ n ih =>
    unfold VkCmDivsAt at hm ⊢
    have hTl := ih (k + 1) (fperm% hm : (VkCmDivsAt numsPtr st1 divs (k + 1) n ⋆ _) m)
    cases hE : divs[k]? with
    | none =>
      rw [hE] at hTl; unfold VkCmOneDivAt at hTl ⊢; exact fperm% hTl
    | some p =>
      rcases p with ⟨dk, cs⟩; rw [hE] at hTl
      obtain ⟨m1, m2, hu, hdj, ⟨h3, h32, hL, hIn, wN, wP, hArr⟩, h2⟩ := sep_iff.mp
        (fperm% hTl : (VkCmOneDivAt numsPtr st1 k (some (dk, cs)) ⋆ _) m)
      have hUp : (VkCmOneDivAt numsPtr st2 k (some (dk, cs)) ⋆ _) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdj,
          ⟨h3, h32, hL, fun c hc => (vkAlgNumInArena_extends hwf1 hwf2 hext (hIn c hc)).1,
           wN, wP, hArr⟩, h2⟩
      exact fperm% hUp

private theorem vk_cm_divs_get_rec {numsPtr : BitVec 64} {st : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} (k n i : Nat)
    (hi1 : k ≤ i) (hi2 : i < k + n) (hiL : i < divs.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCmDivsAt numsPtr st divs k n ⋆ R) m) :
    let dk := (divs[i]'hiL).1
    let cs := (divs[i]'hiL).2
    3 ≤ dk ∧ dk ≤ vkAlgMaxCycN ∧ cs.length ≤ 33 ∧
    (∀ c ∈ cs, VkAlgNumInArena st c) ∧
    loadVal m i64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + i))) = some (BitVec.ofNat 64 dk) ∧
    loadVal m i64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + i)) + 8#64) =
      some (BitVec.ofNat 64 cs.length) ∧
    VkAlgNumRoArrayAt (numsPtr + BitVec.ofNat 64 (32 * (2951 + i * 33))) cs m := by
  induction n generalizing k R m with
  | zero => omega
  | succ n ih =>
    unfold VkCmDivsAt at hm
    by_cases hEq : i = k
    · subst hEq
      have hGet : divs[i]? = some (divs[i]'hiL) := List.getElem?_eq_getElem hiL
      rw [hGet] at hm
      obtain ⟨m1, m2, hu, hdj, ⟨h3, h32, hL, hIn, wN, wP, hInner⟩, h2⟩ := sep_iff.mp
        (fperm% hm : (VkCmOneDivAt numsPtr st i (some (divs[i]'hiL)) ⋆ _) m)
      have hAll : (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (2951 + i * 33)))
          (divs[i]'hiL).2 ⋆
          VkAlgWordSlots _ _ ⋆
          array64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + i)))
            [BitVec.ofNat 64 (divs[i]'hiL).1, BitVec.ofNat 64 (divs[i]'hiL).2.length, wN, wP] ⋆
          _) m := fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hInner, h2⟩)
      refine ⟨h3, h32, hL, hIn, ?_, ?_, ?_⟩
      · simpa using loadVal_array64 (i := 0) (by simp)
          (fperm% hAll : (array64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + i))) _ ⋆ _) m)
      · simpa using loadVal_array64 (i := 1) (by simp)
          (fperm% hAll : (array64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + i))) _ ⋆ _) m)
      · exact vkAlgNumArrayAt_to_ro (Nat.lt_of_le_of_lt hL (by decide))
          (fperm% hAll : (VkAlgNumArrayAt _ (divs[i]'hiL).2 ⋆ _) m)
    · exact ih (k + 1) (by omega) (by omega)
        (fperm% hm : (VkCmDivsAt numsPtr st divs (k + 1) n ⋆ _) m)

private theorem vk_cm_divs_push_carve {numsPtr : BitVec 64} {st : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} (k n : Nat)
    (h1 : k ≤ divs.length) (h2 : divs.length < k + n)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkCmDivsAt numsPtr st divs k n ⋆ R) m) :
    ∃ Rest : Mem 64 → Prop,
      (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + divs.length * 33))) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + divs.length))) 4 ⋆
       Rest ⋆ R) m ∧
      (∀ {st' : VkAlgArenaState} {F : Mem 64 → Prop} {m' : Mem 64},
        st.Wf → st'.Wf → st.Extends st' →
        (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + divs.length * 33))) (4 * 33) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + divs.length))) 4 ⋆
         Rest ⋆ F) m' →
        (VkCmDivsAt numsPtr st' divs k n ⋆ F) m') ∧
      (∀ {st' : VkAlgArenaState} {dk : Nat} {cs : List VkAlgNumModel} {wN wP : BitVec 64}
        {F : Mem 64 → Prop} {m' : Mem 64},
        st.Wf → st'.Wf → st.Extends st' →
        3 ≤ dk → dk ≤ vkAlgMaxCycN → cs.length ≤ 33 → (∀ c ∈ cs, VkAlgNumInArena st' c) →
        (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (2951 + divs.length * 33))) cs ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + divs.length * 33)) +
           BitVec.ofNat 64 (32 * cs.length)) (4 * (33 - cs.length)) ⋆
         array64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + divs.length)))
           [BitVec.ofNat 64 dk, BitVec.ofNat 64 cs.length, wN, wP] ⋆ Rest ⋆ F) m' →
        (VkCmDivsAt numsPtr st' (divs ++ [(dk, cs)]) k n ⋆ F) m') := by
  induction n generalizing k R m with
  | zero => omega
  | succ n ih =>
    unfold VkCmDivsAt at hm
    by_cases hEq : k = divs.length
    · subst hEq
      have hNone : divs[divs.length]? = none := List.getElem?_eq_none (by omega)
      rw [hNone] at hm
      refine ⟨VkCmDivsAt numsPtr st divs (divs.length + 1) n, ?_, ?_, ?_⟩
      · unfold VkCmOneDivAt at hm; exact fperm% hm
      · intro st' F m' hwf hwf' hext hm'
        unfold VkCmDivsAt; rw [hNone]; unfold VkCmOneDivAt
        have hTl := vk_cm_divs_extends (divs.length + 1) n hwf hwf' hext
          (fperm% hm' : (VkCmDivsAt numsPtr st divs (divs.length + 1) n ⋆ _) m')
        exact fperm% hTl
      · intro st' dk cs wN wP F m' hwf hwf' hext h3 h32 hL hIn hm'
        unfold VkCmDivsAt
        have hAt : (divs ++ [(dk, cs)])[divs.length]? = some (dk, cs) := by
          rw [List.getElem?_append_right (by omega), Nat.sub_self]; rfl
        rw [hAt]
        have hTl1 := vk_cm_divs_extends (divs.length + 1) n hwf hwf' hext
          (fperm% hm' : (VkCmDivsAt numsPtr st divs (divs.length + 1) n ⋆ _) m')
        have hEqTl : VkCmDivsAt numsPtr st' divs (divs.length + 1) n =
            VkCmDivsAt numsPtr st' (divs ++ [(dk, cs)]) (divs.length + 1) n := by
          have hGen : ∀ a b, divs.length + 1 ≤ a →
              VkCmDivsAt numsPtr st' divs a b =
              VkCmDivsAt numsPtr st' (divs ++ [(dk, cs)]) a b := by
            intro a b ha; induction b generalizing a with
            | zero => rfl
            | succ b ihb =>
              unfold VkCmDivsAt
              rw [List.getElem?_eq_none (by omega : divs.length ≤ a),
                List.getElem?_eq_none (by simp; omega : (divs ++ [(dk, cs)]).length ≤ a),
                ihb (a + 1) (by omega)]
          exact hGen (divs.length + 1) n (by omega)
        rw [hEqTl] at hTl1
        obtain ⟨mD, mRest, huD, hdjD, hD, hRest⟩ := sep_iff.mp
          (fperm% hTl1 : ((VkAlgNumArrayAt _ cs ⋆ VkAlgWordSlots _ _ ⋆ array64 _ _) ⋆ _) m')
        have hOne : (VkCmOneDivAt numsPtr st' divs.length (some (dk, cs)) ⋆ _) m' :=
          sep_iff.mpr ⟨mD, mRest, huD, hdjD, ⟨h3, h32, hL, hIn, wN, wP, hD⟩, hRest⟩
        exact fperm% hOne
    · obtain ⟨Rest, hOpen, hBack, hPush⟩ := ih (k + 1) (by omega) (by omega)
        (fperm% hm :
          (VkCmDivsAt numsPtr st divs (k + 1) n ⋆ (VkCmOneDivAt numsPtr st k (divs[k]?) ⋆ R)) m)
      refine ⟨VkCmOneDivAt numsPtr st k (divs[k]?) ⋆ Rest, fperm% hOpen, ?_, ?_⟩
      · intro st' F m' hwf hwf' hext hm'
        have h1 := hBack (F := VkCmOneDivAt numsPtr st k (divs[k]?) ⋆ F) hwf hwf' hext
          (fperm% hm')
        unfold VkCmDivsAt
        cases hK : divs[k]? with
        | none => rw [hK] at h1; unfold VkCmOneDivAt at h1 ⊢; exact fperm% h1
        | some p =>
          rcases p with ⟨dk0, cs0⟩; rw [hK] at h1
          obtain ⟨m1, m2, hu, hdj, ⟨h3, h32, hL, hIn, wN, wP, hArr⟩, h2⟩ := sep_iff.mp
            (fperm% h1 : (VkCmOneDivAt numsPtr st k (some (dk0, cs0)) ⋆ _) m')
          have hUp : (VkCmOneDivAt numsPtr st' k (some (dk0, cs0)) ⋆ _) m' :=
            sep_iff.mpr ⟨m1, m2, hu, hdj,
              ⟨h3, h32, hL, fun c hc => (vkAlgNumInArena_extends hwf hwf' hext (hIn c hc)).1,
               wN, wP, hArr⟩, h2⟩
          exact fperm% hUp
      · intro st' dk cs wN wP F m' hwf hwf' hext h3 h32 hL hIn hm'
        have h1 := hPush (F := VkCmOneDivAt numsPtr st k (divs[k]?) ⋆ F)
          hwf hwf' hext h3 h32 hL hIn (fperm% hm')
        unfold VkCmDivsAt
        have hKeq : (divs ++ [(dk, cs)])[k]? = divs[k]? :=
          List.getElem?_append_left (by omega)
        rw [hKeq]
        cases hK : divs[k]? with
        | none => rw [hK] at h1; unfold VkCmOneDivAt at h1 ⊢; exact fperm% h1
        | some p =>
          rcases p with ⟨dk0, cs0⟩; rw [hK] at h1
          obtain ⟨m1, m2, hu, hdj, ⟨h3', h32', hL', hIn', wN', wP', hArr'⟩, h2⟩ := sep_iff.mp
            (fperm% h1 : (VkCmOneDivAt numsPtr st k (some (dk0, cs0)) ⋆ _) m')
          have hUp : (VkCmOneDivAt numsPtr st' k (some (dk0, cs0)) ⋆ _) m' :=
            sep_iff.mpr ⟨m1, m2, hu, hdj,
              ⟨h3', h32', hL', fun c hc => (vkAlgNumInArena_extends hwf hwf' hext (hIn' c hc)).1,
               wN', wP', hArr'⟩, h2⟩
          exact fperm% hUp

/-! ## 3. Scratch Open/Close & Buffer Helpers -/

private def VkCmScrSplit (numsPtr polysPtr ratsPtr : BitVec 64)
    (st : VkAlgArenaState) (divs : List (Nat × List VkAlgNumModel)) : Mem 64 → Prop :=
  VkAlgWordSlots numsPtr (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 363) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2852)) (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2885)) (4 * 33) ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 27)) 4 ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 28)) 4 ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 29)) 4 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆
  VkCmDivsAt numsPtr st divs 0 8

private theorem vk_cm_scr_open {scrPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgScratchAt scrPtr ⋆ R) m) :
    ∃ (numsPtr polysPtr bivsPtr ratsPtr : BitVec 64) (nCap pCap bCap rCap : Nat)
      (RScr : Mem 64 → Prop),
      3584 ≤ nCap ∧ nCap ≤ vkAlgMaxCount ∧
      32 ≤ pCap ∧ pCap ≤ vkAlgMaxCount ∧
      8 ≤ bCap ∧ bCap ≤ vkAlgMaxCount ∧
      16 ≤ rCap ∧ rCap ≤ vkAlgMaxCount ∧
      (VkCmScrSplit numsPtr polysPtr ratsPtr st [] ⋆ RScr ⋆ R) m ∧
      (∀ mR, RScr mR →
        VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR) ∧
      (∀ (st' : VkAlgArenaState) (divs : List (Nat × List VkAlgNumModel))
        {F : Mem 64 → Prop} {m' : Mem 64},
        (VkCmScrSplit numsPtr polysPtr ratsPtr st' divs ⋆ RScr ⋆ F) m' →
        (VkAlgScratchAt scrPtr ⋆ F) m') := by
  obtain ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap,
    hn1, hn2, hp1, hp2, hb1, hb2, hr1, hr2, hOp⟩ := vkAlgScratchAt_open hm
  have hn0 : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * 0)) (4 * nCap) ⋆
      (array64 scrPtr
        [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
        , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
       VkAlgWordSlots polysPtr (4 * pCap) ⋆ VkAlgWordSlots bivsPtr (4 * bCap) ⋆
       VkAlgWordSlots ratsPtr (8 * rCap) ⋆ R)) m := by
    simp only [Nat.mul_zero, BitVec.add_zero]; exact fperm% hOp
  have hnA := vk_cm_ws_split_off 0 (4 * 33) (4 * nCap) (by omega) hn0
  have hnB := vk_cm_ws_split_off (4 * 33) (4 * 363) (4 * nCap - 4 * 33) (by omega)
    (fperm% hnA : (VkAlgWordSlots _ (4 * nCap - 4 * 33) ⋆ _) m)
  have hnC := vk_cm_ws_split_off (4 * 396) (4 * 2357) (4 * nCap - 4 * 396) (by omega)
    (by
      rw [show 4 * 33 + 4 * 363 = 4 * 396 by omega,
        show 4 * nCap - 4 * 33 - 4 * 363 = 4 * nCap - 4 * 396 by omega] at hnB
      exact fperm% hnB)
  have hnD := vk_cm_ws_split_off (4 * 2753) (4 * 99) (4 * nCap - 4 * 2753) (by omega)
    (by
      rw [show 4 * 396 + 4 * 2357 = 4 * 2753 by omega,
        show 4 * nCap - 4 * 396 - 4 * 2357 = 4 * nCap - 4 * 2753 by omega] at hnC
      exact fperm% hnC)
  have hnE := vk_cm_ws_split_off (4 * 2852) (4 * 33) (4 * nCap - 4 * 2852) (by omega)
    (by
      rw [show 4 * 2753 + 4 * 99 = 4 * 2852 by omega,
        show 4 * nCap - 4 * 2753 - 4 * 99 = 4 * nCap - 4 * 2852 by omega] at hnD
      exact fperm% hnD)
  have hnF := vk_cm_ws_split_off (4 * 2885) (4 * 33) (4 * nCap - 4 * 2885) (by omega)
    (by
      rw [show 4 * 2852 + 4 * 33 = 4 * 2885 by omega,
        show 4 * nCap - 4 * 2852 - 4 * 33 = 4 * nCap - 4 * 2885 by omega] at hnE
      exact fperm% hnE)
  have hnG := vk_cm_ws_split_off (4 * 2918) (4 * 33) (4 * nCap - 4 * 2918) (by omega)
    (by
      rw [show 4 * 2885 + 4 * 33 = 4 * 2918 by omega,
        show 4 * nCap - 4 * 2885 - 4 * 33 = 4 * nCap - 4 * 2918 by omega] at hnF
      exact fperm% hnF)
  have hnH := vk_cm_ws_split_off (4 * 2951) (4 * 264) (4 * nCap - 4 * 2951) (by omega)
    (by
      rw [show 4 * 2918 + 4 * 33 = 4 * 2951 by omega,
        show 4 * nCap - 4 * 2918 - 4 * 33 = 4 * nCap - 4 * 2951 by omega] at hnG
      exact fperm% hnG)
  have hnI := vk_cm_ws_split_off (4 * 3215) (4 * 25) (4 * nCap - 4 * 3215) (by omega)
    (by
      rw [show 4 * 2951 + 4 * 264 = 4 * 3215 by omega,
        show 4 * nCap - 4 * 2951 - 4 * 264 = 4 * nCap - 4 * 3215 by omega] at hnH
      exact fperm% hnH)
  have hnJ := vk_cm_ws_split_off (4 * 3240) (4 * 8) (4 * nCap - 4 * 3240) (by omega)
    (by
      rw [show 4 * 3215 + 4 * 25 = 4 * 3240 by omega,
        show 4 * nCap - 4 * 3215 - 4 * 25 = 4 * nCap - 4 * 3240 by omega] at hnI
      exact fperm% hnI)
  have hp0 : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * 0)) (4 * pCap) ⋆
      (array64 scrPtr
        [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
        , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * 0)) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 33))) (4 * 363) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 396))) (4 * 2357) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2753))) (4 * 99) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2852))) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2885))) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2918))) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2951))) (4 * 264) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3215))) (4 * 25) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3240))) (4 * 8) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3240 + 4 * 8)))
         (4 * nCap - 4 * 3240 - 4 * 8) ⋆
       VkAlgWordSlots bivsPtr (4 * bCap) ⋆ VkAlgWordSlots ratsPtr (8 * rCap) ⋆ R)) m := by
    rw [show polysPtr + BitVec.ofNat 64 (8 * 0) = polysPtr by simp]; exact fperm% hnJ
  have hpA := vk_cm_ws_split_off 0 (4 * 12) (4 * pCap) (by omega) hp0
  have hpB := vk_cm_ws_split_off (4 * 12) (4 * 12) (4 * pCap - 4 * 12) (by omega)
    (fperm% hpA : (VkAlgWordSlots _ (4 * pCap - 4 * 12) ⋆ _) m)
  have hpC := vk_cm_ws_split_off (4 * 24) (4 * 3) (4 * pCap - 4 * 24) (by omega)
    (by
      rw [show 4 * 12 + 4 * 12 = 4 * 24 by omega,
        show 4 * pCap - 4 * 12 - 4 * 12 = 4 * pCap - 4 * 24 by omega] at hpB
      exact fperm% hpB)
  have hpD := vk_cm_ws_split_off (4 * 27) 4 (4 * pCap - 4 * 27) (by omega)
    (by
      rw [show 4 * 24 + 4 * 3 = 4 * 27 by omega,
        show 4 * pCap - 4 * 24 - 4 * 3 = 4 * pCap - 4 * 27 by omega] at hpC
      exact fperm% hpC)
  have hpE := vk_cm_ws_split_off (4 * 28) 4 (4 * pCap - 4 * 28) (by omega)
    (by
      rw [show 4 * 27 + 4 = 4 * 28 by omega,
        show 4 * pCap - 4 * 27 - 4 = 4 * pCap - 4 * 28 by omega] at hpD
      exact fperm% hpD)
  have hpF := vk_cm_ws_split_off (4 * 29) 4 (4 * pCap - 4 * 29) (by omega)
    (by
      rw [show 4 * 28 + 4 = 4 * 29 by omega,
        show 4 * pCap - 4 * 28 - 4 = 4 * pCap - 4 * 29 by omega] at hpE
      exact fperm% hpE)
  have hr0 : (VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (8 * 0)) (8 * rCap) ⋆
      (array64 scrPtr
        [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
        , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * 0)) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 33))) (4 * 363) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 396))) (4 * 2357) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2753))) (4 * 99) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2852))) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2885))) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2918))) (4 * 33) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2951))) (4 * 264) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3215))) (4 * 25) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3240))) (4 * 8) ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3240 + 4 * 8)))
         (4 * nCap - 4 * 3240 - 4 * 8) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * 0)) (4 * 12) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 12))) (4 * 12) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 24))) (4 * 3) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 27))) 4 ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 28))) 4 ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 29))) 4 ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 29 + 4))) (4 * pCap - 4 * 29 - 4) ⋆
       VkAlgWordSlots bivsPtr (4 * bCap) ⋆ R)) m := by
    rw [show ratsPtr + BitVec.ofNat 64 (8 * 0) = ratsPtr by simp]; exact fperm% hpF
  have hrA := vk_cm_ws_split_off 0 16 (8 * rCap) (by omega) hr0
  have hrB := vk_cm_ws_split_off 16 16 (8 * rCap - 16) (by omega)
    (fperm% hrA : (VkAlgWordSlots _ (8 * rCap - 16) ⋆ _) m)
  have hrC := vk_cm_ws_split_off 32 48 (8 * rCap - 32) (by omega)
    (by
      rw [show 16 + 16 = 32 by omega, show 8 * rCap - 16 - 16 = 8 * rCap - 32 by omega] at hrB
      exact fperm% hrB)
  have hrD := vk_cm_ws_split_off 80 48 (8 * rCap - 80) (by omega)
    (by
      rw [show 32 + 48 = 80 by omega, show 8 * rCap - 32 - 48 = 8 * rCap - 80 by omega] at hrC
      exact fperm% hrC)
  have hDivs := vk_cm_divs_open_rec (numsPtr := numsPtr) (st := st) 0 8
    (by
      simp only [Nat.zero_mul, Nat.add_zero]
      exact fperm% hrD)
  let RScr : Mem 64 → Prop :=
    array64 scrPtr
      [ numsPtr, BitVec.ofNat 64 nCap, polysPtr, BitVec.ofNat 64 pCap
      , bivsPtr, BitVec.ofNat 64 bCap, ratsPtr, BitVec.ofNat 64 rCap ] ⋆
    VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 396))) (4 * 2357) ⋆
    VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 2918))) (4 * 33) ⋆
    VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3215))) (4 * 25) ⋆
    VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3240 + 4 * 8)))
      (4 * nCap - 4 * 3240 - 4 * 8) ⋆
    VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 12))) (4 * 12) ⋆
    VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 29 + 4))) (4 * pCap - 4 * 29 - 4) ⋆
    VkAlgWordSlots bivsPtr (4 * bCap) ⋆
    VkAlgWordSlots ratsPtr 16 ⋆
    VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (8 * 32)) 48 ⋆
    VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (8 * (80 + 48))) (8 * rCap - 80 - 48)
  refine ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, RScr,
    hn1, hn2, hp1, hp2, hb1, hb2, hr1, hr2, ?_, ?_, ?_⟩
  · unfold VkCmScrSplit RScr
    simp only [Nat.mul_zero, BitVec.add_zero] at hDivs
    exact fperm% hDivs
  · intro mR hmR
    exact vkAlgScratchHdr_to_ro hn1 hn2 hp1 hp2 hb1 hb2 hr1 hr2
      (fperm% hmR : (array64 scrPtr _ ⋆ _) mR)
  · intro st' divs F m' hm'
    unfold VkCmScrSplit RScr at hm'
    have hDC := vk_cm_divs_close_rec 0 8 (fperm% hm' : (VkCmDivsAt numsPtr st' divs 0 8 ⋆ _) m')
    simp only [Nat.zero_mul, Nat.add_zero] at hDC
    have hjJ := vk_cm_ws_join_off (4 * 3240) (4 * 8) (4 * nCap - 4 * 3240) (by omega)
      (fperm% hDC :
        (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3240))) (4 * 8) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (8 * (4 * 3240 + 4 * 8)))
           (4 * nCap - 4 * 3240 - 4 * 8) ⋆ _) m')
    have hjI := vk_cm_ws_join_off (4 * 3215) (4 * 25) (4 * nCap - 4 * 3215) (by omega)
      (by
        rw [show 4 * 3215 + 4 * 25 = 4 * 3240 by omega,
          show 4 * nCap - 4 * 3215 - 4 * 25 = 4 * nCap - 4 * 3240 by omega]
        exact fperm% hjJ)
    have hjH := vk_cm_ws_join_off (4 * 2951) (4 * 264) (4 * nCap - 4 * 2951) (by omega)
      (by
        rw [show 4 * 2951 + 4 * 264 = 4 * 3215 by omega,
          show 4 * nCap - 4 * 2951 - 4 * 264 = 4 * nCap - 4 * 3215 by omega]
        exact fperm% hjI)
    have hjG := vk_cm_ws_join_off (4 * 2918) (4 * 33) (4 * nCap - 4 * 2918) (by omega)
      (by
        rw [show 4 * 2918 + 4 * 33 = 4 * 2951 by omega,
          show 4 * nCap - 4 * 2918 - 4 * 33 = 4 * nCap - 4 * 2951 by omega]
        exact fperm% hjH)
    have hjF := vk_cm_ws_join_off (4 * 2885) (4 * 33) (4 * nCap - 4 * 2885) (by omega)
      (by
        rw [show 4 * 2885 + 4 * 33 = 4 * 2918 by omega,
          show 4 * nCap - 4 * 2885 - 4 * 33 = 4 * nCap - 4 * 2918 by omega]
        exact fperm% hjG)
    have hjE := vk_cm_ws_join_off (4 * 2852) (4 * 33) (4 * nCap - 4 * 2852) (by omega)
      (by
        rw [show 4 * 2852 + 4 * 33 = 4 * 2885 by omega,
          show 4 * nCap - 4 * 2852 - 4 * 33 = 4 * nCap - 4 * 2885 by omega]
        exact fperm% hjF)
    have hjD := vk_cm_ws_join_off (4 * 2753) (4 * 99) (4 * nCap - 4 * 2753) (by omega)
      (by
        rw [show 4 * 2753 + 4 * 99 = 4 * 2852 by omega,
          show 4 * nCap - 4 * 2753 - 4 * 99 = 4 * nCap - 4 * 2852 by omega]
        exact fperm% hjE)
    have hjC := vk_cm_ws_join_off (4 * 396) (4 * 2357) (4 * nCap - 4 * 396) (by omega)
      (by
        rw [show 4 * 396 + 4 * 2357 = 4 * 2753 by omega,
          show 4 * nCap - 4 * 396 - 4 * 2357 = 4 * nCap - 4 * 2753 by omega]
        exact fperm% hjD)
    have hjB := vk_cm_ws_join_off (4 * 33) (4 * 363) (4 * nCap - 4 * 33) (by omega)
      (by
        rw [show 4 * 33 + 4 * 363 = 4 * 396 by omega,
          show 4 * nCap - 4 * 33 - 4 * 363 = 4 * nCap - 4 * 396 by omega]
        exact fperm% hjC)
    have hjA := vk_cm_ws_join_off 0 (4 * 33) (4 * nCap) (by omega)
      (by simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero]; exact fperm% hjB)
    simp only [Nat.mul_zero, BitVec.add_zero] at hjA
    have hjpF := vk_cm_ws_join_off (4 * 29) 4 (4 * pCap - 4 * 29) (by omega)
      (fperm% hjA :
        (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 29))) 4 ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (8 * (4 * 29 + 4)))
           (4 * pCap - 4 * 29 - 4) ⋆ _) m')
    have hjpE := vk_cm_ws_join_off (4 * 28) 4 (4 * pCap - 4 * 28) (by omega)
      (by
        rw [show 4 * 28 + 4 = 4 * 29 by omega,
          show 4 * pCap - 4 * 28 - 4 = 4 * pCap - 4 * 29 by omega]
        exact fperm% hjpF)
    have hjpD := vk_cm_ws_join_off (4 * 27) 4 (4 * pCap - 4 * 27) (by omega)
      (by
        rw [show 4 * 27 + 4 = 4 * 28 by omega,
          show 4 * pCap - 4 * 27 - 4 = 4 * pCap - 4 * 28 by omega]
        exact fperm% hjpE)
    have hjpC := vk_cm_ws_join_off (4 * 24) (4 * 3) (4 * pCap - 4 * 24) (by omega)
      (by
        rw [show 4 * 24 + 4 * 3 = 4 * 27 by omega,
          show 4 * pCap - 4 * 24 - 4 * 3 = 4 * pCap - 4 * 27 by omega]
        exact fperm% hjpD)
    have hjpB := vk_cm_ws_join_off (4 * 12) (4 * 12) (4 * pCap - 4 * 12) (by omega)
      (by
        rw [show 4 * 12 + 4 * 12 = 4 * 24 by omega,
          show 4 * pCap - 4 * 12 - 4 * 12 = 4 * pCap - 4 * 24 by omega]
        exact fperm% hjpC)
    have hjpA := vk_cm_ws_join_off 0 (4 * 12) (4 * pCap) (by omega)
      (by simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero]; exact fperm% hjpB)
    simp only [Nat.mul_zero, BitVec.add_zero] at hjpA
    have hjrD := vk_cm_ws_join_off 80 48 (8 * rCap - 80) (by omega)
      (fperm% hjpA :
        (VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (8 * 80)) 48 ⋆
         VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (8 * (80 + 48))) (8 * rCap - 80 - 48) ⋆ _) m')
    have hjrC := vk_cm_ws_join_off 32 48 (8 * rCap - 32) (by omega)
      (by
        rw [show 32 + 48 = 80 by omega, show 8 * rCap - 32 - 48 = 8 * rCap - 80 by omega]
        exact fperm% hjrD)
    have hjrB := vk_cm_ws_join_off 16 16 (8 * rCap - 16) (by omega)
      (by
        rw [show 16 + 16 = 32 by omega, show 8 * rCap - 16 - 16 = 8 * rCap - 32 by omega]
        exact fperm% hjrC)
    have hjrA := vk_cm_ws_join_off 0 16 (8 * rCap) (by omega)
      (by simp only [Nat.zero_add, Nat.mul_zero, BitVec.add_zero]; exact fperm% hjrB)
    simp only [Nat.mul_zero, BitVec.add_zero] at hjrA
    exact fperm% (vkAlgScratchAt_close hn1 hn2 hp1 hp2 hb1 hb2 hr1 hr2 (fperm% hjrA))

private theorem vk_cm_scr_hdr_lds {scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {m : Mem 64}
    (h : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap m) :
    loadVal m i64 scrPtr = some numsPtr ∧
    loadVal m i64 (scrPtr + 8#64) = some (BitVec.ofNat 64 nCap) ∧
    loadVal m i64 (scrPtr + 16#64) = some polysPtr ∧
    loadVal m i64 (scrPtr + 24#64) = some (BitVec.ofNat 64 pCap) ∧
    loadVal m i64 (scrPtr + 56#64) = some (BitVec.ofNat 64 rCap) :=
  ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem vk_cm_poly1_init0_at {hdrPtr bufPtr : BitVec 64} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ VkAlgWordSlots bufPtr (4 * 33) ⋆ R) m) :
    let m1 := storeMem m i64 hdrPtr bufPtr
    let m2 := storeMem m1 i64 (hdrPtr + 16#64) 33#64
    let m3 := storeMem m2 i64 (hdrPtr + 8#64) 0#64
    storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 16#64) ∧
    storeOk m2 i64 (hdrPtr + 8#64) ∧
    (VkAlgPoly1BufAt hdrPtr bufPtr 33 st [] ⋆ R) m3 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp
    (fperm% hm : (VkAlgWordSlots hdrPtr 4 ⋆ (VkAlgWordSlots bufPtr (4 * 33) ⋆ R)) m)
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ (VkAlgWordSlots bufPtr (4 * 33) ⋆ R)) m :=
      sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 bufPtr (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o2, hm2⟩ := store_array64 33#64 (i := 2) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
    obtain ⟨o1, hm3⟩ := store_array64 0#64 (i := 1) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm3
    obtain ⟨mB, mRest, huB, hdjB, hB, hRest⟩ := sep_iff.mp
      (fperm% hm3 : ((array64 hdrPtr _ ⋆ VkAlgWordSlots bufPtr (4 * 33)) ⋆ R) _)
    refine ⟨o0, o2, o1, sep_iff.mpr ⟨mB, mRest, huB, hdjB, ?_, hRest⟩⟩
    refine ⟨by decide, by decide, fun _ h => by simp at h, fun h => by simp at h, w3, ?_⟩
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
      vkAlgNumArrayAt_nil, sep_emp]
    exact fperm% hB

private theorem vk_cm_poly1_buf_lds {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufAt hdrPtr bufPtr cap st cs ⋆ R) m) :
    cs.length ≤ cap ∧ cap ≤ vkAlgMaxPoly1Len ∧ (∀ c ∈ cs, VkAlgNumInArena st c) ∧
    (∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) ∧
    loadVal m i64 hdrPtr = some bufPtr ∧
    loadVal m i64 (hdrPtr + 8#64) = some (BitVec.ofNat 64 cs.length) ∧
    loadVal m i64 (hdrPtr + 16#64) = some (BitVec.ofNat 64 cap) ∧
    VkAlgNumRoArrayAt bufPtr cs m := by
  obtain ⟨mA, mR, hu, hdj, ⟨hLen, hCap, hIn, hNorm, pad, hInner⟩, hR⟩ := sep_iff.mp hm
  have hAll : (array64 hdrPtr [bufPtr, BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, pad] ⋆
      VkAlgNumArrayAt bufPtr cs ⋆ _ ⋆ R) m :=
    fperm% (sep_iff.mpr ⟨mA, mR, hu, hdj, hInner, hR⟩)
  refine ⟨hLen, hCap, hIn, hNorm,
    by simpa using loadVal_array64 (i := 0) (by simp) (fperm% hAll : (array64 hdrPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 1) (by simp) (fperm% hAll : (array64 hdrPtr _ ⋆ _) m),
    by simpa using loadVal_array64 (i := 2) (by simp) (fperm% hAll : (array64 hdrPtr _ ⋆ _) m),
    vkAlgNumArrayAt_to_ro (by unfold vkAlgMaxPoly1Len at hCap; omega)
      (fperm% hAll : (VkAlgNumArrayAt bufPtr cs ⋆ _) m)⟩

private theorem vk_cm_poly1_slot_open {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgPoly1BufSlot hdrPtr bufPtr cap ⋆ R) m) :
    cap ≤ vkAlgMaxPoly1Len ∧
    ∃ len pad : BitVec 64,
      (array64 hdrPtr [bufPtr, len, BitVec.ofNat 64 cap, pad] ⋆
       VkAlgWordSlots bufPtr (4 * cap) ⋆ R) m := by
  obtain ⟨mS, mR, hu, hdj, ⟨hCap, len, pad, hIn⟩, hR⟩ := sep_iff.mp hm
  exact ⟨hCap, len, pad, fperm% (sep_iff.mpr ⟨mS, mR, hu, hdj, hIn, hR⟩)⟩

private theorem vk_cm_poly1_slot_close_at {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    {st : VkAlgArenaState} {cs : List VkAlgNumModel} {len pad : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : cs.length ≤ cap) (hCap : cap ≤ vkAlgMaxPoly1Len)
    (hIn : ∀ c ∈ cs, VkAlgNumInArena st c)
    (hNorm : ∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len)
    (hm : (array64 hdrPtr [bufPtr, len, BitVec.ofNat 64 cap, pad] ⋆
      VkAlgNumArrayAt bufPtr cs ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length)) ⋆ R) m) :
    storeOk m i64 (hdrPtr + 8#64) ∧
    (VkAlgPoly1BufAt hdrPtr bufPtr cap st cs ⋆ R)
      (storeMem m i64 (hdrPtr + 8#64) (BitVec.ofNat 64 cs.length)) := by
  obtain ⟨okL, hm1⟩ := store_array64 (BitVec.ofNat 64 cs.length) (i := 1) (by simp)
    (fperm% hm : (array64 hdrPtr _ ⋆ _) m)
  simp only [List.set_cons_succ, List.set_cons_zero] at okL hm1
  obtain ⟨mP, mRest, hu, hdj, hP, hRest⟩ := sep_iff.mp
    (fperm% hm1 : ((array64 hdrPtr _ ⋆ VkAlgNumArrayAt bufPtr cs ⋆
      VkAlgWordSlots (bufPtr + BitVec.ofNat 64 (32 * cs.length)) (4 * (cap - cs.length))) ⋆ R) _)
  refine ⟨okL, sep_iff.mpr ⟨mP, mRest, hu, hdj, ⟨hLen, hCap, hIn, hNorm, pad, hP⟩, hRest⟩⟩

private theorem vk_cm_divp_to_words {hdrPtr : BitVec 64} {ws : List (BitVec 64)}
    (hLen : ws.length = 4)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 hdrPtr ws ⋆ R) m) :
    (VkAlgWordSlots hdrPtr 4 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hA, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨ws, hLen, hA⟩, h2⟩

private theorem vk_cm_divp_hdr_store {hdrPtr cPtr : BitVec 64} {len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots hdrPtr 4 ⋆ R) m) :
    ∃ pad : BitVec 64,
      let m1 := storeMem m i64 hdrPtr cPtr
      let m2 := storeMem m1 i64 (hdrPtr + 8#64) (BitVec.ofNat 64 len)
      let m3 := storeMem m2 i64 (hdrPtr + 16#64) 33#64
      storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 8#64) ∧
      storeOk m2 i64 (hdrPtr + 16#64) ∧
      (VkAlgWordSlots hdrPtr 4 ⋆ R) m1 ∧
      (array64 hdrPtr [cPtr, BitVec.ofNat 64 len, 33#64, pad] ⋆ R) m3 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp hm
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ R) m :=
      sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 cPtr (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o1, hm2⟩ := store_array64 (BitVec.ofNat 64 len) (i := 1) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm2
    obtain ⟨o2, hm3⟩ := store_array64 33#64 (i := 2) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm3
    exact ⟨w3, o0, o1, o2, vk_cm_divp_to_words (by simp) hm1, hm3⟩

private theorem vk_cm_divp_ro {hdrPtr cPtr : BitVec 64} {cs : List VkAlgNumModel} {pad : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hLen : cs.length ≤ 33)
    (hArrRo : VkAlgNumRoArrayAt cPtr cs m)
    (hm : (array64 hdrPtr [cPtr, BitVec.ofNat 64 cs.length, 33#64, pad] ⋆ R) m) :
    VkAlgPoly1RoAt hdrPtr ⟨cs, 33, pad.toNat⟩ m := by
  refine ⟨cPtr, hLen, by dsimp; decide, pad.isLt,
    by simpa using loadVal_array64 (i := 0) (by simp) hm,
    by simpa using loadVal_array64 (i := 1) (by simp) hm,
    by simpa using loadVal_array64 (i := 2) (by simp) hm, ?_, hArrRo⟩
  have h3 := loadVal_array64 (i := 3) (by simp) hm
  simpa [BitVec.ofNat_toNat] using h3

private theorem vk_cm_divp_init3 {hdrPtr cPtr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgWordSlots hdrPtr 4 ⋆ R) m) :
    let m1 := storeMem m i64 hdrPtr cPtr
    let m2 := storeMem m1 i64 (hdrPtr + 16#64) 33#64
    let m3 := storeMem m2 i64 (hdrPtr + 8#64) 0#64
    storeOk m i64 hdrPtr ∧ storeOk m1 i64 (hdrPtr + 16#64) ∧
    storeOk m2 i64 (hdrPtr + 8#64) ∧ (VkAlgWordSlots hdrPtr 4 ⋆ R) m3 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp hm
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 hdrPtr [w0, w1, w2, w3] ⋆ R) m :=
      sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 cPtr (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o2, hm2⟩ := store_array64 33#64 (i := 2) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o2 hm2
    obtain ⟨o1, hm3⟩ := store_array64 0#64 (i := 1) (by simp) hm2
    simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm3
    exact ⟨o0, o2, o1, vk_cm_divp_to_words (by simp) hm3⟩

private theorem vk_cm_meta_store2 {metaPtr : BitVec 64} {dk len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (VkAlgWordSlots metaPtr 4 ⋆ R) m) :
    ∃ wN wP : BitVec 64,
      let m1 := storeMem m i64 metaPtr (BitVec.ofNat 64 dk)
      let m2 := storeMem m1 i64 (metaPtr + 8#64) (BitVec.ofNat 64 len)
      storeOk m i64 metaPtr ∧ storeOk m1 i64 (metaPtr + 8#64) ∧
      (VkAlgWordSlots metaPtr 4 ⋆ R) m1 ∧
      (array64 metaPtr [BitVec.ofNat 64 dk, BitVec.ofNat 64 len, wN, wP] ⋆ R) m2 := by
  obtain ⟨mL, mR, hu, hdj, ⟨ws, hLen, hArr⟩, hR⟩ := sep_iff.mp hm
  match ws, hLen with
  | [w0, w1, w2, w3], _ =>
    have hm0 : (array64 metaPtr [w0, w1, w2, w3] ⋆ R) m :=
      sep_iff.mpr ⟨mL, mR, hu, hdj, hArr, hR⟩
    obtain ⟨o0, hm1⟩ := store_array64 (BitVec.ofNat 64 dk) (i := 0) (by simp) hm0
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at o0 hm1
    obtain ⟨o1, hm2⟩ := store_array64 (BitVec.ofNat 64 len) (i := 1) (by simp) hm1
    simp only [List.set_cons_succ, List.set_cons_zero] at o1 hm2
    exact ⟨w2, w3, o0, o1, vk_cm_divp_to_words (by simp) hm1, hm2⟩

private theorem vk_cm_copy_slot_split {dstPtr : BitVec 64} {cap j : Nat}
    (hj : j < cap) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgWordSlots (dstPtr + BitVec.ofNat 64 (32 * j)) (4 * (cap - j)) ⋆ R) m) :
    (VkAlgNumSlot (dstPtr + BitVec.ofNat 64 (32 * j)) ⋆
     VkAlgWordSlots (dstPtr + BitVec.ofNat 64 (32 * (j + 1))) (4 * (cap - (j + 1))) ⋆ R) m := by
  have h1 := vkAlgWordSlots_split_sep (n := 4 * (cap - j)) 4 (by omega) hm
  have hA : dstPtr + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (8 * 4) =
      dstPtr + BitVec.ofNat 64 (32 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hA, show 4 * (cap - j) - 4 = 4 * (cap - (j + 1)) by omega] at h1
  unfold VkAlgNumSlot; exact h1

private theorem vk_cm_copy_step_close {dstPtr : BitVec 64} {acc : List VkAlgNumModel}
    {x : VkAlgNumModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkAlgNumArrayAt dstPtr acc ⋆
      VkAlgNumAt (dstPtr + BitVec.ofNat 64 (32 * acc.length)) x ⋆ R) m) :
    (VkAlgNumArrayAt dstPtr (acc ++ [x]) ⋆ R) m :=
  vkAlgNumArrayAt_snoc hm

private theorem vk_cm_copy_in_arena {st : VkAlgArenaState} {acc : List VkAlgNumModel}
    {x : VkAlgNumModel} (h1 : ∀ c ∈ acc, VkAlgNumInArena st c) (h2 : VkAlgNumInArena st x) :
    ∀ c ∈ acc ++ [{ x with pad := 0 }], VkAlgNumInArena st c := by
  intro c hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with h | rfl
  · exact h1 c h
  · exact vkAlgNumInArena_zeroPad h2

private theorem vk_cm_bv_mul32 {base : BitVec 64} {j : BitVec 64} (hj : j.toNat < 2 ^ 58) :
    base + j * 32#64 = base + BitVec.ofNat 64 (32 * j.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl,
    vkAlg_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-! ## 4. Reusable Call & Loop Helpers -/

private theorem vk_cm_call_build_ret {Γ : Env}
    (hBuild : Γ.Has "brep_vkalg_build_cyclo_raw" brepVkAlgBuildCycloRawSpec)
    {arenaPtr limbsPtr tmpPtr curFPtr curFBufPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr :
      BitVec 64}
    {dBv : BitVec 64} {nCap pCap bCap rCap : Nat} {st : VkAlgArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hD1 : 3 ≤ dBv.toNat) (hD2 : dBv.toNat ≤ vkAlgMaxCycN)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufSlot curFPtr curFBufPtr 33 ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ R) m)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly1BufSlot curFPtr curFBufPtr 33 ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (cs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      cs.map (vkAlgNumVal st'.limbs) = vkAlgCycloRawPoly dBv.toNat →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆
       VkAlgPoly1BufAt curFPtr curFBufPtr 33 st' cs ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
       VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_vkalg_build_cyclo_raw"
      (Arg.var arenaPtr, Arg.var dBv, Arg.var curFPtr, Arg.var scrPtr, ()) fun rc =>
      Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1)) fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hBuild; dsimp only [vals, Arg.val, brepVkAlgBuildCycloRawSpec]
  refine ⟨limbsPtr, tmpPtr, curFBufPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, 33, st, R, hD1, hD2, by decide, hm, hSRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨cs, hRaw, hm'⟩ := h1Ok h1
        rw [h1]; exact hOk st' cs m' hWf' hExt' hRaw hm'

private theorem vk_cm_call_div_ret {Γ : Env}
    (hDiv : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec)
    {arenaPtr limbsPtr tmpPtr curFPtr divPPtr tmpQPtr tmpQBufPtr scrPtr numsPtr polysPtr bivsPtr
      ratsPtr : BitVec 64}
    {nCap pCap bCap rCap : Nat} {st : VkAlgArenaState}
    {pa pb : VkAlgPoly1Model} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]} {hc : _}
    (hInA : ∀ c ∈ pa.coeffs, VkAlgNumInArena st c)
    (hInB : ∀ c ∈ pb.coeffs, VkAlgNumInArena st c)
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 12 ⋆
      VkAlgPoly1BufSlot tmpQPtr tmpQBufPtr 33 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m)
    (hRo : ∀ mR, R mR →
      VkAlgPoly1RoAt curFPtr pa mR ∧ VkAlgPoly1RoAt divPPtr pb mR ∧
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hErr : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → rc ≠ 1#64 → st'.Wf → st.Extends st' →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufSlot tmpQPtr tmpQBufPtr 33 ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m' →
      Q (rc, ()) m')
    (hOk : ∀ (st' : VkAlgArenaState) (qCs : List VkAlgNumModel) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      vkAlgPoly1Eq (vkAlgPoly1Mul (qCs.map (vkAlgNumVal st'.limbs)) (pb.toIntList st.limbs))
        (pa.toIntList st.limbs) →
      (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 12 ⋆
       VkAlgPoly1BufAt tmpQPtr tmpQBufPtr 33 st' qCs ⋆ VkAlgWordSlots numsPtr (4 * 33) ⋆ R) m' →
      wp Γ Q X (kOk (1#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_vkalg_poly1_div_exact"
      (Arg.var arenaPtr, Arg.var curFPtr, Arg.var divPPtr, Arg.var tmpQPtr, Arg.var scrPtr, ())
      fun rc => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool hc) (Arg.var rc.fst) (Arg.imm 1))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.var rc.fst, ())) (kOk rc)) m := by
  apply wp_call_of_spec; apply hDiv; dsimp only [vals, Arg.val, brepVkAlgPoly1DivExactSpec]
  refine ⟨limbsPtr, tmpPtr, tmpQBufPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
    nCap, pCap, bCap, rCap, 33, st, pa, pb, R, hInA, hInB, hm, hRo, ?_⟩
  intro rc st' m' hRc hWf' hExt' h1Ok h1Err
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hNe : rc ≠ 1#64 := by assumption
        exact hErr rc st' m' hRc hNe hWf' hExt' (h1Err hNe)
    · ftactic =>
        have h1 : rc = 1#64 := by assumption
        obtain ⟨qCs, _, _, hMulEq, hm'⟩ := h1Ok h1
        rw [h1]; exact hOk st' qCs m' hWf' hExt' hMulEq hm'

/-- Shared loop heap invariant for `brep_vkalg_cyclotomic_cos_minpoly`. -/
private def VkCmLoopHeap (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr :
    BitVec 64) (outCap : Nat) (st : VkAlgArenaState)
    (curCs : List VkAlgNumModel) (divs : List (Nat × List VkAlgNumModel))
    (mR : Mem 64) : Mem 64 → Prop :=
  VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
  VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
  VkAlgWordSlots (outPtr + 32#64) 32 ⋆
  VkAlgWordSlots numsPtr (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 363) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
  VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27))
    (numsPtr + BitVec.ofNat 64 (32 * 2852)) 33 st curCs ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28))
    (numsPtr + BitVec.ofNat 64 (32 * 2885)) 33 ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 29)) 4 ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆
  VkCmDivsAt numsPtr st divs 0 8 ⋆ Eq mR

private theorem vk_cm_loop_heap_err {arenaPtr limbsPtr tmpPtr outPtr outCPtr scrPtr numsPtr
    polysPtr ratsPtr : BitVec 64} {outCap : Nat} {st : VkAlgArenaState}
    {curCs : List VkAlgNumModel} {divs : List (Nat × List VkAlgNumModel)}
    {mR m : Mem 64} {R RScr : Mem 64 → Prop} (hRm : (RScr ⋆ R) mR)
    (hCloseScr : ∀ (st' : VkAlgArenaState) (ds : List (Nat × List VkAlgNumModel))
      {F : Mem 64 → Prop} {m' : Mem 64},
      (VkCmScrSplit numsPtr polysPtr ratsPtr st' ds ⋆ RScr ⋆ F) m' →
      (VkAlgScratchAt scrPtr ⋆ F) m')
    (hm : VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
      outCap st curCs divs mR m) :
    (VkAlgArenaAt arenaPtr st ⋆ VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
     VkAlgScratchAt scrPtr ⋆ R) m := by
  unfold VkCmLoopHeap at hm
  have h1 := vkAlgPoly1BufAt_to_words (fperm% hm : (VkAlgPoly1BufAt _ _ 33 st curCs ⋆ _) m)
  have h2 := vkAlgPoly1BufSlot_to_words
    (fperm% h1 : (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28)) _ 33 ⋆ _) m)
  have h3 := vk_cm_frame_slot_close
    (fperm% h2 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots (outPtr + 32#64) 32 ⋆ _) m)
  have h4 := vk_cm_arena_close
    (fperm% h3 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ _) m)
  have h5 := vkAlg_sep_eq_to_pred hRm (fperm% h4 : (_ ⋆ Eq mR) m)
  have h6 : (VkCmScrSplit numsPtr polysPtr ratsPtr st divs ⋆ RScr ⋆
      (VkAlgArenaAt arenaPtr st ⋆ VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆ R)) m := by
    unfold VkCmScrSplit; exact fperm% h5
  exact fperm% (hCloseScr st divs h6)

private theorem vk_cm_loop_heap_err_curSlot {arenaPtr limbsPtr tmpPtr outPtr outCPtr scrPtr numsPtr
    polysPtr ratsPtr : BitVec 64} {outCap : Nat} {st : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)}
    {mR m : Mem 64} {R RScr : Mem 64 → Prop} (hRm : (RScr ⋆ R) mR)
    (hCloseScr : ∀ (st' : VkAlgArenaState) (ds : List (Nat × List VkAlgNumModel))
      {F : Mem 64 → Prop} {m' : Mem 64},
      (VkCmScrSplit numsPtr polysPtr ratsPtr st' ds ⋆ RScr ⋆ F) m' →
      (VkAlgScratchAt scrPtr ⋆ F) m')
    (hm : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkAlgWordSlots numsPtr (4 * 33) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 363) ⋆
      VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
      VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 27))
        (numsPtr + BitVec.ofNat 64 (32 * 2852)) 33 ⋆
      VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28))
        (numsPtr + BitVec.ofNat 64 (32 * 2885)) 33 ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 29)) 4 ⋆
      VkAlgWordSlots polysPtr (4 * 12) ⋆
      VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
      VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆
      VkCmDivsAt numsPtr st divs 0 8 ⋆ Eq mR) m) :
    (VkAlgArenaAt arenaPtr st ⋆ VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
     VkAlgScratchAt scrPtr ⋆ R) m := by
  have h1 := vkAlgPoly1BufSlot_to_words
    (fperm% hm : (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 ⋆ _) m)
  have h2 := vkAlgPoly1BufSlot_to_words
    (fperm% h1 : (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28)) _ 33 ⋆ _) m)
  have h3 := vk_cm_frame_slot_close
    (fperm% h2 : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆
      VkAlgWordSlots (outPtr + 32#64) 32 ⋆ _) m)
  have h4 := vk_cm_arena_close
    (fperm% h3 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆ _) m)
  have h5 := vkAlg_sep_eq_to_pred hRm (fperm% h4 : (_ ⋆ Eq mR) m)
  have h6 : (VkCmScrSplit numsPtr polysPtr ratsPtr st divs ⋆ RScr ⋆
      (VkAlgArenaAt arenaPtr st ⋆ VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆ R)) m := by
    unfold VkCmScrSplit; exact fperm% h5
  exact fperm% (hCloseScr st divs h6)

private theorem vk_cm_copy_poly1_loop_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {dstHdrPtr dstBufPtr srcHdrPtr srcBufPtr : BitVec 64} {dstCap srcCap : Nat}
    {st : VkAlgArenaState} {srcCs : List VkAlgNumModel} {lenOld padOld : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kNext : Expr Val Cont [i64]} {hc : _}
    (hFit : srcCs.length ≤ dstCap) (hDstCap : dstCap ≤ vkAlgMaxPoly1Len)
    (hm : (array64 dstHdrPtr [dstBufPtr, lenOld, BitVec.ofNat 64 dstCap, padOld] ⋆
      VkAlgWordSlots dstBufPtr (4 * dstCap) ⋆
      VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ R) m)
    (hCont : ∀ (dstCs : List VkAlgNumModel) (m' : Mem 64),
      dstCs.length = srcCs.length →
      dstCs.map (vkAlgNumVal st.limbs) = srcCs.map (vkAlgNumVal st.limbs) →
      (VkAlgPoly1BufAt dstHdrPtr dstBufPtr dstCap st dstCs ⋆
       VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ R) m' →
      wp Γ Q X kNext m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js =>
        Blocks.cons (fun j =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var srcHdrPtr) (Arg.imm 8)) fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun ldLen =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var j.fst) (Arg.var ldLen))
            fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.load i64 (Arg.var dstHdrPtr) fun ldDstC =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var j.fst) (Arg.imm 32)) fun p2 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldDstC) (Arg.var p2.fst)) fun p3 =>
             Expr.load i64 (Arg.var srcHdrPtr) fun ldSrcC =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var j.fst) (Arg.imm 32)) fun p4 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldSrcC) (Arg.var p4.fst)) fun p5 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var p3.fst, Arg.var p5.fst, ()) fun _ =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var j.fst) (Arg.imm 1)) fun j1 =>
             Expr.jump Js.fst (Arg.var j1.fst, ()))
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var srcHdrPtr) (Arg.imm 8)) fun p6 =>
             Expr.load i64 (Arg.var p6.fst) fun ldLen2 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var dstHdrPtr) (Arg.imm 8)) fun p7 =>
             Expr.store (Arg.var ldLen2) (Arg.var p7.fst) kNext)) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  have hCapMax : vkAlgMaxPoly1Len = 33 := rfl
  have hm0 : (array64 dstHdrPtr [dstBufPtr, lenOld, BitVec.ofNat 64 dstCap, padOld] ⋆
      VkAlgNumArrayAt dstBufPtr [] ⋆
      VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * 0)) (4 * (dstCap - 0)) ⋆
      VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ R) m := by
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, vkAlgNumArrayAt_nil]
    exact fperm% hm
  have hm0Hide : VkAlgHide _ := ⟨hm0⟩; clear hm hm0
  sym =>
  ftactic =>
    floop_inv
      (inv := fun (j, ()) ml =>
        ∃ acc : List VkAlgNumModel,
          acc.length = j.toNat ∧ j.toNat ≤ srcCs.length ∧
          (∀ c ∈ acc, VkAlgNumInArena st c) ∧
          (∀ (k : Nat) (hk : k < acc.length) (hks : k < srcCs.length),
            (acc[k]'hk).len = (srcCs[k]'hks).len) ∧
          VkAlgHide (acc.map (vkAlgNumVal st.limbs) =
            (srcCs.take j.toNat).map (vkAlgNumVal st.limbs)) ∧
          (array64 dstHdrPtr [dstBufPtr, lenOld, BitVec.ofNat 64 dstCap, padOld] ⋆
           VkAlgNumArrayAt dstBufPtr acc ⋆
           VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * j.toNat)) (4 * (dstCap - j.toNat)) ⋆
           VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ R) ml)
      (μ := fun (j, ()) => srcCs.length - j.toNat)
    · fjump
      exact ⟨[], rfl, Nat.zero_le _, fun _ h => by simp at h, fun _ h _ => by simp at h,
        ⟨rfl⟩, hm0Hide.val⟩
    rename_i ml ihJ acc hAccL hJLe hAccIn hAccLens hAccValH hmJ
    obtain ⟨_, _, hSrcIn, hSrcNorm, hLdSrcC, hLdSrcL, _, hSrcRo⟩ :=
      vk_cm_poly1_buf_lds
        (fperm% hmJ : (VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ _) ml)
    have hLdDstC : loadVal ml i64 dstHdrPtr = some dstBufPtr := by
      simpa using loadVal_array64 (i := 0) (by simp)
        (fperm% hmJ : (array64 dstHdrPtr _ ⋆ _) ml)
    have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdSrcL
  fsteps_nogrp
  · ftactic =>
      have hJLt : j.toNat < srcCs.length := by
        have hSL : (BitVec.ofNat 64 srcCs.length).toNat = srcCs.length :=
          vkAlg_bv64_ofNat_toNat (by omega)
        omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := by
        change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
      have hSp := vk_cm_copy_slot_split (cap := dstCap) (j := j.toNat) (by omega)
        (fperm% hmJHide.val :
          (VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * j.toNat)) _ ⋆ _) ml)
      have hSpHide : VkAlgHide _ := ⟨hSp⟩; clear hSp hmJHide
      apply vkAlg_wp_load64 hLdDstC
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdSrcC
    fsteps_nogrp; ftactic =>
      (try dsimp only)
      rw [show dstBufPtr + j * 32 = dstBufPtr + BitVec.ofNat 64 (32 * j.toNat) from
            vk_cm_bv_mul32 (by omega),
          show srcBufPtr + j * 32 = srcBufPtr + BitVec.ofNat 64 (32 * j.toNat) from
            vk_cm_bv_mul32 (by omega)]
      apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
      refine ⟨srcCs[j.toNat]'hJLt, _, fperm% hSpHide.val, fun mF hmF => ?_, ?_⟩
      · have hRoF := (vk_cm_poly1_buf_lds
          (fperm% hmF : (VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ _) mF)).2.2.2.2.2.2.2
        exact hRoF.2 j.toNat hJLt
      intro m1 hm1; clear hSpHide
      have hSnoc : (VkAlgNumArrayAt dstBufPtr (acc ++ [{ srcCs[j.toNat]'hJLt with pad := 0 }]) ⋆
          array64 dstHdrPtr [dstBufPtr, lenOld, BitVec.ofNat 64 dstCap, padOld] ⋆
          VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * (j.toNat + 1)))
            (4 * (dstCap - (j.toNat + 1))) ⋆
          VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ R) m1 := by
        have hS := vk_cm_copy_step_close (R :=
            array64 dstHdrPtr [dstBufPtr, lenOld, BitVec.ofNat 64 dstCap, padOld] ⋆
            VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * (j.toNat + 1)))
              (4 * (dstCap - (j.toNat + 1))) ⋆
            VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ R)
          (by rw [hAccL]; exact fperm% hm1)
        exact fperm% hS
      have hSnocHide : VkAlgHide _ := ⟨hSnoc⟩; clear hm1 hSnoc
    fsteps_nogrp
    · ftactic => rw [hJ1]; omega
    · ftactic =>
        refine ⟨acc ++ [{ srcCs[j.toNat]'hJLt with pad := 0 }],
          by rw [hJ1]; simp [hAccL],
          by rw [hJ1]; omega,
          vk_cm_copy_in_arena hAccIn (hSrcIn _ (List.getElem_mem hJLt)), ?_, ?_, ?_⟩
        · intro k hk hks
          by_cases hkl : k < acc.length
          · rw [List.getElem_append_left hkl]; exact hAccLens k hkl hks
          · have hke : k = acc.length := by simp at hk; omega
            subst hke
            have hGet : (acc ++ [{ srcCs[j.toNat]'hJLt with pad := 0 }])[acc.length] =
                { srcCs[j.toNat]'hJLt with pad := 0 } := by simp
            rw [hGet]; dsimp only
            have hIdx : srcCs[j.toNat]'hJLt = srcCs[acc.length]'hks := by
              congr 1; exact hAccL.symm
            rw [hIdx]
        · exact ⟨by
            rw [hJ1, List.take_add_one, List.getElem?_eq_getElem hJLt, Option.toList_some,
              List.map_append, List.map_append, List.map_singleton, List.map_singleton,
              hAccValH.val, vkAlgNumVal_zeroPad]⟩
        · rw [hJ1]; exact fperm% hSnocHide.val
  · ftactic =>
      have hJEq : j.toNat = srcCs.length := by
        have hSL : (BitVec.ofNat 64 srcCs.length).toNat = srcCs.length :=
          vkAlg_bv64_ofNat_toNat (by omega)
        omega
      have hNormAcc : ∀ h : 0 < acc.length, 0 < (acc[acc.length - 1]'(by omega)).len := fun h => by
        have h1 := hAccLens (acc.length - 1) (by omega) (by omega)
        have h2 : srcCs[acc.length - 1]'(by omega) = srcCs[srcCs.length - 1]'(by omega) := by
          congr 1; omega
        rw [h1, h2]; exact hSrcNorm (by omega)
      have hmReady : (array64 dstHdrPtr [dstBufPtr, lenOld, BitVec.ofNat 64 dstCap, padOld] ⋆
          VkAlgNumArrayAt dstBufPtr acc ⋆
          VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * acc.length))
            (4 * (dstCap - acc.length)) ⋆
          VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ R) ml := by
        rw [hAccL]; exact fperm% hmJHide.val
      obtain ⟨okL, hmCls⟩ := vk_cm_poly1_slot_close_at (by omega) hDstCap hAccIn hNormAcc
        (fperm% hmReady : (array64 dstHdrPtr [dstBufPtr, lenOld, BitVec.ofNat 64 dstCap, padOld] ⋆
          VkAlgNumArrayAt dstBufPtr acc ⋆
          VkAlgWordSlots (dstBufPtr + BitVec.ofNat 64 (32 * acc.length))
            (4 * (dstCap - acc.length)) ⋆
          (VkAlgPoly1BufAt srcHdrPtr srcBufPtr srcCap st srcCs ⋆ R)) ml)
      rw [hAccL, hJEq] at hmCls
      clear hmReady hmJHide
      apply vkAlg_wp_load64 hLdSrcL
    fsteps_nogrp; ftactic => apply vkAlg_wp_store64 okL
    fsteps_nogrp; ftactic =>
      exact hCont acc _ (by omega)
        (by have hv := hAccValH.val; rw [hJEq, List.take_length] at hv; exact hv) (fperm% hmCls)

private theorem vk_cm_copy_to_div_loop_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    {scrPtr numsPtr polysPtr bivsPtr ratsPtr curFPtr curFBufPtr : BitVec 64}
    {nCap pCap bCap rCap nDivs : Nat} {st : VkAlgArenaState} {curCs : List VkAlgNumModel}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {kNext : Expr Val Cont [i64]} {hc : _}
    (hNDivs : nDivs < 8)
    (hSRo : ∀ mR, R mR →
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hm : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + nDivs * 33))) (4 * 33) ⋆
      VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ R) m)
    (hCont : ∀ (dstCs : List VkAlgNumModel) (m' : Mem 64),
      dstCs.length = curCs.length → (∀ c ∈ dstCs, VkAlgNumInArena st c) →
      dstCs.map (vkAlgNumVal st.limbs) = curCs.map (vkAlgNumVal st.limbs) →
      (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (2951 + nDivs * 33))) dstCs ⋆
       VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + nDivs * 33)) +
         BitVec.ofNat 64 (32 * dstCs.length)) (4 * (33 - dstCs.length)) ⋆
       VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ R) m' →
      wp Γ Q X kNext m') :
    let dstOffBv : BitVec 64 := 2951#64 + BitVec.ofNat 64 nDivs * 33#64
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js =>
        Blocks.cons (fun j =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var curFPtr) (Arg.imm 8)) fun p1 =>
          Expr.load i64 (Arg.var p1.fst) fun ldLen =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc) (Arg.var j.fst) (Arg.var ldLen))
            fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.load i64 (Arg.var scrPtr) fun ldNums =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var dstOffBv) (Arg.var j.fst)) fun p2 =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var p2.fst) (Arg.imm 32)) fun p3 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldNums) (Arg.var p3.fst)) fun p4 =>
             Expr.load i64 (Arg.var curFPtr) fun ldCurC =>
             Expr.let_ (op2 (OpCode.mul i64) (Arg.var j.fst) (Arg.imm 32)) fun p5 =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var ldCurC) (Arg.var p5.fst)) fun p6 =>
             Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
               (Arg.var p4.fst, Arg.var p6.fst, ()) fun _ =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var j.fst) (Arg.imm 1)) fun j1 =>
             Expr.jump Js.fst (Arg.var j1.fst, ()))
            kNext) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m := by
  let dstBase := numsPtr + BitVec.ofNat 64 (32 * (2951 + nDivs * 33))
  have hDstOff : (2951#64 + BitVec.ofNat 64 nDivs * 33#64).toNat = 2951 + nDivs * 33 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, vkAlg_bv64_ofNat_toNat (by omega),
      vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (show nDivs * 33 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have hm0 : (VkAlgNumArrayAt dstBase [] ⋆
      VkAlgWordSlots (dstBase + BitVec.ofNat 64 (32 * 0)) (4 * (33 - 0)) ⋆
      VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ R) m := by
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, vkAlgNumArrayAt_nil]
    exact fperm% hm
  have hm0Hide : VkAlgHide _ := ⟨hm0⟩; clear hm hm0
  dsimp only
  sym =>
  ftactic =>
    floop_inv
      (inv := fun (j, ()) ml =>
        ∃ acc : List VkAlgNumModel,
          acc.length = j.toNat ∧ j.toNat ≤ curCs.length ∧
          (∀ c ∈ acc, VkAlgNumInArena st c) ∧
          VkAlgHide (acc.map (vkAlgNumVal st.limbs) =
            (curCs.take j.toNat).map (vkAlgNumVal st.limbs)) ∧
          (VkAlgNumArrayAt dstBase acc ⋆
           VkAlgWordSlots (dstBase + BitVec.ofNat 64 (32 * j.toNat)) (4 * (33 - j.toNat)) ⋆
           VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ R) ml)
      (μ := fun (j, ()) => curCs.length - j.toNat)
    · fjump; exact ⟨[], rfl, Nat.zero_le _, fun _ h => by simp at h, ⟨rfl⟩, hm0Hide.val⟩
    rename_i ml ihJ acc hAccL hJLe hAccIn hAccValH hmJ
    obtain ⟨hCurLe, _, hCurIn, _, hLdCurC, hLdCurL, _, _⟩ :=
      vk_cm_poly1_buf_lds (fperm% hmJ : (VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ _) ml)
    have hLdNums : loadVal ml i64 scrPtr = some numsPtr := by
      obtain ⟨m1, m2, hu, hdj, _, hR2⟩ := sep_iff.mp
        (fperm% hmJ : ((VkAlgNumArrayAt dstBase acc ⋆
          VkAlgWordSlots (dstBase + BitVec.ofNat 64 (32 * j.toNat)) (4 * (33 - j.toNat)) ⋆
          VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs) ⋆ R) ml)
      exact (vk_cm_scr_hdr_lds (vkAlgScratchHdrRoAt_lift
        (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩ : (Eq m1 ⋆ Eq m2) ml) (hSRo m2 hR2))).1
    have hmJHide : VkAlgHide _ := ⟨hmJ⟩; clear hmJ
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCurL
  fsteps_nogrp
  · ftactic =>
      have hJLt : j.toNat < curCs.length := by
        have hCL : (BitVec.ofNat 64 curCs.length).toNat = curCs.length :=
          vkAlg_bv64_ofNat_toNat (by omega)
        omega
      have hJ1 : (j + 1).toNat = j.toNat + 1 := by
        change (j + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
      have hSp := vk_cm_copy_slot_split (cap := 33) (j := j.toNat) (by omega)
        (fperm% hmJHide.val :
          (VkAlgWordSlots (dstBase + BitVec.ofNat 64 (32 * j.toNat)) _ ⋆ _) ml)
      have hSpHide : VkAlgHide _ := ⟨hSp⟩; clear hSp hmJHide
      apply vkAlg_wp_load64 hLdNums
    fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCurC
    fsteps_nogrp; ftactic =>
      (try dsimp only)
      have hDstAddr : numsPtr + ((2951#64 + BitVec.ofNat 64 nDivs * 33#64) + j) * 32 =
          dstBase + BitVec.ofNat 64 (32 * j.toNat) := by
        dsimp only [dstBase]; rw [BitVec.add_assoc numsPtr]; apply congrArg (numsPtr + ·)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, BitVec.toNat_add, hDstOff,
          show (32 : BitVec 64).toNat = 32 from rfl,
          BitVec.toNat_add, vkAlg_bv64_ofNat_toNat (by omega), vkAlg_bv64_ofNat_toNat (by omega),
          Nat.mod_eq_of_lt (show 2951 + nDivs * 33 + j.toNat < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hDstAddr,
          show curFBufPtr + j * 32 = curFBufPtr + BitVec.ofNat 64 (32 * j.toNat) from
            vk_cm_bv_mul32 (by omega)]
      apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val, brepVkAlgCopyNumSpec]
      refine ⟨curCs[j.toNat]'hJLt, _, fperm% hSpHide.val, fun mF hmF => ?_, ?_⟩
      · have hRoF := (vk_cm_poly1_buf_lds
          (fperm% hmF : (VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ _) mF)).2.2.2.2.2.2.2
        exact hRoF.2 j.toNat hJLt
      intro m1 hm1; clear hSpHide
      have hSnoc : (VkAlgNumArrayAt dstBase (acc ++ [{ curCs[j.toNat]'hJLt with pad := 0 }]) ⋆
          VkAlgWordSlots (dstBase + BitVec.ofNat 64 (32 * (j.toNat + 1)))
            (4 * (33 - (j.toNat + 1))) ⋆
          VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ R) m1 := by
        have hS := vk_cm_copy_step_close (R :=
            VkAlgWordSlots (dstBase + BitVec.ofNat 64 (32 * (j.toNat + 1)))
              (4 * (33 - (j.toNat + 1))) ⋆
            VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ R)
          (by rw [hAccL]; exact fperm% hm1)
        exact fperm% hS
      have hSnocHide : VkAlgHide _ := ⟨hSnoc⟩; clear hm1 hSnoc
    fsteps_nogrp
    · ftactic => rw [hJ1]; omega
    · ftactic =>
        refine ⟨acc ++ [{ curCs[j.toNat]'hJLt with pad := 0 }], by rw [hJ1]; simp [hAccL],
          by rw [hJ1]; omega, vk_cm_copy_in_arena hAccIn (hCurIn _ (List.getElem_mem hJLt)),
          ⟨by rw [hJ1, List.take_add_one, List.getElem?_eq_getElem hJLt, Option.toList_some,
            List.map_append, List.map_append, List.map_singleton, List.map_singleton,
            hAccValH.val, vkAlgNumVal_zeroPad]⟩, ?_⟩
        rw [hJ1]; exact fperm% hSnocHide.val
  · ftactic =>
      have hJEq : j.toNat = curCs.length := by
        have hCL : (BitVec.ofNat 64 curCs.length).toNat = curCs.length :=
          vkAlg_bv64_ofNat_toNat (by omega)
        omega
      have hmFin : (VkAlgNumArrayAt dstBase acc ⋆
          VkAlgWordSlots (dstBase + BitVec.ofNat 64 (32 * acc.length)) (4 * (33 - acc.length)) ⋆
          VkAlgPoly1BufAt curFPtr curFBufPtr 33 st curCs ⋆ R) ml := by
        rw [hAccL]; exact fperm% hmJHide.val
      exact hCont acc ml (by omega) hAccIn
        (by have hv := hAccValH.val; rw [hJEq, List.take_length] at hv; exact hv) hmFin

private theorem vk_cm_bracket_tail_wp {Γ : Env}
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hBrk : Γ.Has "brep_vkalg_cyclo_bracket_frame" brepVkAlgCycloBracketFrameSpec)
    {arenaPtr limbsPtr tmpPtr outPtr outCPtr scrPtr numsPtr polysPtr bivsPtr ratsPtr : BitVec 64}
    {nCap pCap bCap rCap outCap : Nat} {st stL : VkAlgArenaState}
    {curCs : List VkAlgNumModel} {divs : List (Nat × List VkAlgNumModel)}
    {mR mL : Mem 64} {R RScr : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {hc1 hc2 : _}
    (hRm : (RScr ⋆ R) mR)
    (hSRo : VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR)
    (hCloseScr : ∀ (st' : VkAlgArenaState) (ds : List (Nat × List VkAlgNumModel))
      {F : Mem 64 → Prop} {m' : Mem 64},
      (VkCmScrSplit numsPtr polysPtr ratsPtr st' ds ⋆ RScr ⋆ F) m' →
      (VkAlgScratchAt scrPtr ⋆ F) m')
    (hWfL : stL.Wf) (hExtL : st.Extends stL)
    {nNat : Nat} (hN1 : 3 ≤ nNat) (hN2 : nNat ≤ 32)
    (hCurMin : curCs.map (vkAlgNumVal stL.limbs) = vkAlgCycloMinPoly nNat)
    (hQ : ∀ (rc : BitVec 64) (st' : VkAlgArenaState) (m' : Mem 64),
      vkAlgStatusOk rc → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∃ psi cLo cHi sLo sHi,
        3 ≤ nNat ∧ nNat ≤ vkAlgMaxCycN ∧
        vkAlgCycloCosFrameOk nNat (psi.map (vkAlgNumVal st'.limbs))
          (cLo.toRat st'.limbs) (cHi.toRat st'.limbs)
          (sLo.toRat st'.limbs) (sHi.toRat st'.limbs) ∧
        (VkAlgArenaAt arenaPtr st' ⋆
         VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo cHi sLo sHi ⋆
         VkAlgScratchAt scrPtr ⋆ R) m') →
      (rc ≠ 1#64 →
        (VkAlgArenaAt arenaPtr st' ⋆ VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆
         VkAlgScratchAt scrPtr ⋆ R) m') →
      Q (rc, ()) m')
    (hmL : VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
      outCap stL curCs divs mR mL) :
    let curFPtr := polysPtr + BitVec.ofNat 64 (32 * 27)
    wp Γ Q X
      (Expr.let_ (op2 (OpCode.add i64) (Arg.var curFPtr) (Arg.imm 8)) fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ldCL =>
       Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 16)) fun p2 =>
       Expr.load i64 (Arg.var p2.fst) fun ldOC =>
       Expr.let_ (op2 (OpCode.cmp CmpOp.ugt i64 Ty.bool hc1) (Arg.var ldCL) (Arg.var ldOC))
         fun c1 =>
       Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 5, ()))
         (Expr.group (sig := [[i64]]) (fun Js =>
           Blocks.cons (fun j =>
             Expr.let_ (op2 (OpCode.add i64) (Arg.var curFPtr) (Arg.imm 8)) fun p3 =>
             Expr.load i64 (Arg.var p3.fst) fun ldLen =>
             Expr.let_ (op2 (OpCode.cmp CmpOp.ult i64 Ty.bool hc2) (Arg.var j.fst) (Arg.var ldLen))
               fun c2 =>
             Expr.jnz (Arg.var c2.fst)
               (Expr.load i64 (Arg.var outPtr) fun ldOutC =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.var j.fst) (Arg.imm 32)) fun p4 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var ldOutC) (Arg.var p4.fst)) fun p5 =>
                Expr.load i64 (Arg.var curFPtr) fun ldCurC =>
                Expr.let_ (op2 (OpCode.mul i64) (Arg.var j.fst) (Arg.imm 32)) fun p6 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var ldCurC) (Arg.var p6.fst)) fun p7 =>
                Expr.call (as := [i64, i64]) (bs := [i64]) "brep_vkalg_copy_num"
                  (Arg.var p5.fst, Arg.var p7.fst, ()) fun _ =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var j.fst) (Arg.imm 1)) fun j1 =>
                Expr.jump Js.fst (Arg.var j1.fst, ()))
               (Expr.let_ (op2 (OpCode.add i64) (Arg.var curFPtr) (Arg.imm 8)) fun p8 =>
                Expr.load i64 (Arg.var p8.fst) fun ldLen2 =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var outPtr) (Arg.imm 8)) fun p9 =>
                Expr.store (Arg.var ldLen2) (Arg.var p9.fst)
                  (Expr.call (as := [i64, i64, i64]) (bs := [i64])
                    "brep_vkalg_cyclo_bracket_frame"
                    (Arg.var arenaPtr, Arg.var outPtr, Arg.var scrPtr, ()) fun rc =>
                    Expr.ret (Arg.var rc.fst, ())))) Blocks.nil)
           fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) mL := by
  have hmLU := hmL; unfold VkCmLoopHeap at hmLU
  obtain ⟨hCurLe, _, _, _, _, hLdCurL, _, _⟩ :=
    vk_cm_poly1_buf_lds (fperm% hmLU :
      (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 stL curCs ⋆ _) mL)
  obtain ⟨hOutCap, lenO, padO, hmOutOp⟩ :=
    vk_cm_poly1_slot_open (fperm% hmLU : (VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ _) mL)
  have hLdOutCap : loadVal mL i64 (outPtr + 16#64) = some (BitVec.ofNat 64 outCap) := by
    simpa using loadVal_array64 (i := 2) (by simp) (fperm% hmOutOp : (array64 outPtr _ ⋆ _) mL)
  have hRet5 : Q (5#64, ()) mL := hQ 5#64 stL mL vkAlg_statusOk_5 hWfL hExtL
    (fun h => absurd h (by decide)) (fun _ => vk_cm_loop_heap_err hRm hCloseScr hmL)
  have hmOutHide : VkAlgHide _ := ⟨hmOutOp⟩; clear hmL hmLU hmOutOp
  dsimp only
  sym =>
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCurL
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdOutCap
  fsteps_nogrp
  · ftactic => exact hRet5
  ftactic =>
    have hFit : curCs.length ≤ outCap := by
      have h1 : (BitVec.ofNat 64 curCs.length).toNat = curCs.length :=
        vkAlg_bv64_ofNat_toNat (by omega)
      have h2 : (BitVec.ofNat 64 outCap).toNat = outCap :=
        vkAlg_bv64_ofNat_toNat (by unfold vkAlgMaxPoly1Len at hOutCap; omega)
      omega
    apply vk_cm_copy_poly1_loop_wp hCopy hFit hOutCap (fperm% hmOutHide.val)
    intro psi m1 _ hPsiVal hm1; clear hmOutHide
    have hPsiInL := (vk_cm_poly1_buf_lds
      (fperm% hm1 : (VkAlgPoly1BufAt outPtr outCPtr outCap stL psi ⋆ _) m1)).2.2.1
    have hCurW := vkAlgPoly1BufAt_to_words
      (fperm% hm1 : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 stL curCs ⋆ _) m1)
    have hTmpW := vkAlgPoly1BufSlot_to_words
      (fperm% hCurW : (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28)) _ 33 ⋆ _) m1)
    have hN396 : (VkAlgWordSlots numsPtr (4 * 396) ⋆
        VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 16 ⋆
        VkAlgPoly1BufAt outPtr outCPtr outCap stL psi ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2852)) (4 * 33) ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2885)) (4 * 33) ⋆
        VkAlgWordSlots polysPtr (4 * 12) ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 27)) 4 ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 28)) 4 ⋆
        VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 29)) 4 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆
        VkCmDivsAt numsPtr stL divs 0 8 ⋆ Eq mR) m1 := by
      have hA := vk_cm_ws_join_off (base := numsPtr) 0 (4 * 33) (4 * 396) (by omega)
        (by
          simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add,
            show 4 * 396 - 4 * 33 = 4 * 363 by omega,
            show 8 * (4 * 33) = 32 * 33 by omega]
          exact fperm% hTmpW)
      simp only [Nat.mul_zero, BitVec.add_zero] at hA; exact fperm% hA
    have hBrkM : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stL 16 ⋆
        VkAlgPoly1BufAt outPtr outCPtr outCap stL psi ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
        VkAlgWordSlots numsPtr (4 * 396) ⋆ VkAlgWordSlots polysPtr (4 * 12) ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
        VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆
        (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2852)) (4 * 33) ⋆
         VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2885)) (4 * 33) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 27)) 4 ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 28)) 4 ⋆
         VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 29)) 4 ⋆
         VkCmDivsAt numsPtr stL divs 0 8 ⋆ Eq mR)) m1 := fperm% hN396
    apply wp_call_of_spec; apply hBrk; dsimp only [vals, Arg.val, brepVkAlgCycloBracketFrameSpec]
    refine ⟨limbsPtr, tmpPtr, outCPtr, numsPtr, polysPtr, bivsPtr, ratsPtr,
      nCap, pCap, bCap, rCap, outCap, stL, psi, _, hBrkM,
      fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRo, ?_⟩
    intro rc st' m' hRc hWf' hExt' hOk hErr
    exact hQ rc st' m' hRc hWf' (vkAlgArenaExtends_trans hExtL hExt')
      (fun h1 => by
        obtain ⟨cLo, cHi, sLo, sHi, hBrkOk, hmOk⟩ := hOk h1
        have hNSp := vk_cm_ws_split_off (base := numsPtr) 0 (4 * 33) (4 * 396) (by omega)
          (by simp only [Nat.mul_zero, BitVec.add_zero]; exact fperm% hmOk)
        simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add,
          show 4 * 396 - 4 * 33 = 4 * 363 by omega,
          show 8 * (4 * 33) = 32 * 33 by omega] at hNSp
        have hAr := vk_cm_arena_close
          (fperm% hNSp : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ _) m')
        have hDExt := vk_cm_divs_extends 0 8 hWfL hWf' hExt'
          (fperm% hAr : (VkCmDivsAt numsPtr stL divs 0 8 ⋆ _) m')
        have hEq := vkAlg_sep_eq_to_pred hRm (fperm% hDExt : (_ ⋆ Eq mR) m')
        have hSc : (VkCmScrSplit numsPtr polysPtr ratsPtr st' divs ⋆ RScr ⋆
            (VkAlgArenaAt arenaPtr st' ⋆
             VkAlgCycloFrameAt outPtr outCPtr outCap st' psi cLo cHi sLo sHi ⋆ R)) m' := by
          unfold VkCmScrSplit; exact fperm% hEq
        have hPsiMin : psi.map (vkAlgNumVal stL.limbs) = vkAlgCycloMinPoly nNat :=
          hPsiVal.trans hCurMin
        have hPsiExt : psi.map (vkAlgNumVal st'.limbs) = vkAlgCycloMinPoly nNat := by
          rw [vkAlgNumVal_map_extends hWfL hWf' hExt' hPsiInL, hPsiMin]
        rw [hPsiMin] at hBrkOk
        exact ⟨psi, cLo, cHi, sLo, sHi, hN1, hN2,
          hPsiExt ▸ vkAlg_cyclo_cos_frame_of_bracket hN1 hN2 hBrkOk,
          fperm% (hCloseScr st' divs hSc)⟩)
      (fun hne => by
        have hmE := hErr hne
        have hNSp := vk_cm_ws_split_off (base := numsPtr) 0 (4 * 33) (4 * 396) (by omega)
          (by simp only [Nat.mul_zero, BitVec.add_zero]; exact fperm% hmE)
        simp only [Nat.mul_zero, BitVec.add_zero, Nat.zero_add,
          show 4 * 396 - 4 * 33 = 4 * 363 by omega,
          show 8 * (4 * 33) = 32 * 33 by omega] at hNSp
        have hAr := vk_cm_arena_close
          (fperm% hNSp : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st' 16 ⋆ _) m')
        have hDExt := vk_cm_divs_extends 0 8 hWfL hWf' hExt'
          (fperm% hAr : (VkCmDivsAt numsPtr stL divs 0 8 ⋆ _) m')
        have hEq := vkAlg_sep_eq_to_pred hRm (fperm% hDExt : (_ ⋆ Eq mR) m')
        have hSc : (VkCmScrSplit numsPtr polysPtr ratsPtr st' divs ⋆ RScr ⋆
            (VkAlgArenaAt arenaPtr st' ⋆ VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆ R)) m' := by
          unfold VkCmScrSplit; exact fperm% hEq
        exact fperm% (hCloseScr st' divs hSc))

/-! ## 5. Main WP Theorem: `brep_vkalg_cyclotomic_cos_minpoly_wp` -/

private theorem vk_cm_divs_vals_extends {numsPtr : BitVec 64} {st1 st2 : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen8 : divs.length ≤ 8) (hWf1 : st1.Wf) (hWf2 : st2.Wf) (hExt : st1.Extends st2)
    (hm : (VkCmDivsAt numsPtr st1 divs 0 8 ⋆ R) m) :
    divs.map (fun p => (p.1, p.2.map (vkAlgNumVal st2.limbs))) =
      divs.map (fun p => (p.1, p.2.map (vkAlgNumVal st1.limbs))) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < divs.length := by simpa using h1
  simp only [List.getElem_map]
  have hIn := (vk_cm_divs_get_rec 0 8 i (Nat.zero_le _) (by omega) hi hm).2.2.2.1
  exact congrArg (Prod.mk (divs[i]'hi).1) (vkAlgNumVal_map_extends hWf1 hWf2 hExt hIn)

private theorem vk_cm_buf_norm {st : VkAlgArenaState} {cs : List VkAlgNumModel}
    (hIn : ∀ c ∈ cs, VkAlgNumInArena st c)
    (hTop : ∀ h : 0 < cs.length, 0 < (cs[cs.length - 1]'(by omega)).len) :
    vkAlgPoly1Norm (cs.map (vkAlgNumVal st.limbs)) = cs.map (vkAlgNumVal st.limbs) := by
  cases h : cs with
  | nil => rfl
  | cons a rest =>
    rw [← h]
    have hNe : cs.map (vkAlgNumVal st.limbs) ≠ [] := by rw [h]; simp
    apply vkAlgPoly1Norm_eq_self_of_last_ne; right
    have hPos : 0 < cs.length := by rw [h]; simp
    have hLast : (cs.map (vkAlgNumVal st.limbs)).getLastD 0 =
        vkAlgNumVal st.limbs (cs[cs.length - 1]'(by omega)) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hNe, Option.getD_some,
        List.getLast_eq_getElem]; simp only [List.length_map, List.getElem_map]
    rw [hLast]
    have hWfTop := (hIn (cs[cs.length - 1]'(by omega)) (List.getElem_mem (by omega))).2
    intro hz
    have h0 := (vkAlgNumVal_eq_zero_iff hWfTop).mp hz
    have hPosTop := hTop hPos
    omega

private theorem vk_cm_inner_step_eq {n d k : Nat} {stK st2 : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} {curCsK qCs : List VkAlgNumModel}
    (hN1 : 3 ≤ n) (hN2 : n ≤ 32) (hD3 : 3 ≤ d) (hDLe : d ≤ n) (hNDvd : n % d = 0)
    (hKLt : k < divs.length)
    (hDivsEq : divs.map (fun p => (p.1, p.2.map (vkAlgNumVal stK.limbs))) =
      vkAlgCycloDivTable n (d - 1))
    (hCurEq : curCsK.map (vkAlgNumVal stK.limbs) =
      ((vkAlgCycloDivTable n (d - 1)).take k).foldl
        (fun a pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a)
        (vkAlgCycloRawPoly d))
    (hDDvd : d % (divs[k]'hKLt).1 = 0)
    (hQNorm : vkAlgPoly1Norm (qCs.map (vkAlgNumVal st2.limbs)) = qCs.map (vkAlgNumVal st2.limbs))
    (hMulEq : vkAlgPoly1Eq (vkAlgPoly1Mul (qCs.map (vkAlgNumVal st2.limbs))
        ((divs[k]'hKLt).2.map (vkAlgNumVal stK.limbs))) (curCsK.map (vkAlgNumVal stK.limbs))) :
    qCs.map (vkAlgNumVal st2.limbs) =
      ((vkAlgCycloDivTable n (d - 1)).take (k + 1)).foldl
        (fun a pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a)
        (vkAlgCycloRawPoly d) := by
  have hTab := vkAlg_cyclo_table_check_ok hN1 hN2 hDLe
  rw [show d = (d - 1) + 1 by omega] at hTab
  unfold vkCycloCheckTable at hTab
  rw [show d - 1 + 1 = d by omega, Bool.and_eq_true, ite_eq_left ⟨hD3, hNDvd⟩] at hTab
  have hKLtT : k < (vkAlgCycloDivTable n (d - 1)).length := by
    rw [← hDivsEq, List.length_map]; exact hKLt
  have hEntry : (vkAlgCycloDivTable n (d - 1))[k]'hKLtT =
      ((divs[k]'hKLt).1, (divs[k]'hKLt).2.map (vkAlgNumVal stK.limbs)) := by
    have hG := congrArg (fun l => l[k]?) hDivsEq
    rw [List.getElem?_eq_getElem (by simp; exact hKLt), List.getElem_map,
      List.getElem?_eq_getElem hKLtT] at hG
    exact (Option.some.inj hG).symm
  have hUniq := vkAlg_cyclo_inner_fold_unique hTab.2 hKLtT
    (by rw [hEntry]; exact hDDvd) (qCs.map (vkAlgNumVal st2.limbs)) hQNorm
    (by rw [hEntry, ← hCurEq]; exact hMulEq)
  rw [List.take_add_one, List.getElem?_eq_getElem hKLtT, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hEntry, ite_eq_left hDDvd]
  simpa [hEntry] using hUniq

private theorem vk_cm_inner_skip_eq {n d k : Nat} {stK : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} {curCsK : List VkAlgNumModel}
    (hKLt : k < divs.length)
    (hDivsEq : divs.map (fun p => (p.1, p.2.map (vkAlgNumVal stK.limbs))) =
      vkAlgCycloDivTable n (d - 1))
    (hCurEq : curCsK.map (vkAlgNumVal stK.limbs) =
      ((vkAlgCycloDivTable n (d - 1)).take k).foldl
        (fun a pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a)
        (vkAlgCycloRawPoly d))
    (hNotDvd : d % (divs[k]'hKLt).1 ≠ 0) :
    curCsK.map (vkAlgNumVal stK.limbs) =
      ((vkAlgCycloDivTable n (d - 1)).take (k + 1)).foldl
        (fun a pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a)
        (vkAlgCycloRawPoly d) := by
  have hKLtT : k < (vkAlgCycloDivTable n (d - 1)).length := by
    rw [← hDivsEq, List.length_map]; exact hKLt
  have hEntry : (vkAlgCycloDivTable n (d - 1))[k]'hKLtT =
      ((divs[k]'hKLt).1, (divs[k]'hKLt).2.map (vkAlgNumVal stK.limbs)) := by
    have hG := congrArg (fun l => l[k]?) hDivsEq
    rw [List.getElem?_eq_getElem (by simp; exact hKLt), List.getElem_map,
      List.getElem?_eq_getElem hKLtT] at hG
    exact (Option.some.inj hG).symm
  rw [List.take_add_one, List.getElem?_eq_getElem hKLtT, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, hEntry, ite_eq_right hNotDvd, hCurEq]

private theorem vk_cm_outer_push_eq {n d : Nat} {stK : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} {curCsK dstCs : List VkAlgNumModel}
    (hD3 : 3 ≤ d) (hNDvd : n % d = 0)
    (hDivsEq : divs.map (fun p => (p.1, p.2.map (vkAlgNumVal stK.limbs))) =
      vkAlgCycloDivTable n (d - 1))
    (hCurEq : curCsK.map (vkAlgNumVal stK.limbs) =
      (vkAlgCycloDivTable n (d - 1)).foldl
        (fun a pair => if d % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a)
        (vkAlgCycloRawPoly d))
    (hDstVal : dstCs.map (vkAlgNumVal stK.limbs) = curCsK.map (vkAlgNumVal stK.limbs)) :
    (divs ++ [(d, dstCs)]).map (fun p => (p.1, p.2.map (vkAlgNumVal stK.limbs))) =
      vkAlgCycloDivTable n d ∧
    (d + 1 = n + 1 → curCsK.map (vkAlgNumVal stK.limbs) = vkAlgCycloMinPoly n) := by
  have hTabStep : vkAlgCycloDivTable n d =
      vkAlgCycloDivTable n (d - 1) ++ [(d, curCsK.map (vkAlgNumVal stK.limbs))] := by
    cases hd : d with
    | zero => omega
    | succ d' =>
      have hd1 : d - 1 = d' := by omega
      rw [hd1] at hCurEq
      simp only [vkAlgCycloDivTable, Nat.add_sub_cancel]
      rw [← hd, ite_eq_left ⟨hD3, hNDvd⟩, hCurEq]
  refine ⟨by rw [List.map_append, List.map_singleton, hDivsEq, hDstVal, hTabStep], fun hEq => ?_⟩
  have hdn : d = n := by omega
  subst hdn
  unfold vkAlgCycloMinPoly
  rw [ite_eq_right (by omega), hTabStep]
  simp [List.getLastD_eq_getLast?]

private theorem vk_cm_outer_skip_eq {n d : Nat} {stL : VkAlgArenaState}
    {divs : List (Nat × List VkAlgNumModel)} (hD3 : 3 ≤ d) (hNotDvd : n % d ≠ 0)
    (hDivsEq : divs.map (fun p => (p.1, p.2.map (vkAlgNumVal stL.limbs))) =
      vkAlgCycloDivTable n (d - 1)) :
    divs.map (fun p => (p.1, p.2.map (vkAlgNumVal stL.limbs))) = vkAlgCycloDivTable n d ∧
    d + 1 ≠ n + 1 := by
  refine ⟨?_, fun hEq => ?_⟩
  · cases hd : d with
    | zero => omega
    | succ d' =>
      have hd1 : d - 1 = d' := by omega
      rw [hd1] at hDivsEq
      simp only [vkAlgCycloDivTable]
      rw [← hd, ite_eq_right (fun h => hNotDvd h.2), ← hDivsEq]
  · have hdn : d = n := by omega
    subst hdn
    exact hNotDvd (Nat.mod_self _)

private theorem vk_cm_addr_meta {numsPtr kBv : BitVec 64} (hk : kBv.toNat < 8) :
    numsPtr + BitVec.ofNat 64 (32 * 3240) + kBv * 32 =
      numsPtr + BitVec.ofNat 64 (32 * (3240 + kBv.toNat)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, vkAlg_bv64_ofNat_toNat (by omega),
    vkAlg_bv64_ofNat_toNat (by omega), show (32 : BitVec 64).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem vk_cm_addr_divbuf {numsPtr kBv : BitVec 64} (hk : kBv.toNat < 8) :
    numsPtr + (2951 + kBv * 33) * 32 =
      numsPtr + BitVec.ofNat 64 (32 * (2951 + kBv.toNat * 33)) := by
  apply congrArg (numsPtr + ·); apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul,
    show (2951 : BitVec 64).toNat = 2951 from rfl,
    show (33 : BitVec 64).toNat = 33 from rfl, show (32 : BitVec 64).toNat = 32 from rfl,
    vkAlg_bv64_ofNat_toNat (by omega),
    Nat.mod_eq_of_lt (show kBv.toNat * 33 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2951 + kBv.toNat * 33 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]; omega

private abbrev VkCmDivPushRest (arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
    ratsPtr : BitVec 64) (outCap : Nat) (stK : VkAlgArenaState) (RestD : Mem 64 → Prop)
    (mR : Mem 64) : Mem 64 → Prop :=
  RestD ⋆ VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 16 ⋆
  VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
  VkAlgWordSlots numsPtr (4 * 33) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 363) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
  VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28))
    (numsPtr + BitVec.ofNat 64 (32 * 2885)) 33 ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 29)) 4 ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆
  VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆ Eq mR

private abbrev VkCmDivCallFrame (tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr : BitVec 64)
    (outCap kNat : Nat) (stK : VkAlgArenaState) (curCsK : List VkAlgNumModel)
    (divs : List (Nat × List VkAlgNumModel)) (padP : BitVec 64) (dLen : Nat) (mR : Mem 64) :
    Mem 64 → Prop :=
  VkAlgNumSlot (tmpPtr + 384#64) ⋆ VkAlgNumSlot (tmpPtr + 416#64) ⋆
  VkAlgNumSlot (tmpPtr + 448#64) ⋆ VkAlgNumSlot (tmpPtr + 480#64) ⋆
  VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 33)) (4 * 363) ⋆
  VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2753)) (4 * 99) ⋆
  VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27))
    (numsPtr + BitVec.ofNat 64 (32 * 2852)) 33 stK curCsK ⋆
  array64 (polysPtr + BitVec.ofNat 64 (32 * 29))
    [numsPtr + BitVec.ofNat 64 (32 * (2951 + kNat * 33)), BitVec.ofNat 64 dLen, 33#64, padP] ⋆
  VkAlgWordSlots polysPtr (4 * 12) ⋆ VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 24)) (4 * 3) ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 2)) 16 ⋆
  VkAlgWordSlots (ratsPtr + BitVec.ofNat 64 (64 * 10)) 48 ⋆
  VkCmDivsAt numsPtr stK divs 0 8 ⋆ Eq mR

private theorem vk_cm_div_err_repack {arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr
    ratsPtr : BitVec 64} {outCap kNat dLen : Nat} {stK st2 : VkAlgArenaState}
    {curCsK : List VkAlgNumModel} {divs : List (Nat × List VkAlgNumModel)}
    {padP : BitVec 64} {mR mFrD m2 : Mem 64}
    (hWfK : stK.Wf) (hWf2 : st2.Wf) (hExt2 : stK.Extends st2)
    (hFrD : VkCmDivCallFrame tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr outCap kNat stK curCsK
      divs padP dLen mR mFrD)
    (hmE : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st2 12 ⋆
      VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28))
        (numsPtr + BitVec.ofNat 64 (32 * 2885)) 33 ⋆
      VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mFrD) m2) :
    VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr outCap st2 curCsK
      divs mR m2 := by
  have hmE' := vkAlg_sep_eq_to_pred hFrD (fperm% hmE : (_ ⋆ Eq mFrD) m2)
  have hP16 := vkAlg_prefix16_close12 (fperm% hmE')
  have hDW := vk_cm_divp_to_words (by simp)
    (fperm% hP16 : (array64 (polysPtr + BitVec.ofNat 64 (32 * 29)) _ ⋆ _) m2)
  have hC2 := vkAlgPoly1BufAt_extends hWfK hWf2 hExt2 (fperm% hDW :
    (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 stK curCsK ⋆ _) m2)
  have hD2 := vk_cm_divs_extends 0 8 hWfK hWf2 hExt2
    (fperm% hC2 : (VkCmDivsAt numsPtr stK divs 0 8 ⋆ _) m2)
  unfold VkCmLoopHeap; exact fperm% hD2

public theorem brep_vkalg_cyclotomic_cos_minpoly_wp (Γ : Env)
    (hCopy : Γ.Has "brep_vkalg_copy_num" brepVkAlgCopyNumSpec)
    (hDiv : Γ.Has "brep_vkalg_poly1_div_exact" brepVkAlgPoly1DivExactSpec)
    (hBuild : Γ.Has "brep_vkalg_build_cyclo_raw" brepVkAlgBuildCycloRawSpec)
    (hBrk : Γ.Has "brep_vkalg_cyclo_bracket_frame" brepVkAlgCycloBracketFrameSpec) :
    ∀ xs m Q X, brepVkAlgCyclotomicCosMinpolySpec xs m Q X →
      Func.wp Γ brep_vkalg_cyclotomic_cos_minpoly.body xs m Q X := by
  dsimp [brep_vkalg_cyclotomic_cos_minpoly]
  rintro ⟨arenaPtr, nBv, outPtr, scrPtr, ⟨⟩⟩ m Q X hSpec
  unfold Func.wp brep_vkalg_cyclotomic_cos_minpoly_body
  rcases hSpec with ⟨hNull, hQ3⟩ | ⟨hANz, hONz, hSNz, outCPtr, outCap, st, R, hm0, hQ⟩
  · sym => fsteps_nogrp
  have hRet3 : Q (3#64, ()) m := by
    obtain ⟨_, _, hWf, _⟩ := vk_cm_arena_open (fperm% hm0 : (VkAlgArenaAt arenaPtr st ⋆ _) m)
    exact hQ 3#64 st m vkAlg_statusOk_3 hWf (vkAlgArenaExtends_refl st)
      (fun h => absurd h (by decide)) (fun _ => hm0)
  obtain ⟨limbsPtr, tmpPtr, hWf0, hmAr⟩ :=
    vk_cm_arena_open (fperm% hm0 : (VkAlgArenaAt arenaPtr st ⋆ _) m)
  obtain ⟨numsPtr, polysPtr, bivsPtr, ratsPtr, nCap, pCap, bCap, rCap, RScr,
    hn1, hn2, hp1, hp2, hb1, hb2, hr1, hr2, hmScr, hSRoR, hCloseScr⟩ :=
    vk_cm_scr_open (st := st) (fperm% hmAr : (VkAlgScratchAt scrPtr ⋆ _) m)
  have hmFr := vk_cm_frame_slot_open
    (fperm% hmScr : (VkAlgCycloFrameSlot outPtr outCPtr outCap ⋆ _) m)
  obtain ⟨mL0, mR, hu0, hdj0, hOwn0, hRm⟩ := sep_iff.mp
    (fperm% hmFr : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkCmScrSplit numsPtr polysPtr ratsPtr st []) ⋆ (RScr ⋆ R)) m)
  have hmEq0 : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr st 16 ⋆
      VkAlgPoly1BufSlot outPtr outCPtr outCap ⋆ VkAlgWordSlots (outPtr + 32#64) 32 ⋆
      VkCmScrSplit numsPtr polysPtr ratsPtr st [] ⋆ Eq mR) m :=
    fperm% (sep_iff.mpr ⟨mL0, mR, hu0, hdj0, hOwn0, rfl⟩)
  have hSRo :
      VkAlgScratchHdrRoAt scrPtr numsPtr polysPtr bivsPtr ratsPtr nCap pCap bCap rCap mR := by
    obtain ⟨m1, m2, hu1, hdj1, h1, _⟩ := sep_iff.mp hRm
    exact vkAlgScratchHdrRoAt_lift
      (fperm% (sep_iff.mpr ⟨m1, m2, hu1, hdj1, rfl, rfl⟩ : (Eq m1 ⋆ Eq m2) mR) :
        (Eq m2 ⋆ Eq m1) mR) (hSRoR m1 h1)
  obtain ⟨hLdNums, hLdNCap, hLdPolys, hLdPCap, hLdRCap⟩ :=
    vk_cm_scr_hdr_lds (vkAlgScratchHdrRoAt_lift (fperm% hmEq0 : (_ ⋆ Eq mR) m) hSRo)
  have hmHide0 : VkAlgHide _ := ⟨hmEq0⟩; clear hmEq0 hm0 hmAr hmScr hmFr
  sym =>
  fsteps_nogrp
  · ftactic => exact hRet3
  · ftactic => exact hRet3
  ftactic => apply vkAlg_wp_load64 hLdNCap
  fsteps_nogrp
  · ftactic =>
    have hNC : (BitVec.ofNat 64 nCap).toNat = nCap :=
      vkAlg_bv64_ofNat_toNat (by have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega)
    have : BitVec.toNat (3584 : BitVec 64) = 3584 := rfl; omega
  ftactic => apply vkAlg_wp_load64 hLdPCap
  fsteps_nogrp
  · ftactic =>
    have hPC : (BitVec.ofNat 64 pCap).toNat = pCap :=
      vkAlg_bv64_ofNat_toNat (by have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega)
    have : BitVec.toNat (32 : BitVec 64) = 32 := rfl; omega
  ftactic => apply vkAlg_wp_load64 hLdRCap
  fsteps_nogrp
  · ftactic =>
    have hRC : (BitVec.ofNat 64 rCap).toNat = rCap :=
      vkAlg_bv64_ofNat_toNat (by have : vkAlgMaxCount = 0x0FFFFFFF := rfl; omega)
    have : BitVec.toNat (16 : BitVec 64) = 16 := rfl; omega
  ftactic =>
    have hN1 : 3 ≤ nBv.toNat := by have : BitVec.toNat (3 : BitVec 64) = 3 := rfl; omega
    have hN2 : nBv.toNat ≤ 32 := by have : BitVec.toNat (32 : BitVec 64) = 32 := rfl; omega
    have hUn := hmHide0.val; unfold VkCmScrSplit at hUn
    obtain ⟨oC0, oC2, oC1, hmC⟩ := vk_cm_poly1_init0_at (st := st)
      (fperm% hUn : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 27)) 4 ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2852)) (4 * 33) ⋆ _) m)
    clear hUn hmHide0
    apply vkAlg_wp_load64 hLdPolys
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPolys
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdPolys
  fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdNums
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    rw [show polysPtr + 27#64 * 32 = polysPtr + BitVec.ofNat 64 (32 * 27) by rfl,
      show polysPtr + 28#64 * 32 = polysPtr + BitVec.ofNat 64 (32 * 28) by rfl,
      show polysPtr + 29#64 * 32 = polysPtr + BitVec.ofNat 64 (32 * 29) by rfl,
      show numsPtr + 2852#64 * 32 = numsPtr + BitVec.ofNat 64 (32 * 2852) by rfl]
    apply vkAlg_wp_store64 oC0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oC2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oC1
  fsteps_nogrp; ftactic =>
    apply vk_cm_with_mem hmC; intro mC hmC'; clear hmC oC0 oC1 oC2
    have hLdN_C := (vk_cm_scr_hdr_lds
      (vkAlgScratchHdrRoAt_lift (fperm% hmC' : (_ ⋆ Eq mR) mC) hSRo)).1
    obtain ⟨oQ0, oQ2, oQ1, hmQ⟩ := vkAlgPoly1BufSlot_init3_steps (cap := 33) (by decide)
      (fperm% hmC' : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 28)) 4 ⋆
        VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * 2885)) (4 * 33) ⋆ _) mC)
    clear hmC'; apply vkAlg_wp_load64 hLdN_C
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    rw [show numsPtr + 2885#64 * 32 = numsPtr + BitVec.ofNat 64 (32 * 2885) by rfl]
    apply vkAlg_wp_store64 oQ0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oQ2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oQ1
  fsteps_nogrp; ftactic =>
    apply vk_cm_with_mem hmQ; intro mQ hmQ'; clear hmQ oQ0 oQ1 oQ2
    have hLdN_Q := (vk_cm_scr_hdr_lds
      (vkAlgScratchHdrRoAt_lift (fperm% hmQ' : (_ ⋆ Eq mR) mQ) hSRo)).1
    obtain ⟨oD0, oD2, oD1, hmD⟩ := vk_cm_divp_init3
      (cPtr := numsPtr + BitVec.ofNat 64 (32 * 2918))
      (fperm% hmQ' : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 29)) 4 ⋆ _) mQ)
    clear hmQ'; apply vkAlg_wp_load64 hLdN_Q
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    rw [show numsPtr + 2918#64 * 32 = numsPtr + BitVec.ofNat 64 (32 * 2918) by rfl]
    apply vkAlg_wp_store64 oD0
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oD2
  fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oD1
  fsteps_nogrp; ftactic =>
    apply vk_cm_with_mem hmD; intro mD hmD0; clear hmD oD0 oD1 oD2
    have hLdN_D := (vk_cm_scr_hdr_lds
      (vkAlgScratchHdrRoAt_lift (fperm% hmD0 : (_ ⋆ Eq mR) mD) hSRo)).1
    have hmDHide : VkAlgHide _ := ⟨hmD0⟩; clear hmD0
    apply vkAlg_wp_load64 hLdN_D
  fsteps_nogrp; ftactic =>
    (try dsimp only)
    rw [show numsPtr + 3240#64 * 32 = numsPtr + BitVec.ofNat 64 (32 * 3240) by rfl]
    have hmDLoop : VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
        outCap st [] [] mR mD := by
      unfold VkCmLoopHeap; exact fperm% hmDHide.val
    clear hmDHide
    floop_inv
      (inv := fun (nDivsBv, dBv, ()) ml =>
        ∃ (stL : VkAlgArenaState) (curCs : List VkAlgNumModel)
          (divs : List (Nat × List VkAlgNumModel)),
          3 ≤ dBv.toNat ∧ dBv.toNat ≤ nBv.toNat + 1 ∧
          divs.length = nDivsBv.toNat ∧ divs.length ≤ 8 ∧
          stL.Wf ∧ st.Extends stL ∧
          VkAlgHide (divs.map (fun p => (p.1, p.2.map (vkAlgNumVal stL.limbs))) =
              vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1) ∧
            (dBv.toNat = nBv.toNat + 1 →
              curCs.map (vkAlgNumVal stL.limbs) = vkAlgCycloMinPoly nBv.toNat)) ∧
          VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
            outCap stL curCs divs mR ml)
      (μ := fun (_, dBv, ()) => nBv.toNat + 1 - dBv.toNat)
    · fjump
      exact ⟨st, [], [], by decide, by omega, rfl, by decide, hWf0, vkAlgArenaExtends_refl st,
        ⟨rfl, fun h => by have : (3 : BitVec 64).toNat = 3 := rfl; omega⟩, hmDLoop⟩
    rename_i ml ihD stL curCs divs hD3 hDLe hNDLen hNDLe hWfL hExtL hDInvH hmL
    have hmLHide : VkAlgHide _ := ⟨hmL⟩; clear hmL
  fsteps_nogrp
  · ftactic =>
      have hDLeN : dBv.toNat ≤ nBv.toNat := by omega
      have hD1 : (dBv + 1).toNat = dBv.toNat + 1 := by
        change (dBv + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
      have hDNz : dBv ≠ 0#64 := fun h => by subst h; simp at hD3
      apply wp_join_group (ts := [i64]) (P := fun (nDivsNew, ()) mJ =>
        ∃ (stJ : VkAlgArenaState) (curCsJ : List VkAlgNumModel)
          (divsJ : List (Nat × List VkAlgNumModel)),
          divsJ.length = nDivsNew.toNat ∧ divsJ.length ≤ 8 ∧
          stJ.Wf ∧ st.Extends stJ ∧
          VkAlgHide (divsJ.map (fun p => (p.1, p.2.map (vkAlgNumVal stJ.limbs))) =
              vkAlgCycloDivTable nBv.toNat dBv.toNat ∧
            (dBv.toNat + 1 = nBv.toNat + 1 →
              curCsJ.map (vkAlgNumVal stJ.limbs) = vkAlgCycloMinPoly nBv.toNat)) ∧
          VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
            outCap stJ curCsJ divsJ mR mJ)
      · rintro _Jd ⟨nDivsNew, ⟨⟩⟩ mJ ⟨stJ, curCsJ, divsJ, hNDJ, hNDJLe, hWfJ, hExtJ, hJInvH, hmJ⟩
        sym =>
        fsteps_nogrp
        · ftactic => rw [hD1]; omega
        · ftactic =>
            exact ⟨stJ, curCsJ, divsJ, by rw [hD1]; omega, by rw [hD1]; omega,
              hNDJ, hNDJLe, hWfJ, hExtJ,
              ⟨by rw [hD1, Nat.add_sub_cancel]; exact hJInvH.val.1,
               by rw [hD1]; exact hJInvH.val.2⟩, hmJ⟩
      intro _Jd2 hJd2
    fsteps_nogrp
    · ftactic =>
        have hNDvd : nBv.toNat % dBv.toNat = 0 := by
          have hM : (nBv % dBv).toNat = 0 := by
            have h0 : nBv % dBv = 0#64 := by assumption
            rw [h0]; rfl
          rwa [BitVec.toNat_umod] at hM
        have hmLU := hmLHide.val; unfold VkCmLoopHeap at hmLU
        have hDivsL := (fperm% hmLU : (VkCmDivsAt numsPtr stL divs 0 8 ⋆ _) ml)
        have hCurSl := vkAlgPoly1BufAt_to_slot_sep
          (fperm% hmLU : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 stL _ ⋆ _) ml)
        clear hmLU hmLHide
        apply vk_cm_call_build_ret (hBuild := hBuild) (hD1 := hD3)
          (hD2 := by unfold vkAlgMaxCycN; omega)
        · exact fperm% hCurSl
        · exact fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRo
        · intro rc1 st1 m1 hRc1 hNe1 hWf1 hExt1 hmE
          have hD1E := vk_cm_divs_extends 0 8 hWfL hWf1 hExt1
            (fperm% hmE : (VkCmDivsAt numsPtr stL divs 0 8 ⋆ _) m1)
          exact hQ rc1 st1 m1 hRc1 hWf1 (vkAlgArenaExtends_trans hExtL hExt1)
            (fun h => absurd h hNe1)
            (fun _ => vk_cm_loop_heap_err_curSlot hRm hCloseScr (fperm% hD1E))
        intro st1 curCs1 m1 hWf1 hExt1 hRaw1 hm1
        have hExt01 := vkAlgArenaExtends_trans hExtL hExt1
        have hDivs1Eq : divs.map (fun p => (p.1, p.2.map (vkAlgNumVal st1.limbs))) =
            vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1) := by
          rw [vk_cm_divs_vals_extends hNDLe hWfL hWf1 hExt1 hDivsL]; exact hDInvH.val.1
        have hD1E := vk_cm_divs_extends 0 8 hWfL hWf1 hExt1
          (fperm% hm1 : (VkCmDivsAt numsPtr stL divs 0 8 ⋆ _) m1)
        have hm1Loop : VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
            outCap st1 curCs1 divs mR m1 := by
          unfold VkCmLoopHeap; exact fperm% hD1E
        clear hm1 hD1E hDivsL
        floop_inv
          (inv := fun (_rcK, kBv, ()) mk =>
            ∃ (stK : VkAlgArenaState) (curCsK : List VkAlgNumModel),
              kBv.toNat ≤ divs.length ∧ stK.Wf ∧ st.Extends stK ∧
              VkAlgHide (divs.map (fun p => (p.1, p.2.map (vkAlgNumVal stK.limbs))) =
                  vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1) ∧
                curCsK.map (vkAlgNumVal stK.limbs) =
                  ((vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1)).take kBv.toNat).foldl
                    (fun a pair => if dBv.toNat % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2
                      else a) (vkAlgCycloRawPoly dBv.toNat)) ∧
              VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
                outCap stK curCsK divs mR mk)
          (μ := fun (_, kBv, ()) => divs.length - kBv.toNat)
        · fjump; exact ⟨st1, curCs1, Nat.zero_le _, hWf1, hExt01, ⟨hDivs1Eq, hRaw1⟩, hm1Loop⟩
        rename_i mk ihK stK curCsK hKLe hWfK hExt0K hKInvH hmK
        have hmKHide : VkAlgHide _ := ⟨hmK⟩; clear hmK
      fsteps_nogrp
      · ftactic =>
          have hKLt : kBv.toNat < divs.length := by omega
          have hK1 : (kBv + 1).toNat = kBv.toNat + 1 := by
            change (kBv + 1#64).toNat = _; exact vkAlg_bv64_add1_toNat (by omega)
          have hmKU := hmKHide.val; unfold VkCmLoopHeap at hmKU
          obtain ⟨hDk3, hDk32, hDivCsLe, hDivIn, hLdDk, hLdDivLen, hDivArrRo⟩ :=
            vk_cm_divs_get_rec 0 8 kBv.toNat (Nat.zero_le _) (by omega) hKLt
              (fperm% hmKU : (VkCmDivsAt numsPtr stK divs 0 8 ⋆ _) mk)
          have hMetaAddr := vk_cm_addr_meta (numsPtr := numsPtr) (kBv := kBv) (by omega)
          clear hmKU
          apply vkAlg_wp_load64 (by rw [hMetaAddr]; exact hLdDk)
        fsteps_nogrp; ftactic =>
          have hDkNz : BitVec.ofNat 64 (divs[kBv.toNat]'hKLt).1 ≠ 0#64 := fun h => by
            have := congrArg BitVec.toNat h
            rw [vkAlg_bv64_ofNat_toNat (by unfold vkAlgMaxCycN at hDk32; omega)] at this
            simp at this; omega
          apply wp_join_group (ts := [i64]) (P := fun (_rcI, ()) mI =>
            ∃ (stI : VkAlgArenaState) (curCsI : List VkAlgNumModel),
              stI.Wf ∧ st.Extends stI ∧
              VkAlgHide (divs.map (fun p => (p.1, p.2.map (vkAlgNumVal stI.limbs))) =
                  vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1) ∧
                curCsI.map (vkAlgNumVal stI.limbs) =
                  ((vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1)).take (kBv.toNat + 1)).foldl
                    (fun a pair => if dBv.toNat % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2
                      else a) (vkAlgCycloRawPoly dBv.toNat)) ∧
              VkCmLoopHeap arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
                outCap stI curCsI divs mR mI)
          · rintro _Jk ⟨_rcI, ⟨⟩⟩ mI ⟨stI, curCsI, hWfI, hExt0I, hIInvH, hmI⟩
            sym =>
            fsteps_nogrp
            · ftactic => rw [hK1]; omega
            · ftactic =>
                exact ⟨stI, curCsI, by rw [hK1]; omega, hWfI, hExt0I,
                  ⟨hIInvH.val.1, by rw [hK1]; exact hIInvH.val.2⟩, hmI⟩
          intro _Jk2 hJk2
        fsteps_nogrp
        · ftactic =>
            have hDDvd : dBv.toNat % (divs[kBv.toNat]'hKLt).1 = 0 := by
              have hM : (dBv % BitVec.ofNat 64 (divs[kBv.toNat]'hKLt).1).toNat = 0 := by
                have h0 : dBv % BitVec.ofNat 64 (divs[kBv.toNat]'hKLt).1 = 0#64 := by assumption
                rw [h0]; rfl
              rw [BitVec.toNat_umod,
                vkAlg_bv64_ofNat_toNat (by unfold vkAlgMaxCycN at hDk32; omega)] at hM
              exact hM
            have hmKU := hmKHide.val; unfold VkCmLoopHeap at hmKU
            have hLdNumsK := (vk_cm_scr_hdr_lds
              (vkAlgScratchHdrRoAt_lift (fperm% hmKU : (_ ⋆ Eq mR) mk) hSRo)).1
            obtain ⟨padP, oP0, oP1, oP2, hmDivP1, hmDivP⟩ := vk_cm_divp_hdr_store
              (cPtr := numsPtr + BitVec.ofNat 64 (32 * (2951 + kBv.toNat * 33)))
              (len := (divs[kBv.toNat]'hKLt).2.length)
              (fperm% hmKU : (VkAlgWordSlots (polysPtr + BitVec.ofNat 64 (32 * 29)) 4 ⋆ _) mk)
            have hLdDivLen1 : loadVal
                (storeMem mk i64 (polysPtr + BitVec.ofNat 64 (32 * 29))
                  (numsPtr + BitVec.ofNat 64 (32 * (2951 + kBv.toNat * 33))))
                i64 (numsPtr + BitVec.ofNat 64 (32 * (3240 + kBv.toNat)) + 8#64) =
                some (BitVec.ofNat 64 (divs[kBv.toNat]'hKLt).2.length) :=
              (vk_cm_divs_get_rec 0 8 kBv.toNat (Nat.zero_le _) (by omega) hKLt
                (fperm% hmDivP1 : (VkCmDivsAt numsPtr stK divs 0 8 ⋆ _) _)).2.2.2.2.2.1
            clear hmKU hmKHide hmDivP1
            apply vkAlg_wp_load64 hLdNumsK
          fsteps_nogrp; ftactic =>
            (try dsimp only)
            rw [vk_cm_addr_divbuf (numsPtr := numsPtr) (kBv := kBv) (by omega)]
            apply vkAlg_wp_store64 oP0
          fsteps_nogrp; ftactic =>
            rw [hMetaAddr]; apply vkAlg_wp_load64 hLdDivLen1
          fsteps_nogrp; ftactic => apply vkAlg_wp_store64 oP1
          fsteps_nogrp; ftactic => apply vkAlg_wp_store64_imm oP2
          fsteps_nogrp; ftactic =>
            apply vk_cm_with_mem hmDivP; intro mP hmP; clear hmDivP oP0 oP1 oP2 hLdDivLen1
            have hCurInK := (vk_cm_poly1_buf_lds
              (fperm% hmP : (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27))
                _ 33 stK curCsK ⋆ _) mP)).2.2.1
            have hP12 := vkAlg_prefix16_open12
              (fperm% hmP : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 16 ⋆ _) mP)
            obtain ⟨mOwnD, mFrD, huD, hdjD, hOwnD, hFrD⟩ := sep_iff.mp
              (fperm% hP12 : ((VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 12 ⋆
                VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28))
                  (numsPtr + BitVec.ofNat 64 (32 * 2885)) 33 ⋆
                VkAlgWordSlots numsPtr (4 * 33)) ⋆
                VkCmDivCallFrame tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr outCap kBv.toNat
                  stK curCsK divs padP (divs[kBv.toNat]'hKLt).2.length mR) mP)
            obtain ⟨padA, hRoAF⟩ := vkAlgPoly1BufAt_to_ro (fperm% hFrD :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 stK curCsK ⋆ _) mFrD)
            have hArrF := (vk_cm_divs_get_rec 0 8 kBv.toNat (Nat.zero_le _) (by omega) hKLt
              (fperm% hFrD : (VkCmDivsAt numsPtr stK divs 0 8 ⋆ _) mFrD)).2.2.2.2.2.2
            have hRoBF := vk_cm_divp_ro hDivCsLe hArrF
              (fperm% hFrD : (array64 (polysPtr + BitVec.ofNat 64 (32 * 29)) _ ⋆ _) mFrD)
            have hSRoF := vkAlgScratchHdrRoAt_lift (fperm% hFrD : (_ ⋆ Eq mR) mFrD) hSRo
            have hCallM : (VkAlgArenaPrefixAt arenaPtr limbsPtr tmpPtr stK 12 ⋆
                VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 28))
                  (numsPtr + BitVec.ofNat 64 (32 * 2885)) 33 ⋆
                VkAlgWordSlots numsPtr (4 * 33) ⋆ Eq mFrD) mP :=
              fperm% (sep_iff.mpr ⟨mOwnD, mFrD, huD, hdjD, hOwnD, rfl⟩)
            clear hmP hP12
            apply vk_cm_call_div_ret (hDiv := hDiv)
              (pa := ⟨curCsK, 33, padA⟩) (pb := ⟨(divs[kBv.toNat]'hKLt).2, 33, padP.toNat⟩)
              (hInA := hCurInK) (hInB := hDivIn)
            · exact hCallM
            · intro mF hmF; subst hmF; exact ⟨hRoAF, hRoBF, hSRoF⟩
            · intro rc2 st2 m2 hRc2 hNe2 hWf2 hExt2 hmE
              exact hQ rc2 st2 m2 hRc2 hWf2 (vkAlgArenaExtends_trans hExt0K hExt2)
                (fun h => absurd h hNe2) (fun _ => vk_cm_loop_heap_err hRm hCloseScr
                  (vk_cm_div_err_repack hWfK hWf2 hExt2 hFrD hmE))
            intro st2 qCs m2 hWf2 hExt2 hMulEq hm2
            have hm2' := vkAlg_sep_eq_to_pred hFrD (fperm% hm2 : (_ ⋆ Eq mFrD) m2)
            have hP16 := vkAlg_prefix16_close12 (fperm% hm2')
            have hDW := vk_cm_divp_to_words (by simp)
              (fperm% hP16 : (array64 (polysPtr + BitVec.ofNat 64 (32 * 29)) _ ⋆ _) m2)
            have hCurSl2 := vkAlgPoly1BufAt_to_slot_sep (fperm% hDW :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 stK curCsK ⋆ _) m2)
            obtain ⟨_, lenC, padC, hmCurOp⟩ := vk_cm_poly1_slot_open (fperm% hCurSl2 :
              (VkAlgPoly1BufSlot (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 ⋆ _) m2)
            obtain ⟨hQLe, _, hQIn2, hQTop2, _, _, _, _⟩ := vk_cm_poly1_buf_lds (fperm% hmCurOp :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 28)) _ 33 st2 qCs ⋆ _) m2)
            have hQStep := vk_cm_inner_step_eq hN1 hN2 hD3 hDLeN hNDvd hKLt hKInvH.val.1
              hKInvH.val.2 hDDvd (vk_cm_buf_norm hQIn2 hQTop2) hMulEq
            have hDivs2Eq : divs.map (fun p => (p.1, p.2.map (vkAlgNumVal st2.limbs))) =
                vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1) := by
              rw [vk_cm_divs_vals_extends hNDLe hWfK hWf2 hExt2
                (fperm% hFrD : (VkCmDivsAt numsPtr stK divs 0 8 ⋆ _) mFrD)]
              exact hKInvH.val.1
            have hmCurHide : VkAlgHide _ := ⟨hmCurOp⟩; clear hm2 hP16 hDW hCurSl2 hmCurOp
            apply vk_cm_copy_poly1_loop_wp hCopy hQLe (by decide) (fperm% hmCurHide.val)
            intro curCs2 m3 _ hC2Val hm3; clear hmCurHide
            have hTmpSl3 := vkAlgPoly1BufAt_to_slot_sep (fperm% hm3 :
              (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 28)) _ 33 st2 qCs ⋆ _) m3)
            have hD3E := vk_cm_divs_extends 0 8 hWfK hWf2 hExt2
              (fperm% hTmpSl3 : (VkCmDivsAt numsPtr stK divs 0 8 ⋆ _) m3)
            rw [wp_jump]
            exact hJk2 _ _ ⟨st2, curCs2, hWf2, vkAlgArenaExtends_trans hExt0K hExt2,
              ⟨hDivs2Eq, hC2Val.trans hQStep⟩, by unfold VkCmLoopHeap; exact fperm% hD3E⟩
        · ftactic =>
            have hNotDvd : dBv.toNat % (divs[kBv.toNat]'hKLt).1 ≠ 0 := fun h0 => by
              apply (by assumption : dBv % BitVec.ofNat 64 (divs[kBv.toNat]'hKLt).1 ≠ 0#64)
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_umod,
                vkAlg_bv64_ofNat_toNat (by unfold vkAlgMaxCycN at hDk32; omega), h0]; rfl
            exact ⟨stK, curCsK, hWfK, hExt0K,
              ⟨hKInvH.val.1, vk_cm_inner_skip_eq hKLt hKInvH.val.1 hKInvH.val.2 hNotDvd⟩,
              hmKHide.val⟩
      · ftactic =>
          have hRet5K : Q (5#64, ()) mk := hQ 5#64 stK mk vkAlg_statusOk_5 hWfK hExt0K
            (fun h => absurd h (by decide)) (fun _ => vk_cm_loop_heap_err hRm hCloseScr hmKHide.val)
          exact hRet5K
      · ftactic =>
          have hKFull : kBv.toNat = divs.length := by omega
          have hNDLt8 : divs.length < 8 := by
            have : BitVec.toNat (8 : BitVec 64) = 8 := rfl; omega
          have hND1 : (nDivsBv + 1).toNat = divs.length + 1 := by
            change (nDivsBv + 1#64).toNat = _
            rw [vkAlg_bv64_add1_toNat (by omega)]; omega
          have hmKU := hmKHide.val; unfold VkCmLoopHeap at hmKU
          obtain ⟨RestD, hmCarv, _, hPushD⟩ := vk_cm_divs_push_carve 0 8
            (Nat.zero_le _) (by omega)
            (fperm% hmKU : (VkCmDivsAt numsPtr stK divs 0 8 ⋆ _) mk)
          clear hmKU hmKHide
          rw [show (2951 : BitVec 64) = 2951#64 from rfl,
            show (33 : BitVec 64) = 33#64 from rfl,
            show nDivsBv = BitVec.ofNat 64 divs.length by
              apply BitVec.eq_of_toNat_eq; rw [vkAlg_bv64_ofNat_toNat (by omega), hNDLen]]
          let RDiv : Mem 64 → Prop :=
            VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + divs.length))) 4 ⋆
            VkCmDivPushRest arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
              outCap stK RestD mR
          have hmCarv' :
              (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + divs.length * 33)))
                 (4 * 33) ⋆
               VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27))
                 (numsPtr + BitVec.ofNat 64 (32 * 2852)) 33 stK curCsK ⋆ RDiv) mk := fperm% hmCarv
          clear hmCarv
          apply vk_cm_copy_to_div_loop_wp (hCopy := hCopy) (hNDivs := hNDLt8) (R := RDiv)
            (hSRo := fun mF hmF => vkAlgScratchHdrRoAt_lift (fperm% hmF : (_ ⋆ Eq mR) mF) hSRo)
            (hm := hmCarv')
          intro dstCs m4 hDstLen hDstIn hDstVal hm4; dsimp only [RDiv] at hm4
          have hCurLe4 := (vk_cm_poly1_buf_lds (fperm% hm4 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27)) _ 33 stK curCsK ⋆ _) m4)).1
          have hm4M : (VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (3240 + divs.length))) 4 ⋆
              (VkAlgNumArrayAt (numsPtr + BitVec.ofNat 64 (32 * (2951 + divs.length * 33))) dstCs ⋆
               VkAlgWordSlots (numsPtr + BitVec.ofNat 64 (32 * (2951 + divs.length * 33)) +
                 BitVec.ofNat 64 (32 * dstCs.length)) (4 * (33 - dstCs.length)) ⋆
               VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27))
                 (numsPtr + BitVec.ofNat 64 (32 * 2852)) 33 stK curCsK ⋆
               VkCmDivPushRest arenaPtr limbsPtr tmpPtr outPtr outCPtr numsPtr polysPtr ratsPtr
                 outCap stK RestD mR)) m4 := fperm% hm4
          obtain ⟨wN4, wP4, oM0, oM1, hmMeta1, hmMeta⟩ :=
            vk_cm_meta_store2 (dk := dBv.toNat) (len := dstCs.length) hm4M
          have hMetaPushA := vk_cm_addr_meta (numsPtr := numsPtr)
            (kBv := BitVec.ofNat 64 divs.length)
            (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; exact hNDLt8)
          rw [vkAlg_bv64_ofNat_toNat (by omega)] at hMetaPushA
          have hDBvEq : BitVec.ofNat 64 dBv.toNat = dBv :=
            BitVec.eq_of_toNat_eq (vkAlg_bv64_ofNat_toNat (by omega))
          have hDivClosed := hPushD hWfK hWfK (vkAlgArenaExtends_refl stK) hD3
            (by unfold vkAlgMaxCycN; omega) (by omega) hDstIn (fperm% hmMeta)
          rw [hDBvEq] at oM1 hmMeta1 hDivClosed
          have hLdCurL4 := (vk_cm_poly1_buf_lds (fperm% hmMeta1 :
            (VkAlgPoly1BufAt (polysPtr + BitVec.ofNat 64 (32 * 27))
              _ 33 stK curCsK ⋆ _) _)).2.2.2.2.2.1
          rw [← hDstLen] at hLdCurL4; clear hm4 hm4M hmMeta1 hmMeta; sym =>
          fsteps_nogrp; ftactic => rw [hMetaPushA]; apply vkAlg_wp_store64 oM0
          fsteps_nogrp; ftactic => apply vkAlg_wp_load64 hLdCurL4
          fsteps_nogrp; ftactic => rw [hMetaPushA]; apply vkAlg_wp_store64 oM1
          fsteps_nogrp; ftactic =>
            have hND1' : (BitVec.ofNat 64 divs.length + 1).toNat = divs.length + 1 := by
              change (BitVec.ofNat 64 divs.length + 1#64).toNat = _
              rw [vkAlg_bv64_add1_toNat (by rw [vkAlg_bv64_ofNat_toNat (by omega)]; omega),
                vkAlg_bv64_ofNat_toNat (by omega)]
            have hCurFull : curCsK.map (vkAlgNumVal stK.limbs) =
                (vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1)).foldl
                  (fun a pair => if dBv.toNat % pair.1 = 0 then vkAlgPoly1MonicDiv a pair.2 else a)
                  (vkAlgCycloRawPoly dBv.toNat) := by
              have h1 := hKInvH.val.2
              have hTLen : (vkAlgCycloDivTable nBv.toNat (dBv.toNat - 1)).length = divs.length :=
                by rw [← hKInvH.val.1, List.length_map]
              rwa [hKFull, ← hTLen, List.take_length] at h1
            exact ⟨stK, curCsK, divs ++ [(dBv.toNat, dstCs)], by rw [hND1']; simp, by simp; omega,
              hWfK, hExt0K, ⟨vk_cm_outer_push_eq hD3 hNDvd hKInvH.val.1 hCurFull hDstVal⟩,
              by unfold VkCmLoopHeap; exact fperm% hDivClosed⟩
    · ftactic =>
        have hSk := vk_cm_outer_skip_eq hD3 (fun h0 => (by assumption : nBv % dBv ≠ 0#64)
          (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_umod, h0]; rfl))) hDInvH.val.1
        exact ⟨stL, curCs, divs, hNDLen, hNDLe, hWfL, hExtL,
          ⟨hSk.1, fun hEq => absurd hEq hSk.2⟩, hmLHide.val⟩
  · ftactic =>
      exact vk_cm_bracket_tail_wp hCopy hBrk hRm hSRo hCloseScr hWfL hExtL hN1 hN2
        (hDInvH.val.2 (by omega)) hQ hmLHide.val

#assert_std3 brep_vkalg_cyclotomic_cos_minpoly_wp

end LeanQbe.T.Examples.BRep.Proofs
