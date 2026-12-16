/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Spec.Slvs2CheckSpecs
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Wire
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckHelpers
public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
public import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.Slvs2CheckHelpers`: Shared FrameCalc V2.10 Memory & Wire Helpers for `SLVS2`

Reuses `KrawczykCheckHelpers.lean` and adds:
1. `slvs2Fb64ArrayAt_eq` bridge (`Slvs2Fb64ArrayAt = Specs.Fb64ArrayAt`) plus `slice`/`unslice`
   helpers for disjoint `BrepFb64` scratch workspaces (`work + k` in trig WPs).
2. `Slvs2ValPrefixOk` → `Slvs2DagValIvOk` / `Slvs2DagStrictValIvOk` and `Slvs2ValidInput` bridges.
3. Common `BitVec 64` pointer arithmetic & `loadVal` helpers for `inBuf` and `Slvs2ScrMem`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Ref
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

public section

/-! ## 1. `Slvs2Fb64ArrayAt` Bridge & Sub-Slice Workspace Helpers -/

theorem slvs2Fb64ArrayAt_eq (p : BitVec 64) :
    ∀ ws : List Fb64Word, Slvs2Fb64ArrayAt p ws = Specs.Fb64ArrayAt p ws
  | [] => rfl
  | w :: rest => by
    simp only [Slvs2Fb64ArrayAt, Specs.Fb64ArrayAt, slvs2Fb64ArrayAt_eq (p + 16#64) rest]

theorem slvs2Fb64ArrayAt_append (p : BitVec 64) (xs ys : List Fb64Word) :
    Slvs2Fb64ArrayAt p (xs ++ ys) =
      (Slvs2Fb64ArrayAt p xs ⋆ Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 (16 * xs.length)) ys) := by
  simp only [slvs2Fb64ArrayAt_eq]
  exact fb64ArrayAt_append p xs ys

theorem slvs2Fb64ArrayAt_split {p : BitVec 64} (ws : List Fb64Word) (i : Nat) (hi : i < ws.length) :
    Slvs2Fb64ArrayAt p ws =
      (Fb64WordAt (p + BitVec.ofNat 64 (16 * i)) (ws[i]'hi) ⋆
       (Slvs2Fb64ArrayAt p (ws.take i) ⋆
        Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (ws.drop (i + 1)))) := by
  simp only [slvs2Fb64ArrayAt_eq]
  exact fb64ArrayAt_split ws i hi

theorem slvs2Fb64ArrayAt_set {p : BitVec 64} {ws : List Fb64Word} {i : Nat} (hi : i < ws.length)
    (w' : Fb64Word) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64WordAt (p + BitVec.ofNat 64 (16 * i)) w' ⋆
           (Slvs2Fb64ArrayAt p (ws.take i) ⋆
            Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (ws.drop (i + 1))) ⋆ R) m) :
    (Slvs2Fb64ArrayAt p (ws.set i w') ⋆ R) m := by
  simp only [slvs2Fb64ArrayAt_eq] at hm ⊢
  exact fb64ArrayAt_set hi w' hm

theorem slvs2Fb64ArrayAt_reads {p : BitVec 64} {ws : List Fb64Word} {i : Nat} (hi : i < ws.length)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Slvs2Fb64ArrayAt p ws ⋆ R) m) (hwf : (ws.getD i slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (p + BitVec.ofNat 64 (16 * i)) (ws.getD i slvs2Fb64IndetWord) := by
  rw [slvs2Fb64ArrayAt_eq] at hm
  exact fb64ArrayAt_reads hi hm hwf

theorem slvs2Fb64ArrayAt_focus_slot {p : BitVec 64} {ws : List Fb64Word} {i : Nat}
    (hi : i < ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Slvs2Fb64ArrayAt p ws ⋆ R) m) :
    (Fb64Slot (p + BitVec.ofNat 64 (16 * i)) ⋆
      ((Slvs2Fb64ArrayAt p (ws.take i) ⋆
        Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (i + 1))) (ws.drop (i + 1))) ⋆ R)) m := by
  simp only [slvs2Fb64ArrayAt_eq] at hm ⊢
  exact fb64ArrayAt_focus_slot hi hm

/-- Split a contiguous `Slvs2Fb64ArrayAt p ws` into `(take k, subslice [k, k+len), drop (k+len))`
for passing `p + 16*k` as a scratch workspace of length `len`! -/
theorem slvs2Fb64ArrayAt_slice {p : BitVec 64} {ws : List Fb64Word} {k len : Nat}
    (hkl : k + len ≤ ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Slvs2Fb64ArrayAt p ws ⋆ R) m) :
    let pre := ws.take k
    let mid := (ws.drop k).take len
    let suf := ws.drop (k + len)
    pre.length = k ∧ mid.length = len ∧ suf.length = ws.length - (k + len) ∧
    (Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 (16 * k)) mid ⋆
     (Slvs2Fb64ArrayAt p pre ⋆
      Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (k + len))) suf ⋆ R)) m := by
  intro pre mid suf
  have hpreL : pre.length = k := List.length_take_of_le (by omega)
  have hmidL : mid.length = len := by
    dsimp only [mid]; rw [List.length_take, List.length_drop]; omega
  have hsufL : suf.length = ws.length - (k + len) := List.length_drop
  have hwsEq : ws = pre ++ (mid ++ suf) := by
    dsimp only [pre, mid, suf]
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hwsEq, slvs2Fb64ArrayAt_append, slvs2Fb64ArrayAt_append, hpreL, hmidL] at hm
  have hptr : p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (16 * len) =
      p + BitVec.ofNat 64 (16 * (k + len)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hptr] at hm
  exact ⟨hpreL, hmidL, hsufL, by fperm hm⟩

/-- Re-assemble `Slvs2Fb64ArrayAt p` after a callee updates a length-`len` slice at offset `k`. -/
theorem slvs2Fb64ArrayAt_unslice {p : BitVec 64} {pre mid' suf : List Fb64Word} {k len : Nat}
    (hpreL : pre.length = k) (hmidL : mid'.length = len)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 (16 * k)) mid' ⋆
           (Slvs2Fb64ArrayAt p pre ⋆
            Slvs2Fb64ArrayAt (p + BitVec.ofNat 64 (16 * (k + len))) suf ⋆ R)) m) :
    (pre ++ mid' ++ suf).length = k + len + suf.length ∧
    (∀ j : Nat, j < k → (pre ++ mid' ++ suf).getD j slvs2Fb64IndetWord =
      pre.getD j slvs2Fb64IndetWord) ∧
    (∀ j : Nat, j < len → (pre ++ mid' ++ suf).getD (k + j) slvs2Fb64IndetWord =
      mid'.getD j slvs2Fb64IndetWord) ∧
    (∀ j : Nat, j < suf.length → (pre ++ mid' ++ suf).getD (k + len + j) slvs2Fb64IndetWord =
      suf.getD j slvs2Fb64IndetWord) ∧
    (Slvs2Fb64ArrayAt p (pre ++ mid' ++ suf) ⋆ R) m := by
  have hptr : p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 (16 * len) =
      p + BitVec.ofNat 64 (16 * (k + len)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  refine ⟨by simp [hpreL, hmidL]; omega, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj1 : j < (pre ++ mid').length := by simp [hpreL]; omega
    have hj2 : j < pre.length := by omega
    have hj3 : j < (pre ++ mid' ++ suf).length := by simp [hpreL, hmidL]; omega
    simp only [List.getD, List.getElem?_eq_getElem hj3, List.getElem?_eq_getElem hj2,
      Option.getD_some, List.getElem_append_left hj1, List.getElem_append_left hj2]
  · intro j hj
    have hj1 : k + j < (pre ++ mid').length := by simp [hpreL, hmidL]; omega
    have hj2 : j < mid'.length := by omega
    have hj3 : k + j < (pre ++ mid' ++ suf).length := by simp [hpreL, hmidL]; omega
    have hge : pre.length ≤ k + j := by omega
    simp only [List.getD, List.getElem?_eq_getElem hj3, List.getElem?_eq_getElem hj2,
      Option.getD_some]
    rw [List.getElem_append_left hj1, List.getElem_append_right hge]
    congr 1; omega
  · intro j hj
    have hj3 : k + len + j < (pre ++ mid' ++ suf).length := by simp [hpreL, hmidL]; omega
    have hge : (pre ++ mid').length ≤ k + len + j := by simp [hpreL, hmidL]
    simp only [List.getD, List.getElem?_eq_getElem hj3, List.getElem?_eq_getElem hj,
      Option.getD_some]
    rw [List.getElem_append_right hge]
    congr 1; simp only [List.length_append, hpreL, hmidL]; omega
  · rw [List.append_assoc, slvs2Fb64ArrayAt_append, slvs2Fb64ArrayAt_append, hpreL, hmidL, hptr]
    fperm hm

theorem slvs2Fb64ArrayAt_of_bytes (n : Nat) (p : BitVec 64) (bs : List UInt8) (m : Mem 64)
    (hlen : bs.length = 16 * n) (hnLt : n < 2 ^ 56) (hm : bytes p bs m) :
    ∃ ws : List Fb64Word, ws.length = n ∧ Slvs2Fb64ArrayAt p ws m := by
  obtain ⟨ws, hL, hM⟩ := fb64ArrayAt_of_bytes n p bs m hlen hnLt hm
  exact ⟨ws, hL, by rwa [slvs2Fb64ArrayAt_eq]⟩

theorem slvs2Fb64ArrayAt_to_bytes (p : BitVec 64) (ws : List Fb64Word) (m : Mem 64)
    (hlt : ws.length < 2 ^ 56) (hm : Slvs2Fb64ArrayAt p ws m) :
    ∃ bs : List UInt8, bs.length = 16 * ws.length ∧ bytes p bs m := by
  rw [slvs2Fb64ArrayAt_eq] at hm
  exact fb64ArrayAt_to_bytes p ws m hlt hm

/-! ## 2. `Slvs2ValPrefixOk` → `Slvs2DagValIvOk` Bridge & `Slvs2ScrMem` Helpers -/

theorem slvs2ValPrefixOk_full_to_dagValIvOk {P : Slvs2Problem} {useBoxRad : Bool}
    {valWs : List Fb64Word} (h : Slvs2ValPrefixOk P useBoxRad valWs P.nNodes) :
    Slvs2DagValIvOk P.toSlvs2Dag (slvs2BoxXIv P useBoxRad) (slvs2Fb64ListToKrawIv valWs) := by
  intro i
  have hi := (h i i.isLt).2.2
  dsimp only [Slvs2Problem.toSlvs2Dag]
  exact hi

theorem slvs2_inBuf_load_u32_at {inPtr : BitVec 64} {ws : List (BitVec 64)} {w0 j : Nat}
    (hj : 2 * w0 + j < 2 * ws.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 inPtr ws ⋆ R) m) :
    loadVal m i32 (inPtr + BitVec.ofNat 64 (8 * w0 + 4 * j)) =
      some (BitVec.ofNat 32 (slvs2GetU32 ws w0 j)) :=
  inBuf_load_u32_at hj hm

theorem slvs2Align8_bv_eq (x : BitVec 64) (hx : x.toNat + 7 < 2 ^ 64) :
    ((x + 7#64) &&& ~~~7#64) = BitVec.ofNat 64 (slvs2Align8 x.toNat) :=
  slvs1Align8_bv_eq x hx

theorem slvs2_fb64WordAt_eq_of_set_getD {ws : List Fb64Word} {i : Nat} {w' : Fb64Word}
    (hi : i < ws.length) :
    (ws.set i w').getD i slvs2Fb64IndetWord = w' := by
  simp [List.getD, hi]

theorem slvs2_fb64_set_getD_ne {ws : List Fb64Word} {i j : Nat} {w' : Fb64Word} (hne : j ≠ i) :
    (ws.set i w').getD j slvs2Fb64IndetWord = ws.getD j slvs2Fb64IndetWord := by
  simp only [List.getD, List.getElem?_set_ne (Ne.symm hne)]

/-- Copy all 3 fields of a concrete `Fb64Word` from `srcPtr` into a disjoint `Fb64Slot dstPtr`. -/
theorem fb64Slot_copy {dstPtr srcPtr : BitVec 64} {w : Fb64Word} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64Slot dstPtr ⋆ Fb64WordAt srcPtr w ⋆ R) m) :
    let m1 := storeMem m i64 dstPtr w.mid_m
    let m2 := storeMem m1 i32 (dstPtr + 8#64) w.rad_m
    let m3 := storeMem m2 i32 (dstPtr + 12#64) w.exp
    loadVal m i64 srcPtr = some w.mid_m ∧
    storeOk m i64 dstPtr ∧
    loadVal m1 i32 (srcPtr + 8#64) = some w.rad_m ∧
    storeOk m1 i32 (dstPtr + 8#64) ∧
    loadVal m2 i32 (srcPtr + 12#64) = some w.exp ∧
    storeOk m2 i32 (dstPtr + 12#64) ∧
    (Fb64WordAt dstPtr w ⋆ Fb64WordAt srcPtr w ⋆ R) m3 := by
  have hm' : (Fb64Slot dstPtr ⋆ (Fb64WordAt srcPtr w ⋆ R)) m := by fperm hm
  obtain ⟨m1, m2, hu, hd, ⟨m0, r0, e0, hm1⟩, hm2⟩ := sep_iff.mp hm'
  have h0 : ((cell64 dstPtr m0 ⋆ cell (t := i32) (dstPtr + 8#64) r0 ⋆
      cell (t := i32) (dstPtr + 12#64) e0) ⋆ (Fb64WordAt srcPtr w ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hld0 : loadVal m i64 srcPtr = some w.mid_m := by
    have h0' := h0; unfold Fb64WordAt at h0'
    exact loadVal_cell64 (by fperm h0')
  have hf0 : (cell64 dstPtr m0 ⋆ (cell (t := i32) (dstPtr + 8#64) r0 ⋆
      cell (t := i32) (dstPtr + 12#64) e0 ⋆ Fb64WordAt srcPtr w ⋆ R)) m := by fperm h0
  obtain ⟨hok0, hst1⟩ := store_cell64 w.mid_m hf0
  have hld1 : loadVal (storeMem m i64 dstPtr w.mid_m) i32 (srcPtr + 8#64) = some w.rad_m := by
    have h1' := hst1; unfold Fb64WordAt at h1'
    exact loadVal_cell (t := i32) (by decide) (by fperm h1')
  have hf1 : (cell (t := i32) (dstPtr + 8#64) r0 ⋆ (cell64 dstPtr w.mid_m ⋆
      cell (t := i32) (dstPtr + 12#64) e0 ⋆ Fb64WordAt srcPtr w ⋆ R))
      (storeMem m i64 dstPtr w.mid_m) := by fperm hst1
  obtain ⟨hok1, hst2⟩ := store_cell (t := i32) w.rad_m (by decide) hf1
  have hld2 : loadVal (storeMem (storeMem m i64 dstPtr w.mid_m) i32 (dstPtr + 8#64) w.rad_m)
      i32 (srcPtr + 12#64) = some w.exp := by
    have h2' := hst2; unfold Fb64WordAt at h2'
    exact loadVal_cell (t := i32) (by decide) (by fperm h2')
  have hf2 : (cell (t := i32) (dstPtr + 12#64) e0 ⋆ (cell64 dstPtr w.mid_m ⋆
      cell (t := i32) (dstPtr + 8#64) w.rad_m ⋆ Fb64WordAt srcPtr w ⋆ R))
      (storeMem (storeMem m i64 dstPtr w.mid_m) i32 (dstPtr + 8#64) w.rad_m) := by fperm hst2
  obtain ⟨hok2, hst3⟩ := store_cell (t := i32) w.exp (by decide) hf2
  refine ⟨hld0, hok0, hld1, hok1, hld2, hok2, ?_⟩
  unfold Fb64WordAt at hst3 ⊢; fperm hst3

end

#assert_std3 slvs2Fb64ArrayAt_eq
#assert_std3 slvs2Fb64ArrayAt_append
#assert_std3 slvs2Fb64ArrayAt_split
#assert_std3 slvs2Fb64ArrayAt_set
#assert_std3 slvs2Fb64ArrayAt_reads
#assert_std3 slvs2Fb64ArrayAt_focus_slot
#assert_std3 slvs2Fb64ArrayAt_slice
#assert_std3 slvs2Fb64ArrayAt_unslice
#assert_std3 slvs2Fb64ArrayAt_of_bytes
#assert_std3 slvs2Fb64ArrayAt_to_bytes
#assert_std3 slvs2ValPrefixOk_full_to_dagValIvOk
#assert_std3 slvs2_inBuf_load_u32_at
#assert_std3 slvs2Align8_bv_eq

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
