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
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper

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
  have hpreL : pre.length = k := List.length_take_of_le (by c0_grind)
  have hmidL : mid.length = len := by
    dsimp only [mid]; rw [List.length_take, List.length_drop]; c0_grind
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
  refine ⟨by simp [hpreL, hmidL]; c0_grind, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj1 : j < (pre ++ mid').length := by simp [hpreL]; c0_grind
    have hj2 : j < pre.length := by c0_grind
    have hj3 : j < (pre ++ mid' ++ suf).length := by simp [hpreL, hmidL]; c0_grind
    simp only [List.getD, List.getElem?_eq_getElem hj3, List.getElem?_eq_getElem hj2,
      Option.getD_some, List.getElem_append_left hj1, List.getElem_append_left hj2]
  · intro j hj
    have hj1 : k + j < (pre ++ mid').length := by simp [hpreL, hmidL]; c0_grind
    have hj2 : j < mid'.length := by c0_grind
    have hj3 : k + j < (pre ++ mid' ++ suf).length := by simp [hpreL, hmidL]; c0_grind
    have hge : pre.length ≤ k + j := by c0_grind
    simp only [List.getD, List.getElem?_eq_getElem hj3, List.getElem?_eq_getElem hj2,
      Option.getD_some]
    rw [List.getElem_append_left hj1, List.getElem_append_right hge]
    congr 1; c0_grind
  · intro j hj
    have hj3 : k + len + j < (pre ++ mid' ++ suf).length := by simp [hpreL, hmidL]; c0_grind
    have hge : (pre ++ mid').length ≤ k + len + j := by simp [hpreL, hmidL]
    simp only [List.getD, List.getElem?_eq_getElem hj3, List.getElem?_eq_getElem hj,
      Option.getD_some]
    rw [List.getElem_append_right hge]
    congr 1; simp only [List.length_append, hpreL, hmidL]; c0_grind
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


namespace Kit

open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Helpers.Kit
open LeanQbe.T.Examples.BRep.Proofs
open scoped LeanQbe.T.FC

public theorem ad_node_op_of_eq {ws : List (BitVec 64)} {P : Slvs2Problem} {idx : Nat}
    (n : Nat) (hidx : idx < P.nNodes) (hNdEq : P.nodes ⟨idx, hidx⟩ = slvs2ExtractNode ws idx)
    (hOpLt : slvs1GetU32 ws 8 (4 * idx) ≤ 12) (hn : n ≤ 12)
    (heq : BitVec.ofNat 32 (slvs1GetU32 ws 8 (4 * idx)) = BitVec.ofNat 32 n) :
    (P.nodes ⟨idx, hidx⟩).op = (Slvs2Op.ofNat? n).getD .const := by
  have hEqN : slvs1GetU32 ws 8 (4 * idx) = n := by
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)] at h1; exact h1
  rw [hNdEq]; unfold slvs2ExtractNode
  change (Slvs2Op.ofNat? (slvs1GetU32 ws 8 (4 * idx))).getD .const = _
  rw [hEqN]

public theorem ad_node_val_ptr_eq (scrPtr : BitVec 64) (nv : Nat) (hnv : nv ≤ 2048) :
    scrPtr + 512 + (4 * (BitVec.ofNat 32 nv).setWidth 64 + 7 &&& ~~~7) =
      scrPtr + BitVec.ofNat 64 (slvs2OffVal nv) := by
  rw [bv64_align8_4x nv (by c0_grind)]
  unfold slvs2OffVal slvs2TmpBytes slvs2Align8 slvs1Align8
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    show (512 : BitVec 64).toNat = 512 from rfl]
  rw [Nat.add_mod 512, Nat.mod_mod, ← Nat.add_mod]

public theorem fb64List_getD_set_ne {ws : List Fb64Word} {i j : Nat} {w : Fb64Word}
    (hne : j ≠ i) :
    (ws.set i w).getD j slvs2Fb64IndetWord = ws.getD j slvs2Fb64IndetWord := by
  unfold List.getD; rw [List.getElem?_set_ne (Ne.symm hne)]

public theorem fb64List_getD_set_self {ws : List Fb64Word} {i : Nat} {w : Fb64Word}
    (hi : i < ws.length) :
    (ws.set i w).getD i slvs2Fb64IndetWord = w := by
  unfold List.getD; rw [List.getElem?_set_self hi]; rfl

public theorem fb64_exp_le_2p40 {w : Fb64Word} (hwf : w.Wf) (hfin : w.rad_m ≠ fb64IndetRad) :
    Int.ofNat (w.exp.signExtend 64).toInt.natAbs ≤ 2 ^ 40 ∧
    (w.exp.signExtend 64).toInt = w.exp.toInt := by
  have hF := hwf.resolve_left hfin
  have hse : (w.exp.signExtend 64).toInt = w.exp.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have he : w.exp.toInt.natAbs ≤ 2 ^ 29 := by
    have h := hF.2.2; unfold fb64MaxExp at h
    have h1 : (1 <<< 29 : Int) = 2 ^ 29 := by decide
    rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; c0_grind
  exact ⟨by rw [hse]; simp only [Int.ofNat_eq_natCast]; c0_grind, hse⟩

public theorem mem_cast_of {Q P : Mem 64 → Prop} {m1 m2 : Mem 64}
    (_hsrc : Q m1) (h : P m1) (heq : m1 = m2 := by rfl) : P m2 := heq ▸ h

public theorem scr_focus_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} (hk : k < tmps.length)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (Fb64Slot (scrPtr + BitVec.ofNat 64 (16 * k)) ⋆ F) m ∧
      ∀ (w' : Fb64Word) (m' : Mem 64),
        (Fb64WordAt (scrPtr + BitVec.ofNat 64 (16 * k)) w' ⋆ F) m' →
        (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P (tmps.set k w') v2fWs
          valWs resWs dWs jWs ⋆ R) m' := by
  unfold Slvs2ScrMem at hm ⊢
  let rest : Mem 64 → Prop :=
    array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
    Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
    (if P.resOnly then emp
     else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
          Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆ R
  have hm1 : (Slvs2Fb64ArrayAt scrPtr tmps ⋆ rest) m := by dsimp only [rest]; fperm hm
  have hm2 := slvs2Fb64ArrayAt_focus_slot hk hm1
  refine ⟨(Slvs2Fb64ArrayAt scrPtr (tmps.take k) ⋆
      Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (16 * (k + 1))) (tmps.drop (k + 1))) ⋆ rest,
    hm2, fun w' m' hm' => ?_⟩
  have hm3 : (Slvs2Fb64ArrayAt scrPtr (tmps.set k w') ⋆ rest) m' :=
    slvs2Fb64ArrayAt_set hk w' (by fperm hm')
  dsimp only [rest] at hm3; fperm hm3

public theorem scr_read_tmp {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < tmps.length) (hwf : (tmps.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * j)) (tmps.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt scrPtr tmps ⋆
      (array64 inPtr ws ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

public theorem scr_read_val {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)} {P : Slvs2Problem}
    {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat}
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P tmps v2fWs valWs resWs dWs jWs ⋆ R) m)
    (hj : j < valWs.length) (hwf : (valWs.getD j slvs2Fb64IndetWord).Wf) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars) + BitVec.ofNat 64 (16 * j))
      (valWs.getD j slvs2Fb64IndetWord) := by
  unfold Slvs2ScrMem at hm
  have hm' : (Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffVal P.nVars)) valWs ⋆
      (array64 inPtr ws ⋆ Slvs2Fb64ArrayAt scrPtr tmps ⋆ array (t := i32) (scrPtr + 512#64) v2fWs ⋆
       Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffRes P.nVars P.nNodes)) resWs ⋆
       (if P.resOnly then emp
        else Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffD P.nVars P.mEqs P.nNodes)) dWs ⋆
             Slvs2Fb64ArrayAt (scrPtr + BitVec.ofNat 64 (slvs2OffJ P.nVars P.mEqs P.nNodes)) jWs) ⋆
       R)) m := by fperm hm
  exact slvs2Fb64ArrayAt_reads hj hm' hwf

public theorem slvs2_validInput_extract {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) :
    slvs2CheckHeader ws = true ∧
    slvs2CheckPayload ws (if P.isV2 then 12 else 8) P.flags P.nVars P.mEqs P.nNodes P.nConsts
      P.nGuards = true ∧
    P.flags = slvs1GetU32 ws 0 2 ∧
    P.nVars = slvs1GetU32 ws 0 3 ∧
    P.mEqs = slvs1GetU32 ws 0 4 ∧
    P.nNodes = slvs1GetU32 ws 0 5 ∧
    P.nConsts = slvs1GetU32 ws 0 6 ∧
    P.nGuards = slvs1GetU32 ws 0 7 ∧
    ws.length * 8 = slvs1ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards ∧
    ws.length < 2 ^ 56 ∧
    P.epsRes = f64BitsToRat (ws.getD 4 0#64) ∧
    P.kappaMax = f64BitsToRat (ws.getD 5 0#64) ∧
    (∀ i : Fin P.nNodes, P.nodes i = slvs2ExtractNode ws i.val) ∧
    (∀ k : Fin P.nConsts, P.consts k = f64BitsToRat (ws.getD (8 + 2 * P.nNodes + k.val) 0#64)) ∧
    (let wEq := 8 + 2 * P.nNodes + P.nConsts
     let mU32 := slvs1Align8 (4 * P.mEqs) / 8
     let wFree := wEq + mU32
     let wXStar := wFree + mU32
     let wBRad := wXStar + P.nVars
     let wRMat := wBRad + P.mEqs
     let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
     let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
     (∀ r : Fin P.mEqs, (P.eqRoots r).val = slvs1GetU32 ws wEq r.val) ∧
     (∀ c : Fin P.mEqs, (P.freeIdx c).val = slvs1GetU32 ws wFree c.val) ∧
     (∀ v : Fin P.nVars, P.xStar v = f64BitsToRat (ws.getD (wXStar + v.val) 0#64) ∧
       f64BitsIsFinite (ws.getD (wXStar + v.val) 0#64) = true) ∧
     (∀ c : Fin P.mEqs, P.boxRad c = f64BitsToRat (ws.getD (wBRad + c.val) 0#64) ∧
       slvs1F64IsNonneg (ws.getD (wBRad + c.val) 0#64) = true) ∧
     (P.resOnly = false → ∀ r c : Fin P.mEqs,
       P.rMat r c = f64BitsToRat (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) ∧
       f64BitsIsFinite (ws.getD (wRMat + (r.val * P.mEqs + c.val)) 0#64) = true) ∧
     (P.boxGdt = true → ∀ k : Fin P.nVars,
       P.xRad k = f64BitsToRat (ws.getD (wXRad + k.val) 0#64) ∧
       slvs1F64IsNonneg (ws.getD (wXRad + k.val) 0#64) = true) ∧
     (P.boxGdt = true → ∀ g : Fin P.nGuards,
       (P.guardRoots g).val = slvs1GetU32 ws wGuard g.val)) := by
  have h := decodeSlvs2Words_valid_and_extract hV
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

public theorem validInput_valid {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) : P.Valid :=
  (decodeSlvs2Words_valid_and_extract hV).1

public theorem wp_join0_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hbody : ∀ J : Cont [], wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ J : Cont [], wp Γ Q X (Expr.jump J ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state0 (α := Unit) (Inv := fun _ m' => m' = m)
    (fun J _ _ hEq => hEq ▸ hbody J)
    (fun J hJ => hentry J (hJ () m rfl))

public theorem ad_node_trig_a_lt {ws : List (BitVec 64)} {P : Slvs2Problem} {idx aNat : Nat}
    (hidx : idx < P.nNodes) (hNd : (P.nodes ⟨idx, hidx⟩).ValidWireAt P.isV2 P.nVars P.nConsts idx)
    (hNdEq : P.nodes ⟨idx, hidx⟩ = slvs2ExtractNode ws idx)
    (hOpLt : slvs1GetU32 ws 8 (4 * idx) ≤ 12) (haEq : (P.nodes ⟨idx, hidx⟩).a = aNat)
    (hTrigC : slvs1GetU32 ws 8 (4 * idx) = 9 ∨ slvs1GetU32 ws 8 (4 * idx) = 10 ∨
      slvs1GetU32 ws 8 (4 * idx) = 11 ∨ slvs1GetU32 ws 8 (4 * idx) = 12) :
    aNat < idx := by
  have hnd := hNd.2
  rcases hTrigC with h | h | h | h
  · have hop := ad_node_op_of_eq 9 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := ad_node_op_of_eq 10 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := ad_node_op_of_eq 11 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1
  · have hop := ad_node_op_of_eq 12 hidx hNdEq hOpLt (by decide) (by rw [h])
    rw [hop, haEq] at hnd; exact hnd.1

public theorem scr_read_tmp_set0_after1 {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {w0 w1 : Fb64Word} (hL : tmps.length = slvs2TmpBalls)
    (hwf0 : w0.Wf)
    (hm : (array64 inPtr ws ⋆ Slvs2ScrMem scrPtr P ((tmps.set 0 w0).set 1 w1) v2fWs
      valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m scrPtr w0 := by
  have h := scr_read_tmp hm (j := 0) (by rw [List.length_set, List.length_set, hL]; decide)
    (by rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide)]
        exact hwf0)
  rw [fb64List_getD_set_ne (by decide), fb64List_getD_set_self (by rw [hL]; decide),
    show scrPtr + BitVec.ofNat 64 (16 * 0) = scrPtr by simp] at h
  exact h

public theorem scr_read_tmp_set_self {inPtr scrPtr : BitVec 64} {ws : List (BitVec 64)}
    {P : Slvs2Problem} {tmps valWs resWs dWs jWs : List Fb64Word} {v2fWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Nat} {w : Fb64Word} (hk : k < tmps.length) (hwf : w.Wf)
    (hm : (array64 inPtr ws ⋆
      Slvs2ScrMem scrPtr P (tmps.set k w) v2fWs valWs resWs dWs jWs ⋆ R) m) :
    Fb64Reads m (scrPtr + BitVec.ofNat 64 (16 * k)) w := by
  have h := scr_read_tmp hm (j := k) (by rw [List.length_set]; exact hk)
    (by rw [fb64List_getD_set_self hk]; exact hwf)
  rwa [fb64List_getD_set_self hk] at h

public theorem ad_node_op_le_12 {ws : List (BitVec 64)} {P : Slvs2Problem} {idx : Nat}
    (hV : Slvs2ValidInput ws P) (hidx : idx < P.nNodes) :
    slvs1GetU32 ws 8 (4 * idx) ≤ 12 := by
  have hpay := (slvs2_validInput_extract hV).2.1
  unfold slvs2CheckPayload slvs2CheckPayloadCore at hpay
  simp only [Bool.and_eq_true] at hpay
  have hchk := slvs1_allFin_sound _ hpay.1.1.1.1.1.1 ⟨idx, hidx⟩
  unfold slvs2CheckNodeWord at hchk; dsimp only at hchk
  by_cases hbad : (slvs2GetU32 ws 8 (4 * idx + 3) != 0 ||
      slvs2GetU32 ws 8 (4 * idx) > (if P.isV2 then 12 else 8)) = true
  · rw [hbad] at hchk; cases hchk
  · simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hbad
    cases hp : P.isV2 <;> rw [hp] at hbad <;> simp at hbad <;>
      change slvs2GetU32 ws 8 (4 * idx) ≤ 12 <;> c0_grind

public theorem slvs1_valid_word_bounds {ws : List (BitVec 64)} {P : Slvs2Problem}
    (hV : Slvs2ValidInput ws P) :
    let mU32 := slvs1Align8 (4 * P.mEqs) / 8
    let wConsts := 8 + 2 * P.nNodes
    let wEq := wConsts + P.nConsts
    let wFree := wEq + mU32
    let wXStar := wFree + mU32
    let wBRad := wXStar + P.nVars
    let wRMat := wBRad + P.mEqs
    let wXRad := wRMat + (if P.resOnly then 0 else P.mEqs * P.mEqs)
    let wGuard := wXRad + (if P.boxGdt then P.nVars else 0)
    wGuard + (if P.boxGdt ∧ P.nGuards > 0 then slvs1Align8 (4 * P.nGuards) / 8 else 0) =
      ws.length := by
  have hE := slvs2_validInput_extract hV
  have hlen := hE.2.2.2.2.2.2.2.2.1
  have hfl := (validInput_valid hV).hflags
  have hws8 : 8 ≤ ws.length := by
    have hh := hE.1; unfold slvs2CheckHeader at hh
    by_cases h8 : ws.length < 8
    · rw [ite_eq_left h8] at hh; cases hh
    · c0_grind
  have hval : slvs1ValidDims P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = true :=
    Classical.byContradiction fun hnf => by
      have h0 : slvs1ExpectedBytes P.flags P.nVars P.mEqs P.nNodes P.nConsts P.nGuards = 0 := by
        unfold slvs1ExpectedBytes; rw [ite_eq_right hnf]
      c0_grind
  unfold slvs1ExpectedBytes slvs1PayloadBytesRaw slvs1HdrBytes at hlen
  rw [ite_eq_left hval] at hlen
  have ha1 := slvs1Align8_div8_mul8 (4 * P.mEqs)
  have ha2 := slvs1Align8_div8_mul8 (4 * P.nGuards)
  rw [← hfl.2.1, ← hfl.2.2, Nat.mul_assoc 8 P.mEqs P.mEqs] at hlen; dsimp only
  rcases Bool.eq_false_or_eq_true P.resOnly with hro | hro <;>
    rcases Bool.eq_false_or_eq_true P.boxGdt with hbg | hbg <;> by_cases hng0 : 0 < P.nGuards <;>
    simp only [hro, hbg, hng0, Bool.false_eq_true, and_self, and_false, false_and,
      ↓reduceIte] at hlen ⊢ <;> c0_grind

end Kit

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Slvs2Helpers
