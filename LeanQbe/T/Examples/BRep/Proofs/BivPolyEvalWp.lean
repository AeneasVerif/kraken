/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.BivPoly
public import LeanQbe.T.Examples.BRep.Spec.BivPoly
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
import LeanQbe.T.Examples.BRep.Proofs.BivPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Exact Rational Specializations (`BRep/Proofs/BivPolyEvalWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`framecalc.check true`, `framecalc.foldPk true`,
`<= std3`, `0 sorry`, `#assert_std3`) WP proofs for the `2` rational specialization kernels in
`BRep/Src/BivPoly.lean`:
1. `brep_biv_eval_t_rat_wp`
2. `brep_biv_eval_s_rat_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.BivPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Heap, Arena, `BigRat`, & `fmpz_poly` Helpers -/

private def evalOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p n

private theorem bv24_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (24 * a) + BitVec.ofNat 64 (24 * b) =
      p + BitVec.ofNat 64 (24 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem bv24_step (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 (24 * k) + 24#64 = p + BitVec.ofNat 64 (24 * (k + 1)) := by
  have h := bv24_add p k 1; simpa using h

private theorem bv24_zero (p : BitVec 64) : p + BitVec.ofNat 64 (24 * 0) = p := by simp

private theorem bv24_mul_eq (k : BitVec 64) :
    k * (24 : BitVec 64) = BitVec.ofNat 64 (24 * k.toNat) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; simp [Nat.mul_comm]

private theorem bv8_mul_eq (k : BitVec 64) :
    k * (8 : BitVec 64) = BitVec.ofNat 64 (8 * k.toNat) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; simp [Nat.mul_comm]

private theorem bv_ult_eq_true_lt {a b : BitVec 64} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  unfold BitVec.ult at h; simp at h; exact h

private theorem bv_ult_eq_false_le {a b : BitVec 64} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; simp at h; exact h

private theorem bv_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - (1 : BitVec 64)).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp

private theorem bv_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  have h2 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h1] at hxs; fperm hxs

private theorem region24_init_slot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 0#64) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) ∧
    (FmpzPolySlot p ⋆ R)
      (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
        i64 (p + 16#64) 0#64) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hr, hm2⟩
  obtain ⟨w0, w1, w2, hcells⟩ := region24_to_cells hr
  have hflat : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hcells, hm2⟩; fperm h0
  obtain ⟨hst0, hm1⟩ := store_cell64 0#64 (by framecalc using hflat : (cell64 p w0 ⋆ _) m)
  let m1' := storeMem m i64 p 0#64
  have hm1' : (cell64 p 0#64 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m1' := by fperm hm1
  obtain ⟨hst1, hm2'⟩ := store_cell64 0#64
    (by framecalc using hm1' : (cell64 (p + 8#64) w1 ⋆ _) m1')
  let m2' := storeMem m1' i64 (p + 8#64) 0#64
  have hm2'' : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) w2 ⋆ R) m2' := by
    fperm hm2'
  obtain ⟨hst2, hm3⟩ := store_cell64 0#64 (by
    framecalc using hm2'' : (cell64 (p + 16#64) w2 ⋆ _) m2')
  let m3' := storeMem m2' i64 (p + 16#64) 0#64
  refine ⟨hst0, hst1, hst2, ?_⟩
  have h0 : ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64) ⋆ R) m3' := by
    fperm hm3
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, fmpzPolyEmptySlot_to_slot ⟨0#64, hma⟩, hmb⟩

private theorem arena_retire_pred {arenaPtr : BitVec 64} {ar : ArenaState}
    {P R : Mem 64 → Prop} {m : Mem 64} (hArWf : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ P ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ R) m := by
  obtain ⟨D, hD⟩ := withDom_intro (by fperm hm : (P ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) m)
  have hM := withDom_toMemDom hD
  exact ⟨ar.retire D, ArenaState.Wf.retire hArWf, ArenaState.Extends.retire ar D,
    arena_absorb_memDom (by fperm hM)⟩

private theorem ctx_retire_pred {ctxPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P R : Mem 64 → Prop} {m : Mem 64} (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ P ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintPolyCtxAt ctxPtr st ar' ⋆ R) m := by
  obtain ⟨poolPtr, arenaPtr, hUnp⟩ := flintPolyCtx_unpack
    (by fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆ (P ⋆ R)) m)
  obtain ⟨ar', hAr'Wf, hExt, hRet⟩ := arena_retire_pred hArWf
    (by fperm hUnp : (FlintArenaAt arenaPtr ar ⋆ P ⋆
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆ R)) m)
  exact ⟨ar', hAr'Wf, hExt,
    flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m) (by fperm hRet)⟩

private theorem fmpzPolyArrayAt_append {st : PoolState} (p : BitVec 64) (A B : BivZPoly) :
    FmpzPolyArrayAt st p (A ++ B) =
      (FmpzPolyArrayAt st p A ⋆ FmpzPolyArrayAt st (p + BitVec.ofNat 64 (24 * A.length)) B) := by
  induction A generalizing p with
  | nil =>
    funext m; apply propext
    simp only [List.nil_append, List.length_nil, bv24_zero, FmpzPolyArrayAt]
    constructor <;> intro h <;> fperm h
  | cons c cs ih =>
    funext m; apply propext
    simp only [List.cons_append, List.length_cons, FmpzPolyArrayAt, ih (p + 24#64)]
    have hp : p + 24#64 + BitVec.ofNat 64 (24 * cs.length) =
        p + BitVec.ofNat 64 (24 * (cs.length + 1)) := by
      have := bv24_add p 1 cs.length; simpa [Nat.add_comm] using this
    rw [hp]; constructor <;> intro h <;> fperm h

private theorem fmpzPolyArrayAt_split_idx {st : PoolState} (p : BitVec 64) {F : BivZPoly}
    {i : Nat} (hi : i < F.length) :
    FmpzPolyArrayAt st p F =
      (FmpzPolyArrayAt st p (F.take i) ⋆
       FmpzPolyAt st (p + BitVec.ofNat 64 (24 * i)) (F[i]'hi) ⋆
       FmpzPolyArrayAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (F.drop (i + 1))) := by
  have hsp : F = F.take i ++ (F[i]'hi :: F.drop (i + 1)) := by
    have h1 := (List.take_append_drop i F).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  have h1 := congrArg (FmpzPolyArrayAt st p) hsp
  rw [h1, fmpzPolyArrayAt_append, List.length_take_of_le (by omega)]
  funext m; apply propext; simp only [FmpzPolyArrayAt, bv24_step]
  constructor <;> intro h <;> fperm h

private theorem fmpzPolyArrayAt_mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {F : BivZPoly} {m : Mem 64},
      FmpzPolyArrayAt st p F m → FmpzPolyArrayAt st' p F m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzPolyAt.mono hExt h1, fmpzPolyArrayAt_mono hExt h2⟩

private theorem fmpzPolyArrayAt_mono_sep {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (FmpzPolyArrayAt st p F ⋆ R) m) : (FmpzPolyArrayAt st' p F ⋆ R) m :=
  sep_mono (fun _ ha => fmpzPolyArrayAt_mono hExt ha) hm

private theorem bivPolyAt_mono {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : BivPolyAt st p F m) : BivPolyAt st' p F m := by
  rcases hm with ⟨hN, cPtr, alloc, hLe, h56, hB⟩
  refine ⟨hN, cPtr, alloc, hLe, h56, ?_⟩
  have h1 := fmpzPolyArrayAt_mono_sep hExt
    (by framecalc using hB : (FmpzPolyArrayAt st cPtr F ⋆ _) m)
  fperm h1

private theorem bivPolyAt_mono_sep {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BivPolyAt st p F ⋆ R) m) : (BivPolyAt st' p F ⋆ R) m :=
  sep_mono (fun _ h => bivPolyAt_mono hExt h) hm

private theorem bigRatAt_mono_sep {st st' : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BigRat.At st p q ⋆ R) m) : (BigRat.At st' p q ⋆ R) m :=
  sep_mono (fun _ h => BigRat.At.mono hExt h) hm

private theorem bigRatAt_load_num_den {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hNum hDen : BitVec 64,
      BigInt.Denotes st hNum q.num ∧ BigInt.Denotes st hDen (Int.ofNat q.den) ∧
      loadVal m i64 p = some hNum ∧ loadVal m i64 (p + 8#64) = some hDen := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hNum, hDen, hCells, hDn, hDd⟩, hm2⟩
  have hFlat : (cell64 p hNum ⋆ cell64 (p + 8#64) hDen ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hCells, hm2⟩; fperm h0
  exact ⟨hNum, hDen, hDn, hDd, loadVal_cell64 (by framecalc using hFlat),
    loadVal_cell64 (by framecalc using hFlat)⟩

private theorem fmpzPolyAt_to_withDom_slotCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (al : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolySlotCap p al) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hP, hm2⟩
  obtain ⟨al, hcap⟩ := fmpzPolyAt_to_atCap hP
  obtain ⟨D, hD⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyAtCap_to_slotCap hcap, hm2⟩)
  exact ⟨al, D, hD⟩

private theorem fmpzPolySlot_to_withDom_slotCap {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolySlot p ⋆ R) m) :
    ∃ (al : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolySlotCap p al) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨al, hcap⟩, hm2⟩
  obtain ⟨D, hD⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨al, D, hD⟩

private theorem withDom_atCap_to_at {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {al : Nat} {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P al) D ⋆ R) m) : (FmpzPolyAt st p P ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolyAtCap_to_at h) (withDom_elim hm)

private theorem withDom_slotCap_to_slot {p : BitVec 64} {al : Nat}
    {D : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p al) D ⋆ R) m) : (FmpzPolySlot p ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolySlotCap_to_slot h) (withDom_elim hm)

private theorem fmpzPolyAt_to_slot_sep {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    (FmpzPolySlot p ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolyAt_to_slot h) hm

private theorem fmpzPolyEmptySlot_to_slot_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyEmptySlot p ⋆ R) m) : (FmpzPolySlot p ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolyEmptySlot_to_slot h) hm

private theorem biDenotes_eq_biZero_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro hh; subst hh
    rcases hd with ⟨hinl, heq⟩ | ⟨_, _, hand, _⟩
    · exact (encodeInline_eq_one_iff hinl).mp heq.symm
    · exact absurd hand (by decide)
  · intro hz; subst hz
    rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
    · exact encodeInline_zero
    · exact absurd isInlineInt_zero hni

private theorem biDenotes_zero (st : PoolState) : BigInt.Denotes st 1#64 0 :=
  Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩

private theorem biDenotes_one (st : PoolState) : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; omega, by decide⟩

private theorem zPolyNormalise_of_take_zero {zs : FmpzPoly} {k : Nat}
    (hk : k ≤ zs.length)
    (hdrop : ∀ i, k ≤ i → i < zs.length → zs.getD i 0 = 0)
    (hlast : k = 0 ∨ zs.getD (k - 1) 0 ≠ 0) :
    zPolyNormalise zs = zs.take k := by
  have hNormTake : zPolyIsNormal (zs.take k) := by
    apply zPolyIsNormal_of_last_ne_zero
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl rfl
    · right
      have hne := hlast.resolve_left hk0
      have hlen : (zs.take k).length = k := List.length_take_of_le hk
      rw [list_getD_lt (by omega)]; simp only [hlen, List.getElem_take]
      rw [← list_getD_lt (d := 0) (by omega)]; exact hne
  rw [hNormTake]
  apply zPolyNormalise_eq_of_getD; intro i
  by_cases hik : i < k
  · rw [list_getD_lt (by omega), list_getD_lt (by rw [List.length_take_of_le hk]; exact hik),
      List.getElem_take]
  · rw [list_getD_eq_zero_of_le (l := zs.take k) (by rw [List.length_take_of_le hk]; omega)]
    by_cases hil : i < zs.length
    · exact hdrop i (by omega) hil
    · exact list_getD_eq_zero_of_le (by omega)

private theorem biv_pack_split_idx {st : PoolState} {fPtr fc : BitVec 64} {F : BivZPoly}
    {fa i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hFnorm : bivIsNormal F) (hLe : F.length ≤ fa) (h56 : fa < 2 ^ 56) (hi : i < F.length)
    (hm : (cell64 fPtr fc ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆
      FmpzPolyArrayAt st fc (F.take i) ⋆
      FmpzPolyAt st (fc + BitVec.ofNat 64 (24 * i)) (F[i]'hi) ⋆
      FmpzPolyArrayAt st (fc + BitVec.ofNat 64 (24 * (i + 1))) (F.drop (i + 1)) ⋆
      FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R) m) :
    (BivPolyAt st fPtr F ⋆ R) m := by
  have h0 : ((cell64 fPtr fc ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆ FmpzPolyArrayAt st fc F ⋆
      FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length)) ⋆ R) m := by
    rw [fmpzPolyArrayAt_split_idx fc hi]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hFnorm, fc, fa, hLe, h56, hma⟩, hmb⟩

/-! ## 1. `brep_biv_eval_t_rat_wp` (`8`) -/

private theorem eval_t_step_pow_mul {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr outPtr fPtr t0Ptr term sum : BitVec 64} {st : PoolState} {ar : ArenaState}
    {Out : FmpzPoly} {F : BivZPoly} {t0 : BigRat} {R : Mem 64 → Prop} {m : Mem 64}
    {aVal bVal : Int} {ha hb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec) (hStWf : st.Wf)
    (haD : BigInt.Denotes st ha aVal) (hbD : BigInt.Denotes st hb bVal)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
      FmpzPolyAt st outPtr Out ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R) m)
    (hK : ∀ r st' m', st'.Wf → st.Extends st' →
      (r = 0#64 ∨ BigInt.Denotes st' r (aVal * bVal)) →
      (FlintPolyCtxAt ctxPtr st' ar ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
        FmpzPolyAt st' outPtr Out ⋆ BivPolyAt st' fPtr F ⋆ BigRat.At st' t0Ptr t0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    ∃ poolPtr, loadVal m i64 ctxPtr = some poolPtr ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "bi_mul"
        (Arg.var poolPtr, Arg.var ha, Arg.var hb, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmCtx), ?_⟩
  apply wp_call_of_spec; apply hBiMul; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, _, hStWf, haD, hbD, by framecalc using hmCtx, ?_⟩
  intro r st' m' hSt'Wf hStep hRD hm'
  have hmCtx' := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
    (by framecalc using hm')
  have h1 := FmpzPolyAt.mono_sep hStep
    (by framecalc using hmCtx' : (FmpzPolyAt st outPtr Out ⋆ _) m')
  have h2 := bivPolyAt_mono_sep hStep (by framecalc using h1 : (BivPolyAt st fPtr F ⋆ _) m')
  have h3 := bigRatAt_mono_sep hStep (by framecalc using h2 : (BigRat.At st t0Ptr t0 ⋆ _) m')
  exact hK r st' m' hSt'Wf hStep hRD (by fperm h3)

public theorem brep_biv_eval_t_rat_wp (Γ : Env)
    (hZero : Γ.Has "fmpz_poly_zero" fmpzPolyZeroSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hScalarMul : Γ.Has "fmpz_poly_scalar_mul_fmpz" fmpzPolyScalarMulFmpzSpec)
    (hAdd : Γ.Has "fmpz_poly_add" fmpzPolyAddSpec)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) :
    ∀ xs m Q X, brepBivEvalTRatSpec xs m Q X → Func.wp Γ brep_biv_eval_t_rat.body xs m Q X := by
  dsimp [brep_biv_eval_t_rat]
  rintro ⟨ctxPtr, outPtr, fPtr, t0Ptr, ⟨⟩⟩ m Q X ⟨st, ar, F, t0, R, hStWf, hArWf, hm, hQ⟩
  have hmF : (BivPolyAt st fPtr F ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot outPtr ⋆
      BigRat.At st t0Ptr t0 ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmF with ⟨mF, mR0, huF, hdF, ⟨hFnorm, fc0, fa0, hFLe0, hF560, hFB0⟩, hmR0⟩
  have hFlat0 : (cell64 fPtr fc0 ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa0) ⋆ FmpzPolyArrayAt st fc0 F ⋆
      FmpzPolySlotsAt (fc0 + BitVec.ofNat 64 (24 * F.length)) (fa0 - F.length) ⋆
      FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot outPtr ⋆ BigRat.At st t0Ptr t0 ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mF, mR0, huF, hdF, hFB0, hmR0⟩; fperm h0
  have hFLenLt : F.length < 2 ^ 56 := by omega
  unfold Func.wp brep_biv_eval_t_rat_body
  wp_unfold
  refine ⟨BitVec.ofNat 64 F.length, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
  have hmSlot0 := fmpzPolyEmptySlot_to_slot_sep (by
    fperm hm : (FmpzPolyEmptySlot outPtr ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆
      BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R)) m)
  apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
  refine ⟨st, FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R,
    hStWf, hmSlot0, ?_⟩
  intro m1 hm1; wp_unfold
  by_cases hFnil : F = []
  · subst hFnil
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    exact (hQ 1#64 st ar zPolyZero m1 (Or.inr rfl) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar)).1 rfl
      (fun s => by simp [zPolyZero, evalZPolyCReal, evalBivZPolyCReal]; grind) (by fperm hm1)
  · have hFLenNe0 : BitVec.ofNat 64 F.length ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact hFnil (List.eq_nil_of_length_eq_zero h1)
    have hFPos : 0 < F.length := by cases F with | nil => exact absurd rfl hFnil | cons _ _ => simp
    have hDToNat : (BitVec.ofNat 64 F.length - 1#64).toNat = F.length - 1 := by c0_grind
    refine ⟨fun h => absurd h hFLenNe0, fun _ => ?_⟩
    obtain ⟨pool1, arena1, hm1Ctx⟩ := flintPolyCtx_unpack (by
      fperm hm1 : (FlintPolyCtxAt ctxPtr st ar ⋆ (FmpzPolyAt st outPtr zPolyZero ⋆
        BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R)) m1)
    refine ⟨arena1, loadVal_cell64 (by framecalc using hm1Ctx), ?_⟩
    have hal24 :
        (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
        24 := rfl
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
    refine ⟨ar, cell64 ctxPtr pool1 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆
      FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R,
      hArWf, by fperm hm1Ctx, ?_⟩
    dsimp only; intro term m2 hAl1; rw [hal24] at hAl1
    have hStep1 : ∃ ar1 : ArenaState, ar1.Wf ∧ ar.Extends ar1 ∧
        (FlintArenaAt arena1 ar1 ⋆ evalOptRegion term 24 ⋆ cell64 ctxPtr pool1 ⋆
         cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆ FmpzPolyAt st outPtr zPolyZero ⋆
         BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R) m2 := by
      rcases hAl1 with ⟨rfl, hm2⟩ | ⟨_, hNe, _, hWf1, hExt1, hm2⟩
      · exact ⟨ar, hArWf, ArenaState.Extends.refl ar, by unfold evalOptRegion; simp; fperm hm2⟩
      · exact ⟨ar.bump 24, hWf1, hExt1, by
          unfold evalOptRegion; simp only [hNe, ↓reduceIte]; fperm hm2⟩
    obtain ⟨ar1, hAr1Wf, hArExt1, hm2⟩ := hStep1
    wp_unfold; refine ⟨arena1, loadVal_cell64 (by framecalc using hm2), ?_⟩
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
    refine ⟨ar1, evalOptRegion term 24 ⋆ cell64 ctxPtr pool1 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆
      BiPool.At pool1 st ⋆ FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆
      BigRat.At st t0Ptr t0 ⋆ R, hAr1Wf, by fperm hm2, ?_⟩
    dsimp only; intro sum m3 hAl2; rw [hal24] at hAl2
    have hStep2 : ∃ ar2 : ArenaState, ar2.Wf ∧ ar.Extends ar2 ∧
        (FlintArenaAt arena1 ar2 ⋆ evalOptRegion sum 24 ⋆ evalOptRegion term 24 ⋆
         cell64 ctxPtr pool1 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆
         FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R) m3 := by
      rcases hAl2 with ⟨rfl, hm3⟩ | ⟨_, hNe, _, hWf2, hExt2, hm3⟩
      · exact ⟨ar1, hAr1Wf, hArExt1, by unfold evalOptRegion at hm3 ⊢; simp; fperm hm3⟩
      · exact ⟨ar1.bump 24, hWf2, ArenaState.Extends.trans hArExt1 hExt2,
          by unfold evalOptRegion at hm3 ⊢; simp only [hNe, ↓reduceIte]; fperm hm3⟩
    obtain ⟨ar2, hAr2Wf, hArExt2, hm3⟩ := hStep2
    have hEarlyOom : Q (0#64, ()) m3 := by
      obtain ⟨ar3, hAr3Wf, hArExt3, hmRet⟩ := arena_retire_pred hAr2Wf (by
        framecalc using hm3 :
          (FlintArenaAt arena1 ar2 ⋆ (evalOptRegion sum 24 ⋆ evalOptRegion term 24) ⋆ _) m3)
      have hCtx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := m3)
        (by framecalc using hmRet)
      have hOutSl := fmpzPolyAt_to_slot_sep
        (by framecalc using hCtx : (FmpzPolyAt st outPtr zPolyZero ⋆ _) m3)
      exact (hQ 0#64 st ar3 [] m3 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
        hAr3Wf (ArenaState.Extends.trans hArExt2 hArExt3)).2 rfl (by fperm hOutSl)
    wp_unfold
    refine ⟨fun _ => hEarlyOom, fun hT0 => ⟨fun _ => hEarlyOom, fun hS0 => ?_⟩⟩
    have hTermNe : term ≠ 0#64 := by c0_grind
    have hSumNe : sum ≠ 0#64 := by c0_grind
    unfold evalOptRegion at hm3; simp only [hTermNe, hSumNe, ↓reduceIte] at hm3
    obtain ⟨hstT0, hstT1, hstT2, hmT⟩ := region24_init_slot
      (by framecalc using hm3 : (region term 24 ⋆ _) m3)
    let mT := storeMem (storeMem (storeMem m3 i64 term 0#64) i64 (term + 8#64) 0#64)
      i64 (term + 16#64) 0#64
    have hmT' : (FmpzPolySlot term ⋆ region sum 24 ⋆ FlintArenaAt arena1 ar2 ⋆
        cell64 ctxPtr pool1 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆
        FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R) mT := by
      fperm hmT
    obtain ⟨hstS0, hstS1, hstS2, hmS⟩ := region24_init_slot
      (by framecalc using hmT' : (region sum 24 ⋆ _) mT)
    let mS := storeMem (storeMem (storeMem mT i64 sum 0#64) i64 (sum + 8#64) 0#64)
      i64 (sum + 16#64) 0#64
    have hmS' : (FmpzPolySlot sum ⋆ FmpzPolySlot term ⋆ FlintArenaAt arena1 ar2 ⋆
        cell64 ctxPtr pool1 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆
        FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R) mS := by
      fperm hmS
    refine ⟨hstT0, hstT1, hstT2, hstS0, hstS1, hstS2, ?_⟩
    have hmInitLoop : (FlintPolyCtxAt ctxPtr st ar2 ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
        FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R) mS := by
      have hCtx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := mS)
        (by framecalc using hmS')
      fperm hCtx
    apply wp_loop_vars1 (t1 := i64) (μ := fun (j : BitVec 64) => F.length - j.toNat)
      (Inv := fun (j : BitVec 64) ml =>
        j.toNat ≤ F.length ∧
        ∃ (stCur : PoolState) (arCur : ArenaState) (Out : FmpzPoly),
          stCur.Wf ∧ st.Extends stCur ∧ arCur.Wf ∧ ar.Extends arCur ∧
          (∀ s : CReal, evalZPolyCReal Out s =
            crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) (F.length - 1) *
              evalBivZPolyCReal (F.take j.toNat) s (bigRatToCReal t0)) ∧
          (FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
           FmpzPolyAt stCur outPtr Out ⋆ BivPolyAt stCur fPtr F ⋆ BigRat.At stCur t0Ptr t0 ⋆ R) ml)
    · intro _ j ml ih ⟨hjLe, stCur, arCur, Out, hStCurWf, hStCurExt, hArCurWf, hArCurExt,
        hOutEv, hmL⟩
      have hRetOom : ∀ {stO : PoolState} {arO : ArenaState} {mO : Mem 64},
          stO.Wf → st.Extends stO → arO.Wf → ar.Extends arO →
          (FlintPolyCtxAt ctxPtr stO arO ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
           FmpzPolySlot outPtr ⋆ BivPolyAt stO fPtr F ⋆ BigRat.At stO t0Ptr t0 ⋆ R) mO →
          Q (0#64, ()) mO := by
        intro stO arO mO hSw hSe hAw hAe hmO
        obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hAw (by
          framecalc using hmO :
            (FlintPolyCtxAt ctxPtr stO arO ⋆ (FmpzPolySlot term ⋆ FmpzPolySlot sum) ⋆ _) mO)
        exact (hQ 0#64 stO arRet [] mO (Or.inl rfl) hSw hSe hArRetWf
          (ArenaState.Extends.trans hAe hArRetStep)).2 rfl (by fperm hmRet)
      wp_unfold
      constructor
      · intro hLt
        have hjLt : j.toNat < F.length := by c0_grind
        apply wp_join0
          (P := fun mJ =>
            ∃ (stJ : PoolState) (arJ : ArenaState) (OutJ : FmpzPoly),
              stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar.Extends arJ ∧
              (∀ s : CReal, evalZPolyCReal OutJ s =
                crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat t0.den))) (F.length - 1) *
                  evalBivZPolyCReal (F.take (j.toNat + 1)) s (bigRatToCReal t0)) ∧
              (FlintPolyCtxAt ctxPtr stJ arJ ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
               FmpzPolyAt stJ outPtr OutJ ⋆ BivPolyAt stJ fPtr F ⋆ BigRat.At stJ t0Ptr t0 ⋆ R) mJ)
        · intro _ mJ ⟨stJ, arJ, OutJ, hStJWf, hStJExt, hArJWf, hArJExt, hEvJ, hmJ⟩
          wp_unfold
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
          apply ih (j + 1#64) mJ (by rw [hj1]; omega)
          exact ⟨by rw [hj1]; omega, stJ, arJ, OutJ, hStJWf, hStJExt, hArJWf, hArJExt,
            by rw [hj1]; exact hEvJ, hmJ⟩
        · intro _ hJoin; wp_unfold
          have hmLF : (BivPolyAt stCur fPtr F ⋆
              (FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
               FmpzPolyAt stCur outPtr Out ⋆ BigRat.At stCur t0Ptr t0 ⋆ R)) ml := by fperm hmL
          rcases sep_iff.mp hmLF with
            ⟨mFL, mRL, huFL, hdFL, ⟨_, fcL, faL, hFLLe, hFL56, hFLB⟩, hmRL⟩
          have hFlatL : (cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
              cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆ FmpzPolyArrayAt stCur fcL F ⋆
              FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
              FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
              FmpzPolyAt stCur outPtr Out ⋆ BigRat.At stCur t0Ptr t0 ⋆ R) ml := by
            have h0 := sep_iff.mpr ⟨mFL, mRL, huFL, hdFL, hFLB, hmRL⟩; fperm h0
          refine ⟨fcL, loadVal_cell64 (by framecalc using hFlatL), ?_⟩
          have hmSplitL : (FmpzPolyAt stCur (fcL + j * (24 : BitVec 64)) (F[j.toNat]'hjLt) ⋆
              (FmpzPolyArrayAt stCur fcL (F.take j.toNat) ⋆
               FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (j.toNat + 1)))
                 (F.drop (j.toNat + 1)) ⋆
               cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
               cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆
               FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
               FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
               FmpzPolyAt stCur outPtr Out ⋆ BigRat.At stCur t0Ptr t0 ⋆ R)) ml := by
            rw [bv24_mul_eq]; have h0 := hFlatL; rw [fmpzPolyArrayAt_split_idx fcL hjLt] at h0
            fperm h0
          apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
          refine ⟨stCur, F[j.toNat]'hjLt, _, hStCurWf, hmSplitL, ?_⟩
          wp_unfold
          by_cases hFj0 : F[j.toNat]'hjLt = []
          · simp only [hFj0, ↓reduceIte]
            refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            apply hJoin ml
            refine ⟨stCur, arCur, Out, hStCurWf, hStCurExt, hArCurWf, hArCurExt, ?_, hmL⟩
            intro s
            rw [List.take_succ_eq_append_getElem hjLt, evalBivZPolyCReal_snoc, hFj0,
              evalZPolyCReal_nil, hOutEv s]
            grind
          · simp only [hFj0, ↓reduceIte]
            refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            obtain ⟨poolL, arenaL, hmCtxL⟩ := flintPolyCtx_unpack
              (by framecalc using hmL : (FlintPolyCtxAt ctxPtr stCur arCur ⋆ _) ml)
            obtain ⟨hNum, hDen, hNumD, hDenD, hLdNum, hLdDen⟩ := bigRatAt_load_num_den
              (by framecalc using hmL : (BigRat.At stCur t0Ptr t0 ⋆ _) ml)
            refine ⟨poolL, loadVal_cell64 (by framecalc using hmCtxL), hNum, hLdNum, ?_⟩
            apply wp_call_of_spec; apply hPowBi; dsimp only [vals, Arg.val]
            refine ⟨stCur, t0.num, _, hStCurWf, hNumD, by framecalc using hmCtxL, ?_⟩
            intro pn st2 m2 hSt2Wf hStStep2 hPnD hm2
            have hStTot2 := PoolState.Extends.trans hStCurExt hStStep2
            have hm2L1 := FmpzPolyAt.mono_sep hStStep2
              (by framecalc using hm2 : (FmpzPolyAt stCur outPtr Out ⋆ _) m2)
            have hm2L2 := bivPolyAt_mono_sep hStStep2
              (by framecalc using hm2L1 : (BivPolyAt stCur fPtr F ⋆ _) m2)
            have hm2L3 := bigRatAt_mono_sep hStStep2
              (by framecalc using hm2L2 : (BigRat.At stCur t0Ptr t0 ⋆ _) m2)
            obtain ⟨_, hDen2, _, hDenD2, _, hLdDen2⟩ := bigRatAt_load_num_den
              (by framecalc using hm2L3 : (BigRat.At st2 t0Ptr t0 ⋆ _) m2)
            wp_unfold; refine ⟨poolL, loadVal_cell64 (by framecalc using hm2L3), hDen2, hLdDen2, ?_⟩
            apply wp_call_of_spec; apply hPowBi; dsimp only [vals, Arg.val]
            refine ⟨st2, Int.ofNat t0.den, _, hSt2Wf, hDenD2, by framecalc using hm2L3, ?_⟩
            intro pd st3 m3 hSt3Wf hStStep3 hPdD hm3
            have hStTot3 := PoolState.Extends.trans hStTot2 hStStep3
            have hm3Ctx := flintPolyCtx_repack (poolPtr := poolL) (arenaPtr := arenaL) (m := m3)
              (by framecalc using hm3)
            have hm3L1 := FmpzPolyAt.mono_sep hStStep3
              (by framecalc using hm3Ctx : (FmpzPolyAt st2 outPtr Out ⋆ _) m3)
            have hm3L2 := bivPolyAt_mono_sep hStStep3
              (by framecalc using hm3L1 : (BivPolyAt st2 fPtr F ⋆ _) m3)
            have hm3L3 := bigRatAt_mono_sep hStStep3
              (by framecalc using hm3L2 : (BigRat.At st2 t0Ptr t0 ⋆ _) m3)
            have hOom3 : Q (0#64, ()) m3 := by
              have hSl := fmpzPolyAt_to_slot_sep
                (by framecalc using hm3L3 : (FmpzPolyAt st3 outPtr Out ⋆ _) m3)
              exact hRetOom hSt3Wf hStTot3 hArCurWf hArCurExt (by fperm hSl)
            wp_unfold
            refine ⟨fun _ => hOom3, fun hPn0 => ⟨fun _ => hOom3, fun hPd0 => ?_⟩⟩
            have hPnNe : pn ≠ 0#64 := by c0_grind
            have hPdNe : pd ≠ 0#64 := by c0_grind
            have hPnOk : BigInt.Denotes st3 pn (polyIntPow t0.num j.toNat) :=
              BigInt.Denotes.mono hStStep3 (hPnD.resolve_left hPnNe)
            have hPdOk :
                BigInt.Denotes st3 pd (polyIntPow (Int.ofNat t0.den) (F.length - 1 - j.toNat)) := by
              have hdj : ((BitVec.ofNat 64 F.length - 1#64) - j).toNat =
                  F.length - 1 - j.toNat := by c0_grind
              rw [← hdj]; exact hPdD.resolve_left hPdNe
            refine eval_t_step_pow_mul (term := term) (sum := sum) hBiMul hSt3Wf hPnOk hPdOk
              (by fperm hm3L3) ?_
            intro sc st4 m4 hSt4Wf hStStep4 hScD hm4L3
            have hStTot4 := PoolState.Extends.trans hStTot3 hStStep4
            wp_unfold
            rcases hScD with rfl | hScOk
            · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              have hSl := fmpzPolyAt_to_slot_sep
                (by framecalc using hm4L3 : (FmpzPolyAt st4 outPtr Out ⋆ _) m4)
              exact hRetOom hSt4Wf hStTot4 hArCurWf hArCurExt (by fperm hSl)
            · have hScNe : sc ≠ 0#64 := BigInt.Denotes.ne_zero hScOk
              refine ⟨fun h => absurd h hScNe, fun _ => ?_⟩
              have hm4F : (BivPolyAt st4 fPtr F ⋆
                  (FlintPolyCtxAt ctxPtr st4 arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
                   FmpzPolyAt st4 outPtr Out ⋆ BigRat.At st4 t0Ptr t0 ⋆ R)) m4 := by fperm hm4L3
              rcases sep_iff.mp hm4F with
                ⟨mF4, mR4, huF4, hdF4, ⟨_, fc4, fa4, hF4Le, hF456, hF4B⟩, hmR4⟩
              have hFlat4 : (cell64 fPtr fc4 ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                  cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa4) ⋆ FmpzPolyArrayAt st4 fc4 F ⋆
                  FmpzPolySlotsAt (fc4 + BitVec.ofNat 64 (24 * F.length)) (fa4 - F.length) ⋆
                  FlintPolyCtxAt ctxPtr st4 arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
                  FmpzPolyAt st4 outPtr Out ⋆ BigRat.At st4 t0Ptr t0 ⋆ R) m4 := by
                have h0 := sep_iff.mpr ⟨mF4, mR4, huF4, hdF4, hF4B, hmR4⟩; fperm h0
              refine ⟨fc4, loadVal_cell64 (by framecalc using hFlat4), ?_⟩
              obtain ⟨alT, dT, hmTDom⟩ := fmpzPolySlot_to_withDom_slotCap
                (by framecalc using hFlat4 : (FmpzPolySlot term ⋆ _) m4)
              have hmSplit4 : (WithDom (FmpzPolySlotCap term alT) dT ⋆
                  FmpzPolyAt st4 (fc4 + j * (24 : BitVec 64)) (F[j.toNat]'hjLt) ⋆
                  (FmpzPolyArrayAt st4 fc4 (F.take j.toNat) ⋆
                   FmpzPolyArrayAt st4 (fc4 + BitVec.ofNat 64 (24 * (j.toNat + 1)))
                     (F.drop (j.toNat + 1)) ⋆
                   cell64 fPtr fc4 ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                   cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa4) ⋆
                   FmpzPolySlotsAt (fc4 + BitVec.ofNat 64 (24 * F.length)) (fa4 - F.length) ⋆
                   FlintPolyCtxAt ctxPtr st4 arCur ⋆ FmpzPolySlot sum ⋆
                   FmpzPolyAt st4 outPtr Out ⋆ BigRat.At st4 t0Ptr t0 ⋆ R)) m4 := by
                rw [bv24_mul_eq]; have h0 := hmTDom
                rw [fmpzPolyArrayAt_split_idx fc4 hjLt] at h0; fperm h0
              obtain ⟨hNeTF, hmPreSc⟩ := fmpzPolyUnaryPre_disjoint hmSplit4
              let scZ : Int := polyIntPow t0.num j.toNat *
                polyIntPow (Int.ofNat t0.den) (F.length - 1 - j.toNat)
              apply wp_call_of_spec; apply hScalarMul; dsimp only [vals, Arg.val]
              refine ⟨st4, arCur, F[j.toNat]'hjLt, scZ, alT, dT, _, hSt4Wf, hArCurWf, hScOk,
                by framecalc using hmPreSc, ?_⟩
              intro rcSc st5 ar5 alT5 dT5 m5 _ hSt5Wf hStStep5 hAr5Wf hArStep5 _ _
              have hStTot5 := PoolState.Extends.trans hStTot4 hStStep5
              have hArTot5 := ArenaState.Extends.trans hArCurExt hArStep5
              constructor
              · intro _ hm5
                wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                have hm5Post0 := fmpzPolyUnaryPost_disjoint (m := m5) hNeTF (by framecalc using hm5)
                have hm5Post := withDom_atCap_to_at (m := m5) (by framecalc using hm5Post0)
                have hm5L1 := fmpzPolyArrayAt_mono_sep hStStep5
                  (by framecalc using hm5Post : (FmpzPolyArrayAt st4 fc4 (F.take j.toNat) ⋆ _) m5)
                have hm5L2 := fmpzPolyArrayAt_mono_sep hStStep5 (by
                  framecalc using hm5L1 :
                    (FmpzPolyArrayAt st4 (fc4 + BitVec.ofNat 64 (24 * (j.toNat + 1)))
                      (F.drop (j.toNat + 1)) ⋆ _) m5)
                have hm5F := biv_pack_split_idx (st := st5) (fPtr := fPtr) (fc := fc4)
                  hFnorm hF4Le hF456 hjLt (m := m5)
                  (by rw [bv24_mul_eq] at hm5L2; framecalc using hm5L2)
                have hm5Out := FmpzPolyAt.mono_sep hStStep5
                  (by framecalc using hm5F : (FmpzPolyAt st4 outPtr Out ⋆ _) m5)
                have hm5Rat := bigRatAt_mono_sep hStStep5
                  (by framecalc using hm5Out : (BigRat.At st4 t0Ptr t0 ⋆ _) m5)
                obtain ⟨alS, dS, hmSDom⟩ := fmpzPolySlot_to_withDom_slotCap
                  (by framecalc using hm5Rat : (FmpzPolySlot sum ⋆ _) m5)
                obtain ⟨hNeSO, hNeST, hNeOT, hmPreAdd⟩ := fmpzPolyBinPre_disjoint (by
                  framecalc using hmSDom :
                    (WithDom (FmpzPolySlotCap sum alS) dS ⋆ FmpzPolyAt st5 outPtr Out ⋆
                     FmpzPolyAt st5 term (zPolyScale scZ (F[j.toNat]'hjLt)) ⋆ _) m5)
                apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val]
                refine ⟨st5, ar5, Out, zPolyScale scZ (F[j.toNat]'hjLt), alS, dS, _, hSt5Wf, hAr5Wf,
                  by framecalc using hmPreAdd, ?_⟩
                intro rcAdd st6 ar6 alS6 dS6 m6 _ hSt6Wf hStStep6 hAr6Wf hArStep6 _ _
                have hStTot6 := PoolState.Extends.trans hStTot5 hStStep6
                have hArTot6 := ArenaState.Extends.trans hArTot5 hArStep6
                constructor
                · intro _ hm6
                  wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                  have hm6Post0 := fmpzPolyBinPost_disjoint (m := m6) hNeSO hNeST hNeOT
                    (by framecalc using hm6)
                  have hm6Post := withDom_atCap_to_at (m := m6) (by framecalc using hm6Post0)
                  have hm6L1 := bivPolyAt_mono_sep hStStep6
                    (by framecalc using hm6Post : (BivPolyAt st5 fPtr F ⋆ _) m6)
                  have hm6L2 := bigRatAt_mono_sep hStStep6
                    (by framecalc using hm6L1 : (BigRat.At st5 t0Ptr t0 ⋆ _) m6)
                  have hm6Term := fmpzPolyAt_to_slot_sep
                    (by framecalc using hm6L2 : (FmpzPolyAt st6 term _ ⋆ _) m6)
                  obtain ⟨pool6, arena6, hm6Ctx⟩ := flintPolyCtx_unpack
                    (by framecalc using hm6Term : (FlintPolyCtxAt ctxPtr st6 ar6 ⋆ _) m6)
                  refine ⟨arena6, loadVal_cell64 (by framecalc using hm6Ctx), ?_⟩
                  obtain ⟨alO, dO, hmODom⟩ := fmpzPolyAt_to_withDom_slotCap
                    (by framecalc using hm6Ctx : (FmpzPolyAt st6 outPtr Out ⋆ _) m6)
                  let OutNew := zPolyAdd Out (zPolyScale scZ (F[j.toNat]'hjLt))
                  obtain ⟨hNeOS6, hmPreSet6⟩ := fmpzPolyUnaryPre_disjoint (by
                    framecalc using hmODom :
                      (WithDom (FmpzPolySlotCap outPtr alO) dO ⋆ FmpzPolyAt st6 sum OutNew ⋆ _) m6)
                  apply wp_call_of_spec; apply hPolySet; dsimp only [vals, Arg.val]
                  refine ⟨st6, ar6, OutNew, alO, dO, _, hSt6Wf, hAr6Wf,
                    by framecalc using hmPreSet6, ?_⟩
                  intro rcS7 ar7 alO7 dO7 m7 _ hAr7Wf hArStep7 _ _
                  have hArTot7 := ArenaState.Extends.trans hArTot6 hArStep7
                  constructor
                  · intro _ hm7
                    wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                    have hm7Post0 := fmpzPolyUnaryPost_disjoint (m := m7) hNeOS6
                      (by framecalc using hm7)
                    have hm7Post := withDom_atCap_to_at (m := m7) (by framecalc using hm7Post0)
                    have hm7Sum := fmpzPolyAt_to_slot_sep
                      (by framecalc using hm7Post : (FmpzPolyAt st6 sum OutNew ⋆ _) m7)
                    have hm7Ctx := flintPolyCtx_repack (poolPtr := pool6) (arenaPtr := arena6)
                      (m := m7) (by framecalc using hm7Sum)
                    apply hJoin m7
                    refine ⟨st6, ar7, OutNew, hSt6Wf, hStTot6, hAr7Wf, hArTot7, ?_, by fperm hm7Ctx⟩
                    intro s; dsimp only [OutNew, scZ]
                    rw [evalZPolyCReal_add, evalZPolyCReal_scale, hOutEv s,
                      biv_eval_t_rat_term t0 (F[j.toNat]'hjLt) (F.length - 1) j.toNat (by omega) s,
                      List.take_succ_eq_append_getElem hjLt, evalBivZPolyCReal_snoc,
                      List.length_take_of_le (by omega)]
                    grind
                  · intro _ hm7
                    wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                    have hm7Fail0 := fmpzPolyUnaryFail_disjoint (m := m7) hNeOS6
                      (by framecalc using hm7)
                    have hm7Fail := withDom_slotCap_to_slot (m := m7) (by framecalc using hm7Fail0)
                    have hm7Sum := fmpzPolyAt_to_slot_sep
                      (by framecalc using hm7Fail : (FmpzPolyAt st6 sum OutNew ⋆ _) m7)
                    have hm7Ctx := flintPolyCtx_repack (poolPtr := pool6) (arenaPtr := arena6)
                      (m := m7) (by framecalc using hm7Sum)
                    exact hRetOom hSt6Wf hStTot6 hAr7Wf hArTot7 (by fperm hm7Ctx)
                · intro _ hm6
                  wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                  have hm6Fail0 := fmpzPolyBinFail_disjoint (m := m6) hNeSO hNeST hNeOT
                    (by framecalc using hm6)
                  have hm6Fail := withDom_slotCap_to_slot (m := m6) (by framecalc using hm6Fail0)
                  have hm6L1 := bivPolyAt_mono_sep hStStep6
                    (by framecalc using hm6Fail : (BivPolyAt st5 fPtr F ⋆ _) m6)
                  have hm6L2 := bigRatAt_mono_sep hStStep6
                    (by framecalc using hm6L1 : (BigRat.At st5 t0Ptr t0 ⋆ _) m6)
                  have hm6Term := fmpzPolyAt_to_slot_sep
                    (by framecalc using hm6L2 : (FmpzPolyAt st6 term _ ⋆ _) m6)
                  have hm6Out := fmpzPolyAt_to_slot_sep
                    (by framecalc using hm6Term : (FmpzPolyAt st6 outPtr Out ⋆ _) m6)
                  exact hRetOom hSt6Wf hStTot6 hAr6Wf hArTot6 (by fperm hm6Out)
              · intro _ hm5
                wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have hm5Fail0 := fmpzPolyUnaryFail_disjoint (m := m5) hNeTF (by framecalc using hm5)
                have hm5Fail := withDom_slotCap_to_slot (m := m5) (by framecalc using hm5Fail0)
                have hm5L1 := fmpzPolyArrayAt_mono_sep hStStep5
                  (by framecalc using hm5Fail : (FmpzPolyArrayAt st4 fc4 (F.take j.toNat) ⋆ _) m5)
                have hm5L2 := fmpzPolyArrayAt_mono_sep hStStep5 (by
                  framecalc using hm5L1 :
                    (FmpzPolyArrayAt st4 (fc4 + BitVec.ofNat 64 (24 * (j.toNat + 1)))
                      (F.drop (j.toNat + 1)) ⋆ _) m5)
                have hm5F := biv_pack_split_idx (st := st5) (fPtr := fPtr) (fc := fc4)
                  hFnorm hF4Le hF456 hjLt (m := m5)
                  (by rw [bv24_mul_eq] at hm5L2; framecalc using hm5L2)
                have hm5Out := fmpzPolyAt_to_slot_sep
                  (by framecalc using hm5F : (FmpzPolyAt st4 outPtr Out ⋆ _) m5)
                have hm5Rat := bigRatAt_mono_sep hStStep5
                  (by framecalc using hm5Out : (BigRat.At st4 t0Ptr t0 ⋆ _) m5)
                exact hRetOom hSt5Wf hStTot5 hAr5Wf hArTot5 (by fperm hm5Rat)
      · intro hGe
        have hjEq : j.toNat = F.length := by
          have hnot : ¬ j.toNat < F.length := by c0_grind
          omega
        rw [hjEq, List.take_of_length_le (Nat.le_refl _)] at hOutEv
        obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hArCurWf (by
          framecalc using hmL :
            (FlintPolyCtxAt ctxPtr stCur arCur ⋆ (FmpzPolySlot term ⋆ FmpzPolySlot sum) ⋆ _) ml)
        exact (hQ 1#64 stCur arRet Out ml (Or.inr rfl) hStCurWf hStCurExt
          hArRetWf (ArenaState.Extends.trans hArCurExt hArRetStep)).1 rfl hOutEv (by fperm hmRet)
    · intro _ hJ; wp_unfold
      apply hJ 0#64 mS
      refine ⟨Nat.zero_le _, st, ar2, zPolyZero, hStWf, PoolState.Extends.refl st, hAr2Wf, hArExt2,
        fun s => by simp [zPolyZero, evalZPolyCReal, evalBivZPolyCReal]; grind, hmInitLoop⟩

#assert_std3 brep_biv_eval_t_rat_wp

/-! ## 2. `brep_biv_eval_s_rat_wp` (`9`) -/

private theorem eval_s_load_coeff_len {st : PoolState} {fc : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat} (hj : j < F.length)
    (hm : (FmpzPolyArrayAt st fc F ⋆ R) m) :
    (F[j]'hj).length < 2 ^ 58 ∧
      loadVal m i64 (fc + BitVec.ofNat 64 (24 * j) + 8#64) =
        some (BitVec.ofNat 64 (F[j]'hj).length) := by
  rw [fmpzPolyArrayAt_split_idx fc hj] at hm
  have hAt : (FmpzPolyAt st (fc + BitVec.ofNat 64 (24 * j)) (F[j]'hj) ⋆
      (FmpzPolyArrayAt st fc (F.take j) ⋆
       FmpzPolyArrayAt st (fc + BitVec.ofNat 64 (24 * (j + 1))) (F.drop (j + 1)) ⋆ R)) m := by
    fperm hm
  rcases sep_iff.mp hAt with ⟨ma, mb, hua, hda, ⟨_, ca, hsa, ta, hLa, hAa, _, hMa⟩, hmb⟩
  have hFl : (cell64 (fc + BitVec.ofNat 64 (24 * j) + 8#64) (BitVec.ofNat 64 (F[j]'hj).length) ⋆
      (cell64 (fc + BitVec.ofNat 64 (24 * j)) ca ⋆
       cell64 (fc + BitVec.ofNat 64 (24 * j) + 16#64) (BitVec.ofNat 64 (hsa.length + ta.length)) ⋆
       array64 ca (hsa ++ ta) ⋆ FmpzPolyArrayAt st fc (F.take j) ⋆
       FmpzPolyArrayAt st (fc + BitVec.ofNat 64 (24 * (j + 1))) (F.drop (j + 1)) ⋆ R)) m := by
    have h1 := sep_iff.mpr ⟨ma, mb, hua, hda, hMa, hmb⟩; fperm h1
  exact ⟨by omega, loadVal_cell64 hFl⟩

private theorem eval_s_load_coeff_elem {st : PoolState} {fPtr j k : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hjLt : j.toNat < F.length) (hkPos : 0 < k.toNat)
    (hk'Lt : k.toNat - 1 < (F[j.toNat]'hjLt).length) (hm : (BivPolyAt st fPtr F ⋆ R) m) :
    ∃ fc cjPtr cjk : BitVec 64,
      loadVal m i64 fPtr = some fc ∧
      loadVal m i64 (fc + j * (24 : BitVec 64)) = some cjPtr ∧
      loadVal m i64 (cjPtr + (k - 1#64) * (8 : BitVec 64)) = some cjk ∧
      BigInt.Denotes st cjk ((F[j.toNat]'hjLt)[k.toNat - 1]'hk'Lt) := by
  have hk'ToNat : (k - 1#64).toNat = k.toNat - 1 := by c0_grind
  rcases sep_iff.mp hm with ⟨mBF, mRF, huBF, hdBF, ⟨_, fc, fa, _, _, hBFB⟩, hmRF⟩
  have hFl1 : (cell64 fPtr fc ⋆ FmpzPolyArrayAt st fc F ⋆
      (cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆
       FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mBF, mRF, huBF, hdBF, hBFB, hmRF⟩; fperm h0
  have hLdF := loadVal_cell64 (by framecalc using hFl1 : (cell64 fPtr fc ⋆ _) m)
  rw [fmpzPolyArrayAt_split_idx fc hjLt] at hFl1
  have hAt : (FmpzPolyAt st (fc + BitVec.ofNat 64 (24 * j.toNat)) (F[j.toNat]'hjLt) ⋆
      (cell64 fPtr fc ⋆ FmpzPolyArrayAt st fc (F.take j.toNat) ⋆
       FmpzPolyArrayAt st (fc + BitVec.ofNat 64 (24 * (j.toNat + 1))) (F.drop (j.toNat + 1)) ⋆
       cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆
       FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R)) m := by
    fperm hFl1
  rcases sep_iff.mp hAt with ⟨ma, mb, hua, hda, ⟨_, cjPtr, hs, tl, hLs, _, hDen, hMem⟩, hmb⟩
  have hFl2 : (cell64 (fc + BitVec.ofNat 64 (24 * j.toNat)) cjPtr ⋆ array64 cjPtr (hs ++ tl) ⋆
      (cell64 (fc + BitVec.ofNat 64 (24 * j.toNat) + 8#64)
         (BitVec.ofNat 64 (F[j.toNat]'hjLt).length) ⋆
       cell64 (fc + BitVec.ofNat 64 (24 * j.toNat) + 16#64)
         (BitVec.ofNat 64 (hs.length + tl.length)) ⋆
       cell64 fPtr fc ⋆ FmpzPolyArrayAt st fc (F.take j.toNat) ⋆
       FmpzPolyArrayAt st (fc + BitVec.ofNat 64 (24 * (j.toNat + 1))) (F.drop (j.toNat + 1)) ⋆
       cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆
       FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨ma, mb, hua, hda, hMem, hmb⟩; fperm h0
  have hLdCjPtr : loadVal m i64 (fc + j * (24 : BitVec 64)) = some cjPtr := by
    rw [bv24_mul_eq]; exact loadVal_cell64 (by framecalc using hFl2)
  have hIdxApp : k.toNat - 1 < (hs ++ tl).length := by simp; omega
  have hLdElem : loadVal m i64 (cjPtr + (k - 1#64) * (8 : BitVec 64)) =
      some (hs[k.toNat - 1]'(by omega)) := by
    rw [bv8_mul_eq, hk'ToNat]
    have h1 := loadVal_array64 hIdxApp (by framecalc using hFl2 : (array64 cjPtr (hs ++ tl) ⋆ _) m)
    simpa [List.getElem_append_left (by omega : k.toNat - 1 < hs.length)] using h1
  exact ⟨fc, cjPtr, hs[k.toNat - 1]'(by omega), hLdF, hLdCjPtr, hLdElem,
    BigIntListDenotes.getElem hDen (k.toNat - 1) (by omega) hk'Lt⟩

private theorem eval_s_take_set {ws : List (BitVec 64)} {j : Nat} {v : BitVec 64}
    (hj : j < ws.length) :
    (ws.set j v).take (j + 1) = ws.take j ++ [v] := by
  rw [List.take_succ_eq_append_getElem (by simp; omega)]
  simp only [List.getElem_set_self]; congr 1
  apply List.ext_getElem
  · simp
  · intro u hu1 hu2
    simp only [List.getElem_take]
    have hne : j ≠ u := by simp at hu1; omega
    rw [List.getElem_set_ne hne]

private theorem eval_s_pack_out {st : PoolState} {outPtr cbuf : BitVec 64}
    {ws : List (BitVec 64)} {zs : FmpzPoly} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnLe : n ≤ ws.length) (hzLen : zs.length = ws.length) (h58 : ws.length < 2 ^ 58)
    (hDen : BigIntListDenotes st ws zs) (hNormEq : zPolyNormalise zs = zs.take n)
    (hm : (cell64 outPtr cbuf ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cbuf ws ⋆ R) m) :
    (FmpzPolyAt st outPtr (zPolyNormalise zs) ⋆ R) m := by
  have hTakeLen : (zPolyNormalise zs).length = n := by
    rw [hNormEq, List.length_take_of_le (by omega)]
  have hSplitWs : ws.take n ++ ws.drop n = ws := List.take_append_drop n ws
  have h0 : ((cell64 outPtr cbuf ⋆
      cell64 (outPtr + 8#64) (BitVec.ofNat 64 (zPolyNormalise zs).length) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 ((ws.take n).length + (ws.drop n).length)) ⋆
      array64 cbuf (ws.take n ++ ws.drop n)) ⋆ R) m := by
    rw [hTakeLen, hSplitWs, List.length_take_of_le (by omega), List.length_drop,
      Nat.add_sub_cancel' (by omega)]
    fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  refine sep_iff.mpr ⟨ma, mb, hua, hda,
    ⟨zPolyIsNormal_normalise zs, cbuf, ws.take n, ws.drop n,
     by rw [List.length_take_of_le (by omega), hTakeLen],
     by rw [List.length_take_of_le (by omega), List.length_drop]; omega,
     by rw [hNormEq]; exact BigIntListDenotes.take n hDen, hma⟩, hmb⟩

private theorem eval_s_biMul_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr outPtr fPtr s0Ptr cbuf : BitVec 64} {st : PoolState} {ar : ArenaState}
    {ws : List (BitVec 64)} {F : BivZPoly} {s0 : BigRat} {R : Mem 64 → Prop} {m : Mem 64}
    {aVal bVal : Int} {ha hb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec) (hStWf : st.Wf)
    (haD : BigInt.Denotes st ha aVal) (hbD : BigInt.Denotes st hb bVal)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws ⋆
      FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R) m)
    (hK : ∀ r st' m', st'.Wf → st.Extends st' →
      (r = 0#64 ∨ BigInt.Denotes st' r (aVal * bVal)) →
      (FlintPolyCtxAt ctxPtr st' ar ⋆ array64 cbuf ws ⋆
        FmpzPolyAt st' outPtr zPolyZero ⋆ BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    ∃ poolPtr, loadVal m i64 ctxPtr = some poolPtr ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "bi_mul"
        (Arg.var poolPtr, Arg.var ha, Arg.var hb, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmCtx), ?_⟩
  apply wp_call_of_spec; apply hBiMul; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, _, hStWf, haD, hbD, by framecalc using hmCtx, ?_⟩
  intro r st' m' hSt'Wf hStep hRD hm'
  have hmCtx' := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
    (by framecalc using hm')
  have h1 := FmpzPolyAt.mono_sep hStep
    (by framecalc using hmCtx' : (FmpzPolyAt st outPtr zPolyZero ⋆ _) m')
  have h2 := bivPolyAt_mono_sep hStep (by framecalc using h1 : (BivPolyAt st fPtr F ⋆ _) m')
  have h3 := bigRatAt_mono_sep hStep (by framecalc using h2 : (BigRat.At st s0Ptr s0 ⋆ _) m')
  exact hK r st' m' hSt'Wf hStep hRD (by fperm h3)

private theorem eval_s_biAdd_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr outPtr fPtr s0Ptr cbuf : BitVec 64} {st : PoolState} {ar : ArenaState}
    {ws : List (BitVec 64)} {F : BivZPoly} {s0 : BigRat} {R : Mem 64 → Prop} {m : Mem 64}
    {aVal bVal : Int} {ha hb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiAdd : Γ.Has "bi_add" biAddOomSpec) (hStWf : st.Wf)
    (haD : BigInt.Denotes st ha aVal) (hbD : BigInt.Denotes st hb bVal)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws ⋆
      FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R) m)
    (hK : ∀ r st' m', st'.Wf → st.Extends st' →
      (r = 0#64 ∨ BigInt.Denotes st' r (aVal + bVal)) →
      (FlintPolyCtxAt ctxPtr st' ar ⋆ array64 cbuf ws ⋆
        FmpzPolyAt st' outPtr zPolyZero ⋆ BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    ∃ poolPtr, loadVal m i64 ctxPtr = some poolPtr ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "bi_add"
        (Arg.var poolPtr, Arg.var ha, Arg.var hb, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmCtx), ?_⟩
  apply wp_call_of_spec; apply hBiAdd; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, _, hStWf, haD, hbD, by framecalc using hmCtx, ?_⟩
  intro r st' m' hSt'Wf hStep hRD hm'
  have hmCtx' := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
    (by framecalc using hm')
  have h1 := FmpzPolyAt.mono_sep hStep
    (by framecalc using hmCtx' : (FmpzPolyAt st outPtr zPolyZero ⋆ _) m')
  have h2 := bivPolyAt_mono_sep hStep (by framecalc using h1 : (BivPolyAt st fPtr F ⋆ _) m')
  have h3 := bigRatAt_mono_sep hStep (by framecalc using h2 : (BigRat.At st s0Ptr s0 ⋆ _) m')
  exact hK r st' m' hSt'Wf hStep hRD (by fperm h3)

private theorem eval_s_powBi_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr outPtr fPtr s0Ptr cbuf : BitVec 64} {st : PoolState} {ar : ArenaState}
    {ws : List (BitVec 64)} {F : BivZPoly} {s0 : BigRat} {R : Mem 64 → Prop} {m : Mem 64}
    {aVal : Int} {ha expBv : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec) (hStWf : st.Wf)
    (haD : BigInt.Denotes st ha aVal)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws ⋆
      FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R) m)
    (hK : ∀ r st' m', st'.Wf → st.Extends st' →
      (r = 0#64 ∨ BigInt.Denotes st' r (polyIntPow aVal expBv.toNat)) →
      (FlintPolyCtxAt ctxPtr st' ar ⋆ array64 cbuf ws ⋆
        FmpzPolyAt st' outPtr zPolyZero ⋆ BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    ∃ poolPtr, loadVal m i64 ctxPtr = some poolPtr ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_pow_bi"
        (Arg.var poolPtr, Arg.var ha, Arg.var expBv, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmCtx), ?_⟩
  apply wp_call_of_spec; apply hPowBi; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, _, hStWf, haD, by framecalc using hmCtx, ?_⟩
  intro r st' m' hSt'Wf hStep hRD hm'
  have hmCtx' := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
    (by framecalc using hm')
  have h1 := FmpzPolyAt.mono_sep hStep
    (by framecalc using hmCtx' : (FmpzPolyAt st outPtr zPolyZero ⋆ _) m')
  have h2 := bivPolyAt_mono_sep hStep (by framecalc using h1 : (BivPolyAt st fPtr F ⋆ _) m')
  have h3 := bigRatAt_mono_sep hStep (by framecalc using h2 : (BigRat.At st s0Ptr s0 ⋆ _) m')
  exact hK r st' m' hSt'Wf hStep hRD (by fperm h3)

private theorem eval_s_unpack_split_j {st : PoolState} {fPtr j : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hjLt : j.toNat < F.length)
    (hm : (BivPolyAt st fPtr F ⋆ R) m) :
    ∃ (fc : BitVec 64) (fa : Nat),
      F.length ≤ fa ∧ fa < 2 ^ 56 ∧ loadVal m i64 fPtr = some fc ∧
      (F[j.toNat]'hjLt).length < 2 ^ 58 ∧
      loadVal m i64 (fc + j * (24 : BitVec 64) + 8#64) =
        some (BitVec.ofNat 64 (F[j.toNat]'hjLt).length) ∧
      (FmpzPolyAt st (fc + j * (24 : BitVec 64)) (F[j.toNat]'hjLt) ⋆
        (FmpzPolyArrayAt st fc (F.take j.toNat) ⋆
         FmpzPolyArrayAt st (fc + BitVec.ofNat 64 (24 * (j.toNat + 1))) (F.drop (j.toNat + 1)) ⋆
         cell64 fPtr fc ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
         cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆
         FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R)) m := by
  rcases sep_iff.mp hm with ⟨mFL, mRL, huFL, hdFL, ⟨_, fc, fa, hLe, h56, hB⟩, hmRL⟩
  have hFlat : (cell64 fPtr fc ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆ FmpzPolyArrayAt st fc F ⋆
      FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mFL, mRL, huFL, hdFL, hB, hmRL⟩; fperm h0
  obtain ⟨h58, hLdLen⟩ := eval_s_load_coeff_len hjLt
    (by framecalc using hFlat : (FmpzPolyArrayAt st fc F ⋆ _) m)
  refine ⟨fc, fa, hLe, h56, loadVal_cell64 (by framecalc using hFlat), h58,
    by rw [bv24_mul_eq]; exact hLdLen, ?_⟩
  rw [bv24_mul_eq]; rw [fmpzPolyArrayAt_split_idx fc hjLt] at hFlat; fperm hFlat

private theorem eval_s_horner_ev_step (s0 : BigRat) (cj : FmpzPoly) {k : Nat}
    (hkPos : 0 < k) (hkLe : k ≤ cj.length) (accZ : Int)
    (hTop : k = cj.length → accZ = 0)
    (hMid : k < cj.length → CReal.ofRat (Rat.ofInt accZ) =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (cj.length - 1 - k) *
        evalZPolyCReal (cj.drop k) (bigRatToCReal s0)) :
    CReal.ofRat (Rat.ofInt (accZ * s0.num + (cj[k - 1]'(by omega)) *
        polyIntPow (Int.ofNat s0.den) (cj.length - 1 - (k - 1)))) =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (cj.length - 1 - (k - 1)) *
        evalZPolyCReal (cj.drop (k - 1)) (bigRatToCReal s0) := by
  apply biv_eval_s_rat_horner_step s0 cj (k - 1) (by omega) accZ
  have hksub : (k - 1) + 1 = k := by omega
  rw [hksub]
  by_cases hktop : k = cj.length
  · rw [hTop hktop, hktop, List.drop_of_length_le (Nat.le_refl _), evalZPolyCReal_nil]
    have h0r : CReal.ofRat (Rat.ofInt 0) = (0 : CReal) := rfl; rw [h0r]; grind
  · rw [hMid (by omega)]
    have hexp : cj.length - 1 - (k - 1) = (cj.length - 1 - k) + 1 := by omega
    rw [hexp, crealPow_add, crealPow_succ, crealPow_zero]; grind

private theorem eval_s_init_out_stores {ctxPtr outPtr cbuf : BitVec 64} {st : PoolState}
    {ar : ArenaState} {len : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyAt st outPtr zPolyZero ⋆ R) m) :
    ∃ (ar' : ArenaState), ar'.Wf ∧ ar.Extends ar' ∧
      storeOk m i64 outPtr ∧
      storeOk (storeMem m i64 outPtr cbuf) i64 (outPtr + 8#64) ∧
      storeOk (storeMem (storeMem m i64 outPtr cbuf) i64 (outPtr + 8#64) (BitVec.ofNat 64 len))
        i64 (outPtr + 16#64) ∧
      (cell64 outPtr cbuf ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 len) ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 len) ⋆ FlintPolyCtxAt ctxPtr st ar' ⋆ R)
        (storeMem (storeMem (storeMem m i64 outPtr cbuf) i64 (outPtr + 8#64)
          (BitVec.ofNat 64 len)) i64 (outPtr + 16#64) (BitVec.ofNat 64 len)) := by
  have hmUnp : (FmpzPolyAt st outPtr zPolyZero ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆ R)) m := by
    fperm hm
  rcases sep_iff.mp hmUnp with ⟨mO, mRO, huO, hdO, ⟨_, oldC, oldHs, oldTail, _, _, _, hOMem⟩, hmRO⟩
  have hFlat : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 oldC (oldHs ++ oldTail) ⋆
      (cell64 outPtr oldC ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 (oldHs.length + oldTail.length)) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mO, mRO, huO, hdO, hOMem, hmRO⟩; fperm h0
  obtain ⟨ar', hAr'Wf, hExt, hmNoOld⟩ := ctx_retire_pred hArWf hFlat
  obtain ⟨hst0, hmO1⟩ := store_cell64 cbuf (by framecalc using hmNoOld : (cell64 outPtr oldC ⋆ _) m)
  let mO1 := storeMem m i64 outPtr cbuf
  have hmO1' : (cell64 (outPtr + 8#64) 0#64 ⋆ cell64 outPtr cbuf ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 (oldHs.length + oldTail.length)) ⋆
      FlintPolyCtxAt ctxPtr st ar' ⋆ R) mO1 := by fperm hmO1
  obtain ⟨hst1, hmO2⟩ := store_cell64 (BitVec.ofNat 64 len)
    (by framecalc using hmO1' : (cell64 (outPtr + 8#64) 0#64 ⋆ _) mO1)
  let mO2 := storeMem mO1 i64 (outPtr + 8#64) (BitVec.ofNat 64 len)
  have hmO2' : (cell64 (outPtr + 16#64) (BitVec.ofNat 64 (oldHs.length + oldTail.length)) ⋆
      cell64 outPtr cbuf ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 len) ⋆
      FlintPolyCtxAt ctxPtr st ar' ⋆ R) mO2 := by fperm hmO2
  obtain ⟨hst2, hmO3⟩ := store_cell64 (BitVec.ofNat 64 len) (by
    framecalc using hmO2' :
      (cell64 (outPtr + 16#64) (BitVec.ofNat 64 (oldHs.length + oldTail.length)) ⋆ _) mO2)
  exact ⟨ar', hAr'Wf, hExt, hst0, hst1, hst2, by fperm hmO3⟩

private theorem eval_s_biMul_s0num {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr outPtr fPtr s0Ptr cbuf ha : BitVec 64} {st : PoolState} {ar : ArenaState}
    {ws : List (BitVec 64)} {F : BivZPoly} {s0 : BigRat} {R : Mem 64 → Prop} {m : Mem 64}
    {aVal : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec) (hStWf : st.Wf) (haD : BigInt.Denotes st ha aVal)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws ⋆
      FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R) m)
    (hK : ∀ r st' m', st'.Wf → st.Extends st' →
      (r = 0#64 ∨ BigInt.Denotes st' r (aVal * s0.num)) →
      (FlintPolyCtxAt ctxPtr st' ar ⋆ array64 cbuf ws ⋆
        FmpzPolyAt st' outPtr zPolyZero ⋆ BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    ∃ poolPtr, loadVal m i64 ctxPtr = some poolPtr ∧
      ∃ hNum, loadVal m i64 s0Ptr = some hNum ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) "bi_mul"
          (Arg.var poolPtr, Arg.var ha, Arg.var hNum, ()) k) m := by
  obtain ⟨hNum, _, hNumD, _, hLdNum, _⟩ := bigRatAt_load_num_den
    (by framecalc using hm : (BigRat.At st s0Ptr s0 ⋆ _) m)
  obtain ⟨poolPtr, hLdPool, hCall⟩ := eval_s_biMul_step hBiMul hStWf haD hNumD hm hK
  exact ⟨poolPtr, hLdPool, hNum, hLdNum, hCall⟩

private theorem eval_s_biMul_s0den {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr outPtr fPtr s0Ptr cbuf ha : BitVec 64} {st : PoolState} {ar : ArenaState}
    {ws : List (BitVec 64)} {F : BivZPoly} {s0 : BigRat} {R : Mem 64 → Prop} {m : Mem 64}
    {aVal : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec) (hStWf : st.Wf) (haD : BigInt.Denotes st ha aVal)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws ⋆
      FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R) m)
    (hK : ∀ r st' m', st'.Wf → st.Extends st' →
      (r = 0#64 ∨ BigInt.Denotes st' r (aVal * Int.ofNat s0.den)) →
      (FlintPolyCtxAt ctxPtr st' ar ⋆ array64 cbuf ws ⋆
        FmpzPolyAt st' outPtr zPolyZero ⋆ BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    ∃ poolPtr, loadVal m i64 ctxPtr = some poolPtr ∧
      ∃ hDen, loadVal m i64 (s0Ptr + 8#64) = some hDen ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) "bi_mul"
          (Arg.var poolPtr, Arg.var ha, Arg.var hDen, ()) k) m := by
  obtain ⟨_, hDen, _, hDenD, _, hLdDen⟩ := bigRatAt_load_num_den
    (by framecalc using hm : (BigRat.At st s0Ptr s0 ⋆ _) m)
  obtain ⟨poolPtr, hLdPool, hCall⟩ := eval_s_biMul_step hBiMul hStWf haD hDenD hm hK
  exact ⟨poolPtr, hLdPool, hDen, hLdDen, hCall⟩

private theorem eval_s_powBi_s0den {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr outPtr fPtr s0Ptr cbuf expBv : BitVec 64} {st : PoolState} {ar : ArenaState}
    {ws : List (BitVec 64)} {F : BivZPoly} {s0 : BigRat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec) (hStWf : st.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws ⋆
      FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R) m)
    (hK : ∀ r st' m', st'.Wf → st.Extends st' →
      (r = 0#64 ∨ BigInt.Denotes st' r (polyIntPow (Int.ofNat s0.den) expBv.toNat)) →
      (FlintPolyCtxAt ctxPtr st' ar ⋆ array64 cbuf ws ⋆
        FmpzPolyAt st' outPtr zPolyZero ⋆ BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    ∃ poolPtr, loadVal m i64 ctxPtr = some poolPtr ∧
      ∃ hDen, loadVal m i64 (s0Ptr + 8#64) = some hDen ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_pow_bi"
          (Arg.var poolPtr, Arg.var hDen, Arg.var expBv, ()) k) m := by
  obtain ⟨_, hDen, _, hDenD, _, hLdDen⟩ := bigRatAt_load_num_den
    (by framecalc using hm : (BigRat.At st s0Ptr s0 ⋆ _) m)
  obtain ⟨poolPtr, hLdPool, hCall⟩ := eval_s_powBi_step hPowBi hStWf hDenD hm hK
  exact ⟨poolPtr, hLdPool, hDen, hLdDen, hCall⟩

private theorem eval_s_biMul_coeff {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr outPtr fPtr s0Ptr cbuf j kv hb : BitVec 64} {st : PoolState} {ar : ArenaState}
    {ws : List (BitVec 64)} {F : BivZPoly} {s0 : BigRat} {R : Mem 64 → Prop} {m : Mem 64}
    {bVal : Int} {k : Tup Val [i64] → Expr Val Cont rs}
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec) (hStWf : st.Wf) (hbD : BigInt.Denotes st hb bVal)
    (hjLt : j.toNat < F.length) (hkPos : 0 < kv.toNat)
    (hk'Lt : kv.toNat - 1 < (F[j.toNat]'hjLt).length)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws ⋆
      FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R) m)
    (hK : ∀ r st' m', st'.Wf → st.Extends st' →
      (r = 0#64 ∨ BigInt.Denotes st' r (((F[j.toNat]'hjLt)[kv.toNat - 1]'hk'Lt) * bVal)) →
      (FlintPolyCtxAt ctxPtr st' ar ⋆ array64 cbuf ws ⋆
        FmpzPolyAt st' outPtr zPolyZero ⋆ BivPolyAt st' fPtr F ⋆ BigRat.At st' s0Ptr s0 ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    ∃ poolPtr, loadVal m i64 ctxPtr = some poolPtr ∧
      ∃ fc, loadVal m i64 fPtr = some fc ∧
        ∃ cjPtr, loadVal m i64 (fc + j * (24 : BitVec 64)) = some cjPtr ∧
          ∃ cjk, loadVal m i64 (cjPtr + (kv - 1#64) * (8 : BitVec 64)) = some cjk ∧
            wp Γ Q X (Expr.call (as := [i64, i64, i64]) "bi_mul"
              (Arg.var poolPtr, Arg.var cjk, Arg.var hb, ()) k) m := by
  obtain ⟨fc, cjPtr, cjk, hLdF, hLdCj, hLdCjk, hCjkD⟩ := eval_s_load_coeff_elem hjLt hkPos hk'Lt
    (by fperm hm : (BivPolyAt st fPtr F ⋆ _) m)
  obtain ⟨poolPtr, hLdPool, hCall⟩ := eval_s_biMul_step hBiMul hStWf hCjkD hbD hm hK
  exact ⟨poolPtr, hLdPool, fc, hLdF, cjPtr, hLdCj, cjk, hLdCjk, hCall⟩

private theorem eval_s_max_deg_update {F : BivZPoly} {maxDs j : BitVec 64}
    (hjLt : j.toNat < F.length) (hMaxEq : maxDs.toNat = bivMaxDegS (F.take j.toNat))
    (hMax58 : maxDs.toNat < 2 ^ 58) (hCj58 : (F[j.toNat]'hjLt).length < 2 ^ 58) :
    ((F[j.toNat]'hjLt).length = 0 →
      maxDs.toNat = bivMaxDegS (F.take (j.toNat + 1)) ∧ maxDs.toNat < 2 ^ 58) ∧
    (0 < (F[j.toNat]'hjLt).length →
      (maxDs.toNat < (F[j.toNat]'hjLt).length - 1 →
        (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64).toNat =
          bivMaxDegS (F.take (j.toNat + 1)) ∧
        (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64).toNat < 2 ^ 58) ∧
      ((F[j.toNat]'hjLt).length - 1 ≤ maxDs.toNat →
        maxDs.toNat = bivMaxDegS (F.take (j.toNat + 1)) ∧ maxDs.toNat < 2 ^ 58)) := by
  constructor
  · intro h0
    have hEm : (F[j.toNat]'hjLt).isEmpty = true := by
      cases h : F[j.toNat]'hjLt with | nil => rfl | cons _ _ => rw [h] at h0; simp at h0
    refine ⟨?_, hMax58⟩; rw [bivMaxDegS_take_step hjLt, hEm]; simp only [↓reduceIte]; omega
  · intro hPos
    have hNe : (F[j.toNat]'hjLt).isEmpty = false := by
      cases h : F[j.toNat]'hjLt with | nil => rw [h] at hPos; simp at hPos | cons _ _ => rfl
    have hDj : (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64).toNat =
        (F[j.toNat]'hjLt).length - 1 := by c0_grind
    refine ⟨fun hGt => ⟨?_, by omega⟩, fun hLe => ⟨?_, hMax58⟩⟩
    · rw [bivMaxDegS_take_step hjLt, hNe]; simp only [Bool.false_eq_true, ↓reduceIte, hDj]; omega
    · rw [bivMaxDegS_take_step hjLt, hNe]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem eval_s_cbuf_to_array {ctxPtr pool1 arena1 cbuf : BitVec 64} {st : PoolState}
    {ar : ArenaState} {len : Nat} {R : Mem 64 → Prop} {m : Mem 64} (h56 : len < 2 ^ 56)
    (hm : (FlintArenaAt arena1 ar ⋆ region cbuf (8 * len) ⋆ cell64 ctxPtr pool1 ⋆
      cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆ R) m) :
    ∃ ws0 : List (BitVec 64), ws0.length = len ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws0 ⋆ R) m := by
  have hmReg : (region cbuf (8 * len) ⋆ (FlintArenaAt arena1 ar ⋆ cell64 ctxPtr pool1 ⋆
      cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmReg with ⟨mA, mR, huA, hdA, hReg, hmR⟩
  obtain ⟨ws0, hLen, hArr⟩ := region_to_array64 len (by omega) hReg
  have hmArr : (array64 cbuf ws0 ⋆ FlintArenaAt arena1 ar ⋆ cell64 ctxPtr pool1 ⋆
      cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mA, mR, huA, hdA, hArr, hmR⟩; fperm h0
  exact ⟨ws0, hLen, by
    have hCtx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := m)
      (by framecalc using hmArr)
    fperm hCtx⟩

private theorem eval_s_load_len {st : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BivPolyAt st p F ⋆ R) m) :
    F.length < 2 ^ 56 ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 F.length) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, fc, fa, hLe, h56, hB⟩, hm2⟩
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hB, hm2⟩
  exact ⟨by omega, loadVal_cell64 (by framecalc using h0)⟩

private theorem eval_s_load_fc_and_jlen {st : PoolState} {fPtr : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BivPolyAt st fPtr F ⋆ R) m) :
    ∃ fc : BitVec 64, loadVal m i64 fPtr = some fc ∧
      ∀ (j : Nat) (hj : j < F.length), (F[j]'hj).length < 2 ^ 58 ∧
        loadVal m i64 (fc + BitVec.ofNat 64 (24 * j) + 8#64) =
          some (BitVec.ofNat 64 (F[j]'hj).length) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, fc, fa, _, _, hB⟩, hm2⟩
  have hFlat := sep_iff.mpr ⟨m1, m2, hu, hd, hB, hm2⟩
  have hArr : (FmpzPolyArrayAt st fc F ⋆
      (cell64 fPtr fc ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆
       FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R)) m := by
    fperm hFlat
  exact ⟨fc, loadVal_cell64 (by framecalc using hFlat), fun j hj =>
    eval_s_load_coeff_len hj hArr⟩

public theorem brep_biv_eval_s_rat_wp (Γ : Env)
    (hZero : Γ.Has "fmpz_poly_zero" fmpzPolyZeroSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hBiMul : Γ.Has "bi_mul" biMulOomSpec)
    (hBiAdd : Γ.Has "bi_add" biAddOomSpec) :
    ∀ xs m Q X, brepBivEvalSRatSpec xs m Q X → Func.wp Γ brep_biv_eval_s_rat.body xs m Q X := by
  dsimp [brep_biv_eval_s_rat]
  rintro ⟨ctxPtr, outPtr, fPtr, s0Ptr, ⟨⟩⟩ m Q X ⟨st, ar, F, s0, R, hStWf, hArWf, hm, hQ⟩
  obtain ⟨hFLenLt, hLdLen⟩ := eval_s_load_len (by framecalc using hm : (BivPolyAt st fPtr F ⋆ _) m)
  unfold Func.wp brep_biv_eval_s_rat_body
  wp_unfold; refine ⟨BitVec.ofNat 64 F.length, hLdLen, ?_⟩
  have hmSlot0 := fmpzPolyEmptySlot_to_slot_sep (by
    fperm hm : (FmpzPolyEmptySlot outPtr ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆
      BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R)) m)
  apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
  refine ⟨st, FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R,
    hStWf, hmSlot0, ?_⟩
  intro m1 hm1; wp_unfold
  by_cases hFnil : F = []
  · subst hFnil; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    exact (hQ 1#64 st ar zPolyZero m1 (Or.inr rfl) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar)).1 rfl
      (fun t => by simp [zPolyZero, evalZPolyCReal, evalBivZPolyCReal]; grind) (by fperm hm1)
  · have hFLenNe0 : BitVec.ofNat 64 F.length ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact hFnil (List.eq_nil_of_length_eq_zero h1)
    have hFPos : 0 < F.length := by cases F with | nil => exact absurd rfl hFnil | cons _ _ => simp
    have hNotOob : BitVec.ult (1152921504606846975 : BitVec 64) (BitVec.ofNat 64 F.length) =
        false := by
      unfold BitVec.ult; simp only [decide_eq_false_iff_not]
      have hL : (1152921504606846975 : BitVec 64).toNat = 2 ^ 60 - 1 := by decide
      rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨fun h => absurd h hFLenNe0, fun _ =>
      ⟨fun h => absurd h (by rw [hNotOob]; decide), fun _ => ?_⟩⟩
    obtain ⟨fc1, hLdFC, hCjLenFn⟩ := eval_s_load_fc_and_jlen
      (by framecalc using hm1 : (BivPolyAt st fPtr F ⋆ _) m1)
    apply wp_loop_vars2 (t1 := i64) (t2 := i64)
      (μ := fun (_ j : BitVec 64) => F.length - j.toNat)
      (Inv := fun (maxDs j : BitVec 64) ml =>
        m1 = ml ∧ j.toNat ≤ F.length ∧ maxDs.toNat = bivMaxDegS (F.take j.toNat) ∧
        maxDs.toNat < 2 ^ 58)
    · intro _ maxDs j ml ih ⟨rfl, hjLe, hMaxEq, hMax58⟩
      wp_unfold; constructor
      · intro hLt
        have hjLt : j.toNat < F.length := by c0_grind
        obtain ⟨hCj58, hLdCjLen⟩ := hCjLenFn j.toNat hjLt
        apply wp_join_vars1 (t1 := i64)
          (Inv := fun maxDs' ml' =>
            m1 = ml' ∧ maxDs'.toNat = bivMaxDegS (F.take (j.toNat + 1)) ∧ maxDs'.toNat < 2 ^ 58)
        · intro _ maxDs' ml' ⟨rfl, hMax', h58'⟩
          wp_unfold
          have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
          apply ih maxDs' (j + 1#64) m1 (by rw [hj1]; omega)
          exact ⟨rfl, by rw [hj1]; omega, by rw [hj1]; exact hMax', h58'⟩
        · intro _ hJoinMax; wp_unfold
          refine ⟨fc1, hLdFC, BitVec.ofNat 64 (F[j.toNat]'hjLt).length,
            by rw [bv24_mul_eq]; exact hLdCjLen, ?_⟩
          have hUpd := eval_s_max_deg_update hjLt hMaxEq hMax58 hCj58
          constructor
          · intro hLenPos
            have hCjPos : 0 < (F[j.toNat]'hjLt).length := by c0_grind
            have hDj : (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64).toNat =
                (F[j.toNat]'hjLt).length - 1 := by c0_grind
            refine ⟨fc1, hLdFC, BitVec.ofNat 64 (F[j.toNat]'hjLt).length,
              by rw [bv24_mul_eq]; exact hLdCjLen, ?_⟩
            apply wp_join_vars1 (t1 := i64)
              (Inv := fun maxDs' ml' =>
                m1 = ml' ∧ maxDs'.toNat = bivMaxDegS (F.take (j.toNat + 1)) ∧ maxDs'.toNat < 2 ^ 58)
            · intro _ maxDs' ml' hP; wp_unfold; exact hJoinMax maxDs' ml' hP
            · intro _ hInnerMax; wp_unfold; constructor
              · intro hGt
                have h := (hUpd.2 hCjPos).1 (by c0_grind)
                exact hInnerMax (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64) m1
                  ⟨rfl, h.1, h.2⟩
              · intro hLe
                have h := (hUpd.2 hCjPos).2 (by c0_grind)
                exact hInnerMax maxDs m1 ⟨rfl, h.1, h.2⟩
          · intro hLen0
            have h := hUpd.1 (by c0_grind)
            exact hJoinMax maxDs m1 ⟨rfl, h.1, h.2⟩
      · intro hGe
        have hjEq : j.toNat = F.length := by
          have hnot : ¬ j.toNat < F.length := by c0_grind
          omega
        rw [hjEq, List.take_of_length_le (Nat.le_refl _)] at hMaxEq
        obtain ⟨pool1, arena1, hm1Ctx⟩ := flintPolyCtx_unpack (by
          fperm hm1 : (FlintPolyCtxAt ctxPtr st ar ⋆ (FmpzPolyAt st outPtr zPolyZero ⋆
            BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R)) m1)
        refine ⟨arena1, loadVal_cell64 (by framecalc using hm1Ctx), ?_⟩
        have hAl8 : (((if (BitVec.ofNat 64 F.length * (8 : BitVec 64)).toNat = 0 then 8
            else (BitVec.ofNat 64 F.length * (8 : BitVec 64)).toNat) + 7) / 8) * 8 =
            8 * F.length := by
          have hMul8 : (BitVec.ofNat 64 F.length * (8 : BitVec 64)).toNat = 8 * F.length := by
            c0_grind
          rw [hMul8]; split <;> omega
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
        refine ⟨ar, cell64 ctxPtr pool1 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆
          FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R,
          hArWf, by fperm hm1Ctx, ?_⟩
        dsimp only; intro cbuf m2 hAl1; rw [hAl8] at hAl1
        rcases hAl1 with ⟨rfl, hm2⟩ | ⟨_, hCbufNe, _, hAr1Wf, hArExt1, hm2⟩
        · wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hCtx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := m2)
            (by framecalc using hm2)
          have hOutSl := fmpzPolyAt_to_slot_sep
            (by framecalc using hCtx : (FmpzPolyAt st outPtr zPolyZero ⋆ _) m2)
          exact (hQ 0#64 st ar [] m2 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
            hArWf (ArenaState.Extends.refl ar)).2 rfl (by fperm hOutSl)
        · let ar1 := ar.bump (8 * F.length)
          wp_unfold; refine ⟨fun h => absurd h hCbufNe, fun _ => ?_⟩
          obtain ⟨ws0, hws0Len, hm2Ctx⟩ := eval_s_cbuf_to_array hFLenLt (by fperm hm2)
          apply wp_loop_vars1 (t1 := i64) (μ := fun (j : BitVec 64) => F.length - j.toNat)
            (Inv := fun (j : BitVec 64) ml =>
              j.toNat ≤ F.length ∧
              ∃ (stCur : PoolState) (ws : List (BitVec 64)) (zs : FmpzPoly),
                stCur.Wf ∧ st.Extends stCur ∧ ws.length = F.length ∧ zs.length = j.toNat ∧
                BigIntListDenotes stCur (ws.take j.toNat) zs ∧
                (∀ (idx : Nat) (h1 : idx < zs.length) (h2 : idx < F.length),
                  CReal.ofRat (Rat.ofInt (zs[idx]'h1)) =
                    crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (bivMaxDegS F) *
                      evalZPolyCReal (F[idx]'h2) (bigRatToCReal s0)) ∧
                (FlintPolyCtxAt ctxPtr stCur ar1 ⋆ array64 cbuf ws ⋆
                 FmpzPolyAt stCur outPtr zPolyZero ⋆ BivPolyAt stCur fPtr F ⋆
                 BigRat.At stCur s0Ptr s0 ⋆ R) ml)
          · intro _ j ml ih ⟨hjLe, stCur, ws, zs, hStCurWf, hStCurExt, hwsLen, hzsLen, hDenL,
              hEvL, hmL⟩
            have hOomLoop : ∀ {stO : PoolState} {wsO : List (BitVec 64)} {mO : Mem 64},
                stO.Wf → st.Extends stO →
                (FlintPolyCtxAt ctxPtr stO ar1 ⋆ array64 cbuf wsO ⋆
                 FmpzPolyAt stO outPtr zPolyZero ⋆ BivPolyAt stO fPtr F ⋆
                 BigRat.At stO s0Ptr s0 ⋆ R) mO → Q (0#64, ()) mO := by
              intro stO wsO mO hSw hSe hmO
              obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hAr1Wf
                (by framecalc using hmO : (FlintPolyCtxAt ctxPtr stO ar1 ⋆ array64 cbuf wsO ⋆ _) mO)
              have hOutSl := fmpzPolyAt_to_slot_sep
                (by framecalc using hmRet : (FmpzPolyAt stO outPtr zPolyZero ⋆ _) mO)
              exact (hQ 0#64 stO arRet [] mO (Or.inl rfl) hSw hSe hArRetWf
                (ArenaState.Extends.trans hArExt1 hArRetStep)).2 rfl (by fperm hOutSl)
            wp_unfold; constructor
            · intro hLt
              have hjLt : j.toNat < F.length := by c0_grind
              apply wp_join0
                (P := fun mJ =>
                  ∃ (stJ : PoolState) (wsJ : List (BitVec 64)) (zJ : Int),
                    stJ.Wf ∧ st.Extends stJ ∧ wsJ.length = F.length ∧
                    BigIntListDenotes stJ (wsJ.take (j.toNat + 1)) (zs ++ [zJ]) ∧
                    CReal.ofRat (Rat.ofInt zJ) =
                      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (bivMaxDegS F) *
                        evalZPolyCReal (F[j.toNat]'hjLt) (bigRatToCReal s0) ∧
                    (FlintPolyCtxAt ctxPtr stJ ar1 ⋆ array64 cbuf wsJ ⋆
                     FmpzPolyAt stJ outPtr zPolyZero ⋆ BivPolyAt stJ fPtr F ⋆
                     BigRat.At stJ s0Ptr s0 ⋆ R) mJ)
              · intro _ mJ ⟨stJ, wsJ, zJ, hStJWf, hStJExt, hwsJLen, hDenJ, hEvJ, hmJ⟩
                wp_unfold
                have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
                apply ih (j + 1#64) mJ (by rw [hj1]; omega)
                refine ⟨by rw [hj1]; omega, stJ, wsJ, zs ++ [zJ], hStJWf, hStJExt, hwsJLen,
                  by simp [hzsLen, hj1], by rw [hj1]; exact hDenJ, ?_, hmJ⟩
                intro idx h1 h2
                by_cases hlt : idx < j.toNat
                · rw [List.getElem_append_left (by omega)]; exact hEvL idx (by omega) h2
                · have heq : idx = j.toNat := by simp [hzsLen] at h1; omega
                  subst heq; rw [List.getElem_append_right (by omega)]
                  simp only [hzsLen, Nat.sub_self, List.getElem_cons_zero]; exact hEvJ
              · intro _ hJoinJ; wp_unfold
                obtain ⟨fcL, _, _, _, hLdFC, hcjLen58, hLdCjLen, hmSplitL⟩ := eval_s_unpack_split_j
                  hjLt (by fperm hmL : (BivPolyAt stCur fPtr F ⋆ _) ml)
                refine ⟨fcL, hLdFC, ?_⟩
                apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
                refine ⟨stCur, F[j.toNat]'hjLt, _, hStCurWf, hmSplitL, ?_⟩
                wp_unfold
                by_cases hFj0 : F[j.toNat]'hjLt = []
                · simp only [hFj0, ↓reduceIte]
                  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  have hjWs : j.toNat < ws.length := by omega
                  obtain ⟨hst, hmSt⟩ := store_array64 1#64 hjWs
                    (by framecalc using hmL : (array64 cbuf ws ⋆ _) ml)
                  rw [← bv8_mul_eq] at hst hmSt
                  refine ⟨hst, hJoinJ _ ⟨stCur, ws.set j.toNat 1#64, 0, hStCurWf, hStCurExt,
                    by simp [hwsLen], by
                      rw [eval_s_take_set hjWs]
                      exact BigIntListDenotes.append hDenL ⟨biDenotes_zero stCur, trivial⟩,
                    by rw [hFj0, evalZPolyCReal_nil]
                       change CReal.ofRat (0 : Rat) = _ * (0 : CReal)
                       have h0 : CReal.ofRat (0 : Rat) = (0 : CReal) := rfl; rw [h0]; grind,
                    by fperm hmSt⟩⟩
                · simp only [hFj0, ↓reduceIte]
                  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                  let cj := F[j.toNat]'hjLt
                  have hcjPos : 0 < cj.length := by
                    cases h : cj with | nil => exact absurd h hFj0 | cons _ _ => simp
                  have hcjDegLe : cj.length - 1 ≤ bivMaxDegS F := bivMaxDegS_ge hjLt hFj0
                  refine ⟨fcL, hLdFC, BitVec.ofNat 64 cj.length, hLdCjLen, ?_⟩
                  apply wp_loop_vars3 (t1 := i64) (t2 := i64) (t3 := i64)
                    (μ := fun (_ k _ : BitVec 64) => k.toNat)
                    (Inv := fun (acc k powD : BitVec 64) mH =>
                      k.toNat ≤ cj.length ∧
                      ∃ (stH : PoolState) (accZ : Int),
                        stH.Wf ∧ stCur.Extends stH ∧ BigInt.Denotes stH acc accZ ∧
                        (k.toNat = cj.length → accZ = 0 ∧ powD = 3#64) ∧
                        (k.toNat < cj.length →
                          CReal.ofRat (Rat.ofInt accZ) =
                            crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den)))
                              (cj.length - 1 - k.toNat) *
                              evalZPolyCReal (cj.drop k.toNat) (bigRatToCReal s0)) ∧
                        (0 < k.toNat → BigInt.Denotes stH powD
                          (polyIntPow (Int.ofNat s0.den) (cj.length - k.toNat))) ∧
                        (FlintPolyCtxAt ctxPtr stH ar1 ⋆ array64 cbuf ws ⋆
                         FmpzPolyAt stH outPtr zPolyZero ⋆ BivPolyAt stH fPtr F ⋆
                         BigRat.At stH s0Ptr s0 ⋆ R) mH)
                  · intro _ acc k powD mH ihH ⟨hkLe, stH, accZ, hStHWf, hStHExt, hAccD, hTopCase,
                      hMidCase, hPowCase, hmH⟩
                    have hStHTot := PoolState.Extends.trans hStCurExt hStHExt
                    wp_unfold; constructor
                    · intro hkGt0
                      have hkPos : 0 < k.toNat := by c0_grind
                      have hk'Lt : k.toNat - 1 < cj.length := by omega
                      have hk'ToNat : (k - 1#64).toNat = k.toNat - 1 := by c0_grind
                      apply eval_s_biMul_s0num hBiMul hStHWf hAccD hmH
                      intro t1 stH1 mH1 hStH1Wf hStHStep1 hT1D hmH1L3
                      have hStH1Ext := PoolState.Extends.trans hStHExt hStHStep1
                      have hStH1Tot := PoolState.Extends.trans hStHTot hStHStep1
                      have hPowD1 := BigInt.Denotes.mono hStHStep1 (hPowCase hkPos)
                      wp_unfold
                      apply eval_s_biMul_coeff hBiMul hStH1Wf hPowD1 hjLt hkPos hk'Lt hmH1L3
                      intro t2 stH2 mH2 hStH2Wf hStHStep2 hT2D hmH2L3
                      have hStH2Ext := PoolState.Extends.trans hStH1Ext hStHStep2
                      have hStH2Tot := PoolState.Extends.trans hStH1Tot hStHStep2
                      have hOomH2 := hOomLoop (wsO := ws) hStH2Wf hStH2Tot (by fperm hmH2L3)
                      wp_unfold
                      refine ⟨fun _ => hOomH2, fun hT10 => ⟨fun _ => hOomH2, fun hT20 => ?_⟩⟩
                      have hT1Ok : BigInt.Denotes stH2 t1 (accZ * s0.num) :=
                        BigInt.Denotes.mono hStHStep2 (hT1D.resolve_left (by c0_grind))
                      have hT2Ok : BigInt.Denotes stH2 t2
                          ((cj[k.toNat - 1]'hk'Lt) * polyIntPow (Int.ofNat s0.den)
                            (cj.length - 1 - (k.toNat - 1))) := by
                        have hx : cj.length - k.toNat = cj.length - 1 - (k.toNat - 1) := by omega
                        rw [← hx]; exact hT2D.resolve_left (by c0_grind)
                      let accZ' := accZ * s0.num + (cj[k.toNat - 1]'hk'Lt) *
                        polyIntPow (Int.ofNat s0.den) (cj.length - 1 - (k.toNat - 1))
                      apply eval_s_biAdd_step hBiAdd hStH2Wf hT1Ok hT2Ok hmH2L3
                      intro acc' stH3 mH3 hStH3Wf hStHStep3 hAcc'D hmH3L3
                      have hStH3Ext := PoolState.Extends.trans hStH2Ext hStHStep3
                      have hStH3Tot := PoolState.Extends.trans hStH2Tot hStHStep3
                      wp_unfold
                      rcases hAcc'D with rfl | hAcc'Ok
                      · exact ⟨fun _ => hOomLoop (wsO := ws) hStH3Wf hStH3Tot (by fperm hmH3L3),
                          fun h => absurd rfl h⟩
                      · refine ⟨fun h => absurd h (BigInt.Denotes.ne_zero hAcc'Ok), fun _ => ?_⟩
                        have hAcc'Ev := eval_s_horner_ev_step s0 cj hkPos hkLe accZ
                          (fun h => (hTopCase h).1) hMidCase
                        apply wp_join_vars1 (t1 := i64)
                          (Inv := fun powD' mJ =>
                            ∃ stJ : PoolState, stJ.Wf ∧ stCur.Extends stJ ∧
                              BigInt.Denotes stJ acc' accZ' ∧
                              (0 < k.toNat - 1 → BigInt.Denotes stJ powD'
                                (polyIntPow (Int.ofNat s0.den) (cj.length - (k.toNat - 1)))) ∧
                              (FlintPolyCtxAt ctxPtr stJ ar1 ⋆ array64 cbuf ws ⋆
                               FmpzPolyAt stJ outPtr zPolyZero ⋆ BivPolyAt stJ fPtr F ⋆
                               BigRat.At stJ s0Ptr s0 ⋆ R) mJ)
                        · intro _ powD' mJ ⟨stJ, hStJWf, hStJExt, hAccJ, hPowJ, hmJ⟩
                          wp_unfold; apply ihH acc' (k - 1#64) powD' mJ (by rw [hk'ToNat]; omega)
                          refine ⟨by rw [hk'ToNat]; omega, stJ, accZ', hStJWf, hStJExt, hAccJ,
                            fun h => by rw [hk'ToNat] at h; omega,
                            fun _ => by rw [hk'ToNat]; exact hAcc'Ev,
                            fun h => by rw [hk'ToNat] at h ⊢; exact hPowJ h, hmJ⟩
                        · intro _ hJoinPow; wp_unfold; constructor
                          · intro hk'Pos0
                            have hk'Pos : 0 < k.toNat - 1 := by c0_grind
                            have hPowD3 := BigInt.Denotes.mono
                              (PoolState.Extends.trans hStHStep2 hStHStep3) hPowD1
                            apply eval_s_biMul_s0den hBiMul hStH3Wf hPowD3 hmH3L3
                            intro powD' stH4 mH4 hStH4Wf hStHStep4 hPow'D hmH4L3
                            have hStH4Ext := PoolState.Extends.trans hStH3Ext hStHStep4
                            have hStH4Tot := PoolState.Extends.trans hStH3Tot hStHStep4
                            wp_unfold
                            rcases hPow'D with rfl | hPow'Ok
                            · exact ⟨fun _ => hOomLoop (wsO := ws) hStH4Wf hStH4Tot
                                (by fperm hmH4L3), fun h => absurd rfl h⟩
                            · refine ⟨fun h => absurd h (BigInt.Denotes.ne_zero hPow'Ok),
                                fun _ => ?_⟩
                              apply hJoinPow powD' mH4
                              refine ⟨stH4, hStH4Wf, hStH4Ext,
                                BigInt.Denotes.mono hStHStep4 hAcc'Ok, ?_, by fperm hmH4L3⟩
                              intro _
                              have hx : cj.length - (k.toNat - 1) = (cj.length - k.toNat) + 1 := by
                                omega
                              rw [hx, polyIntPow, Int.mul_comm]; exact hPow'Ok
                          · intro hk'Eq0
                            have hk'Z : k.toNat - 1 = 0 := by c0_grind
                            exact hJoinPow powD mH3 ⟨stH3, hStH3Wf, hStH3Ext, hAcc'Ok,
                              fun h => by omega, by fperm hmH3L3⟩
                    · intro hkEq0
                      have hk0 : k.toNat = 0 := by c0_grind
                      have hAccEv0 : CReal.ofRat (Rat.ofInt accZ) =
                          crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (cj.length - 1) *
                            evalZPolyCReal cj (bigRatToCReal s0) := by
                        simpa [hk0] using hMidCase (by omega)
                      apply wp_join_vars1 (t1 := i64)
                        (Inv := fun accF mF =>
                          ∃ (stF : PoolState) (accZF : Int),
                            stF.Wf ∧ stCur.Extends stF ∧ BigInt.Denotes stF accF accZF ∧
                            CReal.ofRat (Rat.ofInt accZF) =
                              crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (bivMaxDegS F) *
                                evalZPolyCReal cj (bigRatToCReal s0) ∧
                            (FlintPolyCtxAt ctxPtr stF ar1 ⋆ array64 cbuf ws ⋆
                             FmpzPolyAt stF outPtr zPolyZero ⋆ BivPolyAt stF fPtr F ⋆
                             BigRat.At stF s0Ptr s0 ⋆ R) mF)
                      · intro _ accF mF ⟨stF, accZF, hStFWf, hStFExt, hAccFD, hAccFEv, hmF⟩
                        wp_unfold
                        have hjWs : j.toNat < ws.length := by omega
                        obtain ⟨hst, hmSt⟩ := store_array64 accF hjWs
                          (by framecalc using hmF : (array64 cbuf ws ⋆ _) mF)
                        rw [← bv8_mul_eq] at hst hmSt
                        refine ⟨hst, hJoinJ _ ⟨stF, ws.set j.toNat accF, accZF, hStFWf,
                          PoolState.Extends.trans hStCurExt hStFExt, by simp [hwsLen], by
                            rw [eval_s_take_set hjWs]
                            exact BigIntListDenotes.append (BigIntListDenotes.mono hStFExt hDenL)
                              ⟨hAccFD, trivial⟩, hAccFEv, by fperm hmSt⟩⟩
                      · intro _ hJoinAcc; wp_unfold
                        have hDegToNat : (BitVec.ofNat 64 cj.length - (1 : BitVec 64)).toNat =
                            cj.length - 1 := by
                          have h1 : (BitVec.ofNat 64 cj.length).toNat = cj.length := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                          rw [bv_sub1_toNat (by omega), h1]
                        constructor
                        · intro hGt
                          have hMaxGt : cj.length - 1 < bivMaxDegS F := by
                            have h1 := bv_ult_eq_true_lt hGt; rw [hMaxEq] at h1; omega
                          apply eval_s_powBi_s0den hPowBi hStHWf hmH
                          intro extra stE1 mE1 hStE1Wf hStEStep1 hExtraD hmE1L3
                          have hStE1Tot := PoolState.Extends.trans hStHTot hStEStep1
                          wp_unfold
                          rcases hExtraD with rfl | hExtraOk
                          · exact ⟨fun _ => hOomLoop (wsO := ws) hStE1Wf hStE1Tot (by fperm hmE1L3),
                              fun h => absurd rfl h⟩
                          · refine ⟨fun h => absurd h (BigInt.Denotes.ne_zero hExtraOk),
                              fun _ => ?_⟩
                            have hDiffToNat :
                                (maxDs - (BitVec.ofNat 64 cj.length - (1 : BitVec 64))).toNat =
                                  bivMaxDegS F - (cj.length - 1) := by
                              rw [bv_sub_toNat (by omega), hMaxEq, hDegToNat]
                            rw [hDiffToNat] at hExtraOk
                            apply eval_s_biMul_step hBiMul hStE1Wf
                              (BigInt.Denotes.mono hStEStep1 hAccD) hExtraOk hmE1L3
                            intro accF stE2 mE2 hStE2Wf hStEStep2 hAccFD hmE2L3
                            have hStE2Tot := PoolState.Extends.trans hStE1Tot hStEStep2
                            wp_unfold
                            rcases hAccFD with rfl | hAccFOk
                            · exact ⟨fun _ => hOomLoop (wsO := ws) hStE2Wf hStE2Tot
                                (by fperm hmE2L3), fun h => absurd rfl h⟩
                            · refine ⟨fun h => absurd h (BigInt.Denotes.ne_zero hAccFOk),
                                fun _ => ?_⟩
                              exact hJoinAcc accF mE2 ⟨stE2, accZ * polyIntPow (Int.ofNat s0.den)
                                (bivMaxDegS F - (cj.length - 1)), hStE2Wf,
                                PoolState.Extends.trans hStHExt
                                  (PoolState.Extends.trans hStEStep1 hStEStep2), hAccFOk,
                                biv_eval_s_rat_scale_extra s0 cj (bivMaxDegS F) hcjDegLe accZ
                                  hAccEv0, by fperm hmE2L3⟩
                        · intro hNotGt
                          have hMaxEqDeg : bivMaxDegS F = cj.length - 1 := by
                            have h1 := bv_ult_eq_false_le hNotGt; omega
                          exact hJoinAcc acc mH ⟨stH, accZ, hStHWf, hStHExt, hAccD,
                            by rw [hMaxEqDeg]; exact hAccEv0, hmH⟩
                  · intro _ hJH; wp_unfold
                    have hCjToNat : (BitVec.ofNat 64 cj.length).toNat = cj.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    apply hJH 1#64 (BitVec.ofNat 64 cj.length) 3#64 ml
                    refine ⟨by omega, stCur, 0, hStCurWf, PoolState.Extends.refl stCur,
                      biDenotes_zero stCur, fun _ => ⟨rfl, rfl⟩, fun h => by omega,
                      fun _ => by rw [hCjToNat, Nat.sub_self]; exact biDenotes_one stCur, hmL⟩
            · intro hGe
              have hjEq : j.toNat = F.length := by
                have h1 := bv_ult_eq_false_le hGe
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
              rw [hjEq, List.take_of_length_le (by omega)] at hDenL
              obtain ⟨ar2, hAr2Wf, hArExt2, hst0, hst1, hst2, hmO3⟩ := eval_s_init_out_stores
                (cbuf := cbuf) (len := F.length) hAr1Wf
                (by fperm hmL : (FlintPolyCtxAt ctxPtr stCur ar1 ⋆
                  FmpzPolyAt stCur outPtr zPolyZero ⋆ _) ml)
              have hArTot2 := ArenaState.Extends.trans hArExt1 hArExt2
              refine ⟨hst0, hst1, hst2, ?_⟩
              apply wp_loop_group (ts := [])
                (Inv := fun (n : Nat) _ mN =>
                  n ≤ F.length ∧ (∀ i, n ≤ i → i < F.length → zs.getD i 0 = 0) ∧
                  (cell64 outPtr cbuf ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n) ⋆
                   cell64 (outPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆ array64 cbuf ws ⋆
                   FlintPolyCtxAt ctxPtr stCur ar2 ⋆ BivPolyAt stCur fPtr F ⋆
                   BigRat.At stCur s0Ptr s0 ⋆ R) mN)
              · intro _ n ⟨⟩ mN ihN ⟨hnLe, hDropZ, hmN⟩
                have hReturnNorm : (n = 0 ∨ zs.getD (n - 1) 0 ≠ 0) → Q (1#64, ()) mN := by
                  intro hLast
                  have hNormEq := zPolyNormalise_of_take_zero (by omega)
                    (fun i h1 h2 => hDropZ i h1 (by omega)) hLast
                  have hOutAt := eval_s_pack_out (by omega) (by omega) (by omega) hDenL hNormEq
                    (by rw [hwsLen]; fperm hmN)
                  exact (hQ 1#64 stCur ar2 (zPolyNormalise zs) mN (Or.inr rfl) hStCurWf hStCurExt
                    hAr2Wf hArTot2).1 rfl
                    (fun t => evalZPolyCReal_of_biv_eval_s F zs _ (bigRatToCReal s0) t (by omega)
                      hEvL) (by fperm hOutAt)
                have hLdN : loadVal mN i64 (outPtr + 8#64) = some (BitVec.ofNat 64 n) :=
                  loadVal_cell64 (by framecalc using hmN)
                wp_unfold; refine ⟨BitVec.ofNat 64 n, hLdN, ?_⟩
                constructor
                · intro hGt0
                  have hnPos : 0 < n := by c0_grind
                  have hIdxWs : n - 1 < ws.length := by omega
                  have hSubToNat : (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by c0_grind
                  have hLdW : loadVal mN i64 (cbuf + (BitVec.ofNat 64 n - 1#64) * (8 : BitVec 64)) =
                      some (ws[n - 1]'hIdxWs) := by
                    rw [bv8_mul_eq, hSubToNat]
                    exact loadVal_array64 hIdxWs (by framecalc using hmN : (array64 cbuf ws ⋆ _) mN)
                  refine ⟨cbuf, loadVal_cell64 (by framecalc using hmN), BitVec.ofNat 64 n, hLdN,
                    ws[n - 1]'hIdxWs, hLdW, ?_⟩
                  have hDenElem := BigIntListDenotes.getElem hDenL (n - 1) hIdxWs (by omega)
                  constructor
                  · intro hEqZero
                    have hz0 := (biDenotes_eq_biZero_iff hDenElem).mp hEqZero
                    obtain ⟨hstN, hmN1⟩ := store_cell64 (BitVec.ofNat 64 n - 1#64)
                      (by framecalc using hmN : (cell64 (outPtr + 8#64) (BitVec.ofNat 64 n) ⋆ _) mN)
                    refine ⟨BitVec.ofNat 64 n, hLdN, hstN, ihN (n - 1) () _ (by omega)
                      ⟨by omega, fun i hi1 hi2 => by
                        by_cases heq : i = n - 1
                        · subst heq; rw [list_getD_lt (by omega)]; exact hz0
                        · exact hDropZ i (by omega) hi2, by
                        have hSubBv : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [hSubToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        rw [← hSubBv]; fperm hmN1⟩⟩
                  · intro hNeZero
                    exact hReturnNorm (Or.inr (by
                      rw [list_getD_lt (by omega)]
                      exact fun h0 => hNeZero ((biDenotes_eq_biZero_iff hDenElem).mpr h0)))
                · intro hLe0; exact hReturnNorm (Or.inl (by c0_grind))
              · intro _ hJN; wp_unfold
                exact hJN F.length () _ ⟨Nat.le_refl _, fun _ h1 h2 => by omega, by fperm hmO3⟩
          · intro _ hJL; wp_unfold
            exact hJL 0#64 m2 ⟨Nat.zero_le _, st, ws0, [], hStWf, PoolState.Extends.refl st,
              hws0Len, rfl, trivial, fun _ h1 => by simp at h1, by fperm hm2Ctx⟩
    · intro _ hJM; wp_unfold
      exact hJM 0#64 0#64 m1 ⟨rfl, Nat.zero_le _, rfl, by decide⟩

#assert_std3 brep_biv_eval_s_rat_wp

end LeanQbe.T.Examples.BRep.Proofs
