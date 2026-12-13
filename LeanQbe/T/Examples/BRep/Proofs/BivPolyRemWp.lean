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
# FrameCalc V2 WP Proof — Exact Bivariate Pseudo-Remainder (`BRep/Proofs/BivPolyRemWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`framecalc.check true`, `framecalc.foldPk true`,
`<= std3`, `0 sorry`, `#assert_std3`) WP proof for `brep_biv_pseudo_rem_t` in
`BRep/Src/BivPoly.lean` against `brepBivPseudoRemTSpec`.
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

/-! ## Private Heap, Arena, & `fmpz_poly` Combinators -/

private def remOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = (0 : BitVec 64) then emp else region p n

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

private theorem bv_ult_eq_true_lt {a b : BitVec 64} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  unfold BitVec.ult at h; simp at h; exact h

private theorem bv_ult_eq_false_le {a b : BitVec 64} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; simp at h; exact h

private theorem bv_ule_eq_true_le {a b : BitVec 64} (h : BitVec.ule a b = true) :
    a.toNat ≤ b.toNat := by
  unfold BitVec.ule at h; simp at h; exact h

private theorem bv_ule_eq_false_lt {a b : BitVec 64} (h : BitVec.ule a b = false) :
    b.toNat < a.toNat := by
  unfold BitVec.ule at h; simp at h; exact h

private theorem bv_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - (1 : BitVec 64)).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp

private theorem bv_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem bv_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + (1 : BitVec 64)).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show ((1 : BitVec 64) : BitVec 64).toNat = 1 by decide,
    Nat.mod_eq_of_lt h]

private theorem region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩; simp only [array64] at hxs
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
  obtain ⟨hst2, hm3⟩ := store_cell64 0#64
    (by framecalc using hm2'' : (cell64 (p + 16#64) w2 ⋆ _) m2')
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
  exact ⟨ar.retire D, ArenaState.Wf.retire hArWf, ArenaState.Extends.retire ar D,
    arena_absorb_memDom (by fperm (withDom_toMemDom hD))⟩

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

private theorem fmpzPolyArrayAt_snoc {st : PoolState} (p : BitVec 64) (A : BivZPoly)
    (c : FmpzPoly) :
    FmpzPolyArrayAt st p (A ++ [c]) =
      (FmpzPolyArrayAt st p A ⋆ FmpzPolyAt st (p + BitVec.ofNat 64 (24 * A.length)) c) := by
  rw [fmpzPolyArrayAt_append]; funext m; apply propext; simp only [FmpzPolyArrayAt]
  constructor <;> intro h <;> fperm h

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

private theorem bivPolyEmptySlot_pack {p c l a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p c ⋆ cell64 (p + 8#64) l ⋆ cell64 (p + 16#64) a ⋆ R) m) :
    (BivPolyEmptySlot p ⋆ R) m := by
  have h0 : ((cell64 p c ⋆ cell64 (p + 8#64) l ⋆ cell64 (p + 16#64) a) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨c, l, a, hm1⟩, hm2⟩

private theorem bivPolyAt_retire_to_empty {ctxPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {F : BivZPoly} {R : Mem 64 → Prop} {m : Mem 64} (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyAt st p F ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (FlintPolyCtxAt ctxPtr st ar' ⋆ BivPolyEmptySlot p ⋆ R) m := by
  have h1 : (BivPolyAt st p F ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆ R)) m := by fperm hm
  rcases sep_iff.mp h1 with ⟨mB, mR, hu, hd, ⟨_, cPtr, alloc, _, _, hB⟩, hmR⟩
  have hFlat : (FlintPolyCtxAt ctxPtr st ar ⋆
      (FmpzPolyArrayAt st cPtr F ⋆
       FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length)) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mB, mR, hu, hd, hB, hmR⟩; fperm h0
  obtain ⟨ar', hAr'Wf, hExt, hRet⟩ := ctx_retire_pred hArWf hFlat
  have hEm := bivPolyEmptySlot_pack (by
    framecalc using hRet : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ _) m)
  exact ⟨ar', hAr'Wf, hExt, by fperm hEm⟩

private class RemPoolMono (P : PoolState → Mem 64 → Prop) : Prop where
  mono : ∀ ⦃s1 s2 : PoolState⦄ ⦃m : Mem 64⦄, s1.Extends s2 → P s1 m → P s2 m

private theorem remPoolMono_sep {R : PoolState → Mem 64 → Prop} [RemPoolMono R]
    {P : Mem 64 → Prop} {s1 s2 : PoolState} {m : Mem 64} (hExt : s1.Extends s2)
    (hm : (R s1 ⋆ P) m) : (R s2 ⋆ P) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, RemPoolMono.mono hExt h1, h2⟩

private instance (priority := low) (P : Mem 64 → Prop) : RemPoolMono (fun _ => P) :=
  ⟨fun _ _ _ _ h => h⟩

private instance (P Q : PoolState → Mem 64 → Prop) [RemPoolMono P] [RemPoolMono Q] :
    RemPoolMono (fun st => P st ⋆ Q st) :=
  ⟨fun _ _ _ hExt hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, RemPoolMono.mono hExt h1, RemPoolMono.mono hExt h2⟩⟩

private instance (p : BitVec 64) (P : FmpzPoly) : RemPoolMono (fun st => FmpzPolyAt st p P) :=
  ⟨fun _ _ _ hExt hm => FmpzPolyAt.mono hExt hm⟩

private instance (p : BitVec 64) (F : BivZPoly) : RemPoolMono (fun st => FmpzPolyArrayAt st p F) :=
  ⟨fun _ _ _ hExt hm => fmpzPolyArrayAt_mono hExt hm⟩

private instance (p : BitVec 64) (F : BivZPoly) : RemPoolMono (fun st => BivPolyAt st p F) :=
  ⟨fun _ _ _ hExt hm => bivPolyAt_mono hExt hm⟩

private theorem wp_rem_alloc24 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr : BitVec 64} {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ R) m)
    (hCont : ∀ p ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ remOptRegion p 24 ⋆ R) m' → wp Γ Q X (k (p, ())) m') :
    ∃ v, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v ∧
      wp Γ Q X (Expr.call (as := [i64, i64]) "fmpz_poly_arena_alloc"
        (Arg.var v, Arg.imm 24, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmUnp⟩ := flintPolyCtx_unpack hm
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hmUnp), ?_⟩
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hArWf, by framecalc using hmUnp, ?_⟩
  dsimp only; intro p m' hRes
  rcases hRes with ⟨rfl, hm'⟩ | ⟨_, hpNe, _, hAr'Wf, hArStep, hm'⟩
  · have hRep := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using hm')
    exact hCont 0#64 ar m' hArWf (ArenaState.Extends.refl ar)
      (by unfold remOptRegion; rw [ite_eq_left (by decide)]; fperm hRep)
  · have hRep := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using hm')
    exact hCont p (ar.bump 24) m' hAr'Wf hArStep
      (by unfold remOptRegion; rw [ite_eq_right (by simpa using hpNe)]; fperm hRep)

private theorem wp_zpoly_set_ctx_arr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr rPtr rcPtr idx srcPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {oldA A : FmpzPoly} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ cell64 rPtr rcPtr ⋆
      FmpzPolyAt st (rcPtr + idx * (24 : BitVec 64)) oldA ⋆ FmpzPolyAt st srcPtr A ⋆ R) m)
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ cell64 rPtr rcPtr ⋆
       FmpzPolyAt st (rcPtr + idx * (24 : BitVec 64)) A ⋆ FmpzPolyAt st srcPtr A ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hOom : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ cell64 rPtr rcPtr ⋆
       FmpzPolySlot (rcPtr + idx * (24 : BitVec 64)) ⋆ FmpzPolyAt st srcPtr A ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    ∃ v1, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v1 ∧
      ∃ v2, loadVal m i64 rPtr = some v2 ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
          (Arg.var v1, Arg.var (v2 + idx * (24 : BitVec 64)), Arg.var srcPtr, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmUnp⟩ := flintPolyCtx_unpack (by
    fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆ (cell64 rPtr rcPtr ⋆
      FmpzPolyAt st (rcPtr + idx * (24 : BitVec 64)) oldA ⋆ FmpzPolyAt st srcPtr A ⋆ R)) m)
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolyAt_to_withDom_slotCap
    (by framecalc using hmUnp : (FmpzPolyAt st (rcPtr + idx * (24 : BitVec 64)) oldA ⋆ _) m)
  obtain ⟨hNe, hmPre⟩ := fmpzPolyUnaryPre_disjoint (by
    framecalc using hmDom :
      (WithDom (FmpzPolySlotCap (rcPtr + idx * (24 : BitVec 64)) alD) dD ⋆
       FmpzPolyAt st srcPtr A ⋆ _) m)
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hmUnp),
    rcPtr, loadVal_cell64 (by framecalc using hmUnp), ?_⟩
  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, alD, dD, _, hStWf, hArWf, by framecalc using hmPre, ?_⟩
  intro rc ar' al' d' m' _ hAr'Wf hArStep _ _
  constructor
  · intro _ hm'
    have h1 := fmpzPolyUnaryPost_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_atCap_to_at (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact hOk ar' m' hAr'Wf hArStep (by fperm h3)
  · intro _ hm'
    have h1 := fmpzPolyUnaryFail_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_slotCap_to_slot (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact hOom ar' m' hAr'Wf hArStep (by fperm h3)

private theorem wp_zpoly_set_ctx_from_arr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr dstPtr srcBase srcC idx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆ cell64 srcBase srcC ⋆
      FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ R) m)
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ FmpzPolyAt st dstPtr A ⋆ cell64 srcBase srcC ⋆
       FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ R) m' →
      wp Γ Q X (k (1#64, ())) m')
    (hOom : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ FmpzPolySlot dstPtr ⋆ cell64 srcBase srcC ⋆
       FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ R) m' →
      wp Γ Q X (k (0#64, ())) m') :
    ∃ v1, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v1 ∧
      ∃ v2, loadVal m i64 srcBase = some v2 ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
          (Arg.var v1, Arg.var dstPtr, Arg.var (v2 + idx * (24 : BitVec 64)), ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmUnp⟩ := flintPolyCtx_unpack (by
    fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆ (FmpzPolySlot dstPtr ⋆ cell64 srcBase srcC ⋆
      FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ R)) m)
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hmUnp : (FmpzPolySlot dstPtr ⋆ _) m)
  obtain ⟨hNe, hmPre⟩ := fmpzPolyUnaryPre_disjoint (by
    framecalc using hmDom :
      (WithDom (FmpzPolySlotCap dstPtr alD) dD ⋆
       FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ _) m)
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hmUnp),
    srcC, loadVal_cell64 (by framecalc using hmUnp), ?_⟩
  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, alD, dD, _, hStWf, hArWf, by framecalc using hmPre, ?_⟩
  intro rc ar' al' d' m' _ hAr'Wf hArStep _ _
  constructor
  · intro _ hm'
    have h1 := fmpzPolyUnaryPost_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_atCap_to_at (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact hOk ar' m' hAr'Wf hArStep (by fperm h3)
  · intro _ hm'
    have h1 := fmpzPolyUnaryFail_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_slotCap_to_slot (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact hOom ar' m' hAr'Wf hArStep (by fperm h3)

private theorem wp_zpoly_mul_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr dstPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {R : PoolState → Mem 64 → Prop} [RemPoolMono R] {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R st) m)
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' dstPtr (zPolyMul A B) ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → wp Γ Q X (k (1#64, ())) m')
    (hOom : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
      (Arg.var ctxPtr, Arg.var dstPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hm : (FmpzPolySlot dstPtr ⋆ _) m)
  obtain ⟨h1, h2, h3, hmPre⟩ := fmpzPolyBinPre_disjoint (by
    framecalc using hmDom :
      (WithDom (FmpzPolySlotCap dstPtr alD) dD ⋆ FmpzPolyAt st aPtr A ⋆
       FmpzPolyAt st bPtr B ⋆ _) m)
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, B, alD, dD, R st, hStWf, hArWf, by fperm hmPre, ?_⟩
  intro rc st' ar' al' d' m' _ hSt'Wf hStStep hAr'Wf hArStep _ _
  constructor
  · intro _ hm'
    have hp0 := fmpzPolyBinPost_disjoint (m := m') h1 h2 h3 (by framecalc using hm')
    have hp1 := withDom_atCap_to_at (m := m') (by framecalc using hp0)
    have hp2 := remPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact hOk st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2)
  · intro _ hm'
    have hp0 := fmpzPolyBinFail_disjoint (m := m') h1 h2 h3 (by framecalc using hm')
    have hp1 := withDom_slotCap_to_slot (m := m') (by framecalc using hp0)
    have hp2 := remPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact hOom st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2)

private theorem wp_zpoly_sub_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr dstPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {R : PoolState → Mem 64 → Prop} [RemPoolMono R] {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hSub : Γ.Has "fmpz_poly_sub" fmpzPolySubSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R st) m)
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' dstPtr (zPolySub A B) ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → wp Γ Q X (k (1#64, ())) m')
    (hOom : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → wp Γ Q X (k (0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_sub"
      (Arg.var ctxPtr, Arg.var dstPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hm : (FmpzPolySlot dstPtr ⋆ _) m)
  obtain ⟨h1, h2, h3, hmPre⟩ := fmpzPolyBinPre_disjoint (by
    framecalc using hmDom :
      (WithDom (FmpzPolySlotCap dstPtr alD) dD ⋆ FmpzPolyAt st aPtr A ⋆
       FmpzPolyAt st bPtr B ⋆ _) m)
  apply wp_call_of_spec; apply hSub; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, B, alD, dD, R st, hStWf, hArWf, by fperm hmPre, ?_⟩
  intro rc st' ar' al' d' m' _ hSt'Wf hStStep hAr'Wf hArStep _ _
  constructor
  · intro _ hm'
    have hp0 := fmpzPolyBinPost_disjoint (m := m') h1 h2 h3 (by framecalc using hm')
    have hp1 := withDom_atCap_to_at (m := m') (by framecalc using hp0)
    have hp2 := remPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact hOk st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2)
  · intro _ hm'
    have hp0 := fmpzPolyBinFail_disjoint (m := m') h1 h2 h3 (by framecalc using hm')
    have hp1 := withDom_slotCap_to_slot (m := m') (by framecalc using hp0)
    have hp2 := remPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact hOom st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2)

private def BivBFrameRest (bPtr bc : BitVec 64) (ba : Nat) (B : BivZPoly) (st : PoolState) :
    Mem 64 → Prop :=
  cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
  cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆
  FmpzPolyArrayAt st bc (B.take (B.length - 1)) ⋆
  FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length)

private def BivBFrame (bPtr bc : BitVec 64) (ba : Nat) (B : BivZPoly) (st : PoolState) :
    Mem 64 → Prop :=
  BivBFrameRest bPtr bc ba B st ⋆
  FmpzPolyAt st (bc + BitVec.ofNat 64 (24 * (B.length - 1))) (B.getD (B.length - 1) [])

private def BivBFrameFocusRest (bPtr bc : BitVec 64) (ba idx : Nat) (B : BivZPoly)
    (st : PoolState) : Mem 64 → Prop :=
  FmpzPolyArrayAt st bc (B.take idx) ⋆
  FmpzPolyArrayAt st (bc + BitVec.ofNat 64 (24 * (idx + 1))) (B.drop (idx + 1)) ⋆
  cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
  cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆
  FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length)

private instance (bPtr bc : BitVec 64) (ba : Nat) (B : BivZPoly) :
    RemPoolMono (BivBFrameRest bPtr bc ba B) :=
  ⟨fun _ _ m hExt hm => by
    unfold BivBFrameRest at hm ⊢
    have h1 := fmpzPolyArrayAt_mono_sep hExt
      (by framecalc using hm : (FmpzPolyArrayAt _ bc _ ⋆ _) m)
    fperm h1⟩

private instance (bPtr bc : BitVec 64) (ba : Nat) (B : BivZPoly) :
    RemPoolMono (BivBFrame bPtr bc ba B) :=
  ⟨fun _ _ m hExt hm => by
    unfold BivBFrame at hm ⊢
    have h1 := remPoolMono_sep (R := BivBFrameRest bPtr bc ba B) hExt hm
    have h2 := FmpzPolyAt.mono_sep hExt (by framecalc using h1 : (FmpzPolyAt _ _ _ ⋆ _) m)
    fperm h2⟩

private instance (bPtr bc : BitVec 64) (ba idx : Nat) (B : BivZPoly) :
    RemPoolMono (BivBFrameFocusRest bPtr bc ba idx B) :=
  ⟨fun _ _ m hExt hm => by
    unfold BivBFrameFocusRest at hm ⊢
    have h1 := fmpzPolyArrayAt_mono_sep hExt
      (by framecalc using hm : (FmpzPolyArrayAt _ bc _ ⋆ _) m)
    have h2 := fmpzPolyArrayAt_mono_sep hExt (by
      framecalc using h1 :
        (FmpzPolyArrayAt _ (bc + BitVec.ofNat 64 (24 * (idx + 1))) _ ⋆ _) m)
    fperm h2⟩

private theorem bivBFrame_unpack {st : PoolState} {bPtr : BitVec 64} {B : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hBne : B ≠ []) (hm : (BivPolyAt st bPtr B ⋆ R) m) :
    ∃ (bc : BitVec 64) (ba : Nat),
      bivIsNormal B ∧ B.length ≤ ba ∧ ba < 2 ^ 56 ∧ (BivBFrame bPtr bc ba B st ⋆ R) m := by
  have hBPos : 0 < B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  rcases sep_iff.mp hm with ⟨mB, mR, huB, hdB, ⟨hBn, bc, ba, hLe, h56, hB⟩, hmR⟩
  refine ⟨bc, ba, hBn, hLe, h56, ?_⟩
  have h1 := fmpzPolyArrayAt_split_idx (st := st) (F := B) bc (i := B.length - 1) (by omega)
  rw [List.drop_of_length_le (by omega), FmpzPolyArrayAt,
    ← list_getD_lt (d := []) (by omega)] at h1
  have h0 : ((cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
      cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆ FmpzPolyArrayAt st bc B ⋆
      FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length)) ⋆ R) m :=
    sep_iff.mpr ⟨mB, mR, huB, hdB, hB, hmR⟩
  rw [h1] at h0; unfold BivBFrame BivBFrameRest; fperm h0

private theorem bivBFrame_pack {st : PoolState} {bPtr bc : BitVec 64} {ba : Nat} {B : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hBn : bivIsNormal B) (hBne : B ≠ [])
    (hLe : B.length ≤ ba) (h56 : ba < 2 ^ 56) (hm : (BivBFrame bPtr bc ba B st ⋆ R) m) :
    (BivPolyAt st bPtr B ⋆ R) m := by
  have hBPos : 0 < B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have h1 := fmpzPolyArrayAt_split_idx (st := st) (F := B) bc (i := B.length - 1) (by omega)
  rw [List.drop_of_length_le (by omega), FmpzPolyArrayAt,
    ← list_getD_lt (d := []) (by omega)] at h1
  unfold BivBFrame BivBFrameRest at hm
  have h0 : ((cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
      cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆ FmpzPolyArrayAt st bc B ⋆
      FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length)) ⋆ R) m := by
    rw [h1]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hBn, bc, ba, hLe, h56, hma⟩, hmb⟩

private theorem bivBFrame_focus_idx {st : PoolState} {bPtr bc : BitVec 64} {ba : Nat}
    {B : BivZPoly} {idx : Nat} (hBne : B ≠ []) (hIdx : idx < B.length) :
    BivBFrame bPtr bc ba B st =
      (FmpzPolyAt st (bc + BitVec.ofNat 64 (24 * idx)) (B.getD idx []) ⋆
       BivBFrameFocusRest bPtr bc ba idx B st) := by
  have hBPos : 0 < B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have h1 := fmpzPolyArrayAt_split_idx (st := st) (F := B) bc (i := B.length - 1) (by omega)
  rw [List.drop_of_length_le (by omega), FmpzPolyArrayAt,
    ← list_getD_lt (d := []) (by omega)] at h1
  have h2 := fmpzPolyArrayAt_split_idx (st := st) (F := B) bc (i := idx) hIdx
  rw [← list_getD_lt (d := []) hIdx] at h2
  have hEq := h1.symm.trans h2
  funext m0; apply propext; unfold BivBFrame BivBFrameRest BivBFrameFocusRest
  constructor
  · intro hm
    have h0 : ((FmpzPolyArrayAt st bc (B.take (B.length - 1)) ⋆
        FmpzPolyAt st (bc + BitVec.ofNat 64 (24 * (B.length - 1))) (B.getD (B.length - 1) []) ⋆
        emp) ⋆ (cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
         cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆
         FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length))) m0 := by fperm hm
    rw [hEq] at h0; fperm h0
  · intro hm
    have h0 : ((FmpzPolyArrayAt st bc (B.take idx) ⋆
        FmpzPolyAt st (bc + BitVec.ofNat 64 (24 * idx)) (B.getD idx []) ⋆
        FmpzPolyArrayAt st (bc + BitVec.ofNat 64 (24 * (idx + 1))) (B.drop (idx + 1))) ⋆
        (cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
         cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆
         FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length))) m0 := by fperm hm
    rw [← hEq] at h0; fperm h0

private theorem bivPolyAt_load_len {st : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BivPolyAt st p F ⋆ R) m) :
    bivIsNormal F ∧ F.length < 2 ^ 56 ∧
      loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 F.length) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hN, cPtr, alloc, hLe, h56, hB⟩, hm2⟩
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hB, hm2⟩
  exact ⟨hN, by omega, loadVal_cell64 (by framecalc using h0)⟩

private def RemRTail (rPtr rcL : BitVec 64) (len raL : Nat) : Mem 64 → Prop :=
  cell64 (rPtr + 8#64) (BitVec.ofNat 64 len) ⋆ cell64 (rPtr + 16#64) (BitVec.ofNat 64 raL) ⋆
  FmpzPolySlotsAt (rcL + BitVec.ofNat 64 (24 * len)) (raL - len)

private theorem remRTail_load_len {rPtr rcL : BitVec 64} {len raL : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (RemRTail rPtr rcL len raL ⋆ R) m) :
    loadVal m i64 (rPtr + 8#64) = some (BitVec.ofNat 64 len) := by
  unfold RemRTail at hm; exact loadVal_cell64 (by framecalc using hm)

private theorem rem_unpack_r {st : PoolState} {rPtr : BitVec 64} {Rcur : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BivPolyAt st rPtr Rcur ⋆ R) m) :
    ∃ (rcL : BitVec 64) (raL : Nat), bivIsNormal Rcur ∧ Rcur.length ≤ raL ∧ raL < 2 ^ 56 ∧
      loadVal m i64 (rPtr + 8#64) = some (BitVec.ofNat 64 Rcur.length) ∧
      (cell64 rPtr rcL ⋆ RemRTail rPtr rcL Rcur.length raL ⋆
        FmpzPolyArrayAt st rcL Rcur ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mR, mRR, hu, hd, ⟨hN, rcL, raL, hLe, h56, hB⟩, hmRR⟩
  have h0 : (cell64 rPtr rcL ⋆ cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rcur.length) ⋆
      cell64 (rPtr + 16#64) (BitVec.ofNat 64 raL) ⋆ FmpzPolyArrayAt st rcL Rcur ⋆
      FmpzPolySlotsAt (rcL + BitVec.ofNat 64 (24 * Rcur.length)) (raL - Rcur.length) ⋆ R) m := by
    have h1 := sep_iff.mpr ⟨mR, mRR, hu, hd, hB, hmRR⟩; fperm h1
  refine ⟨rcL, raL, hN, hLe, h56, loadVal_cell64 (by framecalc using h0), ?_⟩
  unfold RemRTail; fperm h0

private theorem rem_pack_rnew {st : PoolState} {rPtr rcL : BitVec 64} {Rcur : BivZPoly}
    {lcbVal : FmpzPoly} {raL : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hRnorm : bivIsNormal Rcur) (hLcbNorm : zPolyIsNormal lcbVal) (hLcbNe : lcbVal ≠ [])
    (hLe : Rcur.length ≤ raL) (h56 : raL < 2 ^ 56)
    (hm : (cell64 rPtr rcL ⋆ RemRTail rPtr rcL Rcur.length raL ⋆
      FmpzPolyArrayAt st rcL (Rcur.map fun c => zPolyMul c lcbVal) ⋆ R) m) :
    (BivPolyAt st rPtr (Rcur.map fun c => zPolyMul c lcbVal) ⋆ R) m := by
  let Rnew := Rcur.map fun c => zPolyMul c lcbVal
  have hLen : Rnew.length = Rcur.length := List.length_map _
  unfold RemRTail at hm
  have h0 : ((cell64 rPtr rcL ⋆ cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rnew.length) ⋆
      cell64 (rPtr + 16#64) (BitVec.ofNat 64 raL) ⋆ FmpzPolyArrayAt st rcL Rnew ⋆
      FmpzPolySlotsAt (rcL + BitVec.ofNat 64 (24 * Rnew.length)) (raL - Rnew.length)) ⋆ R) m := by
    rw [hLen]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda,
    ⟨bivIsNormal_map_mul_nonzero hRnorm hLcbNorm hLcbNe, rcL, raL,
      by rw [List.length_map]; exact hLe, h56, hma⟩, hmb⟩

private theorem rem_pack_raw {st : PoolState} {rPtr rcL : BitVec 64} {Rnew : BivZPoly}
    {len raL : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hEq : Rnew.length = len) (hLe : len ≤ raL) (h56 : raL < 2 ^ 56)
    (hm : (cell64 rPtr rcL ⋆ RemRTail rPtr rcL len raL ⋆ FmpzPolyArrayAt st rcL Rnew ⋆ R) m) :
    (BivPolyRawAt st rPtr Rnew ⋆ R) m := by
  unfold RemRTail at hm
  have h0 : ((cell64 rPtr rcL ⋆ cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rnew.length) ⋆
      cell64 (rPtr + 16#64) (BitVec.ofNat 64 raL) ⋆ FmpzPolyArrayAt st rcL Rnew ⋆
      FmpzPolySlotsAt (rcL + BitVec.ofNat 64 (24 * Rnew.length)) (raL - Rnew.length)) ⋆ R) m := by
    rw [hEq]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rcL, raL, by omega, h56, hma⟩, hmb⟩

private theorem rem_init_4slots {lcr p1 p2 diff : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region lcr 24 ⋆ region p1 24 ⋆ region p2 24 ⋆ region diff 24 ⋆ R) m) :
    let m6 := storeMem (storeMem (storeMem m i64 lcr 0#64) i64 (lcr + 8#64) 0#64)
      i64 (lcr + 16#64) 0#64
    let m7 := storeMem (storeMem (storeMem m6 i64 p1 0#64) i64 (p1 + 8#64) 0#64)
      i64 (p1 + 16#64) 0#64
    let m8 := storeMem (storeMem (storeMem m7 i64 p2 0#64) i64 (p2 + 8#64) 0#64)
      i64 (p2 + 16#64) 0#64
    let m9 := storeMem (storeMem (storeMem m8 i64 diff 0#64) i64 (diff + 8#64) 0#64)
      i64 (diff + 16#64) 0#64
    storeOk m i64 lcr ∧ storeOk (storeMem m i64 lcr 0#64) i64 (lcr + 8#64) ∧
    storeOk (storeMem (storeMem m i64 lcr 0#64) i64 (lcr + 8#64) 0#64) i64 (lcr + 16#64) ∧
    storeOk m6 i64 p1 ∧ storeOk (storeMem m6 i64 p1 0#64) i64 (p1 + 8#64) ∧
    storeOk (storeMem (storeMem m6 i64 p1 0#64) i64 (p1 + 8#64) 0#64) i64 (p1 + 16#64) ∧
    storeOk m7 i64 p2 ∧ storeOk (storeMem m7 i64 p2 0#64) i64 (p2 + 8#64) ∧
    storeOk (storeMem (storeMem m7 i64 p2 0#64) i64 (p2 + 8#64) 0#64) i64 (p2 + 16#64) ∧
    storeOk m8 i64 diff ∧ storeOk (storeMem m8 i64 diff 0#64) i64 (diff + 8#64) ∧
    storeOk (storeMem (storeMem m8 i64 diff 0#64) i64 (diff + 8#64) 0#64) i64 (diff + 16#64) ∧
    (FmpzPolySlot lcr ⋆ FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆ R) m9 := by
  obtain ⟨a0, a1, a2, hm6⟩ := region24_init_slot
    (by fperm hm : (region lcr 24 ⋆ (region p1 24 ⋆ region p2 24 ⋆ region diff 24 ⋆ R)) m)
  obtain ⟨b0, b1, b2, hm7⟩ := region24_init_slot (by
    fperm hm6 : (region p1 24 ⋆ (FmpzPolySlot lcr ⋆ region p2 24 ⋆ region diff 24 ⋆ R)) _)
  obtain ⟨c0, c1, c2, hm8⟩ := region24_init_slot (by
    fperm hm7 : (region p2 24 ⋆ (FmpzPolySlot lcr ⋆ FmpzPolySlot p1 ⋆ region diff 24 ⋆ R)) _)
  obtain ⟨d0, d1, d2, hm9⟩ := region24_init_slot (by
    fperm hm8 : (region diff 24 ⋆ (FmpzPolySlot lcr ⋆ FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ R)) _)
  exact ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, by fperm hm9⟩

private theorem rem_oom_flat_retire {ctxPtr rPtr rcL aPtr bPtr bc1 : BitVec 64}
    {stO : PoolState} {arO : ArenaState} {A B : BivZPoly} {len raL ba1 : Nat}
    {P R : Mem 64 → Prop} {mO : Mem 64}
    (hBnorm : bivIsNormal B) (hBnil : B ≠ []) (hB1Le : B.length ≤ ba1) (hB156 : ba1 < 2 ^ 56)
    (hAw : arO.Wf)
    (hmO : (FlintPolyCtxAt ctxPtr stO arO ⋆ cell64 rPtr rcL ⋆ RemRTail rPtr rcL len raL ⋆
      BivPolyAt stO aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stO ⋆ R ⋆ P) mO) :
    ∃ arRet : ArenaState, arRet.Wf ∧ arO.Extends arRet ∧
      (FlintPolyCtxAt ctxPtr stO arRet ⋆ BivPolyEmptySlot rPtr ⋆
       BivPolyAt stO aPtr A ⋆ BivPolyAt stO bPtr B ⋆ R) mO := by
  unfold RemRTail at hmO
  have hEm := bivPolyEmptySlot_pack (by
    framecalc using hmO : (cell64 rPtr rcL ⋆ cell64 (rPtr + 8#64) (BitVec.ofNat 64 len) ⋆
      cell64 (rPtr + 16#64) (BitVec.ofNat 64 raL) ⋆ _) mO)
  obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hAw (by
    fperm hEm : (FlintPolyCtxAt ctxPtr stO arO ⋆
      (P ⋆ FmpzPolySlotsAt (rcL + BitVec.ofNat 64 (24 * len)) (raL - len)) ⋆
      (BivPolyEmptySlot rPtr ⋆ BivPolyAt stO aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stO ⋆ R)) mO)
  have hBBack := bivBFrame_pack hBnorm hBnil hB1Le hB156
    (by framecalc using hmRet : (BivBFrame bPtr bc1 ba1 B stO ⋆ _) mO)
  exact ⟨arRet, hArRetWf, hArRetStep, by fperm hBBack⟩

private theorem rem_alloc4_oom_retire {ctxPtr rPtr aPtr bPtr bc1 lcr p1 p2 diff : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A B : BivZPoly} {ba1 : Nat} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hBnorm : bivIsNormal B) (hBnil : B ≠ []) (hB1Le : B.length ≤ ba1) (hB156 : ba1 < 2 ^ 56)
    (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ remOptRegion diff 24 ⋆ remOptRegion p2 24 ⋆
      remOptRegion p1 24 ⋆ remOptRegion lcr 24 ⋆ BivPolyAt st rPtr A ⋆ BivPolyAt st aPtr A ⋆
      BivBFrame bPtr bc1 ba1 B st ⋆ R) m) :
    ∃ arRet : ArenaState, arRet.Wf ∧ ar.Extends arRet ∧
      (FlintPolyCtxAt ctxPtr st arRet ⋆ BivPolyEmptySlot rPtr ⋆
       BivPolyAt st aPtr A ⋆ BivPolyAt st bPtr B ⋆ R) m := by
  obtain ⟨ar6, hAr6Wf, hArExt6, hmRet1⟩ := ctx_retire_pred hArWf (by
    fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆
      (remOptRegion diff 24 ⋆ remOptRegion p2 24 ⋆ remOptRegion p1 24 ⋆ remOptRegion lcr 24) ⋆
      (BivPolyAt st rPtr A ⋆ BivPolyAt st aPtr A ⋆ BivBFrame bPtr bc1 ba1 B st ⋆ R)) m)
  obtain ⟨ar7, hAr7Wf, hArExt7, hmRet2⟩ := bivPolyAt_retire_to_empty hAr6Wf
    (by framecalc using hmRet1 : (FlintPolyCtxAt ctxPtr st ar6 ⋆ BivPolyAt st rPtr A ⋆ _) m)
  have hBBack := bivBFrame_pack hBnorm hBnil hB1Le hB156
    (by framecalc using hmRet2 : (BivBFrame bPtr bc1 ba1 B st ⋆ _) m)
  exact ⟨ar7, hAr7Wf, ArenaState.Extends.trans hArExt6 hArExt7, by fperm hBBack⟩

private theorem rem_case1_arr_step {st : PoolState} {rcL : BitVec 64} {Rcur : BivZPoly}
    {lcbVal : FmpzPoly} {k : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hkLt : k.toNat < Rcur.length) (hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1)
    (hm : (FmpzPolyArrayAt st rcL ((Rcur.take k.toNat).map fun c => zPolyMul c lcbVal) ⋆
      FmpzPolyAt st (rcL + k * (24 : BitVec 64)) (zPolyMul (Rcur[k.toNat]'hkLt) lcbVal) ⋆
      FmpzPolyArrayAt st (rcL + BitVec.ofNat 64 (24 * (k.toNat + 1))) (Rcur.drop (k.toNat + 1)) ⋆
      R) m) :
    (FmpzPolyArrayAt st rcL
      ((Rcur.take (k + (1 : BitVec 64)).toNat).map fun c => zPolyMul c lcbVal) ⋆
      FmpzPolyArrayAt st (rcL + BitVec.ofNat 64 (24 * (k + (1 : BitVec 64)).toNat))
        (Rcur.drop (k + (1 : BitVec 64)).toNat) ⋆ R) m := by
  rw [hk1, List.take_succ_eq_append_getElem hkLt, List.map_append, List.map_singleton,
    fmpzPolyArrayAt_snoc, List.length_map, List.length_take_of_le (by omega)]
  rw [bv24_mul_eq] at hm; fperm hm

private theorem rem_case2_ent_step {Rcur B RnewP : BivZPoly} {lcbVal lcrVal : FmpzPoly}
    {shiftNat dbNat k : Nat} (hkLt : k < Rcur.length) (hLen : RnewP.length = k)
    (hEnt : ∀ (idx : Nat) (h1 : idx < RnewP.length) (h2 : idx < Rcur.length),
      RnewP[idx]'h1 = if shiftNat ≤ idx ∧ idx - shiftNat ≤ dbNat then
        zPolySub (zPolyMul (Rcur[idx]'h2) lcbVal) (zPolyMul lcrVal (B.getD (idx - shiftNat) []))
      else zPolyMul (Rcur[idx]'h2) lcbVal) :
    let wantVal := if shiftNat ≤ k ∧ k - shiftNat ≤ dbNat then
        zPolySub (zPolyMul (Rcur[k]'hkLt) lcbVal) (zPolyMul lcrVal (B.getD (k - shiftNat) []))
      else zPolyMul (Rcur[k]'hkLt) lcbVal
    ∀ (idx : Nat) (h1 : idx < (RnewP ++ [wantVal]).length) (h2 : idx < Rcur.length),
      (RnewP ++ [wantVal])[idx]'h1 = if shiftNat ≤ idx ∧ idx - shiftNat ≤ dbNat then
        zPolySub (zPolyMul (Rcur[idx]'h2) lcbVal) (zPolyMul lcrVal (B.getD (idx - shiftNat) []))
      else zPolyMul (Rcur[idx]'h2) lcbVal := by
  intro wantVal idx h1 h2
  by_cases hlt : idx < k
  · rw [List.getElem_append_left (by omega)]; exact hEnt idx (by omega) h2
  · have heq : idx = k := by simp [hLen] at h1; omega
    subst heq; rw [List.getElem_append_right (by omega)]
    simp only [hLen, Nat.sub_self, List.getElem_cons_zero]; rfl

private abbrev ifZeroRet0 (next : Expr Val Cont [i64]) : Tup Val [i64] → Expr Val Cont [i64] :=
  fun (rc, ()) => Expr.let_ (ts := [.bool]) ⟨.cmp .eq i64, (Arg.var rc, Arg.imm 0, ())⟩
    (fun (c, ()) => Expr.jnz (Arg.var c) (Expr.ret (Arg.imm 0, ())) next)

private theorem wp_ifZeroRet0_one {Γ : Env} {Q : Post [i64]} {X : XPost}
    {next : Expr Val Cont [i64]} {m : Mem 64} (h : wp Γ Q X next m) :
    wp Γ Q X (ifZeroRet0 next (1#64, ())) m := by
  dsimp only [ifZeroRet0]; wp_unfold; exact ⟨fun h0 => absurd h0 (by decide), fun _ => h⟩

private theorem wp_ifZeroRet0_zero {Γ : Env} {Q : Post [i64]} {X : XPost}
    {next : Expr Val Cont [i64]} {m : Mem 64} (h : Q (0#64, ()) m) :
    wp Γ Q X (ifZeroRet0 next (0#64, ())) m := by
  dsimp only [ifZeroRet0]; wp_unfold; exact ⟨fun _ => h, fun h0 => absurd rfl h0⟩

private theorem wp_rem_mul_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {R : PoolState → Mem 64 → Prop} [RemPoolMono R] {m : Mem 64}
    {next : Expr Val Cont [i64]} (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R st) m)
    (hOom : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' dstPtr (zPolyMul A B) ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
      (Arg.var ctxPtr, Arg.var dstPtr, Arg.var aPtr, Arg.var bPtr, ()) (ifZeroRet0 next)) m :=
  wp_zpoly_mul_disj hMul hStWf hArWf hm
    (fun st' ar' m' h1 h2 h3 h4 hm' => wp_ifZeroRet0_one (hOk st' ar' m' h1 h2 h3 h4 hm'))
    (fun st' ar' m' h1 h2 h3 h4 hm' => wp_ifZeroRet0_zero (hOom st' ar' m' h1 h2 h3 h4 hm'))

private theorem wp_rem_sub_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {R : PoolState → Mem 64 → Prop} [RemPoolMono R] {m : Mem 64}
    {next : Expr Val Cont [i64]} (hSub : Γ.Has "fmpz_poly_sub" fmpzPolySubSpec)
    (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R st) m)
    (hOom : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' dstPtr (zPolySub A B) ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_sub"
      (Arg.var ctxPtr, Arg.var dstPtr, Arg.var aPtr, Arg.var bPtr, ()) (ifZeroRet0 next)) m :=
  wp_zpoly_sub_disj hSub hStWf hArWf hm
    (fun st' ar' m' h1 h2 h3 h4 hm' => wp_ifZeroRet0_one (hOk st' ar' m' h1 h2 h3 h4 hm'))
    (fun st' ar' m' h1 h2 h3 h4 hm' => wp_ifZeroRet0_zero (hOom st' ar' m' h1 h2 h3 h4 hm'))

private theorem wp_rem_set_arr_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr rPtr rcPtr idx srcPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {oldA A : FmpzPoly} {R : Mem 64 → Prop} {m : Mem 64} {next : Expr Val Cont [i64]}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ cell64 rPtr rcPtr ⋆
      FmpzPolyAt st (rcPtr + idx * (24 : BitVec 64)) oldA ⋆ FmpzPolyAt st srcPtr A ⋆ R) m)
    (hOom : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ cell64 rPtr rcPtr ⋆
       FmpzPolySlot (rcPtr + idx * (24 : BitVec 64)) ⋆ FmpzPolyAt st srcPtr A ⋆ R) m' →
      Q (0#64, ()) m')
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ cell64 rPtr rcPtr ⋆
       FmpzPolyAt st (rcPtr + idx * (24 : BitVec 64)) A ⋆ FmpzPolyAt st srcPtr A ⋆ R) m' →
      wp Γ Q X next m') :
    ∃ v1, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v1 ∧
      ∃ v2, loadVal m i64 rPtr = some v2 ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
          (Arg.var v1, Arg.var (v2 + idx * (24 : BitVec 64)), Arg.var srcPtr, ())
          (ifZeroRet0 next)) m :=
  wp_zpoly_set_ctx_arr hSet hStWf hArWf hm
    (fun ar' m' h1 h2 hm' => wp_ifZeroRet0_one (hOk ar' m' h1 h2 hm'))
    (fun ar' m' h1 h2 hm' => wp_ifZeroRet0_zero (hOom ar' m' h1 h2 hm'))

private theorem wp_rem_set_from_arr_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr srcBase srcC idx : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {R : Mem 64 → Prop} {m : Mem 64} {next : Expr Val Cont [i64]}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆ cell64 srcBase srcC ⋆
      FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ R) m)
    (hOom : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ FmpzPolySlot dstPtr ⋆ cell64 srcBase srcC ⋆
       FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ FmpzPolyAt st dstPtr A ⋆ cell64 srcBase srcC ⋆
       FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ R) m' → wp Γ Q X next m') :
    ∃ v1, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v1 ∧
      ∃ v2, loadVal m i64 srcBase = some v2 ∧
        wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
          (Arg.var v1, Arg.var dstPtr, Arg.var (v2 + idx * (24 : BitVec 64)), ())
          (ifZeroRet0 next)) m :=
  wp_zpoly_set_ctx_from_arr hSet hStWf hArWf hm
    (fun ar' m' h1 h2 hm' => wp_ifZeroRet0_one (hOk ar' m' h1 h2 hm'))
    (fun ar' m' h1 h2 hm' => wp_ifZeroRet0_zero (hOom ar' m' h1 h2 hm'))

private theorem wp_rem_mul_then_set_arr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr rPtr rcL p1 lcbPtr k : BitVec 64} {st : PoolState} {ar : ArenaState}
    {oldC lcbVal : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [RemPoolMono Rest]
    {m : Mem 64} {next : Expr Val Cont [i64]}
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot p1 ⋆ cell64 rPtr rcL ⋆
      FmpzPolyAt st (rcL + k * (24 : BitVec 64)) oldC ⋆
      FmpzPolyAt st lcbPtr lcbVal ⋆ Rest st) m)
    (hOomMul : ∀ st1 ar1 m1, st1.Wf → st.Extends st1 → ar1.Wf → ar.Extends ar1 →
      (FlintPolyCtxAt ctxPtr st1 ar1 ⋆ FmpzPolySlot p1 ⋆ cell64 rPtr rcL ⋆
       FmpzPolyAt st1 (rcL + k * (24 : BitVec 64)) oldC ⋆
       FmpzPolyAt st1 lcbPtr lcbVal ⋆ Rest st1) m1 → Q (0#64, ()) m1)
    (hOomSet : ∀ st1 ar2 m2, st1.Wf → st.Extends st1 → ar2.Wf → ar.Extends ar2 →
      (FlintPolyCtxAt ctxPtr st1 ar2 ⋆ cell64 rPtr rcL ⋆
       FmpzPolySlot (rcL + k * (24 : BitVec 64)) ⋆
       FmpzPolyAt st1 p1 (zPolyMul oldC lcbVal) ⋆
       FmpzPolyAt st1 lcbPtr lcbVal ⋆ Rest st1) m2 → Q (0#64, ()) m2)
    (hOk : ∀ st1 ar2 m2, st1.Wf → st.Extends st1 → ar2.Wf → ar.Extends ar2 →
      (FlintPolyCtxAt ctxPtr st1 ar2 ⋆ FmpzPolySlot p1 ⋆ cell64 rPtr rcL ⋆
       FmpzPolyAt st1 (rcL + k * (24 : BitVec 64)) (zPolyMul oldC lcbVal) ⋆
       FmpzPolyAt st1 lcbPtr lcbVal ⋆ Rest st1) m2 → wp Γ Q X next m2) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
      (Arg.var ctxPtr, Arg.var p1, Arg.var (rcL + k * (24 : BitVec 64)), Arg.var lcbPtr, ())
      (ifZeroRet0 (Expr.load i64 (Arg.var (ctxPtr + (8 : BitVec 64))) fun v1 =>
        Expr.load i64 (Arg.var rPtr) fun v2 =>
          Expr.let_ (ts := [i64]) ⟨.mul i64, (Arg.var k, Arg.imm 24, ())⟩ fun (off, ()) =>
            Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var v2, Arg.var off, ())⟩ fun (dst, ()) =>
              Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                (Arg.var v1, Arg.var dst, Arg.var p1, ()) (ifZeroRet0 next)))) m := by
  apply wp_rem_mul_oom (R := fun st_ => cell64 rPtr rcL ⋆ Rest st_) hMul hStWf hArWf (by fperm hm)
    (fun st1 ar1 m1 h1 h2 h3 h4 hm1 => hOomMul st1 ar1 m1 h1 h2 h3 h4 (by fperm hm1))
  intro st1 ar1 m1 hSt1Wf hStS1 hAr1Wf hArS1 hm1; wp_unfold
  apply wp_rem_set_arr_oom hSet hSt1Wf hAr1Wf (by fperm hm1)
    (fun ar2 m2 hAr2Wf hArS2 hm2 => hOomSet st1 ar2 m2 hSt1Wf hStS1 hAr2Wf
      (ArenaState.Extends.trans hArS1 hArS2) (by fperm hm2))
  intro ar2 m2 hAr2Wf hArS2 hm2
  have h2 := fmpzPolyAt_to_slot_sep (by framecalc using hm2 : (FmpzPolyAt st1 p1 _ ⋆ _) m2)
  exact hOk st1 ar2 m2 hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2) (by fperm h2)

private theorem wp_rem_mul_sub_set_arr {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr rPtr rcL p1 p2 diff lcr bElemPtr k : BitVec 64} {st : PoolState} {ar : ArenaState}
    {oldC p1Val lcrVal bVal : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [RemPoolMono Rest]
    {m : Mem 64} {next : Expr Val Cont [i64]}
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hSub : Γ.Has "fmpz_poly_sub" fmpzPolySubSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyAt st lcr lcrVal ⋆
      FmpzPolyAt st p1 p1Val ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆ cell64 rPtr rcL ⋆
      FmpzPolyAt st (rcL + k * (24 : BitVec 64)) oldC ⋆
      FmpzPolyAt st bElemPtr bVal ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ cell64 rPtr rcL ⋆
       FmpzPolyAt st' bElemPtr bVal ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' lcr lcrVal ⋆
       FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆ cell64 rPtr rcL ⋆
       FmpzPolyAt st' (rcL + k * (24 : BitVec 64)) (zPolySub p1Val (zPolyMul lcrVal bVal)) ⋆
       FmpzPolyAt st' bElemPtr bVal ⋆ Rest st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
      (Arg.var ctxPtr, Arg.var p2, Arg.var lcr, Arg.var bElemPtr, ())
      (ifZeroRet0 (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_sub"
        (Arg.var ctxPtr, Arg.var diff, Arg.var p1, Arg.var p2, ())
        (ifZeroRet0 (Expr.load i64 (Arg.var (ctxPtr + (8 : BitVec 64))) fun v1 =>
          Expr.load i64 (Arg.var rPtr) fun v2 =>
            Expr.let_ (ts := [i64]) ⟨.mul i64, (Arg.var k, Arg.imm 24, ())⟩ fun (off, ()) =>
              Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var v2, Arg.var off, ())⟩ fun (dst, ()) =>
                Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                  (Arg.var v1, Arg.var dst, Arg.var diff, ()) (ifZeroRet0 next)))))) m := by
  let R1 : PoolState → Mem 64 → Prop := fun st_ =>
    FmpzPolyAt st_ p1 p1Val ⋆ FmpzPolySlot diff ⋆ cell64 rPtr rcL ⋆
    FmpzPolyAt st_ (rcL + k * (24 : BitVec 64)) oldC ⋆ Rest st_
  apply wp_rem_mul_oom (R := R1) hMul hStWf hArWf (by dsimp only [R1]; fperm hm)
    (fun st2 ar2 m2 h1 h2 h3 h4 hm2 => by
      dsimp only [R1] at hm2; exact hOom h1 h2 h3 h4 (by framecalc using hm2))
  intro st2 ar2 m2 hSt2Wf hStS2 hAr2Wf hArS2 hm2; dsimp only [R1] at hm2
  let R2 : PoolState → Mem 64 → Prop := fun st_ =>
    FmpzPolyAt st_ lcr lcrVal ⋆ cell64 rPtr rcL ⋆
    FmpzPolyAt st_ (rcL + k * (24 : BitVec 64)) oldC ⋆ FmpzPolyAt st_ bElemPtr bVal ⋆ Rest st_
  apply wp_rem_sub_oom (R := R2) hSub hSt2Wf hAr2Wf (by dsimp only [R2]; fperm hm2)
    (fun st3 ar3 m3 h1 h2 h3 h4 hm3 => by
      dsimp only [R2] at hm3
      exact hOom h1 (PoolState.Extends.trans hStS2 h2) h3 (ArenaState.Extends.trans hArS2 h4)
        (by framecalc using hm3))
  intro st3 ar3 m3 hSt3Wf hStS3 hAr3Wf hArS3 hm3; dsimp only [R2] at hm3
  have hSt3 := PoolState.Extends.trans hStS2 hStS3
  have hAr3 := ArenaState.Extends.trans hArS2 hArS3
  wp_unfold
  apply wp_rem_set_arr_oom hSet hSt3Wf hAr3Wf (by fperm hm3)
    (fun ar4 m4 hAr4Wf hArS4 hm4 => by
      exact hOom hSt3Wf hSt3 hAr4Wf (ArenaState.Extends.trans hAr3 hArS4) (by framecalc using hm4))
  intro ar4 m4 hAr4Wf hArS4 hm4
  have h2 := fmpzPolyAt_to_slot_sep (by framecalc using hm4 : (FmpzPolyAt st3 p1 p1Val ⋆ _) m4)
  have h3 := fmpzPolyAt_to_slot_sep (by framecalc using h2 : (FmpzPolyAt st3 p2 _ ⋆ _) m4)
  have h4 := fmpzPolyAt_to_slot_sep (by framecalc using h3 : (FmpzPolyAt st3 diff _ ⋆ _) m4)
  exact hOk st3 ar4 m4 hSt3Wf hSt3 hAr4Wf (ArenaState.Extends.trans hAr3 hArS4) (by fperm h4)

private theorem bivBFrame_repack_lcb {bPtr bc1 lcbPtr : BitVec 64} {ba1 : Nat} {B : BivZPoly}
    {st : PoolState} {R : Mem 64 → Prop} (m : Mem 64)
    (hPtr : lcbPtr = bc1 + BitVec.ofNat 64 (24 * (B.length - 1)))
    (hm : (FmpzPolyAt st lcbPtr (B.getD (B.length - 1) []) ⋆
      BivBFrameRest bPtr bc1 ba1 B st ⋆ R) m) :
    (BivBFrame bPtr bc1 ba1 B st ⋆ R) m := by
  unfold BivBFrame; rw [← hPtr]; fperm hm

private theorem bivBFrame_unfocus {bPtr bc1 elemPtr : BitVec 64} {ba1 idxB : Nat} {B : BivZPoly}
    {st : PoolState} {R : Mem 64 → Prop} (m : Mem 64)
    (hBnil : B ≠ []) (hIdx : idxB < B.length)
    (hPtr : elemPtr = bc1 + BitVec.ofNat 64 (24 * idxB))
    (hm : (FmpzPolyAt st elemPtr (B.getD idxB []) ⋆
      BivBFrameFocusRest bPtr bc1 ba1 idxB B st ⋆ R) m) :
    (BivBFrame bPtr bc1 ba1 B st ⋆ R) m := by
  rw [bivBFrame_focus_idx hBnil hIdx, ← hPtr]; fperm hm

private abbrev RemStepState (ctxPtr rPtr aPtr bPtr bc1 lcr p1 p2 diff : BitVec 64) (ba1 : Nat)
    (st : PoolState) (ar : ArenaState) (A B : BivZPoly) (R : Mem 64 → Prop)
    (stepNat : Nat) (ml : Mem 64) : Prop :=
  ∃ (stCur : PoolState) (arCur : ArenaState) (Rcur Qcur : BivZPoly),
    stCur.Wf ∧ st.Extends stCur ∧ arCur.Wf ∧ ar.Extends arCur ∧
    Rcur.length + stepNat ≤ A.length ∧
    (∀ s t : CReal, crealPow (evalZPolyCReal (B.getD (B.length - 1) []) s) stepNat *
      evalBivZPolyCReal A s t =
        evalBivZPolyCReal Qcur s t * evalBivZPolyCReal B s t + evalBivZPolyCReal Rcur s t) ∧
    (FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot lcr ⋆ FmpzPolySlot p1 ⋆
     FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆ BivPolyAt stCur rPtr Rcur ⋆
     BivPolyAt stCur aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stCur ⋆ R) ml

private theorem rem_steps_toNat {nA nB : Nat} (hBPos : 0 < nB)
    (hDa : (BitVec.ofNat 64 nA - (1 : BitVec 64)).toNat = nA - 1)
    (hDb : (BitVec.ofNat 64 nB - (1 : BitVec 64)).toNat = nB - 1)
    (hBA : nB ≤ nA) (h56 : nA < 2 ^ 56) :
    ((BitVec.ofNat 64 nA - (1 : BitVec 64)) -
      (BitVec.ofNat 64 nB - (1 : BitVec 64)) + (1 : BitVec 64)).toNat = nA - nB + 1 := by
  have hSub := bv_sub_toNat (a := BitVec.ofNat 64 nA - (1 : BitVec 64))
    (b := BitVec.ofNat 64 nB - (1 : BitVec 64)) (by rw [hDa, hDb]; omega)
  rw [bv_add1_toNat (by rw [hSub, hDa, hDb]; omega), hSub, hDa, hDb]; omega

private theorem rem_alg_final_of_step {A B Qcur Rcur : BivZPoly} {stepNat : Nat}
    (hBA : B.length ≤ A.length) (hEq : stepNat = A.length - B.length + 1)
    (hInv : ∀ s t : CReal, crealPow (evalZPolyCReal (B.getD (B.length - 1) []) s) stepNat *
      evalBivZPolyCReal A s t =
        evalBivZPolyCReal Qcur s t * evalBivZPolyCReal B s t + evalBivZPolyCReal Rcur s t) :
    (∃ Q : BivZPoly, ∀ s t : CReal,
      crealPow (evalZPolyCReal (B.getD (B.length - 1) []) s)
        (if A.length < B.length then 0 else A.length - B.length + 1) *
        evalBivZPolyCReal A s t =
      evalBivZPolyCReal Q s t * evalBivZPolyCReal B s t + evalBivZPolyCReal Rcur s t) ∧
    (∀ s t : CReal, evalBivZPolyCReal A s t = (0 : CReal) →
      evalBivZPolyCReal B s t = (0 : CReal) → evalBivZPolyCReal Rcur s t = (0 : CReal)) := by
  have h1 : ∃ Q : BivZPoly, ∀ s t : CReal,
      crealPow (evalZPolyCReal (B.getD (B.length - 1) []) s)
        (if A.length < B.length then 0 else A.length - B.length + 1) *
        evalBivZPolyCReal A s t =
      evalBivZPolyCReal Q s t * evalBivZPolyCReal B s t + evalBivZPolyCReal Rcur s t :=
    ⟨Qcur, fun s t => by
      rw [ite_eq_right (by omega : ¬ A.length < B.length)]
      have h := hInv s t; rw [hEq] at h; exact h⟩
  exact ⟨h1, fun s t hA0 hB0 => by
    obtain ⟨Q, hQ⟩ := h1; have h := hQ s t; rw [hA0, hB0] at h; grind⟩

private theorem rem_len_ne0 {L : BivZPoly} (hNe : L ≠ []) (h56 : L.length < 2 ^ 56) :
    BitVec.ofNat 64 L.length ≠ 0#64 ∧ 0 < L.length ∧
      (BitVec.ofNat 64 L.length - (1 : BitVec 64)).toNat = L.length - 1 := by
  have hPos : 0 < L.length := by cases L with | nil => exact absurd rfl hNe | cons _ _ => simp
  have hNe0 : BitVec.ofNat 64 L.length ≠ 0#64 := fun h => by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    exact hNe (List.eq_nil_of_length_eq_zero h1)
  have hSub : (BitVec.ofNat 64 L.length - (1 : BitVec 64)).toNat = L.length - 1 := by
    have hp : 0 < (BitVec.ofNat 64 L.length).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [bv_sub1_toNat hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hNe0, hPos, hSub⟩

private theorem rem_case2_lcr_split {st : PoolState} {rcL : BitVec 64} {Rcur : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hPos : 0 < Rcur.length) (h56 : Rcur.length < 2 ^ 56)
    (hm : (FmpzPolyArrayAt st rcL Rcur ⋆ R) m) :
    (FmpzPolyAt st (rcL + (BitVec.ofNat 64 Rcur.length - (1 : BitVec 64)) * (24 : BitVec 64))
      (Rcur.getD (Rcur.length - 1) []) ⋆
     FmpzPolyArrayAt st rcL (Rcur.take (Rcur.length - 1)) ⋆ R) m := by
  have hDr : (BitVec.ofNat 64 Rcur.length - (1 : BitVec 64)).toNat = Rcur.length - 1 := by
    have hp : 0 < (BitVec.ofNat 64 Rcur.length).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [bv_sub1_toNat hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [bv24_mul_eq, hDr]
  rw [fmpzPolyArrayAt_split_idx (F := Rcur) rcL (i := Rcur.length - 1) (by omega),
    List.drop_of_length_le (by omega), FmpzPolyArrayAt,
    ← list_getD_lt (d := []) (by omega)] at hm
  fperm hm

private theorem rem_case2_lcr_repack {st : PoolState} {rcL : BitVec 64} {Rcur : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hPos : 0 < Rcur.length) (h56 : Rcur.length < 2 ^ 56)
    (hm : (FmpzPolyAt st (rcL + (BitVec.ofNat 64 Rcur.length - (1 : BitVec 64)) * (24 : BitVec 64))
      (Rcur.getD (Rcur.length - 1) []) ⋆
     FmpzPolyArrayAt st rcL (Rcur.take (Rcur.length - 1)) ⋆ R) m) :
    (FmpzPolyArrayAt st rcL Rcur ⋆ R) m := by
  have hDr : (BitVec.ofNat 64 Rcur.length - (1 : BitVec 64)).toNat = Rcur.length - 1 := by
    have hp : 0 < (BitVec.ofNat 64 Rcur.length).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [bv_sub1_toNat hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [fmpzPolyArrayAt_split_idx (F := Rcur) rcL (i := Rcur.length - 1) (by omega),
    List.drop_of_length_le (by omega), FmpzPolyArrayAt, ← list_getD_lt (d := []) (by omega)]
  rw [bv24_mul_eq, hDr] at hm; fperm hm

private theorem rem_loop_exit_retire {ctxPtr lcr p1 p2 diff rPtr aPtr bPtr bc1 : BitVec 64}
    {stCur : PoolState} {arCur : ArenaState} {Rcur A B : BivZPoly} {ba1 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hBnorm : bivIsNormal B) (hBnil : B ≠ []) (hB1Le : B.length ≤ ba1) (hB156 : ba1 < 2 ^ 56)
    (hArWf : arCur.Wf)
    (hm : (FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot lcr ⋆ FmpzPolySlot p1 ⋆
      FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆ BivPolyAt stCur rPtr Rcur ⋆
      BivPolyAt stCur aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stCur ⋆ R) m) :
    ∃ arRet : ArenaState, arRet.Wf ∧ arCur.Extends arRet ∧
      (FlintPolyCtxAt ctxPtr stCur arRet ⋆ BivPolyAt stCur rPtr Rcur ⋆
       BivPolyAt stCur aPtr A ⋆ BivPolyAt stCur bPtr B ⋆ R) m := by
  obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hArWf (by
    fperm hm : (FlintPolyCtxAt ctxPtr stCur arCur ⋆
      (FmpzPolySlot lcr ⋆ FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot diff) ⋆
      (BivPolyAt stCur rPtr Rcur ⋆ BivPolyAt stCur aPtr A ⋆
       BivBFrame bPtr bc1 ba1 B stCur ⋆ R)) m)
  have hBBack := bivBFrame_pack hBnorm hBnil hB1Le hB156
    (by framecalc using hmRet : (BivBFrame bPtr bc1 ba1 B stCur ⋆ _) m)
  exact ⟨arRet, hArRetWf, hArRetStep, by fperm hBBack⟩

/-! ## `brep_biv_pseudo_rem_t_wp` (`10`) -/

set_option maxHeartbeats 400000 in
public theorem brep_biv_pseudo_rem_t_wp (Γ : Env)
    (hBivSet : Γ.Has "brep_biv_set" brepBivSetSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec)
    (hPolyMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hPolySub : Γ.Has "fmpz_poly_sub" fmpzPolySubSpec)
    (hBivNorm : Γ.Has "brep_biv_normalise" brepBivNormaliseSpec) :
    ∀ xs m Q X, brepBivPseudoRemTSpec xs m Q X → Func.wp Γ brep_biv_pseudo_rem_t.body xs m Q X := by
  dsimp [brep_biv_pseudo_rem_t]
  rintro ⟨ctxPtr, rPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, B, R, hStWf, hArWf, hm, hQ⟩
  obtain ⟨hBnorm, hBLenLt, hLdBLen⟩ := bivPolyAt_load_len
    (by framecalc using hm : (BivPolyAt st bPtr B ⋆ _) m)
  unfold Func.wp brep_biv_pseudo_rem_t_body; wp_unfold
  refine ⟨BitVec.ofNat 64 B.length, hLdBLen, ?_⟩
  by_cases hBnil : B = []
  · subst hBnil; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    exact (hQ 3#64 st ar [] m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar) (fun _ => rfl)).2 (by decide) hm
  · obtain ⟨hBLenNe0, hBPos, hDbToNat⟩ := rem_len_ne0 hBnil hBLenLt
    have hLcbNorm : zPolyIsNormal (B.getD (B.length - 1) []) := by
      rw [list_getD_lt (by omega)]; exact hBnorm.1 _ (List.getElem_mem _)
    have hLcbNe : B.getD (B.length - 1) [] ≠ [] := bivIsNormal_last_ne_nil hBnorm hBnil
    refine ⟨fun h => absurd h hBLenNe0, fun _ => ?_⟩
    obtain ⟨pool0, arena0, hmCtx0⟩ := flintPolyCtx_unpack
      (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
    refine ⟨arena0, loadVal_cell64 (by framecalc using hmCtx0), ?_⟩
    apply wp_call_of_spec; apply hBivSet; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A, cell64 ctxPtr pool0 ⋆ cell64 (ctxPtr + 8#64) arena0 ⋆ BiPool.At pool0 st ⋆
      BivPolyAt st bPtr B ⋆ R, hStWf, hArWf, by framecalc using hmCtx0, ?_⟩
    intro rcSet ar1 m1 _ hAr1Wf hAr1Ext; constructor
    · intro _ hm1; wp_unfold; refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
      have hm1Ctx := flintPolyCtx_repack (poolPtr := pool0) (arenaPtr := arena0) (m := m1)
        (by framecalc using hm1)
      obtain ⟨bc1, ba1, _, hB1Le, hB156, hm1BF⟩ := bivBFrame_unpack hBnil (by
        fperm hm1Ctx : (BivPolyAt st bPtr B ⋆ (FlintPolyCtxAt ctxPtr st ar1 ⋆
          BivPolyAt st rPtr A ⋆ BivPolyAt st aPtr A ⋆ R)) m1)
      have hLdBL1 : loadVal m1 i64 (bPtr + 8#64) = some (BitVec.ofNat 64 B.length) := by
        unfold BivBFrame BivBFrameRest at hm1BF; exact loadVal_cell64 (by framecalc using hm1BF)
      obtain ⟨_, hALenLt, hLdRL1⟩ := bivPolyAt_load_len
        (by framecalc using hm1BF : (BivPolyAt st rPtr A ⋆ _) m1)
      refine ⟨BitVec.ofNat 64 B.length, hLdBL1, BitVec.ofNat 64 A.length, hLdRL1, ?_⟩
      have hEarlyOk : A.length < B.length → Q (1#64, ()) m1 := fun hABlt =>
        (hQ 1#64 st ar1 A m1 (Or.inr (Or.inl rfl)) hStWf (PoolState.Extends.refl st) hAr1Wf hAr1Ext
          (fun h => absurd h (by decide))).1 rfl hBnil hABlt
          ⟨[], fun s t => by simp [hABlt, crealPow_zero, evalBivZPolyCReal_nil]; grind⟩
          (fun _ _ hA0 _ => hA0) (by fperm hm1Ctx)
      by_cases hAnil : A = []
      · subst hAnil; exact ⟨fun _ => hEarlyOk (by simp; omega), fun h => absurd rfl h⟩
      · obtain ⟨hALenNe0, hAPos, hDaToNat⟩ := rem_len_ne0 hAnil hALenLt
        refine ⟨fun h => absurd h hALenNe0, fun _ => ⟨BitVec.ofNat 64 A.length, hLdRL1, ?_⟩⟩
        constructor
        · intro hLtDb
          have h1 := bv_ult_eq_true_lt hLtDb; rw [hDaToNat, hDbToNat] at h1
          exact hEarlyOk (by omega)
        · intro hGeDb
          have hBA : B.length ≤ A.length := by
            have h1 := bv_ult_eq_false_le hGeDb; rw [hDaToNat, hDbToNat] at h1; omega
          let dbNat := B.length - 1
          let lcbVal : FmpzPoly := B.getD dbNat []
          have hLcbPtrEq : bc1 + (BitVec.ofNat 64 B.length - (1 : BitVec 64)) * (24 : BitVec 64) =
              bc1 + BitVec.ofNat 64 (24 * dbNat) := by
            dsimp only [dbNat]; rw [bv24_mul_eq, hDbToNat]
          have hLdBC1 : loadVal m1 i64 bPtr = some bc1 := by
            unfold BivBFrame BivBFrameRest at hm1BF; exact loadVal_cell64 (by framecalc using hm1BF)
          refine ⟨bc1, hLdBC1, ?_⟩
          apply wp_rem_alloc24 hAlloc hAr1Wf (by framecalc using hm1BF)
          intro lcr ar2 m2 hAr2Wf hArS2 hm2; wp_unfold
          have hArExt2 := ArenaState.Extends.trans hAr1Ext hArS2
          apply wp_rem_alloc24 hAlloc hAr2Wf (by framecalc using hm2)
          intro p1 ar3 m3 hAr3Wf hArS3 hm3; wp_unfold
          have hArExt3 := ArenaState.Extends.trans hArExt2 hArS3
          apply wp_rem_alloc24 hAlloc hAr3Wf (by framecalc using hm3)
          intro p2 ar4 m4 hAr4Wf hArS4 hm4; wp_unfold
          have hArExt4 := ArenaState.Extends.trans hArExt3 hArS4
          apply wp_rem_alloc24 hAlloc hAr4Wf (by framecalc using hm4)
          intro diff ar5 m5 hAr5Wf hArS5 hm5; wp_unfold
          have hArExt5 := ArenaState.Extends.trans hArExt4 hArS5
          have hEarlyOom5 : Q (0#64, ()) m5 := by
            obtain ⟨ar7, hAr7Wf, hArExt7, hmRet⟩ := rem_alloc4_oom_retire (rPtr := rPtr)
              (aPtr := aPtr) (lcr := lcr) (p1 := p1) (p2 := p2) (diff := diff) (A := A)
              hBnorm hBnil hB1Le hB156 hAr5Wf (by fperm hm5)
            exact (hQ 0#64 st ar7 [] m5 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr7Wf
              (ArenaState.Extends.trans hArExt5 hArExt7) (fun h => absurd h (by decide))).2
              (by decide) hmRet
          refine ⟨fun _ => hEarlyOom5, fun hLcr0 => ⟨fun _ => hEarlyOom5, fun hP10 =>
            ⟨fun _ => hEarlyOom5, fun hP20 => ⟨fun _ => hEarlyOom5, fun hDiff0 => ?_⟩⟩⟩⟩
          unfold remOptRegion at hm5
          rw [ite_eq_right hLcr0, ite_eq_right hP10, ite_eq_right hP20, ite_eq_right hDiff0] at hm5
          obtain ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, hm9Ctx⟩ := rem_init_4slots (by
            fperm hm5 : (region lcr 24 ⋆ region p1 24 ⋆ region p2 24 ⋆ region diff 24 ⋆
              (FlintPolyCtxAt ctxPtr st ar5 ⋆ BivPolyAt st rPtr A ⋆ BivPolyAt st aPtr A ⋆
               BivBFrame bPtr bc1 ba1 B st ⋆ R)) m5)
          obtain ⟨_, _, hLdRL9⟩ := bivPolyAt_load_len (by
            fperm hm9Ctx : (BivPolyAt st rPtr A ⋆ (FmpzPolySlot lcr ⋆ FmpzPolySlot p1 ⋆
              FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆ FlintPolyCtxAt ctxPtr st ar5 ⋆
              BivPolyAt st aPtr A ⋆ BivBFrame bPtr bc1 ba1 B st ⋆ R)) _)
          refine ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, BitVec.ofNat 64 A.length,
            hLdRL9, ?_⟩
          let stepsNat : Nat := A.length - B.length + 1
          have hStepsToNat := rem_steps_toNat hBPos hDaToNat hDbToNat hBA hALenLt
          let StepInv := RemStepState ctxPtr rPtr aPtr bPtr bc1 lcr p1 p2 diff ba1 st ar A B R
          apply wp_loop_vars1 (t1 := i64) (μ := fun (step : BitVec 64) => stepsNat - step.toNat)
            (Inv := fun (step : BitVec 64) ml => step.toNat ≤ stepsNat ∧ StepInv step.toNat ml)
          · intro _ step ml ih ⟨hStepLe, stCur, arCur, Rcur, Qcur, hStCurWf, hStCurExt, hArCurWf,
              hArCurExt, hLenInv, hAlgInv, hmL⟩
            wp_unfold; constructor
            · intro hStepLt0
              have hStepLt : step.toNat < stepsNat := by
                have h1 := bv_ult_eq_true_lt hStepLt0; rw [hStepsToNat] at h1; exact h1
              obtain ⟨rcL, raL, hRnorm, hRLLe, hRL56, hLdRL, hFlatL⟩ := rem_unpack_r
                (by fperm hmL : (BivPolyAt stCur rPtr Rcur ⋆ _) ml)
              have hRLenLt : Rcur.length < 2 ^ 56 := by omega
              have hOomFlat : ∀ {stO arO P mO}, stO.Wf → st.Extends stO → arO.Wf → ar.Extends arO →
                  (FlintPolyCtxAt ctxPtr stO arO ⋆ cell64 rPtr rcL ⋆
                   RemRTail rPtr rcL Rcur.length raL ⋆
                   BivPolyAt stO aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stO ⋆ R ⋆ P) mO →
                  Q (0#64, ()) mO := by
                intro stO arO P mO hSw hSe hAw hAe hmO
                obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := rem_oom_flat_retire hBnorm hBnil
                  hB1Le hB156 hAw hmO
                exact (hQ 0#64 stO arRet [] mO (Or.inl rfl) hSw hSe hArRetWf
                  (ArenaState.Extends.trans hAe hArRetStep) (fun h => absurd h (by decide))).2
                  (by decide) hmRet
              apply wp_join0 (P := fun mJ => StepInv (step.toNat + 1) mJ)
              · intro _ mJ hStepJ; wp_unfold
                have hStep1 : (step + (1 : BitVec 64)).toNat = step.toNat + 1 :=
                  bv_add1_toNat (by dsimp only [stepsNat] at hStepLt; omega)
                exact ih (step + (1 : BitVec 64)) mJ (by rw [hStep1]; omega)
                  ⟨by rw [hStep1]; omega, by rw [hStep1]; exact hStepJ⟩
              · intro _ hOuterJ; wp_unfold
                apply wp_join0 (P := fun mT => ml = mT ∧ Rcur.length < B.length)
                · intro _ mT ⟨rfl, hRltB⟩; wp_unfold
                  apply wp_loop_vars1 (t1 := i64)
                    (μ := fun (k : BitVec 64) => Rcur.length - k.toNat)
                    (Inv := fun (k : BitVec 64) mK =>
                      k.toNat ≤ Rcur.length ∧
                      ∃ (stK : PoolState) (arK : ArenaState),
                        stK.Wf ∧ st.Extends stK ∧ arK.Wf ∧ ar.Extends arK ∧
                        (FlintPolyCtxAt ctxPtr stK arK ⋆ FmpzPolySlot lcr ⋆ FmpzPolySlot p1 ⋆
                         FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆ cell64 rPtr rcL ⋆
                         RemRTail rPtr rcL Rcur.length raL ⋆
                         FmpzPolyArrayAt stK rcL
                           ((Rcur.take k.toNat).map fun c => zPolyMul c lcbVal) ⋆
                         FmpzPolyArrayAt stK (rcL + BitVec.ofNat 64 (24 * k.toNat))
                           (Rcur.drop k.toNat) ⋆
                         BivPolyAt stK aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stK ⋆ R) mK)
                  · intro _ k mK ihK ⟨hkLe, stK, arK, hStKWf, hStKExt, hArKWf, hArKExt, hmK⟩
                    wp_unfold
                    refine ⟨BitVec.ofNat 64 Rcur.length,
                      remRTail_load_len (by framecalc using hmK), ?_⟩
                    constructor
                    · intro hkLt0
                      have hkLt : k.toNat < Rcur.length := by
                        have h1 := bv_ult_eq_true_lt hkLt0
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
                      refine ⟨rcL, loadVal_cell64 (by framecalc using hmK), ?_⟩
                      let Rf1 : PoolState → Mem 64 → Prop := fun st_ =>
                        FmpzPolySlot lcr ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆
                        RemRTail rPtr rcL Rcur.length raL ⋆
                        FmpzPolyArrayAt st_ rcL
                          ((Rcur.take k.toNat).map fun c => zPolyMul c lcbVal) ⋆
                        FmpzPolyArrayAt st_ (rcL + BitVec.ofNat 64 (24 * (k.toNat + 1)))
                          (Rcur.drop (k.toNat + 1)) ⋆
                        BivPolyAt st_ aPtr A ⋆ BivBFrameRest bPtr bc1 ba1 B st_ ⋆ R
                      apply wp_rem_mul_then_set_arr (Rest := Rf1) hPolyMul hPolySet hStKWf hArKWf
                        (by dsimp only [Rf1]; rw [bv24_mul_eq, hLcbPtrEq]; have h0 := hmK
                            rw [List.drop_eq_getElem_cons hkLt, FmpzPolyArrayAt, bv24_step] at h0
                            unfold BivBFrame at h0; fperm h0)
                        (fun st1 ar1 m1 h1 h2 h3 h4 hm1 => by
                          dsimp only [Rf1] at hm1
                          have hB := bivBFrame_repack_lcb m1 hLcbPtrEq (by framecalc using hm1)
                          exact hOomFlat h1 (PoolState.Extends.trans hStKExt h2) h3
                            (ArenaState.Extends.trans hArKExt h4) (by framecalc using hB))
                        (fun st1 ar2 m2 h1 h2 h3 h4 hm2 => by
                          dsimp only [Rf1] at hm2
                          have hB := bivBFrame_repack_lcb m2 hLcbPtrEq (by framecalc using hm2)
                          exact hOomFlat h1 (PoolState.Extends.trans hStKExt h2) h3
                            (ArenaState.Extends.trans hArKExt h4) (by framecalc using hB))
                      intro stK1 arK2 mK2 hStK1Wf hStKStep1 hArK2Wf hArKStep2 hmK2
                      dsimp only [Rf1] at hmK2; wp_unfold
                      have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                        bv_add1_toNat (by omega)
                      have hB := bivBFrame_repack_lcb mK2 hLcbPtrEq (by framecalc using hmK2)
                      have hArr := rem_case1_arr_step (m := mK2) hkLt hk1 (by framecalc using hB)
                      exact ihK (k + (1 : BitVec 64)) mK2 (by rw [hk1]; omega)
                        ⟨by rw [hk1]; omega, stK1, arK2, hStK1Wf,
                          PoolState.Extends.trans hStKExt hStKStep1, hArK2Wf,
                          ArenaState.Extends.trans hArKExt hArKStep2, by fperm hArr⟩
                    · intro hkGe
                      have hkEq : k.toNat = Rcur.length := by
                        have h1 := bv_ult_eq_false_le hkGe
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
                      rw [hkEq, List.take_of_length_le (Nat.le_refl _),
                        List.drop_of_length_le (Nat.le_refl _), FmpzPolyArrayAt] at hmK
                      have hmKPack := rem_pack_rnew hRnorm hLcbNorm hLcbNe hRLLe hRL56
                        (by fperm hmK)
                      exact hOuterJ mK ⟨stK, arK, Rcur.map fun c => zPolyMul c lcbVal,
                        Qcur.map fun c => zPolyMul c lcbVal, hStKWf, hStKExt, hArKWf, hArKExt,
                        by rw [List.length_map]; dsimp only [stepsNat] at hStepLt; omega,
                        bivPseudoRem_quot_step_mul hAlgInv, by fperm hmKPack⟩
                  · intro _ hJK; wp_unfold
                    apply hJK 0#64 ml
                    refine ⟨Nat.zero_le _, stCur, arCur, hStCurWf, hStCurExt, hArCurWf, hArCurExt,
                      ?_⟩
                    simp only [BitVec.toNat_zero, List.take_zero, List.map_nil, List.drop_zero,
                      FmpzPolyArrayAt, bv24_zero]; fperm hFlatL
                · intro _ hTrueCase1; wp_unfold; refine ⟨BitVec.ofNat 64 Rcur.length, hLdRL, ?_⟩
                  by_cases hRnil : Rcur = []
                  · subst hRnil; exact ⟨fun _ => hTrueCase1 ml ⟨rfl, hBPos⟩, fun h => absurd rfl h⟩
                  · obtain ⟨hRLenNe0, hRPos, hDrToNat⟩ := rem_len_ne0 hRnil hRLenLt
                    refine ⟨fun h => absurd h hRLenNe0, fun _ =>
                      ⟨BitVec.ofNat 64 Rcur.length, hLdRL, ?_⟩⟩
                    constructor
                    · intro hLtDb
                      have h1 := bv_ult_eq_true_lt hLtDb; rw [hDrToNat, hDbToNat] at h1
                      exact hTrueCase1 ml ⟨rfl, by omega⟩
                    · intro hGeDb
                      have hBR : B.length ≤ Rcur.length := by
                        have h1 := bv_ult_eq_false_le hGeDb; rw [hDrToNat, hDbToNat] at h1; omega
                      let drNat := Rcur.length - 1
                      let shiftNat := drNat - dbNat
                      let lcrVal : FmpzPoly := Rcur.getD drNat []
                      have hShiftToNat : ((BitVec.ofNat 64 Rcur.length - (1 : BitVec 64)) -
                          (BitVec.ofNat 64 B.length - (1 : BitVec 64))).toNat = shiftNat := by
                        rw [bv_sub_toNat (by rw [hDrToNat, hDbToNat]; omega), hDrToNat, hDbToNat]
                      refine ⟨BitVec.ofNat 64 Rcur.length, hLdRL, ?_⟩
                      have hLcrSp := rem_case2_lcr_split hRPos hRLenLt
                        (by framecalc using hFlatL : (FmpzPolyArrayAt stCur rcL Rcur ⋆ _) ml)
                      apply wp_rem_set_from_arr_oom (A := lcrVal) hPolySet hStCurWf hArCurWf
                        (by fperm hLcrSp)
                        (fun arL1 mL1 hArL1Wf hArLStep1 hmL1 => by
                          exact hOomFlat hStCurWf hStCurExt hArL1Wf
                            (ArenaState.Extends.trans hArCurExt hArLStep1)
                            (by framecalc using hmL1))
                      intro arL1 mL1 hArL1Wf hArLStep1 hmL1
                      have hArL1Ext := ArenaState.Extends.trans hArCurExt hArLStep1
                      have hmL1RFull := rem_case2_lcr_repack hRPos hRLenLt (by fperm hmL1)
                      apply wp_loop_vars1 (t1 := i64)
                        (μ := fun (k : BitVec 64) => Rcur.length - k.toNat)
                        (Inv := fun (k : BitVec 64) mK =>
                          k.toNat ≤ Rcur.length ∧
                          ∃ (stK : PoolState) (arK : ArenaState) (RnewP : BivZPoly),
                            stK.Wf ∧ st.Extends stK ∧ arK.Wf ∧ ar.Extends arK ∧
                            RnewP.length = k.toNat ∧
                            (∀ (idx : Nat) (h1 : idx < RnewP.length) (h2 : idx < Rcur.length),
                              RnewP[idx]'h1 =
                                if shiftNat ≤ idx ∧ idx - shiftNat ≤ dbNat then
                                  zPolySub (zPolyMul (Rcur[idx]'h2) lcbVal)
                                    (zPolyMul lcrVal (B.getD (idx - shiftNat) []))
                                else zPolyMul (Rcur[idx]'h2) lcbVal) ∧
                            (FlintPolyCtxAt ctxPtr stK arK ⋆ FmpzPolyAt stK lcr lcrVal ⋆
                             FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆
                             cell64 rPtr rcL ⋆ RemRTail rPtr rcL Rcur.length raL ⋆
                             FmpzPolyArrayAt stK rcL RnewP ⋆
                             FmpzPolyArrayAt stK (rcL + BitVec.ofNat 64 (24 * k.toNat))
                               (Rcur.drop k.toNat) ⋆
                             BivPolyAt stK aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stK ⋆ R) mK)
                      · intro _ k mK ihK ⟨hkLe, stK, arK, RnewP, hStKWf, hStKExt, hArKWf,
                          hArKExt, hRnLen, hRnEnt, hmK⟩
                        wp_unfold; constructor
                        · intro hkLeDr
                          have hkLt : k.toNat < Rcur.length := by
                            have h1 := bv_ule_eq_true_le hkLeDr; rw [hDrToNat] at h1; omega
                          refine ⟨rcL, loadVal_cell64 (by framecalc using hmK), ?_⟩
                          let Rf2 : PoolState → Mem 64 → Prop := fun st_ =>
                            FmpzPolyAt st_ lcr lcrVal ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆
                            cell64 rPtr rcL ⋆ RemRTail rPtr rcL Rcur.length raL ⋆
                            FmpzPolyArrayAt st_ rcL RnewP ⋆
                            FmpzPolyArrayAt st_ (rcL + BitVec.ofNat 64 (24 * (k.toNat + 1)))
                              (Rcur.drop (k.toNat + 1)) ⋆
                            BivPolyAt st_ aPtr A ⋆ BivBFrameRest bPtr bc1 ba1 B st_ ⋆ R
                          apply wp_rem_mul_oom (R := Rf2) hPolyMul hStKWf hArKWf (by
                            dsimp only [Rf2]; rw [bv24_mul_eq, hLcbPtrEq]
                            have h0 := hmK
                            rw [List.drop_eq_getElem_cons hkLt, FmpzPolyArrayAt, bv24_step] at h0
                            unfold BivBFrame at h0; fperm h0)
                            (fun stK1 arK1 mK1 hStK1Wf hStKStep1 hArK1Wf hArKStep1 hmK1 => by
                              dsimp only [Rf2] at hmK1
                              have hB := bivBFrame_repack_lcb mK1 hLcbPtrEq
                                (by framecalc using hmK1)
                              exact hOomFlat hStK1Wf (PoolState.Extends.trans hStKExt hStKStep1)
                                hArK1Wf (ArenaState.Extends.trans hArKExt hArKStep1)
                                (by framecalc using hB))
                          intro stK1 arK1 mK1 hStK1Wf hStKStep1 hArK1Wf hArKStep1 hmK1
                          dsimp only [Rf2] at hmK1
                          have hStK1Ext := PoolState.Extends.trans hStKExt hStKStep1
                          have hArK1Ext := ArenaState.Extends.trans hArKExt hArKStep1
                          let p1Val := zPolyMul (Rcur[k.toNat]'hkLt) lcbVal
                          let wantVal := if shiftNat ≤ k.toNat ∧ k.toNat - shiftNat ≤ dbNat then
                              zPolySub p1Val (zPolyMul lcrVal (B.getD (k.toNat - shiftNat) []))
                            else p1Val
                          have hmK1Full : (FlintPolyCtxAt ctxPtr stK1 arK1 ⋆
                              FmpzPolyAt stK1 lcr lcrVal ⋆ FmpzPolyAt stK1 p1 p1Val ⋆
                              FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆ cell64 rPtr rcL ⋆
                              RemRTail rPtr rcL Rcur.length raL ⋆ FmpzPolyArrayAt stK1 rcL RnewP ⋆
                              FmpzPolyAt stK1 (rcL + k * (24 : BitVec 64)) (Rcur[k.toNat]'hkLt) ⋆
                              FmpzPolyArrayAt stK1 (rcL + BitVec.ofNat 64 (24 * (k.toNat + 1)))
                                (Rcur.drop (k.toNat + 1)) ⋆
                              BivPolyAt stK1 aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stK1 ⋆ R) mK1 := by
                            unfold BivBFrame; rw [← hLcbPtrEq]; fperm hmK1
                          apply wp_join0
                            (P := fun mKJ =>
                              ∃ (stKJ : PoolState) (arKJ : ArenaState),
                                stKJ.Wf ∧ st.Extends stKJ ∧ arKJ.Wf ∧ ar.Extends arKJ ∧
                                (FlintPolyCtxAt ctxPtr stKJ arKJ ⋆ FmpzPolyAt stKJ lcr lcrVal ⋆
                                 FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot diff ⋆
                                 cell64 rPtr rcL ⋆ RemRTail rPtr rcL Rcur.length raL ⋆
                                 FmpzPolyArrayAt stKJ rcL (RnewP ++ [wantVal]) ⋆
                                 FmpzPolyArrayAt stKJ (rcL + BitVec.ofNat 64 (24 * (k.toNat + 1)))
                                   (Rcur.drop (k.toNat + 1)) ⋆
                                 BivPolyAt stKJ aPtr A ⋆ BivBFrame bPtr bc1 ba1 B stKJ ⋆ R) mKJ)
                          · intro _ mKJ ⟨stKJ, arKJ, hStKJWf, hStKJExt, hArKJWf, hArKJExt, hmKJ⟩
                            wp_unfold
                            have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 :=
                              bv_add1_toNat (by omega)
                            exact ihK (k + (1 : BitVec 64)) mKJ (by rw [hk1]; omega)
                              ⟨by rw [hk1]; omega, stKJ, arKJ, RnewP ++ [wantVal],
                                hStKJWf, hStKJExt, hArKJWf, hArKJExt, by rw [hk1]; simp [hRnLen],
                                rem_case2_ent_step hkLt hRnLen hRnEnt, by rw [hk1]; exact hmKJ⟩
                          · intro _ hJoinK; wp_unfold
                            apply wp_join0 (P := fun mE =>
                              mK1 = mE ∧ ¬ (shiftNat ≤ k.toNat ∧ k.toNat - shiftNat ≤ dbNat))
                            · intro _ mE ⟨rfl, hNotInRange⟩; wp_unfold
                              apply wp_rem_set_arr_oom hPolySet hStK1Wf hArK1Wf (by fperm hmK1Full)
                                (fun arE2 mE2 hArE2Wf hArEStep2 hmE2 => by
                                  exact hOomFlat hStK1Wf hStK1Ext hArE2Wf
                                    (ArenaState.Extends.trans hArK1Ext hArEStep2)
                                    (by framecalc using hmE2))
                              intro arE2 mE2 hArE2Wf hArEStep2 hmE2; wp_unfold
                              have h2 := fmpzPolyAt_to_slot_sep
                                (by framecalc using hmE2 : (FmpzPolyAt stK1 p1 p1Val ⋆ _) mE2)
                              exact hJoinK mE2 ⟨stK1, arE2, hStK1Wf, hStK1Ext, hArE2Wf,
                                ArenaState.Extends.trans hArK1Ext hArEStep2, by
                                  rw [show wantVal = p1Val from ite_eq_right hNotInRange,
                                    fmpzPolyArrayAt_snoc, hRnLen]
                                  rw [bv24_mul_eq] at h2; fperm h2⟩
                            · intro _ hElseJ; wp_unfold; constructor
                              · intro hkGeSh
                                have hkGeShNat : shiftNat ≤ k.toNat := by
                                  have h1 := bv_ule_eq_true_le hkGeSh
                                  rw [hShiftToNat] at h1; exact h1
                                have hkSubShToNat :
                                    (k - ((BitVec.ofNat 64 Rcur.length - (1 : BitVec 64)) -
                                      (BitVec.ofNat 64 B.length - (1 : BitVec 64)))).toNat =
                                      k.toNat - shiftNat := by
                                  rw [bv_sub_toNat (by rw [hShiftToNat]; exact hkGeShNat),
                                    hShiftToNat]
                                constructor
                                · intro hkSubLeDb
                                  have hkSubLeDbNat : k.toNat - shiftNat ≤ dbNat := by
                                    have h1 := bv_ule_eq_true_le hkSubLeDb
                                    rw [hDbToNat, hkSubShToNat] at h1; exact h1
                                  have hInRange :
                                      shiftNat ≤ k.toNat ∧ k.toNat - shiftNat ≤ dbNat :=
                                    ⟨hkGeShNat, hkSubLeDbNat⟩
                                  have hLdBCK1 : loadVal mK1 i64 bPtr = some bc1 := by
                                    have h0 := hmK1Full; unfold BivBFrame BivBFrameRest at h0
                                    exact loadVal_cell64 (by framecalc using h0)
                                  refine ⟨bc1, hLdBCK1, ?_⟩
                                  let idxB := k.toNat - shiftNat
                                  have hIdxBLt : idxB < B.length := by
                                    dsimp only [idxB, dbNat] at *; omega
                                  have hBElemEq :
                                      bc1 + (k - ((BitVec.ofNat 64 Rcur.length - (1 : BitVec 64)) -
                                        (BitVec.ofNat 64 B.length - (1 : BitVec 64)))) *
                                        (24 : BitVec 64) = bc1 + BitVec.ofNat 64 (24 * idxB) := by
                                    dsimp only [idxB]; rw [bv24_mul_eq, hkSubShToNat]
                                  let Rf3 : PoolState → Mem 64 → Prop := fun st_ =>
                                    RemRTail rPtr rcL Rcur.length raL ⋆
                                    FmpzPolyArrayAt st_ rcL RnewP ⋆
                                    FmpzPolyArrayAt st_ (rcL + BitVec.ofNat 64 (24 * (k.toNat + 1)))
                                      (Rcur.drop (k.toNat + 1)) ⋆ BivPolyAt st_ aPtr A ⋆
                                    BivBFrameFocusRest bPtr bc1 ba1 idxB B st_ ⋆ R
                                  apply wp_rem_mul_sub_set_arr (Rest := Rf3) hPolyMul hPolySub
                                    hPolySet hStK1Wf hArK1Wf
                                    (by dsimp only [Rf3]; rw [hBElemEq]; have h0 := hmK1Full
                                        rw [bivBFrame_focus_idx hBnil hIdxBLt] at h0; fperm h0)
                                    (fun {st' ar' P m'} h1 h2 h3 h4 hm' => by
                                      dsimp only [Rf3] at hm'
                                      have hB := bivBFrame_unfocus m' hBnil hIdxBLt hBElemEq
                                        (by framecalc using hm')
                                      exact hOomFlat h1 (PoolState.Extends.trans hStK1Ext h2) h3
                                        (ArenaState.Extends.trans hArK1Ext h4)
                                        (by framecalc using hB))
                                  intro stK3 arK4 mK4 hStK3Wf hStKStep3 hArK4Wf hArKStep4 hmK4
                                  dsimp only [Rf3] at hmK4; wp_unfold
                                  have hB := bivBFrame_unfocus mK4 hBnil hIdxBLt hBElemEq
                                    (by framecalc using hmK4)
                                  exact hJoinK mK4 ⟨stK3, arK4, hStK3Wf,
                                    PoolState.Extends.trans hStK1Ext hStKStep3, hArK4Wf,
                                    ArenaState.Extends.trans hArK1Ext hArKStep4, by
                                      rw [show wantVal = zPolySub p1Val (zPolyMul lcrVal
                                        (B.getD idxB [])) from ite_eq_left hInRange,
                                        fmpzPolyArrayAt_snoc, hRnLen]
                                      rw [bv24_mul_eq] at hB; fperm hB⟩
                                · intro hkSubGtDb
                                  have h1 := bv_ule_eq_false_lt hkSubGtDb
                                  rw [hDbToNat, hkSubShToNat] at h1
                                  exact hElseJ mK1 ⟨rfl, fun h => by omega⟩
                              · intro hkLtSh
                                have h1 := bv_ule_eq_false_lt hkLtSh; rw [hShiftToNat] at h1
                                exact hElseJ mK1 ⟨rfl, fun h => by omega⟩
                        · intro hkGtDr
                          have hkEq : k.toNat = Rcur.length := by
                            have h1 := bv_ule_eq_false_lt hkGtDr; rw [hDrToNat] at h1; omega
                          rw [hkEq, List.drop_of_length_le (Nat.le_refl _), FmpzPolyArrayAt] at hmK
                          have hmKLcrSl := fmpzPolyAt_to_slot_sep
                            (by framecalc using hmK : (FmpzPolyAt stK lcr lcrVal ⋆ _) mK)
                          have hmRawK := rem_pack_raw (Rnew := RnewP) (len := Rcur.length)
                            (by omega) hRLLe hRL56 (by fperm hmKLcrSl)
                          apply wp_call_of_spec; apply hBivNorm; dsimp only [vals, Arg.val]
                          refine ⟨stK, RnewP, _, hStKWf, hmRawK, ?_⟩
                          intro mNorm hmNorm; wp_unfold
                          obtain ⟨hDegDrop, hElimEv⟩ := bivPseudoRem_elim_eval (R := Rcur) (B := B)
                            (Rnew := RnewP) hBnil hBR (by omega)
                            (fun idx hi => hRnEnt idx (by omega) hi)
                          obtain ⟨Qnext, hQnext⟩ := bivPseudoRem_quot_step_elim hAlgInv hElimEv
                          exact hOuterJ mNorm ⟨stK, arK, bivNormalise RnewP, Qnext, hStKWf, hStKExt,
                            hArKWf, hArKExt, by omega, hQnext, by fperm hmNorm⟩
                      · intro _ hJK; wp_unfold
                        exact hJK 0#64 mL1 ⟨Nat.zero_le _, stCur, arL1, [], hStCurWf, hStCurExt,
                          hArL1Wf, hArL1Ext, rfl, fun _ h1 => by simp at h1, by
                            simp only [BitVec.toNat_zero, List.drop_zero, FmpzPolyArrayAt,
                              bv24_zero]; fperm hmL1RFull⟩
            · intro hStepGe
              have hStepEq : step.toNat = stepsNat := by
                have h1 := bv_ult_eq_false_le hStepGe; rw [hStepsToNat] at h1; omega
              obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := rem_loop_exit_retire hBnorm hBnil
                hB1Le hB156 hArCurWf hmL
              obtain ⟨hAlgFin, hVanFin⟩ := rem_alg_final_of_step hBA hStepEq hAlgInv
              exact (hQ 1#64 stCur arRet Rcur ml (Or.inr (Or.inl rfl)) hStCurWf hStCurExt hArRetWf
                (ArenaState.Extends.trans hArCurExt hArRetStep) (fun h => absurd h (by decide))).1
                rfl hBnil (by dsimp only [stepsNat] at hStepEq; omega) hAlgFin hVanFin hmRet
          · intro _ hJStep; wp_unfold
            exact hJStep 0#64 _ ⟨Nat.zero_le _, st, ar5, A, [], hStWf, PoolState.Extends.refl st,
              hAr5Wf, hArExt5, by simp,
              fun s t => by simp [crealPow_zero, evalBivZPolyCReal_nil]; grind, by fperm hm9Ctx⟩
    · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hm1Ctx := flintPolyCtx_repack (poolPtr := pool0) (arenaPtr := arena0) (m := m1)
        (by framecalc using hm1)
      exact (hQ 0#64 st ar1 [] m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf hAr1Ext
        (fun h => absurd h (by decide))).2 (by decide) (by fperm hm1Ctx)

#assert_std3 brep_biv_pseudo_rem_t_wp

end LeanQbe.T.Examples.BRep.Proofs
