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
# FrameCalc V2 WP Proofs — Bivariate Core, Content, Primitive Part, & Derivative
  (`BRep/Proofs/BivPolyCoreWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0 sorry`, `#assert_std3`) WP proofs for the `6`
core operations in `BRep/Src/BivPoly.lean`:
1. `brep_biv_init_wp`
2. `brep_biv_normalise_wp`
3. `brep_biv_set_wp`
4. `brep_biv_content_s_wp`
5. `brep_biv_primitive_part_s_wp`
6. `brep_biv_deriv_t_wp`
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

/-! ## Private Heap, Array, Slot, & Arena-Retirement Helpers -/

private theorem bv24_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (24 * a) + BitVec.ofNat 64 (24 * b) =
      p + BitVec.ofNat 64 (24 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem bv24_step (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 (24 * k) + 24#64 = p + BitVec.ofNat 64 (24 * (k + 1)) := by
  have h := bv24_add p k 1
  simpa using h

private theorem bv24_zero (p : BitVec 64) : p + BitVec.ofNat 64 (24 * 0) = p := by
  simp

private theorem bv24_mul_eq (k : BitVec 64) :
    k * (24 : BitVec 64) = BitVec.ofNat 64 (24 * k.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp [Nat.mul_comm]

private theorem bv24_mul_eq64 (k : BitVec 64) : k * 24#64 = BitVec.ofNat 64 (24 * k.toNat) :=
  bv24_mul_eq k

private theorem fmpzPolyEmptySlotsAt_succ (p : BitVec 64) (n : Nat) :
    FmpzPolyEmptySlotsAt p (n + 1) =
      (FmpzPolyEmptySlot p ⋆ FmpzPolyEmptySlotsAt (p + 24#64) n) := rfl

private theorem region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  have h2 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h1] at hxs; fperm hxs

private theorem fmpzPolyEmptySlotsAt_snoc (p : BitVec 64) (k : Nat) :
    FmpzPolyEmptySlotsAt p (k + 1) =
      (FmpzPolyEmptySlotsAt p k ⋆ FmpzPolyEmptySlot (p + BitVec.ofNat 64 (24 * k))) := by
  induction k generalizing p with
  | zero =>
    funext m; apply propext
    simp only [FmpzPolyEmptySlotsAt, bv24_zero]
    constructor <;> intro h <;> fperm h
  | succ j ih =>
    funext m; apply propext
    have h1 : FmpzPolyEmptySlotsAt p (j + 2) =
        (FmpzPolyEmptySlot p ⋆ FmpzPolyEmptySlotsAt (p + 24#64) (j + 1)) := rfl
    rw [h1, ih (p + 24#64)]
    have hp : p + 24#64 + BitVec.ofNat 64 (24 * j) = p + BitVec.ofNat 64 (24 * (j + 1)) := by
      have := bv24_add p 1 j
      simpa [Nat.add_comm] using this
    rw [hp]
    have h2 : FmpzPolyEmptySlotsAt p (j + 1) =
        (FmpzPolyEmptySlot p ⋆ FmpzPolyEmptySlotsAt (p + 24#64) j) := rfl
    rw [h2]
    constructor <;> intro h <;> fperm h

private theorem fmpzPolyEmptySlotsAt_to_slotsAt {p : BitVec 64} {n : Nat} {m : Mem 64}
    (hm : FmpzPolyEmptySlotsAt p n m) : FmpzPolySlotsAt p n m := by
  induction n generalizing p m with
  | zero => exact hm
  | succ k ih =>
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyEmptySlot_to_slot h1, ih h2⟩

private theorem fmpzPolyEmptySlot_to_at_nil {st : PoolState} {p : BitVec 64} {m : Mem 64}
    (hm : FmpzPolyEmptySlot p m) : FmpzPolyAt st p [] m := by
  rcases hm with ⟨cPtr, hcells⟩
  refine ⟨rfl, cPtr, [], [], rfl, by decide, trivial, ?_⟩
  simp only [List.append_nil, List.length_nil, array64]
  fperm hcells

private theorem fmpzPolyEmptySlot_to_at_nil_sep {st : PoolState} {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (FmpzPolyEmptySlot p ⋆ R) m) : (FmpzPolyAt st p [] ⋆ R) m :=
  sep_mono (fun _ he => fmpzPolyEmptySlot_to_at_nil he) hm

private theorem fmpzPolySlot_to_withDom_slotCap {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolySlot p ⋆ R) m) :
    ∃ (al : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolySlotCap p al) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨al, hcap⟩, hm2⟩
  obtain ⟨D, hD⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, hcap, hm2⟩)
  exact ⟨al, D, hD⟩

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
      have := bv24_add p 1 cs.length
      simpa [Nat.add_comm] using this
    rw [hp]
    constructor <;> intro h <;> fperm h

private theorem fmpzPolyArrayAt_snoc {st : PoolState} (p : BitVec 64)
    (A : BivZPoly) (c : FmpzPoly) :
    FmpzPolyArrayAt st p (A ++ [c]) =
      (FmpzPolyArrayAt st p A ⋆ FmpzPolyAt st (p + BitVec.ofNat 64 (24 * A.length)) c) := by
  rw [fmpzPolyArrayAt_append]
  funext m; apply propext
  simp only [FmpzPolyArrayAt]
  constructor <;> intro h <;> fperm h

private theorem fmpzPolyArrayAt_split_idx {st : PoolState} (p : BitVec 64) {F : BivZPoly}
    {i : Nat} (hi : i < F.length) :
    FmpzPolyArrayAt st p F =
      (FmpzPolyArrayAt st p (F.take i) ⋆
       FmpzPolyAt st (p + BitVec.ofNat 64 (24 * i)) (F[i]'hi) ⋆
       FmpzPolyArrayAt st (p + BitVec.ofNat 64 (24 * (i + 1))) (F.drop (i + 1))) := by
  have hsp : F = F.take i ++ (F[i]'hi :: F.drop (i + 1)) := by
    have h1 := (List.take_append_drop i F).symm
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1
  have h1 := congrArg (FmpzPolyArrayAt st p) hsp
  rw [h1, fmpzPolyArrayAt_append, List.length_take_of_le (by omega)]
  funext m; apply propext
  simp only [FmpzPolyArrayAt, bv24_step]
  constructor <;> intro h <;> fperm h

private theorem fmpzPolyArrayAt_to_slotsAt {st : PoolState} {p : BitVec 64} {F : BivZPoly}
    {m : Mem 64} (hm : FmpzPolyArrayAt st p F m) : FmpzPolySlotsAt p F.length m := by
  induction F generalizing p m with
  | nil => exact hm
  | cons c cs ih =>
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyAt_to_slot h1, ih h2⟩

private theorem fmpzPolySlotsAt_add (p : BitVec 64) (a b : Nat) :
    FmpzPolySlotsAt p (a + b) =
      (FmpzPolySlotsAt p a ⋆ FmpzPolySlotsAt (p + BitVec.ofNat 64 (24 * a)) b) := by
  induction a generalizing p with
  | zero =>
    funext m; apply propext
    simp only [Nat.zero_add, bv24_zero, FmpzPolySlotsAt]
    constructor <;> intro h <;> fperm h
  | succ k ih =>
    funext m; apply propext
    have h1 : FmpzPolySlotsAt p (k + 1 + b) =
        (FmpzPolySlot p ⋆ FmpzPolySlotsAt (p + 24#64) (k + b)) := by
      rw [Nat.succ_add]; rfl
    rw [h1, ih (p + 24#64)]
    have hp : p + 24#64 + BitVec.ofNat 64 (24 * k) = p + BitVec.ofNat 64 (24 * (k + 1)) := by
      have := bv24_add p 1 k
      simpa [Nat.add_comm] using this
    rw [hp]
    have h2 : FmpzPolySlotsAt p (k + 1) = (FmpzPolySlot p ⋆ FmpzPolySlotsAt (p + 24#64) k) := rfl
    rw [h2]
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

private theorem bivPolyRawAt_mono {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : BivPolyRawAt st p F m) :
    BivPolyRawAt st' p F m := by
  rcases hm with ⟨cPtr, alloc, hLe, h56, hB⟩
  refine ⟨cPtr, alloc, hLe, h56, ?_⟩
  have h1 : (FmpzPolyArrayAt st cPtr F ⋆ (cell64 p cPtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆
      FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length))) m := by
    fperm hB
  have h2 := sep_mono (fun _ ha => fmpzPolyArrayAt_mono hExt ha) h1
  fperm h2

private theorem bivPolyAt_mono {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {m : Mem 64} (hExt : st.Extends st') (hm : BivPolyAt st p F m) : BivPolyAt st' p F m :=
  ⟨hm.1, bivPolyRawAt_mono hExt hm.2⟩

private theorem bivPolyAt_mono_sep {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (BivPolyAt st p F ⋆ R) m) :
    (BivPolyAt st' p F ⋆ R) m :=
  sep_mono (fun _ h => bivPolyAt_mono hExt h) hm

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
  obtain ⟨ar', hAr'Wf, hExt, hRet⟩ := arena_retire_pred hArWf (by
    fperm hUnp : (FlintArenaAt arenaPtr ar ⋆ P ⋆
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆ R)) m)
  exact ⟨ar', hAr'Wf, hExt,
    flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (by fperm hRet)⟩

private theorem fmpzPolyEmptySlot_to_withDom_slotCap0 {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (FmpzPolyEmptySlot p ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (WithDom (FmpzPolySlotCap p 0) D ⋆ R) m := by
  have h1 := sep_mono (P := FmpzPolyEmptySlot p) (P' := FmpzPolySlotCap p 0)
    (fun _ he => fmpzPolyEmptySlot_to_slotCap he) hm
  exact withDom_intro h1

private theorem fmpzPolyAt_to_withDom_slotCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (al : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolySlotCap p al) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hP, hm2⟩
  obtain ⟨al, hcap⟩ := fmpzPolyAt_to_atCap hP
  obtain ⟨D, hD⟩ := withDom_intro (sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyAtCap_to_slotCap hcap, hm2⟩)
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

private theorem bivPolyEmptySlot_pack {p c l a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p c ⋆ cell64 (p + 8#64) l ⋆ cell64 (p + 16#64) a ⋆ R) m) :
    (BivPolyEmptySlot p ⋆ R) m := by
  have h0 : ((cell64 p c ⋆ cell64 (p + 8#64) l ⋆ cell64 (p + 16#64) a) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨c, l, a, hm1⟩, hm2⟩

private theorem biDenotes_eq_biOne_val {st : PoolState} {z : Int}
    (hd : BigInt.Denotes st 3#64 z) : z = 1 := by
  rcases hd with ⟨hinl, heq⟩ | ⟨_, _, hand, _⟩
  · have h1 : encodeInline 1 = 3#64 := by decide
    have h2 : encodeInline z = encodeInline 1 := heq.symm.trans h1
    exact encodeInline_inj hinl (by unfold isInlineInt; omega) h2
  · exact absurd hand (by decide)

/-! ## 1. `brep_biv_init_wp` (`1`) -/

public theorem brep_biv_init_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, brepBivInitSpec xs m Q X → Func.wp Γ brep_biv_init.body xs m Q X := by
  dsimp [brep_biv_init]
  rintro ⟨arenaPtr, pPtr, allocT, ⟨⟩⟩ m Q X ⟨ar, R, hArWf, hm, hQ⟩
  have hmUnp : (BivPolyEmptySlot pPtr ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmUnp with ⟨mP, mR, huP, hdP, ⟨c0, l0, a0, hCells⟩, hmR⟩
  have hFlat : (cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆
      FlintArenaAt arenaPtr ar ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mP, mR, huP, hdP, hCells, hmR⟩; fperm h0
  unfold Func.wp brep_biv_init_body
  wp_unfold
  constructor
  · -- Branch 1: `alloc_t == 0`
    intro hAl0
    subst hAl0
    obtain ⟨hst0, hmS1⟩ := store_cell64 0#64 (by framecalc using hFlat : (cell64 pPtr c0 ⋆ _) m)
    let mS1 := storeMem m i64 pPtr 0#64
    have hmS1' : (cell64 pPtr 0#64 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆
        FlintArenaAt arenaPtr ar ⋆ R) mS1 := by fperm hmS1
    obtain ⟨hst1, hmS2⟩ := store_cell64 0#64
      (by framecalc using hmS1' : (cell64 (pPtr + 8#64) l0 ⋆ _) mS1)
    let mS2 := storeMem mS1 i64 (pPtr + 8#64) 0#64
    have hmS2' : (cell64 pPtr 0#64 ⋆ cell64 (pPtr + 8#64) 0#64 ⋆ cell64 (pPtr + 16#64) a0 ⋆
        FlintArenaAt arenaPtr ar ⋆ R) mS2 := by fperm hmS2
    obtain ⟨hst2, hmS3⟩ := store_cell64 0#64
      (by framecalc using hmS2' : (cell64 (pPtr + 16#64) a0 ⋆ _) mS2)
    let mS3 := storeMem mS2 i64 (pPtr + 16#64) 0#64
    refine ⟨hst0, hst1, hst2, ?_⟩
    apply (hQ 1#64 ar mS3 (Or.inr (Or.inl rfl)) (fun _ => rfl) hArWf
      (ArenaState.Extends.refl ar)).1 rfl
    have h0 : ((cell64 pPtr 0#64 ⋆ cell64 (pPtr + 8#64) 0#64 ⋆ cell64 (pPtr + 16#64) 0#64 ⋆
        FmpzPolyEmptySlotsAt 0#64 0) ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) mS3 := by
      simp only [FmpzPolyEmptySlotsAt]; fperm hmS3
    rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
    have h0bv : (0 : BitVec 64) = 0#64 := rfl
    have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
    have h0n' : (0 : BitVec 64).toNat = 0 := rfl
    have h1 : ((fun m0 => ∃ cPtr, (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) 0#64 ⋆
        cell64 (pPtr + 16#64) 0#64 ⋆ FmpzPolyEmptySlotsAt cPtr 0) m0) ⋆
        (FlintArenaAt arenaPtr ar ⋆ R)) mS3 :=
      sep_iff.mpr ⟨ma, mb, hua, hda, ⟨0#64, hma⟩, hmb⟩
    simpa only [h0bv, h0n, h0n'] using (by fperm h1 : (FlintArenaAt arenaPtr ar ⋆
      (fun m0 => ∃ cPtr, (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) 0#64 ⋆
        cell64 (pPtr + 16#64) 0#64 ⋆ FmpzPolyEmptySlotsAt cPtr 0) m0) ⋆ R) mS3)
  · -- `alloc_t ≠ 0`
    intro hAlNe0
    constructor
    · -- Branch 2: `alloc_t > 0x0FFFFFFF` -> `BREP_ERR_CAPACITY` (`5#64`)
      intro _
      exact (hQ 5#64 ar m (Or.inr (Or.inr rfl)) (fun h0 => absurd h0 hAlNe0)
        hArWf (ArenaState.Extends.refl ar)).2 (by decide) hm
    · -- Branch 3: `0 < alloc_t ≤ 0x0FFFFFFF`
      intro hAlNotGt
      have hAlLe : allocT.toNat ≤ 0x0FFFFFFF := by c0_grind
      have hAlPos : 0 < allocT.toNat := Classical.byContradiction fun h0 =>
        hAlNe0 (BitVec.eq_of_toNat_eq (by simp; omega))
      have hMul24 : (allocT * (24 : BitVec 64)).toNat = 24 * allocT.toNat := by
        rw [BitVec.toNat_mul, show ((24 : BitVec 64) : BitVec 64).toNat = 24 by decide,
          Nat.mod_eq_of_lt (by omega)]; omega
      have hAlBytes : (((if (allocT * (24 : BitVec 64)).toNat = 0 then 8
          else (allocT * (24 : BitVec 64)).toNat) + 7) / 8) * 8 =
          24 * allocT.toNat := by rw [hMul24]; split <;> omega
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
      refine ⟨ar, cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆ R,
        hArWf, by fperm hFlat, ?_⟩
      dsimp only
      intro arr m1 hRes
      rw [hAlBytes] at hRes
      rcases hRes with ⟨rfl, hm1⟩ | ⟨_, hArrNe, _, hAr1Wf, hAr1Ext, hm1⟩
      · -- OOM on arena_alloc -> return 0
        wp_unfold
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        exact (hQ 0#64 ar m1 (Or.inl rfl) (fun h0 => absurd h0 hAlNe0)
          hArWf (ArenaState.Extends.refl ar)).2 (by decide) (by
            have h1 := bivPolyEmptySlot_pack (by
              framecalc using hm1 :
                (cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆ _) m1)
            fperm h1)
      · -- Alloc succeeded -> loop `i = 0 .. alloc_t` zeroing `arr[i]`
        let ar1 := ar.bump (24 * allocT.toNat)
        wp_unfold
        refine ⟨fun h => absurd h hArrNe, fun _ => ?_⟩
        apply wp_loop_vars1 (t1 := i64) (μ := fun (i : BitVec 64) => allocT.toNat - i.toNat)
          (Inv := fun (i : BitVec 64) ml =>
            i.toNat ≤ allocT.toNat ∧
            (FmpzPolyEmptySlotsAt arr i.toNat ⋆
             region (arr + BitVec.ofNat 64 (24 * i.toNat)) (24 * (allocT.toNat - i.toNat)) ⋆
             FlintArenaAt arenaPtr ar1 ⋆
             cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆ R) ml)
        · intro _ i ml ih ⟨hiLe, hmL⟩
          wp_unfold
          constructor
          · -- `i < allocT`
            intro hLt
            have hiLt : i.toNat < allocT.toNat := by c0_grind
            have hSplit :
                24 * (allocT.toNat - i.toNat) = 24 + 24 * (allocT.toNat - (i.toNat + 1)) := by omega
            let remReg := region (arr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
              (24 * (allocT.toNat - (i.toNat + 1)))
            have hReg1 : (region (arr + BitVec.ofNat 64 (24 * i.toNat)) 24 ⋆
                (remReg ⋆ FmpzPolyEmptySlotsAt arr i.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆
                 cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆ R)) ml := by
              have h1 : (region (arr + BitVec.ofNat 64 (24 * i.toNat))
                  (24 * (allocT.toNat - i.toNat)) ⋆
                  (FmpzPolyEmptySlotsAt arr i.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆
                   cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆
                   cell64 (pPtr + 16#64) a0 ⋆ R)) ml := by fperm hmL
              rw [hSplit, region_split (by omega), bv24_step] at h1
              dsimp only [remReg]; fperm h1
            rcases sep_iff.mp hReg1 with ⟨mSlot, mRest, huS, hdS, hReg24, hmRest⟩
            obtain ⟨w0, w1, w2, hScells⟩ := region24_to_cells hReg24
            have hmFlatS : (cell64 (arr + i * (24 : BitVec 64)) w0 ⋆
                cell64 (arr + i * (24 : BitVec 64) + 8#64) w1 ⋆
                cell64 (arr + i * (24 : BitVec 64) + 16#64) w2 ⋆ remReg ⋆
                FmpzPolyEmptySlotsAt arr i.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆
                cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆ R) ml := by
              rw [bv24_mul_eq]
              have h0 := sep_iff.mpr ⟨mSlot, mRest, huS, hdS, hScells, hmRest⟩; fperm h0
            obtain ⟨hst0, hmS1⟩ := store_cell64 0#64 (by
              framecalc using hmFlatS : (cell64 (arr + i * (24 : BitVec 64)) w0 ⋆ _) ml)
            let mS1 := storeMem ml i64 (arr + i * (24 : BitVec 64)) 0#64
            have hmS1' : (cell64 (arr + i * (24 : BitVec 64)) 0#64 ⋆
                cell64 (arr + i * (24 : BitVec 64) + 8#64) w1 ⋆
                cell64 (arr + i * (24 : BitVec 64) + 16#64) w2 ⋆ remReg ⋆
                FmpzPolyEmptySlotsAt arr i.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆
                cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆ R) mS1 := by
              fperm hmS1
            obtain ⟨hst1, hmS2⟩ := store_cell64 0#64 (by
              framecalc using hmS1' : (cell64 (arr + i * (24 : BitVec 64) + 8#64) w1 ⋆ _) mS1)
            let mS2 := storeMem mS1 i64 (arr + i * (24 : BitVec 64) + 8#64) 0#64
            have hmS2' : (cell64 (arr + i * (24 : BitVec 64)) 0#64 ⋆
                cell64 (arr + i * (24 : BitVec 64) + 8#64) 0#64 ⋆
                cell64 (arr + i * (24 : BitVec 64) + 16#64) w2 ⋆ remReg ⋆
                FmpzPolyEmptySlotsAt arr i.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆
                cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆ R) mS2 := by
              fperm hmS2
            obtain ⟨hst2, hmS3⟩ := store_cell64 0#64 (by
              framecalc using hmS2' : (cell64 (arr + i * (24 : BitVec 64) + 16#64) w2 ⋆ _) mS2)
            let mS3 := storeMem mS2 i64 (arr + i * (24 : BitVec 64) + 16#64) 0#64
            refine ⟨hst0, hst1, hst2, ?_⟩
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by c0_grind
            apply ih (i + 1#64) mS3 (by rw [hi1]; omega)
            refine ⟨by rw [hi1]; omega, ?_⟩
            rw [hi1, fmpzPolyEmptySlotsAt_snoc]
            have hPackSlot : (FmpzPolyEmptySlot (arr + BitVec.ofNat 64 (24 * i.toNat)) ⋆
                (remReg ⋆ FmpzPolyEmptySlotsAt arr i.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆
                 cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆ R)) mS3 := by
              have h0 : ((cell64 (arr + BitVec.ofNat 64 (24 * i.toNat)) 0#64 ⋆
                  cell64 (arr + BitVec.ofNat 64 (24 * i.toNat) + 8#64) 0#64 ⋆
                  cell64 (arr + BitVec.ofNat 64 (24 * i.toNat) + 16#64) 0#64) ⋆
                  (remReg ⋆ FmpzPolyEmptySlotsAt arr i.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆
                   cell64 pPtr c0 ⋆ cell64 (pPtr + 8#64) l0 ⋆
                   cell64 (pPtr + 16#64) a0 ⋆ R)) mS3 := by
                rw [← bv24_mul_eq]; fperm hmS3
              rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
              exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨0#64, hma⟩, hmb⟩
            dsimp only [remReg] at hPackSlot; fperm hPackSlot
          · -- Loop exit: `i == allocT`
            intro hGe
            have hiEq : i.toNat = allocT.toNat := by
              have hnot : ¬ i.toNat < allocT.toNat := by c0_grind
              omega
            rw [hiEq, Nat.sub_self, region_zero] at hmL
            obtain ⟨hst0, hmE1⟩ := store_cell64 arr
              (by framecalc using hmL : (cell64 pPtr c0 ⋆ _) ml)
            let mE1 := storeMem ml i64 pPtr arr
            have hmE1' : (cell64 pPtr arr ⋆ cell64 (pPtr + 8#64) l0 ⋆ cell64 (pPtr + 16#64) a0 ⋆
                FmpzPolyEmptySlotsAt arr allocT.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mE1 := by
              fperm hmE1
            obtain ⟨hst1, hmE2⟩ := store_cell64 0#64
              (by framecalc using hmE1' : (cell64 (pPtr + 8#64) l0 ⋆ _) mE1)
            let mE2 := storeMem mE1 i64 (pPtr + 8#64) 0#64
            have hmE2' : (cell64 pPtr arr ⋆ cell64 (pPtr + 8#64) 0#64 ⋆ cell64 (pPtr + 16#64) a0 ⋆
                FmpzPolyEmptySlotsAt arr allocT.toNat ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mE2 := by
              fperm hmE2
            obtain ⟨hst2, hmE3⟩ := store_cell64 allocT
              (by framecalc using hmE2' : (cell64 (pPtr + 16#64) a0 ⋆ _) mE2)
            let mE3 := storeMem mE2 i64 (pPtr + 16#64) allocT
            refine ⟨hst0, hst1, hst2, ?_⟩
            apply (hQ 1#64 ar1 mE3 (Or.inr (Or.inl rfl)) (fun _ => rfl) hAr1Wf hAr1Ext).1 rfl
            have h0 : ((cell64 pPtr arr ⋆ cell64 (pPtr + 8#64) 0#64 ⋆ cell64 (pPtr + 16#64) allocT ⋆
                FmpzPolyEmptySlotsAt arr allocT.toNat) ⋆ (FlintArenaAt arenaPtr ar1 ⋆ R)) mE3 := by
              fperm hmE3
            rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
            have h1 : ((fun m0 => ∃ cPtr, (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) 0#64 ⋆
                cell64 (pPtr + 16#64) allocT ⋆ FmpzPolyEmptySlotsAt cPtr allocT.toNat) m0) ⋆
                (FlintArenaAt arenaPtr ar1 ⋆ R)) mE3 :=
              sep_iff.mpr ⟨ma, mb, hua, hda, ⟨arr, hma⟩, hmb⟩
            fperm h1
        · intro _ hJ
          wp_unfold
          apply hJ 0#64 m1
          refine ⟨Nat.zero_le _, ?_⟩
          simp only [BitVec.toNat_zero, FmpzPolyEmptySlotsAt, bv24_zero, Nat.sub_zero]
          fperm hm1

#assert_std3 brep_biv_init_wp

/-! ## 2. `brep_biv_normalise_wp` (`2`) -/

public theorem brep_biv_normalise_wp (Γ : Env)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec) :
    ∀ xs m Q X, brepBivNormaliseSpec xs m Q X → Func.wp Γ brep_biv_normalise.body xs m Q X := by
  dsimp [brep_biv_normalise]
  rintro ⟨pPtr, ⟨⟩⟩ m Q X ⟨st, F, R, hStWf, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mB, mR, huB, hdB, ⟨cPtr, alloc, hLe, h56, hB⟩, hmR⟩
  have hFlat : (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆
      FmpzPolyArrayAt st cPtr F ⋆
      FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mB, mR, huB, hdB, hB, hmR⟩; fperm h0
  have hAllNorm : ∀ c ∈ F, zPolyIsNormal c := by
    have hArr : (FmpzPolyArrayAt st cPtr F ⋆ (cell64 pPtr cPtr ⋆
        cell64 (pPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
        cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆
        FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆ R)) m := by
      fperm hFlat
    rcases sep_iff.mp hArr with ⟨mA, _, _, _, hA, _⟩
    have hRec : ∀ (p : BitVec 64) (L : BivZPoly) (m0 : Mem 64),
        FmpzPolyArrayAt st p L m0 → ∀ c ∈ L, zPolyIsNormal c := by
      intro p L; induction L generalizing p with
      | nil => intro _ _ _ hc; simp at hc
      | cons c cs ih =>
        intro m0 hm0 x hx
        rcases sep_iff.mp hm0 with ⟨m1, m2, _, _, h1, h2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h1.1
        · exact ih (p + 24#64) m2 h2 x hx'
    exact hRec cPtr F mA hA
  have hLdLen : loadVal m i64 (pPtr + 8#64) = some (BitVec.ofNat 64 F.length) :=
    loadVal_cell64 (by framecalc using hFlat)
  unfold Func.wp brep_biv_normalise_body
  wp_unfold
  refine ⟨BitVec.ofNat 64 F.length, hLdLen, ?_⟩
  apply wp_while_break_state
    (projBrk := fun (l : BitVec 64) => (l, ()))
    (BrkPost := fun l m' =>
      m = m' ∧ l.toNat ≤ F.length ∧
      (∀ i, l.toNat ≤ i → i < F.length → F.getD i [] = []) ∧
      (l.toNat = 0 ∨ F.getD (l.toNat - 1) [] ≠ []))
    (projLp := fun (l : BitVec 64) => (l, ()))
    (μ := fun (l : BitVec 64) => l.toNat)
    (Inv := fun l m' =>
      m = m' ∧ l.toNat ≤ F.length ∧
      (∀ i, l.toNat ≤ i → i < F.length → F.getD i [] = []))
  · -- After-loop (`p->len_t = l; return ()`)
    intro _ l m' ⟨rfl, hlLe, hDrop, hLast⟩
    wp_unfold
    obtain ⟨hst, hm1⟩ := store_cell64 l
      (by framecalc using hFlat : (cell64 (pPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆ _) m)
    let m1 := storeMem m i64 (pPtr + 8#64) l
    refine ⟨hst, ?_⟩
    have hNormEq : bivNormalise F = F.take l.toNat :=
      bivNormalise_of_take_zero hlLe hDrop hLast
    have hTakeLen : (bivNormalise F).length = l.toNat := by
      rw [hNormEq, List.length_take_of_le hlLe]
    have hlBv : BitVec.ofNat 64 (bivNormalise F).length = l := by
      rw [hTakeLen]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    apply hQ m1
    have hSplitArr : (FmpzPolyArrayAt st cPtr (F.take l.toNat) ⋆
        FmpzPolyArrayAt st (cPtr + BitVec.ofNat 64 (24 * l.toNat)) (F.drop l.toNat) ⋆
        FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆
        cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) l ⋆
        cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ R) m1 := by
      have h0 : (FmpzPolyArrayAt st cPtr F ⋆
          (FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆
           cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) l ⋆
           cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ R)) m1 := by
        fperm hm1
      have hTA := congrArg (FmpzPolyArrayAt st cPtr) (List.take_append_drop l.toNat F).symm
      rw [hTA, fmpzPolyArrayAt_append, List.length_take_of_le hlLe] at h0
      fperm h0
    have hDropSlots :
        (FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * l.toNat)) (F.length - l.toNat) ⋆
        FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆
        FmpzPolyArrayAt st cPtr (F.take l.toNat) ⋆ cell64 pPtr cPtr ⋆
        cell64 (pPtr + 8#64) l ⋆ cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ R) m1 := by
      have h1 : (FmpzPolyArrayAt st (cPtr + BitVec.ofNat 64 (24 * l.toNat)) (F.drop l.toNat) ⋆
          (FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆
           FmpzPolyArrayAt st cPtr (F.take l.toNat) ⋆ cell64 pPtr cPtr ⋆
           cell64 (pPtr + 8#64) l ⋆ cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ R)) m1 := by
        fperm hSplitArr
      have h2 := sep_mono (fun _ ha => fmpzPolyArrayAt_to_slotsAt ha) h1
      rw [List.length_drop] at h2
      fperm h2
    have hMergedSlots : (FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * l.toNat)) (alloc - l.toNat) ⋆
        FmpzPolyArrayAt st cPtr (F.take l.toNat) ⋆ cell64 pPtr cPtr ⋆
        cell64 (pPtr + 8#64) l ⋆ cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ R) m1 := by
      have hsum : (F.length - l.toNat) + (alloc - F.length) = alloc - l.toNat := by omega
      have hptr : cPtr + BitVec.ofNat 64 (24 * l.toNat) +
            BitVec.ofNat 64 (24 * (F.length - l.toNat)) =
          cPtr + BitVec.ofNat 64 (24 * F.length) := by
        rw [bv24_add, Nat.add_sub_cancel' hlLe]
      have h0 : ((FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * l.toNat)) (F.length - l.toNat) ⋆
          FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * l.toNat) +
            BitVec.ofNat 64 (24 * (F.length - l.toNat))) (alloc - F.length)) ⋆
          (FmpzPolyArrayAt st cPtr (F.take l.toNat) ⋆ cell64 pPtr cPtr ⋆
           cell64 (pPtr + 8#64) l ⋆ cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ R)) m1 := by
        rw [hptr]; fperm hDropSlots
      rw [← fmpzPolySlotsAt_add, hsum] at h0
      fperm h0
    have hPack : ((cell64 pPtr cPtr ⋆
        cell64 (pPtr + 8#64) (BitVec.ofNat 64 (bivNormalise F).length) ⋆
        cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆
        FmpzPolyArrayAt st cPtr (bivNormalise F) ⋆
        FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * (bivNormalise F).length))
          (alloc - (bivNormalise F).length)) ⋆ R) m1 := by
      rw [hlBv, hTakeLen, hNormEq]; fperm hMergedSlots
    rcases sep_iff.mp hPack with ⟨ma, mb, hua, hda, hma, hmb⟩
    exact sep_iff.mpr ⟨ma, mb, hua, hda,
      ⟨bivNormalise_isNormal hAllNorm, cPtr, alloc, by omega, h56, hma⟩, hmb⟩
  · -- Loop body (`while (l > 0)`)
    intro _ _ l m' hBrk hLp ⟨rfl, hlLe, hDrop⟩
    wp_unfold
    constructor
    · -- `l > 0`
      intro hGt0
      have hlPos : 0 < l.toNat := by c0_grind
      have hIdxLt : l.toNat - 1 < F.length := by omega
      have hLdC : loadVal m i64 pPtr = some cPtr := loadVal_cell64 (by framecalc using hFlat)
      refine ⟨cPtr, hLdC, ?_⟩
      have hOff : cPtr + (l - 1#64) * 24#64 = cPtr + BitVec.ofNat 64 (24 * (l.toNat - 1)) := by
        rw [bv24_mul_eq64]; congr 2; c0_grind
      have hSplitI : (FmpzPolyAt st (cPtr + (l - 1#64) * 24#64) (F[l.toNat - 1]'hIdxLt) ⋆
          (FmpzPolyArrayAt st cPtr (F.take (l.toNat - 1)) ⋆
           FmpzPolyArrayAt st (cPtr + BitVec.ofNat 64 (24 * ((l.toNat - 1) + 1)))
             (F.drop ((l.toNat - 1) + 1)) ⋆
           cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
           cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆
           FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length) ⋆ R)) m := by
        rw [hOff]
        have h0 : (FmpzPolyArrayAt st cPtr F ⋆
            (cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
             cell64 (pPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆
             FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length))
               (alloc - F.length) ⋆ R)) m := by
          fperm hFlat
        rw [fmpzPolyArrayAt_split_idx cPtr hIdxLt] at h0
        fperm h0
      apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
      refine ⟨st, F[l.toNat - 1]'hIdxLt, _, hStWf, hSplitI, ?_⟩
      wp_unfold
      by_cases hElem0 : F[l.toNat - 1]'hIdxLt = []
      · simp only [hElem0, ↓reduceIte]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hlSub : (l - 1#64).toNat = l.toNat - 1 := by c0_grind
        apply hLp (l - 1#64) m (by rw [hlSub]; omega)
        refine ⟨rfl, by rw [hlSub]; omega, fun i hi1 hi2 => ?_⟩
        by_cases heq : i = l.toNat - 1
        · subst heq; rw [list_getD_lt hIdxLt]; exact hElem0
        · exact hDrop i (by omega) hi2
      · simp only [hElem0, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        apply hBrk l m
        refine ⟨rfl, hlLe, hDrop, Or.inr ?_⟩
        rw [list_getD_lt hIdxLt]; exact hElem0
    · -- `l == 0` -> jump to break block
      intro hLe0
      have hl0 : l.toNat = 0 := by c0_grind
      exact hBrk l m ⟨rfl, hlLe, hDrop, Or.inl hl0⟩
  · -- Entry: jump to loop with `l = F.length`
    intro _ _ _ hLp
    wp_unfold
    have hLenToNat : (BitVec.ofNat 64 F.length).toNat = F.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hLp (BitVec.ofNat 64 F.length) m
      ⟨rfl, by omega, fun _ h1 h2 => by omega⟩

#assert_std3 brep_biv_normalise_wp

/-! ## 3. `brep_biv_set_wp` (`4`) -/

public theorem brep_biv_set_wp (Γ : Env)
    (hInit : Γ.Has "brep_biv_init" brepBivInitSpec)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) :
    ∀ xs m Q X, brepBivSetSpec xs m Q X → Func.wp Γ brep_biv_set.body xs m Q X := by
  dsimp [brep_biv_set]
  rintro ⟨arenaPtr, dstPtr, srcPtr, ⟨⟩⟩ m Q X ⟨st, ar, F, R, hStWf, hArWf, hm, hQ⟩
  have hmSrc : (BivPolyAt st srcPtr F ⋆
      (FlintArenaAt arenaPtr ar ⋆ BivPolyEmptySlot dstPtr ⋆ R)) m := by
    fperm hm
  rcases sep_iff.mp hmSrc with ⟨mS, mR0, huS, hdS, ⟨hFnorm, scPtr, sAlloc, hSLe, hS56, hSB⟩, hmR0⟩
  have hFlat0 : (cell64 srcPtr scPtr ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sAlloc) ⋆
      FmpzPolyArrayAt st scPtr F ⋆
      FmpzPolySlotsAt (scPtr + BitVec.ofNat 64 (24 * F.length)) (sAlloc - F.length) ⋆
      FlintArenaAt arenaPtr ar ⋆ BivPolyEmptySlot dstPtr ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mS, mR0, huS, hdS, hSB, hmR0⟩; fperm h0
  have hPackSrc : ∀ {m' : Mem 64} {R' : Mem 64 → Prop},
      (cell64 srcPtr scPtr ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sAlloc) ⋆
       FmpzPolyArrayAt st scPtr F ⋆
       FmpzPolySlotsAt (scPtr + BitVec.ofNat 64 (24 * F.length)) (sAlloc - F.length) ⋆ R') m' →
      (BivPolyAt st srcPtr F ⋆ R') m' := by
    intro m' R' hm'
    have h0 : ((cell64 srcPtr scPtr ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
        cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sAlloc) ⋆
        FmpzPolyArrayAt st scPtr F ⋆
        FmpzPolySlotsAt (scPtr + BitVec.ofNat 64 (24 * F.length))
          (sAlloc - F.length)) ⋆ R') m' := by
      fperm hm'
    rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
    exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hFnorm, scPtr, sAlloc, hSLe, hS56, hma⟩, hmb⟩
  have hFLenLt : F.length < 2 ^ 56 := by omega
  have hFLenToNat : (BitVec.ofNat 64 F.length).toNat = F.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLdLen : loadVal m i64 (srcPtr + 8#64) = some (BitVec.ofNat 64 F.length) :=
    loadVal_cell64 (by framecalc using hFlat0)
  unfold Func.wp brep_biv_set_body
  wp_unfold
  refine ⟨BitVec.ofNat 64 F.length, hLdLen, ?_⟩
  -- Call `brep_biv_init(arena, dst, l)`
  apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
  refine ⟨ar, BivPolyAt st srcPtr F ⋆ R, hArWf, by fperm hm, ?_⟩
  intro rcInit ar1 m1 hrcInit _ hAr1Wf hAr1Ext
  constructor
  · -- `brep_biv_init` succeeded (`rc = 1#64`)
    intro hOk hm1
    wp_unfold
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    have hm1Dst : ((fun m0 => ∃ dcPtr, (cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
        cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
        FmpzPolyEmptySlotsAt dcPtr (BitVec.ofNat 64 F.length).toNat) m0) ⋆
        (FlintArenaAt arenaPtr ar1 ⋆ BivPolyAt st srcPtr F ⋆ R)) m1 := by fperm hm1
    rcases sep_iff.mp hm1Dst with ⟨mD, mRest1, huD, hdD, ⟨dcPtr, hmD⟩, hmRest1⟩
    rw [hFLenToNat] at hmD
    have hm1Src : (BivPolyAt st srcPtr F ⋆ (FlintArenaAt arenaPtr ar1 ⋆
        cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
        cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
        FmpzPolyEmptySlotsAt dcPtr F.length ⋆ R)) m1 := by
      have h0 := sep_iff.mpr ⟨mD, mRest1, huD, hdD, hmD, hmRest1⟩; fperm h0
    rcases sep_iff.mp hm1Src with ⟨mS1, mR1, huS1, hdS1, ⟨_, sc1, sa1, hS1Le, hS156, hS1B⟩, hmR1⟩
    have hFlat1 : (FlintArenaAt arenaPtr ar1 ⋆
        cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
        cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
        FmpzPolyEmptySlotsAt dcPtr F.length ⋆
        cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
        cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆
        FmpzPolyArrayAt st sc1 F ⋆
        FmpzPolySlotsAt (sc1 + BitVec.ofNat 64 (24 * F.length)) (sa1 - F.length) ⋆ R) m1 := by
      have h0 := sep_iff.mpr ⟨mS1, mR1, huS1, hdS1, hS1B, hmR1⟩; fperm h0
    have hPackSrc1 : ∀ {m' : Mem 64} {R' : Mem 64 → Prop},
        (cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
         cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆
         FmpzPolyArrayAt st sc1 F ⋆
         FmpzPolySlotsAt (sc1 + BitVec.ofNat 64 (24 * F.length)) (sa1 - F.length) ⋆ R') m' →
        (BivPolyAt st srcPtr F ⋆ R') m' := by
      intro m' R' hm'
      have h0 : ((cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
          cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆
          FmpzPolyArrayAt st sc1 F ⋆
          FmpzPolySlotsAt (sc1 + BitVec.ofNat 64 (24 * F.length)) (sa1 - F.length)) ⋆ R') m' := by
        fperm hm'
      rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
      exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hFnorm, sc1, sa1, hS1Le, hS156, hma⟩, hmb⟩
    -- Loop `i = 0 .. F.length` copying `src->c[i]` into `dst->c[i]`
    apply wp_loop_vars1 (t1 := i64) (μ := fun (i : BitVec 64) => F.length - i.toNat)
      (Inv := fun (i : BitVec 64) ml =>
        i.toNat ≤ F.length ∧
        ∃ arCur : ArenaState, arCur.Wf ∧ ar.Extends arCur ∧
          (FlintArenaAt arenaPtr arCur ⋆
           FmpzPolyArrayAt st dcPtr (F.take i.toNat) ⋆
           FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * i.toNat)) (F.length - i.toNat) ⋆
           cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
           cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
           cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
           cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆
           FmpzPolyArrayAt st sc1 F ⋆
           FmpzPolySlotsAt (sc1 + BitVec.ofNat 64 (24 * F.length)) (sa1 - F.length) ⋆ R) ml)
    · intro _ i ml ih ⟨hiLe, arCur, hArCurWf, hArCurExt, hmL⟩
      wp_unfold
      constructor
      · -- `i < l`
        intro hLt
        have hiLt : i.toNat < F.length := by c0_grind
        have hLdDstC : loadVal ml i64 dstPtr = some dcPtr := loadVal_cell64 (by framecalc using hmL)
        have hLdSrcC : loadVal ml i64 srcPtr = some sc1 := loadVal_cell64 (by framecalc using hmL)
        refine ⟨dcPtr, hLdDstC, sc1, hLdSrcC, ?_⟩
        -- Split `FmpzPolyEmptySlotsAt (dcPtr + 24*i) (F.length - i)` and `FmpzPolyArrayAt st sc1 F`
        have hRemEq : F.length - i.toNat = (F.length - (i.toNat + 1)) + 1 := by omega
        let dstTail := FmpzPolyEmptySlotsAt
          (dcPtr + BitVec.ofNat 64 (24 * (i.toNat + 1))) (F.length - (i.toNat + 1))
        let srcTail := FmpzPolySlotsAt (sc1 + BitVec.ofNat 64 (24 * F.length)) (sa1 - F.length)
        have hmSplit : (FmpzPolyEmptySlot (dcPtr + BitVec.ofNat 64 (24 * i.toNat)) ⋆
            (FmpzPolyAt st (sc1 + BitVec.ofNat 64 (24 * i.toNat)) (F[i.toNat]'hiLt) ⋆
             FlintArenaAt arenaPtr arCur ⋆ FmpzPolyArrayAt st dcPtr (F.take i.toNat) ⋆ dstTail ⋆
             cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
             cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
             cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
             cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆
             FmpzPolyArrayAt st sc1 (F.take i.toNat) ⋆
             FmpzPolyArrayAt st (sc1 + BitVec.ofNat 64 (24 * (i.toNat + 1)))
               (F.drop (i.toNat + 1)) ⋆ srcTail ⋆ R)) ml := by
          have h0 : (FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * i.toNat))
              (F.length - i.toNat) ⋆ FmpzPolyArrayAt st sc1 F ⋆
              (FlintArenaAt arenaPtr arCur ⋆ FmpzPolyArrayAt st dcPtr (F.take i.toNat) ⋆
               cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
               cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
               cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
               cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆ srcTail ⋆ R)) ml := by
            dsimp only [srcTail]; fperm hmL
          rw [hRemEq, fmpzPolyEmptySlotsAt_succ, bv24_step,
            fmpzPolyArrayAt_split_idx sc1 hiLt] at h0
          dsimp only [dstTail]; fperm h0
        obtain ⟨dSlot, hmDom⟩ := fmpzPolyEmptySlot_to_withDom_slotCap0 hmSplit
        obtain ⟨hNePtr, hmPre⟩ := fmpzPolyUnaryPre_disjoint (by fperm hmDom :
          (WithDom (FmpzPolySlotCap (dcPtr + BitVec.ofNat 64 (24 * i.toNat)) 0) dSlot ⋆
           FmpzPolyAt st (sc1 + BitVec.ofNat 64 (24 * i.toNat)) (F[i.toNat]'hiLt) ⋆
           (FlintArenaAt arenaPtr arCur ⋆ FmpzPolyArrayAt st dcPtr (F.take i.toNat) ⋆ dstTail ⋆
            cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
            cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
            cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
            cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆
            FmpzPolyArrayAt st sc1 (F.take i.toNat) ⋆
            FmpzPolyArrayAt st (sc1 + BitVec.ofNat 64 (24 * (i.toNat + 1)))
              (F.drop (i.toNat + 1)) ⋆ srcTail ⋆ R)) ml)
        apply wp_call_of_spec; apply hPolySet; dsimp only [vals, Arg.val]
        rw [bv24_mul_eq]
        refine ⟨st, arCur, F[i.toNat]'hiLt, 0, dSlot,
          FmpzPolyArrayAt st dcPtr (F.take i.toNat) ⋆ dstTail ⋆
          cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
          cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
          cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
          cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆
          FmpzPolyArrayAt st sc1 (F.take i.toNat) ⋆
          FmpzPolyArrayAt st (sc1 + BitVec.ofNat 64 (24 * (i.toNat + 1)))
            (F.drop (i.toNat + 1)) ⋆ srcTail ⋆ R,
          hStWf, hArCurWf, by fperm hmPre, ?_⟩
        intro rcS arNxt alNxt dNxt m2 _ hArNxtWf hArStep _ _
        have hArTot := ArenaState.Extends.trans hArCurExt hArStep
        constructor
        · -- `fmpz_poly_set` succeeded (`rcS = 1#64`)
          intro _ hm2
          wp_unfold
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hm2Post := fmpzPolyUnaryPost_disjoint (m := m2) hNePtr (by framecalc using hm2)
          have hm2At := withDom_atCap_to_at (m := m2) (by framecalc using hm2Post)
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by c0_grind
          apply ih (i + 1#64) m2 (by rw [hi1]; omega)
          refine ⟨by rw [hi1]; omega, arNxt, hArNxtWf, hArTot, ?_⟩
          rw [hi1, List.take_succ_eq_append_getElem hiLt, fmpzPolyArrayAt_snoc,
            List.length_take_of_le (by omega)]
          have hReSrc : (FmpzPolyArrayAt st sc1 F ⋆
              (FlintArenaAt arenaPtr arNxt ⋆ FmpzPolyArrayAt st dcPtr (F.take i.toNat) ⋆
               FmpzPolyAt st (dcPtr + BitVec.ofNat 64 (24 * i.toNat)) (F[i.toNat]'hiLt) ⋆
               dstTail ⋆ cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
               cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
               cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
               cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆ srcTail ⋆ R)) m2 := by
            rw [fmpzPolyArrayAt_split_idx sc1 hiLt]; fperm hm2At
          dsimp only [dstTail, srcTail] at hReSrc; fperm hReSrc
        · -- `fmpz_poly_set` failed -> retire dst's backing array into arena, return 0
          intro _ hm2
          wp_unfold
          refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hm2Fail := fmpzPolyUnaryFail_disjoint (m := m2) hNePtr (by framecalc using hm2)
          have hReSrc : (FlintArenaAt arenaPtr arNxt ⋆
              (WithDom (FmpzPolySlotCap (dcPtr + BitVec.ofNat 64 (24 * i.toNat)) alNxt) dNxt ⋆
               FmpzPolyArrayAt st dcPtr (F.take i.toNat) ⋆ dstTail) ⋆
              (cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
               cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
               cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
               cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆
               FmpzPolyArrayAt st sc1 F ⋆ srcTail ⋆ R)) m2 := by
            rw [fmpzPolyArrayAt_split_idx sc1 hiLt]; fperm hm2Fail
          obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := arena_retire_pred hArNxtWf hReSrc
          have hArFin := ArenaState.Extends.trans hArTot hArRetStep
          have hDstEm := bivPolyEmptySlot_pack (by framecalc using hmRet :
            (cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) 0#64 ⋆
             cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆ _) m2)
          have hSrcBack := hPackSrc1 (m' := m2) (by framecalc using hDstEm)
          exact (hQ 0#64 arRet m2 (Or.inl rfl) hArRetWf hArFin).2 rfl (by fperm hSrcBack)
      · -- Loop exit: `i == l` -> store `dst->len_t = l; return 1`
        intro hGe
        have hiEq : i.toNat = F.length := by
          have hnot : ¬ i.toNat < F.length := by c0_grind
          omega
        rw [hiEq, List.take_of_length_le (Nat.le_refl _), Nat.sub_self, FmpzPolyEmptySlotsAt] at hmL
        obtain ⟨hst, hmFin⟩ := store_cell64 (BitVec.ofNat 64 F.length)
          (by framecalc using hmL : (cell64 (dstPtr + 8#64) 0#64 ⋆ _) ml)
        let mFin := storeMem ml i64 (dstPtr + 8#64) (BitVec.ofNat 64 F.length)
        refine ⟨hst, ?_⟩
        have hDstPack : (BivPolyAt st dstPtr F ⋆
            (FlintArenaAt arenaPtr arCur ⋆
             cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
             cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆ FmpzPolyArrayAt st sc1 F ⋆
             FmpzPolySlotsAt (sc1 + BitVec.ofNat 64 (24 * F.length))
               (sa1 - F.length) ⋆ R)) mFin := by
          have h0 : ((cell64 dstPtr dcPtr ⋆ cell64 (dstPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
              cell64 (dstPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
              FmpzPolyArrayAt st dcPtr F ⋆
              FmpzPolySlotsAt (dcPtr + BitVec.ofNat 64 (24 * F.length)) (F.length - F.length)) ⋆
              (FlintArenaAt arenaPtr arCur ⋆
               cell64 srcPtr sc1 ⋆ cell64 (srcPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
               cell64 (srcPtr + 16#64) (BitVec.ofNat 64 sa1) ⋆ FmpzPolyArrayAt st sc1 F ⋆
               FmpzPolySlotsAt (sc1 + BitVec.ofNat 64 (24 * F.length))
                 (sa1 - F.length) ⋆ R)) mFin := by
            rw [Nat.sub_self, FmpzPolySlotsAt]; fperm hmFin
          rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
          exact sep_iff.mpr
            ⟨ma, mb, hua, hda, ⟨hFnorm, dcPtr, F.length, Nat.le_refl _, hFLenLt, hma⟩, hmb⟩
        have hSrcBack := hPackSrc1 (m' := mFin) (by framecalc using hDstPack)
        exact (hQ 1#64 arCur mFin (Or.inr rfl) hArCurWf hArCurExt).1 rfl (by fperm hSrcBack)
    · intro _ hJ
      wp_unfold
      apply hJ 0#64 m1
      refine ⟨Nat.zero_le _, ar1, hAr1Wf, hAr1Ext, ?_⟩
      simp only [BitVec.toNat_zero, List.take_zero, FmpzPolyArrayAt, bv24_zero, Nat.sub_zero]
      fperm hFlat1
  · -- `brep_biv_init` failed (`rcInit ≠ 1#64`) -> return 0
    intro hNe1 hm1
    wp_unfold
    refine ⟨fun _ => ?_, fun h => absurd h hNe1⟩
    exact (hQ 0#64 ar1 m1 (Or.inl rfl) hAr1Wf hAr1Ext).2 rfl (by fperm hm1)

#assert_std3 brep_biv_set_wp

/-! ## 4. `brep_biv_content_s_wp` (`5`) -/

private theorem biv_region24_zero_init {tmp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region tmp 24 ⋆ R) m) :
    storeOk m i64 tmp ∧
    storeOk (storeMem m i64 tmp 0#64) i64 (tmp + 8#64) ∧
    storeOk (storeMem (storeMem m i64 tmp 0#64) i64 (tmp + 8#64) 0#64) i64 (tmp + 16#64) ∧
    (FmpzPolySlot tmp ⋆ R)
      (storeMem (storeMem (storeMem m i64 tmp 0#64) i64 (tmp + 8#64) 0#64)
        i64 (tmp + 16#64) 0#64) := by
  rcases sep_iff.mp hm with ⟨mT, mR, huT, hdT, hRegT, hmR⟩
  obtain ⟨w0, w1, w2, hTCells⟩ := region24_to_cells hRegT
  have hFlat : (cell64 tmp w0 ⋆ cell64 (tmp + 8#64) w1 ⋆ cell64 (tmp + 16#64) w2 ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mT, mR, huT, hdT, hTCells, hmR⟩; fperm h0
  obtain ⟨hst0, hm1⟩ := store_cell64 0#64 (by framecalc using hFlat : (cell64 tmp w0 ⋆ _) m)
  obtain ⟨hst1, hm2⟩ := store_cell64 0#64 (by
    framecalc using hm1 : (cell64 (tmp + 8#64) w1 ⋆ _) (storeMem m i64 tmp 0#64))
  obtain ⟨hst2, hm3⟩ := store_cell64 0#64 (by
    framecalc using hm2 :
      (cell64 (tmp + 16#64) w2 ⋆ _) (storeMem (storeMem m i64 tmp 0#64) i64 (tmp + 8#64) 0#64))
  refine ⟨hst0, hst1, hst2, ?_⟩
  have h0 : ((cell64 tmp 0#64 ⋆ cell64 (tmp + 8#64) 0#64 ⋆ cell64 (tmp + 16#64) 0#64) ⋆ R)
      (storeMem (storeMem (storeMem m i64 tmp 0#64) i64 (tmp + 8#64) 0#64)
        i64 (tmp + 16#64) 0#64) := by fperm hm3
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact fmpzPolyEmptySlot_to_slot_sep (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨0#64, hma⟩, hmb⟩)

private theorem biv_pack_split_idx {st : PoolState} {fPtr fcL : BitVec 64} {F : BivZPoly}
    {faL i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hFnorm : bivIsNormal F) (hLe : F.length ≤ faL) (h56 : faL < 2 ^ 56) (hi : i < F.length)
    (hm : (cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆
      FmpzPolyArrayAt st fcL (F.take i) ⋆
      FmpzPolyAt st (fcL + BitVec.ofNat 64 (24 * i)) (F[i]'hi) ⋆
      FmpzPolyArrayAt st (fcL + BitVec.ofNat 64 (24 * (i + 1))) (F.drop (i + 1)) ⋆
      FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆ R) m) :
    (BivPolyAt st fPtr F ⋆ R) m := by
  have h0 : ((cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆ FmpzPolyArrayAt st fcL F ⋆
      FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length)) ⋆ R) m := by
    rw [fmpzPolyArrayAt_split_idx fcL hi]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hFnorm, fcL, faL, hLe, h56, hma⟩, hmb⟩

private theorem biv_fmpzPolyAt_one_of_len1_biOne {st : PoolState} {CM : FmpzPoly}
    {cmHs cmTail : List (BitVec 64)} (hLen1 : CM.length = 1) (hcmLen : cmHs.length = CM.length)
    (hcmDen : BigIntListDenotes st cmHs CM) (h0Lt : 0 < (cmHs ++ cmTail).length)
    (hIsOne : (cmHs ++ cmTail)[0]'h0Lt = 3#64) : CM = zPolyOne := by
  cases hCMc : CM with
  | nil => rw [hCMc] at hLen1; simp at hLen1
  | cons c0 rest =>
    cases rest with
    | cons _ _ => rw [hCMc] at hLen1; simp at hLen1
    | nil =>
      cases hHsc : cmHs with
      | nil => rw [hHsc, hCMc] at hcmLen; simp at hcmLen
      | cons h0 hs' =>
        have h0Eq : (cmHs ++ cmTail)[0]'h0Lt = h0 := by simp [hHsc]
        rw [h0Eq] at hIsOne
        rw [hHsc, hCMc, hIsOne] at hcmDen
        have hc0 : c0 = 1 := biDenotes_eq_biOne_val hcmDen.1
        rw [hc0]; rfl

private theorem biv_gcd_ne_nil_of_ne {G C B : FmpzPoly}
    (hIsGcd : zPolyIsGcd G C B) (hCn : zPolyIsNormal C) (hC0 : C ≠ []) : G ≠ [] := by
  intro hG0; subst hG0
  rcases hIsGcd with ⟨_, _, ⟨qa, hqa⟩, _, _⟩
  have hzm : zPolyMul qa [] = [] := by
    rw [zPolyMul_comm]; simp [zPolyMul, zPolyMulRaw, zPolyNormalise]
  rw [hzm, ← hCn] at hqa; exact hC0 hqa

private theorem biv_arrayAt_all_normal {st : PoolState} :
    ∀ {p : BitVec 64} {L : BivZPoly} {m : Mem 64},
      FmpzPolyArrayAt st p L m → ∀ c ∈ L, zPolyIsNormal c
  | _, [], _, _, _, hc => absurd hc (by simp)
  | _, _ :: _, _, hm, _, hc => by
    rcases sep_iff.mp hm with ⟨_, _, _, _, h1, h2⟩
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact h1.1
    · exact biv_arrayAt_all_normal h2 _ hmem

private theorem biv_bivPolyAt_nil_of_init0 {st : PoolState} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((fun m0 => ∃ cPtr, (cell64 p cPtr ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (0 : BitVec 64) ⋆
      FmpzPolyEmptySlotsAt cPtr (0 : BitVec 64).toNat) m0) ⋆ R) m) :
    (BivPolyAt st p [] ⋆ R) m := by
  have h0bv : (0 : BitVec 64) = 0#64 := rfl
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  simp only [h0bv, h0n] at hm
  rcases sep_iff.mp hm with ⟨ma, mb, hua, hda, ⟨cP, hma⟩, hmb⟩
  refine sep_iff.mpr ⟨ma, mb, hua, hda, ⟨bivIsNormal_nil, cP, 0, Nat.le_refl _, by decide, ?_⟩,
    hmb⟩
  simp only [List.length_nil, Nat.sub_self, FmpzPolyArrayAt, FmpzPolySlotsAt,
    FmpzPolyEmptySlotsAt] at hma ⊢
  fperm hma

private theorem biv_prim_normalise_idemp {F PAcc : BivZPoly} {C : FmpzPoly}
    (hFnorm : bivIsNormal F) (hFne : F ≠ []) (hAllNorm : ∀ c ∈ PAcc, zPolyIsNormal c)
    (hLen : PAcc.length = F.length)
    (hMul : ∀ (k : Nat) (hk1 : k < PAcc.length) (hk2 : k < F.length),
      zPolyMul (PAcc[k]'hk1) C = F[k]'hk2) :
    bivNormalise PAcc = PAcc := by
  apply bivNormalise_idemp_of_isNormal
  apply bivIsNormal_of_take_last hAllNorm
  right; intro hLast0
  have hFpos : 0 < F.length := by
    cases F with | nil => exact absurd rfl hFne | cons _ _ => simp
  have hP0 : PAcc[PAcc.length - 1]'(by omega) = [] := by
    rwa [list_getD_lt (by omega)] at hLast0
  have hM := hMul (PAcc.length - 1) (by omega) (by omega)
  rw [hP0] at hM
  have hzm : zPolyMul [] C = [] := by simp [zPolyMul, zPolyMulRaw, zPolyNormalise]
  have hFLast := bivIsNormal_last_ne_nil hFnorm hFne
  rw [list_getD_lt (by omega)] at hFLast
  have hIdx : PAcc.length - 1 = F.length - 1 := by omega
  have hEq : F[PAcc.length - 1]'(by omega) = F[F.length - 1]'(by omega) := by congr 1
  exact hFLast (hEq.symm.trans (hM.symm.trans hzm))

public theorem brep_biv_content_s_wp (Γ : Env)
    (hZero : Γ.Has "fmpz_poly_zero" fmpzPolyZeroSpec)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hPolySet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdSpec) :
    ∀ xs m Q X, brepBivContentSSpec xs m Q X → Func.wp Γ brep_biv_content_s.body xs m Q X := by
  dsimp [brep_biv_content_s]
  rintro ⟨ctxPtr, contPtr, fPtr, ⟨⟩⟩ m Q X ⟨st, ar, F, R, hStWf, hArWf, hm, hQ⟩
  have hmF : (BivPolyAt st fPtr F ⋆
      (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot contPtr ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmF with ⟨mF, mR0, huF, hdF, ⟨hFnorm, fcPtr, fAlloc, hFLe, hF56, hFB⟩, hmR0⟩
  have hFlat0 : (cell64 fPtr fcPtr ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 fAlloc) ⋆ FmpzPolyArrayAt st fcPtr F ⋆
      FmpzPolySlotsAt (fcPtr + BitVec.ofNat 64 (24 * F.length)) (fAlloc - F.length) ⋆
      FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot contPtr ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mF, mR0, huF, hdF, hFB, hmR0⟩; fperm h0
  have hFLenLt : F.length < 2 ^ 56 := by omega
  unfold Func.wp brep_biv_content_s_body
  wp_unfold
  refine ⟨BitVec.ofNat 64 F.length, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
  have hmSlot0 := fmpzPolyEmptySlot_to_slot_sep (by
    fperm hm : (FmpzPolyEmptySlot contPtr ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆
      BivPolyAt st fPtr F ⋆ R)) m)
  apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
  refine ⟨st, FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyAt st fPtr F ⋆ R, hStWf, hmSlot0, ?_⟩
  intro m1 hm1; wp_unfold
  by_cases hFnil : F = []
  · subst hFnil
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    exact (hQ 1#64 st ar zPolyZero m1 (Or.inr rfl) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar)).1 rfl bivIsContentS_nil
      (fun _ hc => absurd hc (by simp)) (by fperm hm1)
  · have hFLenNe0 : BitVec.ofNat 64 F.length ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      exact hFnil (List.eq_nil_of_length_eq_zero h1)
    refine ⟨fun h => absurd h hFLenNe0, fun _ => ?_⟩
    obtain ⟨poolPtr, arenaPtr, hm1Ctx⟩ := flintPolyCtx_unpack (by
      fperm hm1 : (FlintPolyCtxAt ctxPtr st ar ⋆
        (FmpzPolyAt st contPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ R)) m1)
    refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hm1Ctx), ?_⟩
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
    refine ⟨ar, cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FmpzPolyAt st contPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ R, hArWf, by fperm hm1Ctx, ?_⟩
    dsimp only; intro tmp m2 hRes
    have hal24 :
        (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
        24 := rfl
    rw [hal24] at hRes
    rcases hRes with ⟨rfl, hm2⟩ | ⟨_, hTmpNe, _, hAr1Wf, hAr1Ext, hm2⟩
    · wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      have hPack := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m2)
        (by framecalc using hm2)
      have hContSl := fmpzPolyAt_to_slot_sep
        (by framecalc using hPack : (FmpzPolyAt st contPtr zPolyZero ⋆ _) m2)
      exact (hQ 0#64 st ar zPolyZero m2 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
        hArWf (ArenaState.Extends.refl ar)).2 rfl (by fperm hContSl)
    · let ar1 := ar.bump 24
      wp_unfold; refine ⟨fun h => absurd h hTmpNe, fun _ => ?_⟩
      obtain ⟨hst0, hst1, hst2, hmTmpSl0⟩ := biv_region24_zero_init (by
        fperm hm2 : (region tmp 24 ⋆ (FlintArenaAt arenaPtr ar1 ⋆ cell64 ctxPtr poolPtr ⋆
          cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          FmpzPolyAt st contPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ R)) m2)
      let mT3 := storeMem (storeMem (storeMem m2 i64 tmp 0#64) i64 (tmp + 8#64) 0#64)
        i64 (tmp + 16#64) 0#64
      refine ⟨hst0, hst1, hst2, ?_⟩
      have hmTmpSl0' : (FmpzPolySlot tmp ⋆ (FlintArenaAt arenaPtr ar1 ⋆ cell64 ctxPtr poolPtr ⋆
          cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          FmpzPolyAt st contPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ R)) mT3 := hmTmpSl0
      have hmTmpSl := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := mT3)
        (by framecalc using hmTmpSl0')
      apply wp_loop_vars1 (t1 := i64) (μ := fun (i : BitVec 64) => F.length - i.toNat)
        (Inv := fun (i : BitVec 64) ml =>
          i.toNat ≤ F.length ∧
          ∃ (stCur : PoolState) (arCur : ArenaState) (C : FmpzPoly),
            stCur.Wf ∧ st.Extends stCur ∧ arCur.Wf ∧ ar.Extends arCur ∧
            (C = [] → ∀ k < i.toNat, F.getD k [] = []) ∧
            (∀ k < i.toNat, zPolyDivides C (F.getD k [])) ∧
            (∀ d : FmpzPoly, (∀ k < i.toNat, zPolyDivides d (F.getD k [])) → zPolyDivides d C) ∧
            (FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot tmp ⋆
             FmpzPolyAt stCur contPtr C ⋆ BivPolyAt stCur fPtr F ⋆ R) ml)
      · intro _ i ml ih ⟨hiLe, stCur, arCur, C, hStCurWf, hStCurExt, hArCurWf, hArCurExt,
          hCnil, hCdvd, hCmax, hmL⟩
        have hRetOom : ∀ {stO : PoolState} {arO : ArenaState} {mO : Mem 64},
            stO.Wf → st.Extends stO → arO.Wf → ar.Extends arO →
            (FlintPolyCtxAt ctxPtr stO arO ⋆ FmpzPolySlot tmp ⋆
             FmpzPolySlot contPtr ⋆ BivPolyAt stO fPtr F ⋆ R) mO → Q (0#64, ()) mO := by
          intro stO arO mO hSw hSe hAw hAe hmO
          obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hAw
            (by framecalc using hmO : (FlintPolyCtxAt ctxPtr stO arO ⋆ FmpzPolySlot tmp ⋆ _) mO)
          exact (hQ 0#64 stO arRet [] mO (Or.inl rfl) hSw hSe hArRetWf
            (ArenaState.Extends.trans hAe hArRetStep)).2 rfl (by fperm hmRet)
        have hRetOk : ∀ {stO : PoolState} {arO : ArenaState} {CO : FmpzPoly} {mO : Mem 64},
            stO.Wf → st.Extends stO → arO.Wf → ar.Extends arO → bivIsContentS F CO →
            (FlintPolyCtxAt ctxPtr stO arO ⋆ FmpzPolySlot tmp ⋆
             FmpzPolyAt stO contPtr CO ⋆ BivPolyAt stO fPtr F ⋆ R) mO → Q (1#64, ()) mO := by
          intro stO arO CO mO hSw hSe hAw hAe hCont hmO
          obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hAw
            (by framecalc using hmO : (FlintPolyCtxAt ctxPtr stO arO ⋆ FmpzPolySlot tmp ⋆ _) mO)
          exact (hQ 1#64 stO arRet CO mO (Or.inr rfl) hSw hSe hArRetWf
            (ArenaState.Extends.trans hAe hArRetStep)).1 rfl hCont
            (fun c hc s h0 => zPolyDivides_root (hCont.2.2.1 c hc) s h0) (by fperm hmRet)
        wp_unfold; constructor
        · intro hLt
          have hiLt : i.toNat < F.length := by c0_grind
          apply wp_join0
            (P := fun mJ =>
              ∃ (stJ : PoolState) (arJ : ArenaState) (CJ : FmpzPoly),
                stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar.Extends arJ ∧
                (CJ = [] → ∀ k < i.toNat + 1, F.getD k [] = []) ∧
                (∀ k < i.toNat + 1, zPolyDivides CJ (F.getD k [])) ∧
                (∀ d : FmpzPoly,
                  (∀ k < i.toNat + 1, zPolyDivides d (F.getD k [])) → zPolyDivides d CJ) ∧
                (FlintPolyCtxAt ctxPtr stJ arJ ⋆ FmpzPolySlot tmp ⋆
                 FmpzPolyAt stJ contPtr CJ ⋆ BivPolyAt stJ fPtr F ⋆ R) mJ)
          · intro _ mJ ⟨stJ, arJ, CJ, hStJWf, hStJExt, hArJWf, hArJExt, hCJnil, hCJdvd,
              hCJmax, hmJ⟩
            wp_unfold
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := by c0_grind
            apply ih (i + 1#64) mJ (by rw [hi1]; omega)
            exact ⟨by rw [hi1]; omega, stJ, arJ, CJ, hStJWf, hStJExt, hArJWf, hArJExt,
              by rw [hi1]; exact hCJnil, by rw [hi1]; exact hCJdvd, by rw [hi1]; exact hCJmax, hmJ⟩
          · intro _ hOuterJ; wp_unfold
            have hmLF : (BivPolyAt stCur fPtr F ⋆ (FlintPolyCtxAt ctxPtr stCur arCur ⋆
                FmpzPolySlot tmp ⋆ FmpzPolyAt stCur contPtr C ⋆ R)) ml := by fperm hmL
            rcases sep_iff.mp hmLF with
              ⟨mFL, mRL, huFL, hdFL, ⟨_, fcL, faL, hFLLe, hFL56, hFLB⟩, hmRL⟩
            have hFlatL : (cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆ FmpzPolyArrayAt stCur fcL F ⋆
                FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
                FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot tmp ⋆
                FmpzPolyAt stCur contPtr C ⋆ R) ml := by
              have h0 := sep_iff.mpr ⟨mFL, mRL, huFL, hdFL, hFLB, hmRL⟩; fperm h0
            refine ⟨fcL, loadVal_cell64 (by framecalc using hFlatL), ?_⟩
            let fDrop := FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (i.toNat + 1)))
              (F.drop (i.toNat + 1))
            have hmSplitF : (FmpzPolyAt stCur (fcL + i * (24 : BitVec 64)) (F[i.toNat]'hiLt) ⋆
                (FmpzPolyArrayAt stCur fcL (F.take i.toNat) ⋆ fDrop ⋆
                 cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                 cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆
                 FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
                 FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot tmp ⋆
                 FmpzPolyAt stCur contPtr C ⋆ R)) ml := by
              rw [bv24_mul_eq]; have h0 := hFlatL
              rw [fmpzPolyArrayAt_split_idx fcL hiLt] at h0; dsimp only [fDrop]; fperm h0
            apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
            refine ⟨stCur, F[i.toNat]'hiLt, _, hStCurWf, hmSplitF, ?_⟩
            wp_unfold
            by_cases hFi0 : F[i.toNat]'hiLt = []
            · simp only [hFi0, ↓reduceIte]
              refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              apply hOuterJ ml
              refine ⟨stCur, arCur, C, hStCurWf, hStCurExt, hArCurWf, hArCurExt, ?_, ?_, ?_, hmL⟩
              · intro hC0 k hk
                by_cases hki : k < i.toNat
                · exact hCnil hC0 k hki
                · have hkeq : k = i.toNat := by omega
                  subst hkeq; rw [list_getD_lt hiLt]; exact hFi0
              · intro k hk
                by_cases hki : k < i.toNat
                · exact hCdvd k hki
                · have hkeq : k = i.toNat := by omega
                  subst hkeq; rw [list_getD_lt hiLt, hFi0]; exact zPolyDivides_zero C
              · exact fun d hd => hCmax d (fun k hk => hd k (by omega))
            · simp only [hFi0, ↓reduceIte]
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              apply wp_join0
                (P := fun mMid =>
                  ∃ (stM : PoolState) (arM : ArenaState) (CM : FmpzPoly),
                    stM.Wf ∧ st.Extends stM ∧ arM.Wf ∧ ar.Extends arM ∧ CM ≠ [] ∧
                    (∀ k < i.toNat + 1, zPolyDivides CM (F.getD k [])) ∧
                    (∀ d : FmpzPoly,
                      (∀ k < i.toNat + 1, zPolyDivides d (F.getD k [])) → zPolyDivides d CM) ∧
                    (FlintPolyCtxAt ctxPtr stM arM ⋆ FmpzPolySlot tmp ⋆
                     FmpzPolyAt stM contPtr CM ⋆ BivPolyAt stM fPtr F ⋆ R) mMid)
              · intro _ mMid ⟨stM, arM, CM, hStMWf, hStMExt, hArMWf, hArMExt, hCMne, hCMdvd,
                  hCMmax, hmMid⟩
                have hmContUnp : (FmpzPolyAt stM contPtr CM ⋆ (FlintPolyCtxAt ctxPtr stM arM ⋆
                    FmpzPolySlot tmp ⋆ BivPolyAt stM fPtr F ⋆ R)) mMid := by fperm hmMid
                rcases sep_iff.mp hmContUnp with ⟨mCM, mRM, huCM, hdCM,
                  ⟨_, cmPtr, cmHs, cmTail, hcmLen, hcmAlloc, hcmDen, hcmMem⟩, hmRM⟩
                have hFlatM : (cell64 contPtr cmPtr ⋆
                    cell64 (contPtr + 8#64) (BitVec.ofNat 64 CM.length) ⋆
                    cell64 (contPtr + 16#64) (BitVec.ofNat 64 (cmHs.length + cmTail.length)) ⋆
                    array64 cmPtr (cmHs ++ cmTail) ⋆ FlintPolyCtxAt ctxPtr stM arM ⋆
                    FmpzPolySlot tmp ⋆ BivPolyAt stM fPtr F ⋆ R) mMid := by
                  have h0 := sep_iff.mpr ⟨mCM, mRM, huCM, hdCM, hcmMem, hmRM⟩; fperm h0
                wp_unfold
                refine ⟨BitVec.ofNat 64 CM.length, loadVal_cell64 (by framecalc using hFlatM), ?_⟩
                constructor
                · intro hLenEq1
                  have hCMlen1 : CM.length = 1 := by
                    have h1 := congrArg BitVec.toNat hLenEq1
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
                  have h0Lt : 0 < (cmHs ++ cmTail).length := by simp; omega
                  have hLdCm0 : loadVal mMid i64
                      (cmPtr + BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64)) =
                      some ((cmHs ++ cmTail)[0]'h0Lt) := by
                    simpa using loadVal_array64 h0Lt
                      (by framecalc using hFlatM : (array64 cmPtr (cmHs ++ cmTail) ⋆ _) mMid)
                  refine ⟨cmPtr, loadVal_cell64 (by framecalc using hFlatM),
                    (cmHs ++ cmTail)[0]'h0Lt, hLdCm0, ?_⟩
                  constructor
                  · intro hIsOne
                    have hCM1 : CM = zPolyOne := biv_fmpzPolyAt_one_of_len1_biOne hCMlen1 hcmLen
                      hcmDen h0Lt hIsOne
                    apply hRetOk hStMWf hStMExt hArMWf hArMExt _ hmMid
                    exact hCM1 ▸ bivIsContentS_one_of_prefix (k := i.toNat + 1) hFnil (by omega)
                      (by rw [← hCM1]; exact hCMmax)
                  · intro _
                    exact hOuterJ mMid ⟨stM, arM, CM, hStMWf, hStMExt, hArMWf, hArMExt,
                      fun h0 => absurd h0 hCMne, hCMdvd, hCMmax, hmMid⟩
                · intro _
                  exact hOuterJ mMid ⟨stM, arM, CM, hStMWf, hStMExt, hArMWf, hArMExt,
                    fun h0 => absurd h0 hCMne, hCMdvd, hCMmax, hmMid⟩
              · intro _ hInnerJ; wp_unfold
                apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
                refine ⟨stCur, C, FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot tmp ⋆
                  BivPolyAt stCur fPtr F ⋆ R, hStCurWf, by fperm hmL, ?_⟩
                wp_unfold
                by_cases hC0 : C = []
                · simp only [hC0, ↓reduceIte]
                  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                  obtain ⟨poolL, arenaL, hmCtxL⟩ := flintPolyCtx_unpack
                    (by framecalc using hFlatL : (FlintPolyCtxAt ctxPtr stCur arCur ⋆ _) ml)
                  refine ⟨arenaL, loadVal_cell64 (by framecalc using hmCtxL),
                    fcL, loadVal_cell64 (by framecalc using hmCtxL), ?_⟩
                  obtain ⟨alC, dC, hmCDom⟩ := fmpzPolyAt_to_withDom_slotCap
                    (by framecalc using hmCtxL : (FmpzPolyAt stCur contPtr C ⋆ _) ml)
                  have hmSplit2 : (WithDom (FmpzPolySlotCap contPtr alC) dC ⋆
                      FmpzPolyAt stCur (fcL + i * (24 : BitVec 64)) (F[i.toNat]'hiLt) ⋆
                      (FlintArenaAt arenaL arCur ⋆ cell64 ctxPtr poolL ⋆
                       cell64 (ctxPtr + 8#64) arenaL ⋆ BiPool.At poolL stCur ⋆ FmpzPolySlot tmp ⋆
                       cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                       cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆
                       FmpzPolyArrayAt stCur fcL (F.take i.toNat) ⋆ fDrop ⋆
                       FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length))
                         (faL - F.length) ⋆ R)) ml := by
                    rw [bv24_mul_eq]; have h0 := hmCDom
                    rw [fmpzPolyArrayAt_split_idx fcL hiLt] at h0; dsimp only [fDrop]; fperm h0
                  obtain ⟨hNeC, hmPreC⟩ := fmpzPolyUnaryPre_disjoint hmSplit2
                  apply wp_call_of_spec; apply hPolySet; dsimp only [vals, Arg.val]
                  refine ⟨stCur, arCur, F[i.toNat]'hiLt, alC, dC, _, hStCurWf, hArCurWf,
                    by framecalc using hmPreC, ?_⟩
                  intro rcS ar2 al2 d2 m2 _ hAr2Wf hArStep _ _
                  have hArTot := ArenaState.Extends.trans hArCurExt hArStep
                  constructor
                  · intro _ hm2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                    have hm2Post0 := fmpzPolyUnaryPost_disjoint (m := m2) hNeC
                      (by framecalc using hm2)
                    have hm2Post := withDom_atCap_to_at (m := m2) (by framecalc using hm2Post0)
                    have hm2Ctx := flintPolyCtx_repack (poolPtr := poolL) (arenaPtr := arenaL)
                      (m := m2) (by framecalc using hm2Post)
                    have hm2F := biv_pack_split_idx hFnorm hFLLe hFL56 hiLt (m := m2) (by
                      rw [bv24_mul_eq] at hm2Ctx; framecalc using hm2Ctx)
                    apply hInnerJ m2
                    refine ⟨stCur, ar2, F[i.toNat]'hiLt, hStCurWf, hStCurExt, hAr2Wf, hArTot, hFi0,
                      ?_, ?_, by fperm hm2F⟩
                    · intro k hk
                      by_cases hki : k < i.toNat
                      · rw [hCnil hC0 k hki]; exact zPolyDivides_zero _
                      · have hkeq : k = i.toNat := by omega
                        subst hkeq; rw [list_getD_lt hiLt]; exact zPolyDivides_refl _
                    · intro d hd; have h := hd i.toNat (by omega); rwa [list_getD_lt hiLt] at h
                  · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                    have hm2Fail0 := fmpzPolyUnaryFail_disjoint (m := m2) hNeC
                      (by framecalc using hm2)
                    have hm2Fail := withDom_slotCap_to_slot (m := m2) (by framecalc using hm2Fail0)
                    have hm2Ctx := flintPolyCtx_repack (poolPtr := poolL) (arenaPtr := arenaL)
                      (m := m2) (by framecalc using hm2Fail)
                    have hm2F := biv_pack_split_idx hFnorm hFLLe hFL56 hiLt (m := m2) (by
                      rw [bv24_mul_eq] at hm2Ctx; framecalc using hm2Ctx)
                    exact hRetOom hStCurWf hStCurExt hAr2Wf hArTot (by fperm hm2F)
                · simp only [hC0, ↓reduceIte]
                  refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
                  refine ⟨fcL, loadVal_cell64 (by framecalc using hFlatL), ?_⟩
                  obtain ⟨alT, dT, hmTmpDom⟩ := fmpzPolySlot_to_withDom_slotCap
                    (by framecalc using hFlatL : (FmpzPolySlot tmp ⋆ _) ml)
                  have hmSplitG : (WithDom (FmpzPolySlotCap tmp alT) dT ⋆
                      FmpzPolyAt stCur contPtr C ⋆
                      FmpzPolyAt stCur (fcL + i * (24 : BitVec 64)) (F[i.toNat]'hiLt) ⋆
                      (FlintPolyCtxAt ctxPtr stCur arCur ⋆ cell64 fPtr fcL ⋆
                       cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                       cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆
                       FmpzPolyArrayAt stCur fcL (F.take i.toNat) ⋆ fDrop ⋆
                       FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length))
                         (faL - F.length) ⋆ R)) ml := by
                    rw [bv24_mul_eq]; have h0 := hmTmpDom
                    rw [fmpzPolyArrayAt_split_idx fcL hiLt] at h0; dsimp only [fDrop]; fperm h0
                  obtain ⟨hNeTC, hNeTF, hNeCF, hmPreG⟩ := fmpzPolyBinPre_disjoint hmSplitG
                  apply wp_call_of_spec; apply hGcd; dsimp only [vals, Arg.val]
                  refine ⟨stCur, arCur, C, F[i.toNat]'hiLt, alT, dT, _, hStCurWf, hArCurWf,
                    by framecalc using hmPreG, ?_⟩
                  dsimp only
                  intro rcG st2 ar2 alT2 dT2 m2 _ hSt2Wf hStStep2 hAr2Wf hArStep2 _ _
                  have hStTot2 := PoolState.Extends.trans hStCurExt hStStep2
                  have hArTot2 := ArenaState.Extends.trans hArCurExt hArStep2
                  constructor
                  · intro _ G hIsGcd hm2
                    wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                    have hm2Post0 := fmpzPolyBinPost_disjoint (m := m2) hNeTC hNeTF hNeCF
                      (by framecalc using hm2)
                    have hm2Post := withDom_atCap_to_at (m := m2) (by framecalc using hm2Post0)
                    have hm2L1 := fmpzPolyArrayAt_mono_sep hStStep2 (by
                      framecalc using hm2Post : (FmpzPolyArrayAt stCur fcL (F.take i.toNat) ⋆ _) m2)
                    have hm2L2 := fmpzPolyArrayAt_mono_sep hStStep2 (by
                      framecalc using hm2L1 :
                        (FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                          (F.drop (i.toNat + 1)) ⋆ _) m2)
                    have hm2F := biv_pack_split_idx hFnorm hFLLe hFL56 hiLt (m := m2)
                      (by rw [bv24_mul_eq] at hm2L2; framecalc using hm2L2)
                    obtain ⟨pool2, arena2, hm2Ctx⟩ := flintPolyCtx_unpack
                      (by framecalc using hm2F : (FlintPolyCtxAt ctxPtr st2 ar2 ⋆ _) m2)
                    refine ⟨arena2, loadVal_cell64 (by framecalc using hm2Ctx), ?_⟩
                    obtain ⟨alC2, dC2, hmC2Dom⟩ := fmpzPolyAt_to_withDom_slotCap
                      (by framecalc using hm2Ctx : (FmpzPolyAt st2 contPtr C ⋆ _) m2)
                    obtain ⟨hNeCT2, hmPreSet2⟩ := fmpzPolyUnaryPre_disjoint (by
                      framecalc using hmC2Dom :
                        (WithDom (FmpzPolySlotCap contPtr alC2) dC2 ⋆ FmpzPolyAt st2 tmp G ⋆ _) m2)
                    apply wp_call_of_spec; apply hPolySet; dsimp only [vals, Arg.val]
                    refine ⟨st2, ar2, G, alC2, dC2, _, hSt2Wf, hAr2Wf,
                      by framecalc using hmPreSet2, ?_⟩
                    intro rcS2 ar3 alC3 dC3 m3 _ hAr3Wf hArStep3 _ _
                    have hArTot3 := ArenaState.Extends.trans hArTot2 hArStep3
                    constructor
                    · intro _ hm3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                      have hm3Post0 := fmpzPolyUnaryPost_disjoint (m := m3) hNeCT2
                        (by framecalc using hm3)
                      have hm3Post := withDom_atCap_to_at (m := m3) (by framecalc using hm3Post0)
                      have hm3Tmp := fmpzPolyAt_to_slot_sep
                        (by framecalc using hm3Post : (FmpzPolyAt st2 tmp G ⋆ _) m3)
                      have hm3Ctx := flintPolyCtx_repack (poolPtr := pool2) (arenaPtr := arena2)
                        (m := m3) (by framecalc using hm3Tmp)
                      have hCn : zPolyIsNormal C := by
                        rcases sep_iff.mp (by fperm hmL : (FmpzPolyAt stCur contPtr C ⋆ _) ml)
                          with ⟨_, _, _, _, hAt, _⟩
                        exact hAt.1
                      apply hInnerJ m3
                      refine ⟨st2, ar3, G, hSt2Wf, hStTot2, hAr3Wf, hArTot3,
                        biv_gcd_ne_nil_of_ne hIsGcd hCn hC0, ?_, ?_, by fperm hm3Ctx⟩
                      · intro k hk
                        by_cases hki : k < i.toNat
                        · exact zPolyDivides_trans hIsGcd.2.2.1 (hCdvd k hki)
                        · have hkeq : k = i.toNat := by omega
                          subst hkeq; rw [list_getD_lt hiLt]; exact hIsGcd.2.2.2.1
                      · intro d hd
                        refine hIsGcd.2.2.2.2 d (hCmax d fun k hk => hd k (by omega)) ?_
                        have h := hd i.toNat (by omega); rwa [list_getD_lt hiLt] at h
                    · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                      have hm3Fail0 := fmpzPolyUnaryFail_disjoint (m := m3) hNeCT2
                        (by framecalc using hm3)
                      have hm3Fail := withDom_slotCap_to_slot (m := m3)
                        (by framecalc using hm3Fail0)
                      have hm3Tmp := fmpzPolyAt_to_slot_sep
                        (by framecalc using hm3Fail : (FmpzPolyAt st2 tmp G ⋆ _) m3)
                      have hm3Ctx := flintPolyCtx_repack (poolPtr := pool2) (arenaPtr := arena2)
                        (m := m3) (by framecalc using hm3Tmp)
                      exact hRetOom hSt2Wf hStTot2 hAr3Wf hArTot3 (by fperm hm3Ctx)
                  · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                    have hm2Fail0 := fmpzPolyBinFail_disjoint (m := m2) hNeTC hNeTF hNeCF
                      (by framecalc using hm2)
                    have hm2Fail := withDom_slotCap_to_slot (m := m2) (by framecalc using hm2Fail0)
                    have hm2L1 := fmpzPolyArrayAt_mono_sep hStStep2 (by
                      framecalc using hm2Fail : (FmpzPolyArrayAt stCur fcL (F.take i.toNat) ⋆ _) m2)
                    have hm2L2 := fmpzPolyArrayAt_mono_sep hStStep2 (by
                      framecalc using hm2L1 :
                        (FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                          (F.drop (i.toNat + 1)) ⋆ _) m2)
                    have hm2F := biv_pack_split_idx hFnorm hFLLe hFL56 hiLt (m := m2)
                      (by rw [bv24_mul_eq] at hm2L2; framecalc using hm2L2)
                    have hm2C := fmpzPolyAt_to_slot_sep
                      (by framecalc using hm2F : (FmpzPolyAt st2 contPtr C ⋆ _) m2)
                    exact hRetOom hSt2Wf hStTot2 hAr2Wf hArTot2 (by fperm hm2C)
        · intro hGe
          have hiEq : i.toNat = F.length := by
            have hnot : ¬ i.toNat < F.length := by c0_grind
            omega
          apply hRetOk hStCurWf hStCurExt hArCurWf hArCurExt _ hmL
          exact bivIsContentS_of_prefix hFnorm hFnil (by rw [← hiEq]; exact hCnil)
            (by rw [← hiEq]; exact hCdvd) (by rw [← hiEq]; exact hCmax)
      · intro _ hJ; wp_unfold
        apply hJ 0#64 mT3
        refine ⟨Nat.zero_le _, st, ar1, zPolyZero, hStWf, PoolState.Extends.refl st,
          hAr1Wf, hAr1Ext, fun _ k hk => by change k < 0 at hk; omega,
          fun k hk => by change k < 0 at hk; omega, fun d _ => zPolyDivides_zero d,
          by fperm hmTmpSl⟩

#assert_std3 brep_biv_content_s_wp

/-! ## 5. `brep_biv_primitive_part_s_wp` (`6`) -/

public theorem brep_biv_primitive_part_s_wp (Γ : Env)
    (hContent : Γ.Has "brep_biv_content_s" brepBivContentSSpec)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hInit : Γ.Has "brep_biv_init" brepBivInitSpec)
    (hDivexact : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hNorm : Γ.Has "brep_biv_normalise" brepBivNormaliseSpec) :
    ∀ xs m Q X, brepBivPrimitivePartSSpec xs m Q X →
      Func.wp Γ brep_biv_primitive_part_s.body xs m Q X := by
  dsimp [brep_biv_primitive_part_s]
  rintro ⟨ctxPtr, primPtr, contPtr, fPtr, ⟨⟩⟩ m Q X ⟨st, ar, F, R, hStWf, hArWf, hm, hQ⟩
  unfold Func.wp brep_biv_primitive_part_s_body
  apply wp_call_of_spec; apply hContent; dsimp only [vals, Arg.val]
  refine ⟨st, ar, F, BivPolyEmptySlot primPtr ⋆ R, hStWf, hArWf, by fperm hm, ?_⟩
  intro rcC st1 ar1 C m1 _ hSt1Wf hSt1Ext hAr1Wf hAr1Ext
  constructor
  · intro _ hCont hCdvd hm1
    wp_unfold
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    have hm1F : (BivPolyAt st1 fPtr F ⋆ (FlintPolyCtxAt ctxPtr st1 ar1 ⋆
        FmpzPolyAt st1 contPtr C ⋆ BivPolyEmptySlot primPtr ⋆ R)) m1 := by fperm hm1
    rcases sep_iff.mp hm1F with ⟨mF1, mR1, huF1, hdF1, ⟨hFnorm, fc1, fa1, hF1Le, hF156, hF1B⟩, hmR1⟩
    have hFlat1 : (cell64 fPtr fc1 ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
        cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa1) ⋆ FmpzPolyArrayAt st1 fc1 F ⋆
        FmpzPolySlotsAt (fc1 + BitVec.ofNat 64 (24 * F.length)) (fa1 - F.length) ⋆
        FlintPolyCtxAt ctxPtr st1 ar1 ⋆ FmpzPolyAt st1 contPtr C ⋆
        BivPolyEmptySlot primPtr ⋆ R) m1 := by
      have h0 := sep_iff.mpr ⟨mF1, mR1, huF1, hdF1, hF1B, hmR1⟩; fperm h0
    have hFLenLt : F.length < 2 ^ 56 := by omega
    have hFLenToNat : (BitVec.ofNat 64 F.length).toNat = F.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨BitVec.ofNat 64 F.length, loadVal_cell64 (by framecalc using hFlat1), ?_⟩
    apply wp_join0 (P := fun mJ =>
      m1 = mJ ∧ F = [] ∧
      (∀ s t : CReal, evalBivZPolyCReal F s t = evalZPolyCReal C s * evalBivZPolyCReal [] s t))
    · intro _ mJ ⟨rfl, hFnilJ, hEvalZero⟩
      obtain ⟨pool1, arena1, hUnp⟩ := flintPolyCtx_unpack
        (by framecalc using hm1 : (FlintPolyCtxAt ctxPtr st1 ar1 ⋆ _) m1)
      wp_unfold
      refine ⟨arena1, loadVal_cell64 (by framecalc using hUnp), ?_⟩
      apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
      refine ⟨ar1, cell64 ctxPtr pool1 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st1 ⋆
        FmpzPolyAt st1 contPtr C ⋆ BivPolyAt st1 fPtr F ⋆ R, hAr1Wf, by framecalc using hUnp, ?_⟩
      intro rcI ar2 m2 _ hRc1 hAr2Wf hArStep
      have hrcEq : rcI = 1#64 := hRc1 rfl
      subst hrcEq
      refine ⟨fun _ hm2 => ?_, fun h => absurd rfl h⟩
      wp_unfold
      have hArTot := ArenaState.Extends.trans hAr1Ext hArStep
      have hm2Ctx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := m2)
        (by framecalc using hm2)
      have hm2Prim := biv_bivPolyAt_nil_of_init0 (st := st1) (p := primPtr)
        (R := FlintPolyCtxAt ctxPtr st1 ar2 ⋆ FmpzPolyAt st1 contPtr C ⋆ BivPolyAt st1 fPtr F ⋆ R)
        (by fperm hm2Ctx)
      exact (hQ 1#64 st1 ar2 [] C m2 (Or.inr rfl) hSt1Wf hSt1Ext hAr2Wf hArTot).1 rfl
        hCont (fun _ => rfl) (fun h => absurd hFnilJ h) hEvalZero (by fperm hm2Prim)
    · intro _ hTrueJ
      wp_unfold
      by_cases hFnil : F = []
      · subst hFnil
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        apply hTrueJ m1 ⟨rfl, rfl, fun s t => by simp [evalBivZPolyCReal]; grind⟩
      · have hFLenNe0 : BitVec.ofNat 64 F.length ≠ 0#64 := fun h => by
          have h1 := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
          exact hFnil (List.eq_nil_of_length_eq_zero h1)
        refine ⟨fun h => absurd h hFLenNe0, fun _ => ?_⟩
        apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
        refine ⟨st1, C, FlintPolyCtxAt ctxPtr st1 ar1 ⋆ BivPolyEmptySlot primPtr ⋆
          BivPolyAt st1 fPtr F ⋆ R, hSt1Wf, by fperm hm1, ?_⟩
        wp_unfold
        by_cases hC0 : C = []
        · exact absurd hC0 (hCont.2.1 hFnil)
        · simp only [hC0, ↓reduceIte]
          refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
          obtain ⟨pool1, arena1, hm1Ctx⟩ := flintPolyCtx_unpack
            (by framecalc using hm1 : (FlintPolyCtxAt ctxPtr st1 ar1 ⋆ _) m1)
          refine ⟨arena1, loadVal_cell64 (by framecalc using hm1Ctx), ?_⟩
          apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
          refine ⟨ar1, cell64 ctxPtr pool1 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st1 ⋆
            FmpzPolyAt st1 contPtr C ⋆ BivPolyAt st1 fPtr F ⋆ R, hAr1Wf, by fperm hm1Ctx, ?_⟩
          intro rcI ar2 m2 _ _ hAr2Wf hArStep2
          have hArTot2 := ArenaState.Extends.trans hAr1Ext hArStep2
          constructor
          · intro _ hm2
            wp_unfold
            refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hm2Ctx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := m2)
              (by framecalc using hm2)
            have hm2Prim : ((fun m0 => ∃ pcPtr, (cell64 primPtr pcPtr ⋆
                cell64 (primPtr + 8#64) 0#64 ⋆
                cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                FmpzPolyEmptySlotsAt pcPtr (BitVec.ofNat 64 F.length).toNat) m0) ⋆
                (FlintPolyCtxAt ctxPtr st1 ar2 ⋆ FmpzPolyAt st1 contPtr C ⋆
                 BivPolyAt st1 fPtr F ⋆ R)) m2 := by fperm hm2Ctx
            rcases sep_iff.mp hm2Prim with ⟨mP2, mR2, huP2, hdP2, ⟨pcPtr, hmP2⟩, hmR2⟩
            rw [hFLenToNat] at hmP2
            have hFlat2 : (FlintPolyCtxAt ctxPtr st1 ar2 ⋆
                cell64 primPtr pcPtr ⋆ cell64 (primPtr + 8#64) 0#64 ⋆
                cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                FmpzPolyEmptySlotsAt pcPtr F.length ⋆
                FmpzPolyAt st1 contPtr C ⋆ BivPolyAt st1 fPtr F ⋆ R) m2 := by
              have h0 := sep_iff.mpr ⟨mP2, mR2, huP2, hdP2, hmP2, hmR2⟩; fperm h0
            apply wp_loop_vars1 (t1 := i64) (μ := fun (i : BitVec 64) => F.length - i.toNat)
              (Inv := fun (i : BitVec 64) ml =>
                i.toNat ≤ F.length ∧
                ∃ (stCur : PoolState) (arCur : ArenaState) (PAcc : BivZPoly),
                  stCur.Wf ∧ st.Extends stCur ∧ arCur.Wf ∧ ar.Extends arCur ∧
                  PAcc.length = i.toNat ∧
                  (∀ (k : Nat) (hk1 : k < PAcc.length) (hk2 : k < F.length),
                    zPolyMul (PAcc[k]'hk1) C = F[k]'hk2) ∧
                  (FlintPolyCtxAt ctxPtr stCur arCur ⋆
                   cell64 primPtr pcPtr ⋆ cell64 (primPtr + 8#64) 0#64 ⋆
                   cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                   FmpzPolyArrayAt stCur pcPtr PAcc ⋆
                   FmpzPolyEmptySlotsAt (pcPtr + BitVec.ofNat 64 (24 * i.toNat))
                     (F.length - i.toNat) ⋆
                   FmpzPolyAt stCur contPtr C ⋆ BivPolyAt stCur fPtr F ⋆ R) ml)
            · intro _ i ml ih ⟨hiLe, stCur, arCur, PAcc, hStCurWf, hStCurExt, hArCurWf, hArCurExt,
                hPLen, hPMul, hmL⟩
              wp_unfold
              constructor
              · intro hLt
                have hiLt : i.toNat < F.length := by c0_grind
                apply wp_join0
                  (P := fun mJ =>
                    ∃ (stJ : PoolState) (arJ : ArenaState) (qI : FmpzPoly),
                      stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar.Extends arJ ∧
                      zPolyMul qI C = F[i.toNat]'hiLt ∧
                      (FlintPolyCtxAt ctxPtr stJ arJ ⋆
                       cell64 primPtr pcPtr ⋆ cell64 (primPtr + 8#64) 0#64 ⋆
                       cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                       FmpzPolyArrayAt stJ pcPtr (PAcc ++ [qI]) ⋆
                       FmpzPolyEmptySlotsAt (pcPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                         (F.length - (i.toNat + 1)) ⋆
                       FmpzPolyAt stJ contPtr C ⋆ BivPolyAt stJ fPtr F ⋆ R) mJ)
                · intro _ mJ ⟨stJ, arJ, qI, hStJWf, hStJExt, hArJWf, hArJExt, hqMul, hmJ⟩
                  wp_unfold
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by c0_grind
                  apply ih (i + 1#64) mJ (by rw [hi1]; omega)
                  refine ⟨by rw [hi1]; omega, stJ, arJ, PAcc ++ [qI],
                    hStJWf, hStJExt, hArJWf, hArJExt, by simp [hPLen, hi1], ?_,
                    by rw [hi1]; fperm hmJ⟩
                  intro k hk1 hk2
                  by_cases hki : k < i.toNat
                  · rw [List.getElem_append_left (by omega)]
                    exact hPMul k (by omega) hk2
                  · have hkeq : k = i.toNat := by simp [hPLen] at hk1; omega
                    subst hkeq; rw [List.getElem_append_right (by omega)]; simp [hPLen, hqMul]
                · intro _ hJoin
                  wp_unfold
                  have hmLF : (BivPolyAt stCur fPtr F ⋆
                      (FlintPolyCtxAt ctxPtr stCur arCur ⋆
                       cell64 primPtr pcPtr ⋆ cell64 (primPtr + 8#64) 0#64 ⋆
                       cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                       FmpzPolyArrayAt stCur pcPtr PAcc ⋆
                       FmpzPolyEmptySlotsAt (pcPtr + BitVec.ofNat 64 (24 * i.toNat))
                         (F.length - i.toNat) ⋆ FmpzPolyAt stCur contPtr C ⋆ R)) ml := by fperm hmL
                  rcases sep_iff.mp hmLF with
                    ⟨mFL, mRL, huFL, hdFL, ⟨_, fcL, faL, hFLLe, hFL56, hFLB⟩, hmRL⟩
                  have hFlatL : (cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                      cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆ FmpzPolyArrayAt stCur fcL F ⋆
                      FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
                      FlintPolyCtxAt ctxPtr stCur arCur ⋆
                      cell64 primPtr pcPtr ⋆ cell64 (primPtr + 8#64) 0#64 ⋆
                      cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                      FmpzPolyArrayAt stCur pcPtr PAcc ⋆
                      FmpzPolyEmptySlotsAt (pcPtr + BitVec.ofNat 64 (24 * i.toNat))
                        (F.length - i.toNat) ⋆ FmpzPolyAt stCur contPtr C ⋆ R) ml := by
                    have h0 := sep_iff.mpr ⟨mFL, mRL, huFL, hdFL, hFLB, hmRL⟩; fperm h0
                  have hLdFC : loadVal ml i64 fPtr = some fcL :=
                    loadVal_cell64 (by framecalc using hFlatL)
                  refine ⟨fcL, hLdFC, ?_⟩
                  have hRemEq : F.length - i.toNat = (F.length - (i.toNat + 1)) + 1 := by omega
                  have hmSplitL : (FmpzPolyAt stCur (fcL + i * (24 : BitVec 64)) (F[i.toNat]'hiLt) ⋆
                      (FmpzPolyEmptySlot (pcPtr + BitVec.ofNat 64 (24 * i.toNat)) ⋆
                       FmpzPolyEmptySlotsAt (pcPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                         (F.length - (i.toNat + 1)) ⋆
                       FmpzPolyArrayAt stCur fcL (F.take i.toNat) ⋆
                       FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                         (F.drop (i.toNat + 1)) ⋆
                       cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                       cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆
                       FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
                       FlintPolyCtxAt ctxPtr stCur arCur ⋆
                       cell64 primPtr pcPtr ⋆ cell64 (primPtr + 8#64) 0#64 ⋆
                       cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                       FmpzPolyArrayAt stCur pcPtr PAcc ⋆ FmpzPolyAt stCur contPtr C ⋆ R)) ml := by
                    rw [bv24_mul_eq]
                    have h0 := hFlatL
                    rw [hRemEq, fmpzPolyEmptySlotsAt_succ, bv24_step,
                      fmpzPolyArrayAt_split_idx fcL hiLt] at h0
                    fperm h0
                  apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
                  refine ⟨stCur, F[i.toNat]'hiLt, _, hStCurWf, hmSplitL, ?_⟩
                  wp_unfold
                  by_cases hFi0 : F[i.toNat]'hiLt = []
                  · simp only [hFi0, ↓reduceIte]
                    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                    have hSlotNil := fmpzPolyEmptySlot_to_at_nil_sep (st := stCur)
                      (by framecalc using hmSplitL :
                        (FmpzPolyEmptySlot (pcPtr + BitVec.ofNat 64 (24 * i.toNat)) ⋆ _) ml)
                    have hFBack := biv_pack_split_idx hFnorm hFLLe hFL56 hiLt (m := ml)
                      (by rw [bv24_mul_eq] at hSlotNil; framecalc using hSlotNil)
                    apply hJoin ml
                    refine ⟨stCur, arCur, [], hStCurWf, hStCurExt, hArCurWf, hArCurExt, ?_, ?_⟩
                    · rw [hFi0]; simp [zPolyMul, zPolyMulRaw, zPolyNormalise]
                    · rw [fmpzPolyArrayAt_snoc, hPLen]; fperm hFBack
                  · simp only [hFi0, ↓reduceIte]
                    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                    refine ⟨pcPtr, loadVal_cell64 (by framecalc using hFlatL), fcL, hLdFC, ?_⟩
                    obtain ⟨dP, hmPDom⟩ := fmpzPolyEmptySlot_to_withDom_slotCap0
                      (by framecalc using hmSplitL :
                        (FmpzPolyEmptySlot (pcPtr + BitVec.ofNat 64 (24 * i.toNat)) ⋆ _) ml)
                    obtain ⟨hNe1, hNe2, hNe3, hmPreD⟩ := fmpzPolyBinPre_disjoint
                      (by rw [bv24_mul_eq]; framecalc using hmPDom :
                        (WithDom (FmpzPolySlotCap (pcPtr + i * (24 : BitVec 64)) 0) dP ⋆
                         FmpzPolyAt stCur (fcL + i * (24 : BitVec 64)) (F[i.toNat]'hiLt) ⋆
                         FmpzPolyAt stCur contPtr C ⋆ _) ml)
                    apply wp_call_of_spec; apply hDivexact; dsimp only [vals, Arg.val]
                    refine ⟨stCur, arCur, F[i.toNat]'hiLt, C, 0, dP, _, hStCurWf, hArCurWf,
                      by framecalc using hmPreD, ?_⟩
                    dsimp only
                    intro rcD st2 ar3 al3 d3 m3 _ hSt2Wf hStStep3 hAr3Wf hArStep3 _ _
                    have hStTot3 := PoolState.Extends.trans hStCurExt hStStep3
                    have hArTot3 := ArenaState.Extends.trans hArCurExt hArStep3
                    constructor
                    · intro _ qI _ hMulEq hm3
                      wp_unfold
                      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                      have hm3Post0 := fmpzPolyBinPost_disjoint (m := m3) hNe1 hNe2 hNe3
                        (by framecalc using hm3)
                      have hm3Post := withDom_atCap_to_at (m := m3) (by framecalc using hm3Post0)
                      have hm3L1 := fmpzPolyArrayAt_mono_sep hStStep3
                        (by framecalc using hm3Post : (FmpzPolyArrayAt stCur pcPtr PAcc ⋆ _) m3)
                      have hm3L2 := fmpzPolyArrayAt_mono_sep hStStep3
                        (by framecalc using hm3L1 :
                          (FmpzPolyArrayAt stCur fcL (F.take i.toNat) ⋆ _) m3)
                      have hm3L3 := fmpzPolyArrayAt_mono_sep hStStep3
                        (by framecalc using hm3L2 :
                          (FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                            (F.drop (i.toNat + 1)) ⋆ _) m3)
                      have hm3F := biv_pack_split_idx hFnorm hFLLe hFL56 hiLt (m := m3)
                        (by rw [bv24_mul_eq] at hm3L3; framecalc using hm3L3)
                      apply hJoin m3
                      refine ⟨st2, ar3, qI, hSt2Wf, hStTot3, hAr3Wf, hArTot3, hMulEq, ?_⟩
                      rw [fmpzPolyArrayAt_snoc, hPLen, ← bv24_mul_eq, bv24_mul_eq]; fperm hm3F
                    · intro _ hm3
                      wp_unfold
                      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                      have hm3Fail0 := fmpzPolyBinFail_disjoint (m := m3) hNe1 hNe2 hNe3
                        (by framecalc using hm3)
                      have hm3Fail := withDom_slotCap_to_slot (m := m3)
                        (by framecalc using hm3Fail0)
                      have hm3L1 := fmpzPolyArrayAt_mono_sep hStStep3
                        (by framecalc using hm3Fail :
                          (FmpzPolyArrayAt stCur fcL (F.take i.toNat) ⋆ _) m3)
                      have hm3L2 := fmpzPolyArrayAt_mono_sep hStStep3
                        (by framecalc using hm3L1 :
                          (FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                            (F.drop (i.toNat + 1)) ⋆ _) m3)
                      have hm3F := biv_pack_split_idx hFnorm hFLLe hFL56 hiLt (m := m3)
                        (by rw [bv24_mul_eq] at hm3L2; framecalc using hm3L2)
                      have hm3C := fmpzPolyAt_to_slot_sep
                        (by framecalc using hm3F : (FmpzPolyAt st2 contPtr C ⋆ _) m3)
                      have hm3P := bivPolyEmptySlot_pack (by framecalc using hm3C :
                        (cell64 primPtr pcPtr ⋆ cell64 (primPtr + 8#64) 0#64 ⋆
                         cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆ _) m3)
                      obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hAr3Wf
                        (by framecalc using hm3P : (FlintPolyCtxAt ctxPtr st2 ar3 ⋆
                          (FmpzPolySlot (pcPtr + i * (24 : BitVec 64)) ⋆
                           FmpzPolyArrayAt stCur pcPtr PAcc ⋆
                           FmpzPolyEmptySlotsAt (pcPtr + BitVec.ofNat 64 (24 * (i.toNat + 1)))
                             (F.length - (i.toNat + 1))) ⋆ _) m3)
                      exact (hQ 0#64 st2 arRet [] C m3 (Or.inl rfl) hSt2Wf hStTot3
                        hArRetWf (ArenaState.Extends.trans hArTot3 hArRetStep)).2 rfl
                        (by fperm hmRet)
              · intro hGe
                have hiEq : i.toNat = F.length := by
                  have hnot : ¬ i.toNat < F.length := by c0_grind
                  omega
                rw [hiEq, Nat.sub_self, FmpzPolyEmptySlotsAt] at hmL
                have hPAllNorm : ∀ c ∈ PAcc, zPolyIsNormal c := by
                  have hP : (FmpzPolyArrayAt stCur pcPtr PAcc ⋆
                      (FlintPolyCtxAt ctxPtr stCur arCur ⋆ cell64 primPtr pcPtr ⋆
                       cell64 (primPtr + 8#64) 0#64 ⋆
                       cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆ emp ⋆
                       FmpzPolyAt stCur contPtr C ⋆ BivPolyAt stCur fPtr F ⋆ R)) ml := by fperm hmL
                  rcases sep_iff.mp hP with ⟨_, _, _, _, hPa, _⟩
                  exact biv_arrayAt_all_normal hPa
                have hCnorm : zPolyIsNormal C := by
                  have hC : (FmpzPolyAt stCur contPtr C ⋆
                      (FlintPolyCtxAt ctxPtr stCur arCur ⋆ cell64 primPtr pcPtr ⋆
                       cell64 (primPtr + 8#64) 0#64 ⋆
                       cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                       FmpzPolyArrayAt stCur pcPtr PAcc ⋆ emp ⋆
                       BivPolyAt stCur fPtr F ⋆ R)) ml := by fperm hmL
                  rcases sep_iff.mp hC with ⟨_, _, _, _, hCa, _⟩
                  exact hCa.1
                have hNormEq : bivNormalise PAcc = PAcc :=
                  biv_prim_normalise_idemp hFnorm hFnil hPAllNorm (by omega) hPMul
                obtain ⟨hst, hmE⟩ := store_cell64 (BitVec.ofNat 64 F.length)
                  (by framecalc using hmL : (cell64 (primPtr + 8#64) 0#64 ⋆ _) ml)
                let mE := storeMem ml i64 (primPtr + 8#64) (BitVec.ofNat 64 F.length)
                refine ⟨hst, ?_⟩
                have hmRaw : (BivPolyRawAt stCur primPtr PAcc ⋆ (FlintPolyCtxAt ctxPtr stCur arCur ⋆
                    FmpzPolyAt stCur contPtr C ⋆ BivPolyAt stCur fPtr F ⋆ R)) mE := by
                  have h0 : ((cell64 primPtr pcPtr ⋆
                      cell64 (primPtr + 8#64) (BitVec.ofNat 64 PAcc.length) ⋆
                      cell64 (primPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆
                      FmpzPolyArrayAt stCur pcPtr PAcc ⋆
                      FmpzPolySlotsAt (pcPtr + BitVec.ofNat 64 (24 * PAcc.length))
                        (F.length - PAcc.length)) ⋆
                      (FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolyAt stCur contPtr C ⋆
                       BivPolyAt stCur fPtr F ⋆ R)) mE := by
                    rw [hPLen, hiEq, Nat.sub_self, FmpzPolySlotsAt]; fperm hmE
                  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
                  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨pcPtr, F.length, by omega, hFLenLt, hma⟩,
                    hmb⟩
                apply wp_call_of_spec; apply hNorm; dsimp only [vals, Arg.val]
                refine ⟨stCur, PAcc, _, hStCurWf, hmRaw, ?_⟩
                intro mFin hmFin
                wp_unfold
                have hEvalEq : ∀ s t : CReal,
                    evalBivZPolyCReal F s t =
                      evalZPolyCReal C s * evalBivZPolyCReal (bivNormalise PAcc) s t := by
                  intro s t
                  rw [evalBivZPolyCReal_normalise]
                  have hMap : F = PAcc.map (fun c => zPolyMul c C) := by
                    apply List.ext_getElem
                    · simp [hPLen, hiEq]
                    · intro k hk1 hk2
                      simp only [List.getElem_map]
                      exact (hPMul k (by simp at hk2; exact hk2) hk1).symm
                  have hMapEval := congrArg (fun L => evalBivZPolyCReal L s t) hMap
                  rw [hMapEval]; exact evalBivZPolyCReal_scale_s C PAcc s t
                have hPrim := bivIsPrimitiveS_of_divexact hFnorm hFnil hCnorm hCont (by omega)
                  (fun k hk => hPMul k (by omega) hk)
                rw [← hNormEq] at hPrim
                exact (hQ 1#64 stCur arCur (bivNormalise PAcc) C mFin (Or.inr rfl)
                  hStCurWf hStCurExt hArCurWf hArCurExt).1 rfl hCont
                  (fun h => absurd h hFnil) (fun _ => hPrim) hEvalEq (by fperm hmFin)
            · intro _ hJ
              wp_unfold
              apply hJ 0#64 m2
              refine ⟨Nat.zero_le _, st1, ar2, [], hSt1Wf, hSt1Ext, hAr2Wf, hArTot2, rfl,
                fun _ hk => by simp at hk, ?_⟩
              simp only [BitVec.toNat_zero, FmpzPolyArrayAt, bv24_zero, Nat.sub_zero]
              fperm hFlat2
          · intro hNe1 hm2
            wp_unfold
            refine ⟨fun _ => ?_, fun h => absurd h hNe1⟩
            have hm2Ctx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := m2)
              (by framecalc using hm2)
            have hm2C := fmpzPolyAt_to_slot_sep
              (by framecalc using hm2Ctx : (FmpzPolyAt st1 contPtr C ⋆ _) m2)
            exact (hQ 0#64 st1 ar2 [] C m2 (Or.inl rfl) hSt1Wf hSt1Ext hAr2Wf hArTot2).2 rfl
              (by fperm hm2C)
  · intro _ hm1
    wp_unfold
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    exact (hQ 0#64 st1 ar1 [] C m1 (Or.inl rfl) hSt1Wf hSt1Ext hAr1Wf hAr1Ext).2 rfl (by fperm hm1)

#assert_std3 brep_biv_primitive_part_s_wp

/-! ## 6. `brep_biv_deriv_t_wp` (`7`) -/

public theorem brep_biv_deriv_t_wp (Γ : Env)
    (hInit : Γ.Has "brep_biv_init" brepBivInitSpec)
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hBiFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hScalarMul : Γ.Has "fmpz_poly_scalar_mul_fmpz" fmpzPolyScalarMulFmpzSpec)
    (hNorm : Γ.Has "brep_biv_normalise" brepBivNormaliseSpec) :
    ∀ xs m Q X, brepBivDerivTSpec xs m Q X → Func.wp Γ brep_biv_deriv_t.body xs m Q X := by
  dsimp [brep_biv_deriv_t]
  rintro ⟨ctxPtr, dfPtr, fPtr, ⟨⟩⟩ m Q X ⟨st, ar, F, R, hStWf, hArWf, hm, hQ⟩
  have hmF : (BivPolyAt st fPtr F ⋆
      (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyEmptySlot dfPtr ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmF with ⟨mF, mR0, huF, hdF, ⟨hFnorm, fcPtr, fAlloc, hFLe, hF56, hFB⟩, hmR0⟩
  have hFlat0 : (cell64 fPtr fcPtr ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 fAlloc) ⋆ FmpzPolyArrayAt st fcPtr F ⋆
      FmpzPolySlotsAt (fcPtr + BitVec.ofNat 64 (24 * F.length)) (fAlloc - F.length) ⋆
      FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyEmptySlot dfPtr ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mF, mR0, huF, hdF, hFB, hmR0⟩; fperm h0
  have hFLenLt : F.length < 2 ^ 56 := by omega
  unfold Func.wp brep_biv_deriv_t_body
  wp_unfold
  refine ⟨BitVec.ofNat 64 F.length, loadVal_cell64 (by framecalc using hFlat0), ?_⟩
  constructor
  · intro hLe1
    have hFLe1 : F.length ≤ 1 := by c0_grind
    obtain ⟨pool0, arena0, hmCtx0⟩ := flintPolyCtx_unpack
      (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
    refine ⟨arena0, loadVal_cell64 (by framecalc using hmCtx0), ?_⟩
    apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
    refine ⟨ar, cell64 ctxPtr pool0 ⋆ cell64 (ctxPtr + 8#64) arena0 ⋆ BiPool.At pool0 st ⋆
      BivPolyAt st fPtr F ⋆ R, hArWf, by fperm hmCtx0, ?_⟩
    intro rcI ar1 m1 _ hRc1 hAr1Wf hAr1Ext
    have hrcEq : rcI = 1#64 := hRc1 rfl
    subst hrcEq
    refine ⟨fun _ hm1 => ?_, fun h => absurd rfl h⟩
    wp_unfold
    have hm1Ctx := flintPolyCtx_repack (poolPtr := pool0) (arenaPtr := arena0) (m := m1)
      (by framecalc using hm1)
    have hm1Df : (BivPolyAt st dfPtr (bivDerivT F) ⋆
        (FlintPolyCtxAt ctxPtr st ar1 ⋆ BivPolyAt st fPtr F ⋆ R)) m1 := by
      rw [bivDerivT_of_length_le_one hFLe1]
      exact biv_bivPolyAt_nil_of_init0 (st := st) (p := dfPtr)
        (R := FlintPolyCtxAt ctxPtr st ar1 ⋆ BivPolyAt st fPtr F ⋆ R) (by fperm hm1Ctx)
    exact (hQ 1#64 st ar1 m1 (Or.inr rfl) hStWf (PoolState.Extends.refl st) hAr1Wf hAr1Ext).1 rfl
      (by fperm hm1Df)
  · intro hGt1
    have hFGt1 : 1 < F.length := by c0_grind
    have hSub1ToNat : (BitVec.ofNat 64 F.length - 1#64).toNat = F.length - 1 := by c0_grind
    have hSub1Bv : BitVec.ofNat 64 F.length - 1#64 = BitVec.ofNat 64 (F.length - 1) := by
      apply BitVec.eq_of_toNat_eq; rw [hSub1ToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨pool0, arena0, hmCtx0⟩ := flintPolyCtx_unpack
      (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
    refine ⟨arena0, loadVal_cell64 (by framecalc using hmCtx0), ?_⟩
    apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
    refine ⟨ar, cell64 ctxPtr pool0 ⋆ cell64 (ctxPtr + 8#64) arena0 ⋆ BiPool.At pool0 st ⋆
      BivPolyAt st fPtr F ⋆ R, hArWf, by fperm hmCtx0, ?_⟩
    intro rcI ar1 m1 _ _ hAr1Wf hAr1Ext
    constructor
    · intro _ hm1
      wp_unfold
      refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
      have hm1Ctx := flintPolyCtx_repack (poolPtr := pool0) (arenaPtr := arena0) (m := m1)
        (by framecalc using hm1)
      have hm1Df : ((fun m0 => ∃ dcPtr, (cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
          cell64 (dfPtr + 16#64) (BitVec.ofNat 64 F.length - 1#64) ⋆
          FmpzPolyEmptySlotsAt dcPtr (BitVec.ofNat 64 F.length - 1#64).toNat) m0) ⋆
          (FlintPolyCtxAt ctxPtr st ar1 ⋆ BivPolyAt st fPtr F ⋆ R)) m1 := by fperm hm1Ctx
      rcases sep_iff.mp hm1Df with ⟨mD1, mR1, huD1, hdD1, ⟨dcPtr, hmD1⟩, hmR1⟩
      rw [hSub1ToNat, hSub1Bv] at hmD1
      have hFlat1 : (FlintPolyCtxAt ctxPtr st ar1 ⋆
          cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
          cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
          FmpzPolyEmptySlotsAt dcPtr (F.length - 1) ⋆ BivPolyAt st fPtr F ⋆ R) m1 := by
        have h0 := sep_iff.mpr ⟨mD1, mR1, huD1, hdD1, hmD1, hmR1⟩; fperm h0
      apply wp_loop_vars1 (t1 := i64) (μ := fun (j : BitVec 64) => F.length - j.toNat)
        (Inv := fun (j : BitVec 64) ml =>
          1 ≤ j.toNat ∧ j.toNat ≤ F.length ∧
          ∃ (stCur : PoolState) (arCur : ArenaState) (DAcc : BivZPoly),
            stCur.Wf ∧ st.Extends stCur ∧ arCur.Wf ∧ ar.Extends arCur ∧
            DAcc.length = j.toNat - 1 ∧
            (∀ (k : Nat), 1 ≤ k → k < j.toNat →
              DAcc.getD (k - 1) [] = zPolyScale (Int.ofNat k) (F.getD k [])) ∧
            (FlintPolyCtxAt ctxPtr stCur arCur ⋆
             cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
             cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
             FmpzPolyArrayAt stCur dcPtr DAcc ⋆
             FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1)))
               (F.length - j.toNat) ⋆ BivPolyAt stCur fPtr F ⋆ R) ml)
      · intro _ j ml ih ⟨hjGe1, hjLe, stCur, arCur, DAcc, hStCurWf, hStCurExt, hArCurWf, hArCurExt,
          hDLen, hDEnt, hmL⟩
        wp_unfold
        constructor
        · intro hLt
          have hjLt : j.toNat < F.length := by c0_grind
          apply wp_join0
            (P := fun mJ =>
              ∃ (stJ : PoolState) (arJ : ArenaState),
                stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar.Extends arJ ∧
                (FlintPolyCtxAt ctxPtr stJ arJ ⋆
                 cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
                 cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
                 FmpzPolyArrayAt stJ dcPtr
                   (DAcc ++ [zPolyScale (Int.ofNat j.toNat) (F[j.toNat]'hjLt)]) ⋆
                 FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * j.toNat))
                   (F.length - (j.toNat + 1)) ⋆ BivPolyAt stJ fPtr F ⋆ R) mJ)
          · intro _ mJ ⟨stJ, arJ, hStJWf, hStJExt, hArJWf, hArJExt, hmJ⟩
            wp_unfold
            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by c0_grind
            apply ih (j + 1#64) mJ (by rw [hj1]; omega)
            refine ⟨by rw [hj1]; omega, by rw [hj1]; omega, stJ, arJ,
              DAcc ++ [zPolyScale (Int.ofNat j.toNat) (F[j.toNat]'hjLt)],
              hStJWf, hStJExt, hArJWf, hArJExt, by simp [hDLen, hj1]; omega, ?_,
              by rw [hj1, Nat.add_sub_cancel]; fperm hmJ⟩
            intro k hk1 hk2; rw [hj1] at hk2
            by_cases hkj : k < j.toNat
            · rw [list_getD_lt (by simp [hDLen]; omega), List.getElem_append_left (by omega),
                ← list_getD_lt (by omega)]
              exact hDEnt k hk1 hkj
            · have hkeq : k = j.toNat := by omega
              subst hkeq
              rw [list_getD_lt (by simp [hDLen]), List.getElem_append_right (by omega)]
              simp only [hDLen, Nat.sub_self, List.getElem_cons_zero]; rw [list_getD_lt hjLt]
          · intro _ hJoin
            wp_unfold
            have hmLF : (BivPolyAt stCur fPtr F ⋆
                (FlintPolyCtxAt ctxPtr stCur arCur ⋆
                 cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
                 cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
                 FmpzPolyArrayAt stCur dcPtr DAcc ⋆
                 FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1)))
                   (F.length - j.toNat) ⋆ R)) ml := by fperm hmL
            rcases sep_iff.mp hmLF with
              ⟨mFL, mRL, huFL, hdFL, ⟨_, fcL, faL, hFLLe, hFL56, hFLB⟩, hmRL⟩
            have hFlatL : (cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆ FmpzPolyArrayAt stCur fcL F ⋆
                FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
                FlintPolyCtxAt ctxPtr stCur arCur ⋆
                cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
                cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
                FmpzPolyArrayAt stCur dcPtr DAcc ⋆
                FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1)))
                  (F.length - j.toNat) ⋆ R) ml := by
              have h0 := sep_iff.mpr ⟨mFL, mRL, huFL, hdFL, hFLB, hmRL⟩; fperm h0
            have hLdFC : loadVal ml i64 fPtr = some fcL :=
              loadVal_cell64 (by framecalc using hFlatL)
            refine ⟨fcL, hLdFC, ?_⟩
            have hRemEq : F.length - j.toNat = (F.length - (j.toNat + 1)) + 1 := by omega
            have hStep24 : dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1)) + 24#64 =
                dcPtr + BitVec.ofNat 64 (24 * j.toNat) := by
              rw [bv24_step, Nat.sub_add_cancel hjGe1]
            have hmSplitL : (FmpzPolyAt stCur (fcL + j * (24 : BitVec 64)) (F[j.toNat]'hjLt) ⋆
                (FmpzPolyEmptySlot (dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1))) ⋆
                 FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * j.toNat))
                   (F.length - (j.toNat + 1)) ⋆
                 FmpzPolyArrayAt stCur fcL (F.take j.toNat) ⋆
                 FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (j.toNat + 1)))
                   (F.drop (j.toNat + 1)) ⋆
                 cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                 cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆
                 FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
                 FlintPolyCtxAt ctxPtr stCur arCur ⋆
                 cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
                 cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
                 FmpzPolyArrayAt stCur dcPtr DAcc ⋆ R)) ml := by
              rw [bv24_mul_eq]
              have h0 := hFlatL
              rw [hRemEq, fmpzPolyEmptySlotsAt_succ, hStep24,
                fmpzPolyArrayAt_split_idx fcL hjLt] at h0
              fperm h0
            apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
            refine ⟨stCur, F[j.toNat]'hjLt, _, hStCurWf, hmSplitL, ?_⟩
            wp_unfold
            by_cases hFj0 : F[j.toNat]'hjLt = []
            · simp only [hFj0, ↓reduceIte]
              refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              have hSlotNil := fmpzPolyEmptySlot_to_at_nil_sep (st := stCur)
                (by framecalc using hmSplitL :
                  (FmpzPolyEmptySlot (dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1))) ⋆ _) ml)
              have hFBack := biv_pack_split_idx hFnorm hFLLe hFL56 hjLt (m := ml)
                (by rw [bv24_mul_eq] at hSlotNil; framecalc using hSlotNil)
              apply hJoin ml
              refine ⟨stCur, arCur, hStCurWf, hStCurExt, hArCurWf, hArCurExt, ?_⟩
              have hSc0 : zPolyScale (Int.ofNat j.toNat) (F[j.toNat]'hjLt) = [] := by
                rw [hFj0]; rfl
              rw [hSc0, fmpzPolyArrayAt_snoc, hDLen]; fperm hFBack
            · simp only [hFj0, ↓reduceIte]
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              obtain ⟨poolL, arenaL, hmCtxL⟩ := flintPolyCtx_unpack
                (by framecalc using hmSplitL : (FlintPolyCtxAt ctxPtr stCur arCur ⋆ _) ml)
              refine ⟨poolL, loadVal_cell64 (by framecalc using hmCtxL), ?_⟩
              apply wp_call_of_spec; apply hBiFromI64; dsimp only [vals, Arg.val]
              refine ⟨stCur, _, hStCurWf, by framecalc using hmCtxL, ?_⟩
              intro jh st2 m2 hSt2Wf hStStep2 hJhDen hm2
              have hStTot2 := PoolState.Extends.trans hStCurExt hStStep2
              have hm2Ctx := flintPolyCtx_repack (poolPtr := poolL) (arenaPtr := arenaL) (m := m2)
                (by framecalc using hm2)
              have hm2L1 := FmpzPolyAt.mono_sep hStStep2
                (by framecalc using hm2Ctx :
                  (FmpzPolyAt stCur (fcL + j * (24 : BitVec 64)) (F[j.toNat]'hjLt) ⋆ _) m2)
              have hm2L2 := fmpzPolyArrayAt_mono_sep hStStep2
                (by framecalc using hm2L1 : (FmpzPolyArrayAt stCur fcL (F.take j.toNat) ⋆ _) m2)
              have hm2L3 := fmpzPolyArrayAt_mono_sep hStStep2
                (by framecalc using hm2L2 :
                  (FmpzPolyArrayAt stCur (fcL + BitVec.ofNat 64 (24 * (j.toNat + 1)))
                    (F.drop (j.toNat + 1)) ⋆ _) m2)
              have hm2L4 := fmpzPolyArrayAt_mono_sep hStStep2
                (by framecalc using hm2L3 : (FmpzPolyArrayAt stCur dcPtr DAcc ⋆ _) m2)
              wp_unfold
              rcases hJhDen with rfl | hJhOk
              · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have hm2F := biv_pack_split_idx (st := st2) (fPtr := fPtr) (fcL := fcL)
                  (R := FlintPolyCtxAt ctxPtr st2 arCur ⋆
                    FmpzPolyEmptySlot (dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1))) ⋆
                    FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * j.toNat))
                      (F.length - (j.toNat + 1)) ⋆ FmpzPolyArrayAt st2 dcPtr DAcc ⋆
                    cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
                    cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆ R)
                  hFnorm hFLLe hFL56 hjLt (m := m2)
                  (by rw [bv24_mul_eq] at hm2L4; fperm hm2L4)
                have hm2Df := bivPolyEmptySlot_pack (by framecalc using hm2F :
                  (cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
                   cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆ _) m2)
                obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hArCurWf
                  (by framecalc using hm2Df : (FlintPolyCtxAt ctxPtr st2 arCur ⋆
                    (FmpzPolyEmptySlot (dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1))) ⋆
                     FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * j.toNat))
                       (F.length - (j.toNat + 1)) ⋆ FmpzPolyArrayAt st2 dcPtr DAcc) ⋆ _) m2)
                exact (hQ 0#64 st2 arRet m2 (Or.inl rfl) hSt2Wf hStTot2
                  hArRetWf (ArenaState.Extends.trans hArCurExt hArRetStep)).2 rfl (by fperm hmRet)
              · have hJhNe : jh ≠ 0#64 := BigInt.Denotes.ne_zero hJhOk
                have hjToInt : j.toInt = Int.ofNat j.toNat := by
                  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]; rfl
                rw [hjToInt] at hJhOk
                refine ⟨fun h => absurd h hJhNe, fun _ => ?_⟩
                refine ⟨dcPtr, loadVal_cell64 (by framecalc using hm2L4),
                  fcL, loadVal_cell64 (by framecalc using hm2L4), ?_⟩
                have hJsub24 : (j - 1#64) * (24 : BitVec 64) =
                    BitVec.ofNat 64 (24 * (j.toNat - 1)) := by
                  rw [bv24_mul_eq]; congr 2; c0_grind
                obtain ⟨dD, hmDDom⟩ := fmpzPolyEmptySlot_to_withDom_slotCap0
                  (by framecalc using hm2L4 :
                    (FmpzPolyEmptySlot (dcPtr + BitVec.ofNat 64 (24 * (j.toNat - 1))) ⋆ _) m2)
                obtain ⟨hNeDF, hmPreSc⟩ := fmpzPolyUnaryPre_disjoint
                  (by rw [hJsub24]; framecalc using hmDDom :
                    (WithDom (FmpzPolySlotCap (dcPtr + (j - 1#64) * (24 : BitVec 64)) 0) dD ⋆
                     FmpzPolyAt st2 (fcL + j * (24 : BitVec 64)) (F[j.toNat]'hjLt) ⋆ _) m2)
                apply wp_call_of_spec; apply hScalarMul; dsimp only [vals, Arg.val]
                refine ⟨st2, arCur, F[j.toNat]'hjLt, Int.ofNat j.toNat, 0, dD, _,
                  hSt2Wf, hArCurWf, hJhOk, by framecalc using hmPreSc, ?_⟩
                intro rcS st3 ar3 al3 d3 m3 _ hSt3Wf hStStep3 hAr3Wf hArStep3 _ _
                have hStTot3 := PoolState.Extends.trans hStTot2 hStStep3
                have hArTot3 := ArenaState.Extends.trans hArCurExt hArStep3
                constructor
                · intro _ hm3
                  wp_unfold
                  refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                  have hm3Post0 := fmpzPolyUnaryPost_disjoint (m := m3) hNeDF
                    (by framecalc using hm3)
                  have hm3Post := withDom_atCap_to_at (m := m3) (by framecalc using hm3Post0)
                  have hm3L1 := fmpzPolyArrayAt_mono_sep hStStep3
                    (by framecalc using hm3Post : (FmpzPolyArrayAt st2 dcPtr DAcc ⋆ _) m3)
                  have hm3L2 := fmpzPolyArrayAt_mono_sep hStStep3
                    (by framecalc using hm3L1 : (FmpzPolyArrayAt st2 fcL (F.take j.toNat) ⋆ _) m3)
                  have hm3L3 := fmpzPolyArrayAt_mono_sep hStStep3
                    (by framecalc using hm3L2 :
                      (FmpzPolyArrayAt st2 (fcL + BitVec.ofNat 64 (24 * (j.toNat + 1)))
                        (F.drop (j.toNat + 1)) ⋆ _) m3)
                  have hm3F := biv_pack_split_idx hFnorm hFLLe hFL56 hjLt (m := m3)
                    (by rw [bv24_mul_eq] at hm3L3; framecalc using hm3L3)
                  apply hJoin m3
                  refine ⟨st3, ar3, hSt3Wf, hStTot3, hAr3Wf, hArTot3, ?_⟩
                  rw [fmpzPolyArrayAt_snoc, hDLen, ← hJsub24, bv24_mul_eq]; fperm hm3F
                · intro _ hm3
                  wp_unfold
                  refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                  have hm3Fail0 := fmpzPolyUnaryFail_disjoint (m := m3) hNeDF
                    (by framecalc using hm3)
                  have hm3Fail := withDom_slotCap_to_slot (m := m3) (by framecalc using hm3Fail0)
                  have hm3L1 := fmpzPolyArrayAt_mono_sep hStStep3
                    (by framecalc using hm3Fail : (FmpzPolyArrayAt st2 fcL (F.take j.toNat) ⋆ _) m3)
                  have hm3L2 := fmpzPolyArrayAt_mono_sep hStStep3
                    (by framecalc using hm3L1 :
                      (FmpzPolyArrayAt st2 (fcL + BitVec.ofNat 64 (24 * (j.toNat + 1)))
                        (F.drop (j.toNat + 1)) ⋆ _) m3)
                  have hm3F := biv_pack_split_idx hFnorm hFLLe hFL56 hjLt (m := m3)
                    (by rw [bv24_mul_eq] at hm3L2; framecalc using hm3L2)
                  have hm3Df := bivPolyEmptySlot_pack (by framecalc using hm3F :
                    (cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) 0#64 ⋆
                     cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆ _) m3)
                  obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hAr3Wf
                    (by framecalc using hm3Df : (FlintPolyCtxAt ctxPtr st3 ar3 ⋆
                      (FmpzPolySlot (dcPtr + (j - 1#64) * (24 : BitVec 64)) ⋆
                       FmpzPolyEmptySlotsAt (dcPtr + BitVec.ofNat 64 (24 * j.toNat))
                         (F.length - (j.toNat + 1)) ⋆ FmpzPolyArrayAt st2 dcPtr DAcc) ⋆ _) m3)
                  exact (hQ 0#64 st3 arRet m3 (Or.inl rfl) hSt3Wf hStTot3
                    hArRetWf (ArenaState.Extends.trans hArTot3 hArRetStep)).2 rfl (by fperm hmRet)
        · intro hGe
          have hjEq : j.toNat = F.length := by
            have hnot : ¬ j.toNat < F.length := by c0_grind
            omega
          rw [hjEq, Nat.sub_self, FmpzPolyEmptySlotsAt] at hmL
          obtain ⟨hst, hmE⟩ := store_cell64 (BitVec.ofNat 64 F.length - 1#64)
            (by framecalc using hmL : (cell64 (dfPtr + 8#64) 0#64 ⋆ _) ml)
          let mE := storeMem ml i64 (dfPtr + 8#64) (BitVec.ofNat 64 F.length - 1#64)
          refine ⟨hst, ?_⟩
          have hmRaw : (BivPolyRawAt stCur dfPtr DAcc ⋆ (FlintPolyCtxAt ctxPtr stCur arCur ⋆
              BivPolyAt stCur fPtr F ⋆ R)) mE := by
            have h0 : ((cell64 dfPtr dcPtr ⋆ cell64 (dfPtr + 8#64) (BitVec.ofNat 64 DAcc.length) ⋆
                cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
                FmpzPolyArrayAt stCur dcPtr DAcc ⋆
                FmpzPolySlotsAt (dcPtr + BitVec.ofNat 64 (24 * DAcc.length))
                  ((F.length - 1) - DAcc.length)) ⋆
                (FlintPolyCtxAt ctxPtr stCur arCur ⋆ BivPolyAt stCur fPtr F ⋆ R)) mE := by
              have hmE' : (cell64 (dfPtr + 8#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
                  (FlintPolyCtxAt ctxPtr stCur arCur ⋆ cell64 dfPtr dcPtr ⋆
                   cell64 (dfPtr + 16#64) (BitVec.ofNat 64 (F.length - 1)) ⋆
                   FmpzPolyArrayAt stCur dcPtr DAcc ⋆ BivPolyAt stCur fPtr F ⋆ R)) mE := by
                have hCellEq : cell64 (dfPtr + 8#64) (BitVec.ofNat 64 (F.length - 1)) =
                    cell64 (dfPtr + 8#64) (BitVec.ofNat 64 F.length - 1#64) := by rw [hSub1Bv]
                rw [hCellEq]; fperm hmE
              rw [hDLen, hjEq, Nat.sub_self, FmpzPolySlotsAt]; fperm hmE'
            rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
            exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨dcPtr, F.length - 1, by omega, by omega, hma⟩,
              hmb⟩
          apply wp_call_of_spec; apply hNorm; dsimp only [vals, Arg.val]
          refine ⟨stCur, DAcc, _, hStCurWf, hmRaw, ?_⟩
          intro mFin hmFin
          wp_unfold
          have hDerivEq : bivNormalise DAcc = bivDerivT F :=
            bivDerivT_eq_of_entries hFGt1 (by omega) (fun k hk1 hk2 => by
              have h := hDEnt k hk1 (by omega)
              rwa [list_getD_lt (by omega), list_getD_lt hk2] at h)
          rw [hDerivEq] at hmFin
          exact (hQ 1#64 stCur arCur mFin (Or.inr rfl) hStCurWf hStCurExt hArCurWf hArCurExt).1 rfl
            (by fperm hmFin)
      · intro _ hJ
        wp_unfold
        apply hJ 1#64 m1
        refine ⟨by decide, by simp; omega, st, ar1, [], hStWf, PoolState.Extends.refl st,
          hAr1Wf, hAr1Ext, rfl, fun k hk1 hk2 => by simp at hk2; omega, ?_⟩
        simp only [show (1#64 : BitVec 64).toNat = 1 by decide, Nat.sub_self,
          FmpzPolyArrayAt, bv24_zero]
        fperm hFlat1
    · intro hNe1 hm1
      wp_unfold
      refine ⟨fun _ => ?_, fun h => absurd h hNe1⟩
      have hm1Ctx := flintPolyCtx_repack (poolPtr := pool0) (arenaPtr := arena0) (m := m1)
        (by framecalc using hm1)
      exact (hQ 0#64 st ar1 m1 (Or.inl rfl) hStWf (PoolState.Extends.refl st) hAr1Wf hAr1Ext).2 rfl
        (by fperm hm1Ctx)

#assert_std3 brep_biv_deriv_t_wp

end LeanQbe.T.Examples.BRep.Proofs
