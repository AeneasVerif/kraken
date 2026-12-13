/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.BivPoly
public import LeanQbe.T.Examples.BRep.Spec.BivPoly
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
import LeanQbe.T.Examples.BRep.Proofs.BivPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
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
# FrameCalc V2 WP Combinators — Collins–Brown Subresultant PRS Helpers
  (`BRep/Proofs/BivPolySubresHelpers.lean`)

`Γ`-parametric `FrameCalc` V2 (`framecalc.check`, `framecalc.foldPk`, `<= std3`, `0 sorry`,
`#assert_std3`) WP proof for `brep_biv_subresultant_res_t_wp` (exact Sylvester resultant
`bivIsResultantT` + common-root vanishing) plus the complete `12/12` `brepBivPolySegCert`
composing `BivPolyWallWp`, `BivPolyCoreWp`, `BivPolyEvalWp`, `BivPolyRemWp`, and this module:
1. `brep_biv_subresultant_res_t_wp` (`11`)
2. `brepBivPoly_allFns_wf`, `brepBivPolySpecs_sigs`, `brepBivPolySegCert` (`12/12` functions)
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

/-! ## 1. Private Arithmetic, Heap, Arena, & `fmpz_poly` Helpers -/

private theorem bv24_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (24 * a) + BitVec.ofNat 64 (24 * b) =
      p + BitVec.ofNat 64 (24 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem bv24_step (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 (24 * k) + 24#64 = p + BitVec.ofNat 64 (24 * (k + 1)) := by
  have h := bv24_add p k 1; simpa using h

private theorem bv24_zero (p : BitVec 64) : p + BitVec.ofNat 64 (24 * 0) = p := by simp

public theorem bv24_mul_eq (k : BitVec 64) :
    k * (24 : BitVec 64) = BitVec.ofNat 64 (24 * k.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp [Nat.mul_comm]

public theorem bv_ult_eq_true_lt {a b : BitVec 64} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact of_decide_eq_true h

public theorem bv_ult_eq_false_le {a b : BitVec 64} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.le_of_not_lt (of_decide_eq_false h)

public theorem bv_ule_eq_true_le {a b : BitVec 64} (h : BitVec.ule a b = true) :
    a.toNat ≤ b.toNat := by
  unfold BitVec.ule at h; exact of_decide_eq_true h

public theorem bv_ule_eq_false_lt {a b : BitVec 64} (h : BitVec.ule a b = false) :
    b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.lt_of_not_le (of_decide_eq_false h)

private theorem bv_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - (1 : BitVec 64)).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp

private theorem bv_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

public theorem bv_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + (1 : BitVec 64)).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show ((1 : BitVec 64) : BitVec 64).toNat = 1 by decide,
    Nat.mod_eq_of_lt h]

public theorem bv_ofNat_sub1 {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 56) :
    BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [bv_sub1_toNat (by omega), hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem region24_to_cells {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    ∃ w0 w1 w2 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hm
  rcases xs with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩
  simp only [array64] at hxs
  have h1 : p + 8 = p + 8#64 := rfl
  have h2 : p + 8 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h1] at hxs; fperm hxs

private theorem region24_to_bivEmptySlot {p : BitVec 64} {m : Mem 64} (hm : region p 24 m) :
    BivPolyEmptySlot p m := region24_to_cells hm

private theorem region24_to_bivEmptySlot_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) : (BivPolyEmptySlot p ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, region24_to_bivEmptySlot h1, h2⟩

private theorem region24_init_slot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 0#64) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) ∧
    (FmpzPolySlot p ⋆ R)
      (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hr, hm2⟩
  obtain ⟨w0, w1, w2, hcells⟩ := region24_to_cells hr
  have hflat : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hcells, hm2⟩; fperm h0
  obtain ⟨hst0, hm1⟩ := store_cell64 0#64 (by framecalc using hflat : (cell64 p w0 ⋆ _) m)
  let m1' := storeMem m i64 p 0#64
  have hm1' : (cell64 p 0#64 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m1' := by
    fperm hm1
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

public theorem subres_init_4slots {p0 p1 p2 p3 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p0 24 ⋆ region p1 24 ⋆ region p2 24 ⋆ region p3 24 ⋆ R) m) :
    let m1 := storeMem (storeMem (storeMem m i64 p0 0#64) i64 (p0 + 8#64) 0#64) i64
      (p0 + 16#64) 0#64
    let m2 := storeMem (storeMem (storeMem m1 i64 p1 0#64) i64 (p1 + 8#64) 0#64) i64
      (p1 + 16#64) 0#64
    let m3 := storeMem (storeMem (storeMem m2 i64 p2 0#64) i64 (p2 + 8#64) 0#64) i64
      (p2 + 16#64) 0#64
    let m4 := storeMem (storeMem (storeMem m3 i64 p3 0#64) i64 (p3 + 8#64) 0#64) i64
      (p3 + 16#64) 0#64
    storeOk m i64 p0 ∧ storeOk (storeMem m i64 p0 0#64) i64 (p0 + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p0 0#64) i64 (p0 + 8#64) 0#64) i64 (p0 + 16#64) ∧
    storeOk m1 i64 p1 ∧ storeOk (storeMem m1 i64 p1 0#64) i64 (p1 + 8#64) ∧
    storeOk (storeMem (storeMem m1 i64 p1 0#64) i64 (p1 + 8#64) 0#64) i64 (p1 + 16#64) ∧
    storeOk m2 i64 p2 ∧ storeOk (storeMem m2 i64 p2 0#64) i64 (p2 + 8#64) ∧
    storeOk (storeMem (storeMem m2 i64 p2 0#64) i64 (p2 + 8#64) 0#64) i64 (p2 + 16#64) ∧
    storeOk m3 i64 p3 ∧ storeOk (storeMem m3 i64 p3 0#64) i64 (p3 + 8#64) ∧
    storeOk (storeMem (storeMem m3 i64 p3 0#64) i64 (p3 + 8#64) 0#64) i64 (p3 + 16#64) ∧
    (FmpzPolySlot p0 ⋆ FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ FmpzPolySlot p3 ⋆ R) m4 := by
  obtain ⟨a0, a1, a2, hm1⟩ := region24_init_slot
    (R := region p1 24 ⋆ region p2 24 ⋆ region p3 24 ⋆ R) (by fperm hm)
  obtain ⟨b0, b1, b2, hm2⟩ := region24_init_slot
    (R := FmpzPolySlot p0 ⋆ region p2 24 ⋆ region p3 24 ⋆ R) (by fperm hm1)
  obtain ⟨c0, c1, c2, hm3⟩ := region24_init_slot
    (R := FmpzPolySlot p0 ⋆ FmpzPolySlot p1 ⋆ region p3 24 ⋆ R) (by fperm hm2)
  obtain ⟨d0, d1, d2, hm4⟩ := region24_init_slot
    (R := FmpzPolySlot p0 ⋆ FmpzPolySlot p1 ⋆ FmpzPolySlot p2 ⋆ R) (by fperm hm3)
  exact ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2, d0, d1, d2, by fperm hm4⟩

private theorem arena_retire_pred {arenaPtr : BitVec 64} {ar : ArenaState}
    {P R : Mem 64 → Prop} {m : Mem 64} (hArWf : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ P ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ R) m := by
  obtain ⟨D, hD⟩ := withDom_intro (by fperm hm : (P ⋆ (FlintArenaAt arenaPtr ar ⋆ R)) m)
  have hM := withDom_toMemDom hD
  exact ⟨ar.retire D, ArenaState.Wf.retire hArWf, ArenaState.Extends.retire ar D,
    arena_absorb_memDom (by fperm hM)⟩

public theorem ctx_retire_pred {ctxPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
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
    rw [hp]
    constructor <;> intro h <;> fperm h

private theorem fmpzPolyArrayAt_snoc {st : PoolState} (p : BitVec 64) (A : BivZPoly)
    (c : FmpzPoly) :
    FmpzPolyArrayAt st p (A ++ [c]) =
      (FmpzPolyArrayAt st p A ⋆ FmpzPolyAt st (p + BitVec.ofNat 64 (24 * A.length)) c) := by
  rw [fmpzPolyArrayAt_append]
  funext m; apply propext; simp only [FmpzPolyArrayAt]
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

private theorem bivPolyAt_mono_sep {st st' : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BivPolyAt st p F ⋆ R) m) : (BivPolyAt st' p F ⋆ R) m :=
  sep_mono (fun _ h => bivPolyAt_mono hExt h) hm

private theorem fmpzPolyAt_to_withDom_slotCap {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    ∃ (al : Nat) (D : BitVec 64 → Prop), (WithDom (FmpzPolySlotCap p al) D ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hP, hm2⟩
  obtain ⟨al, hcap⟩ := fmpzPolyAt_to_atCap hP
  obtain ⟨D, hD⟩ := withDom_intro
    (sep_iff.mpr ⟨m1, m2, hu, hd, fmpzPolyAtCap_to_slotCap hcap, hm2⟩)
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

public theorem fmpzPolyAt_to_slot_sep {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) :
    (FmpzPolySlot p ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolyAt_to_slot h) hm

public theorem fmpzPolyEmptySlot_to_slot_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyEmptySlot p ⋆ R) m) : (FmpzPolySlot p ⋆ R) m :=
  sep_mono (fun _ h => fmpzPolyEmptySlot_to_slot h) hm

private theorem fmpzPolyAt_isNormal {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzPolyAt st p P ⋆ R) m) : zPolyIsNormal P := by
  rcases sep_iff.mp hm with ⟨_, _, _, _, h1, _⟩; exact h1.1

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
  have hmB : (BivPolyAt st p F ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆ R)) m := by fperm hm
  rcases sep_iff.mp hmB with ⟨mB, mR, huB, hdB, ⟨_, cPtr, alloc, _, _, hB⟩, hmR⟩
  have hFlat : (FlintPolyCtxAt ctxPtr st ar ⋆
      (FmpzPolyArrayAt st cPtr F ⋆
        FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (alloc - F.length)) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mB, mR, huB, hdB, hB, hmR⟩; fperm h0
  obtain ⟨ar', hAr'Wf, hExt, hRet⟩ := ctx_retire_pred hArWf hFlat
  have hEm := bivPolyEmptySlot_pack (by framecalc using hRet :
    (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 F.length) ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ _) m)
  exact ⟨ar', hAr'Wf, hExt, by fperm hEm⟩

public theorem bivPolyAt_load_len {st : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BivPolyAt st p F ⋆ R) m) :
    bivIsNormal F ∧ F.length < 2 ^ 56 ∧
      loadVal m i64 (p + (8 : BitVec 64)) = some (BitVec.ofNat 64 F.length) := by
  rcases sep_iff.mp hm with ⟨mB, mR, huB, hdB, ⟨hN, cPtr, al, hLe, h56, hB⟩, hmR⟩
  have hFlat : (cell64 (p + (8 : BitVec 64)) (BitVec.ofNat 64 F.length) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 al) ⋆ FmpzPolyArrayAt st cPtr F ⋆
       FmpzPolySlotsAt (cPtr + BitVec.ofNat 64 (24 * F.length)) (al - F.length) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mB, mR, huB, hdB, hB, hmR⟩; fperm h0
  exact ⟨hN, by omega, loadVal_cell64 hFlat⟩

public theorem bivPolyAt_singleton_unpack {st : PoolState} {p : BitVec 64} {b0 : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BivPolyAt st p [b0] ⋆ R) m) :
    ∃ (bc : BitVec 64) (ba : Nat),
      bivIsNormal [b0] ∧ 1 ≤ ba ∧ ba < 2 ^ 56 ∧
      (cell64 p bc ⋆ cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 ba) ⋆
       FmpzPolyAt st bc b0 ⋆ FmpzPolySlotsAt (bc + 24#64) (ba - 1) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨mB, mR, huB, hdB, ⟨hN, bc, ba, hLe, h56, hB⟩, hmR⟩
  refine ⟨bc, ba, hN, hLe, h56, ?_⟩
  have h0 := sep_iff.mpr ⟨mB, mR, huB, hdB, hB, hmR⟩
  simp only [List.length_singleton, FmpzPolyArrayAt] at h0; fperm h0

@[expose] public def BivBFrame (bPtr bc : BitVec 64) (ba : Nat) (B : BivZPoly) (st : PoolState) :
    Mem 64 → Prop :=
  cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
  cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆
  FmpzPolyArrayAt st bc (B.take (B.length - 1)) ⋆
  FmpzPolyAt st (bc + BitVec.ofNat 64 (24 * (B.length - 1))) (B.getD (B.length - 1) []) ⋆
  FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length)

public theorem bivBFrame_unpack {st : PoolState} {bPtr : BitVec 64} {B : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hBne : B ≠ []) (hm : (BivPolyAt st bPtr B ⋆ R) m) :
    ∃ (bc : BitVec 64) (ba : Nat),
      bivIsNormal B ∧ B.length ≤ ba ∧ ba < 2 ^ 56 ∧ (BivBFrame bPtr bc ba B st ⋆ R) m := by
  have hBPos : 0 < B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  rcases sep_iff.mp hm with ⟨mB, mR, huB, hdB, ⟨hBn, bc, ba, hLe, h56, hB⟩, hmR⟩
  refine ⟨bc, ba, hBn, hLe, h56, ?_⟩
  have h1 := fmpzPolyArrayAt_split_idx (st := st) (F := B) bc (i := B.length - 1) (by omega)
  rw [List.drop_of_length_le (by omega), FmpzPolyArrayAt, ← list_getD_lt (d := []) (by omega)] at h1
  have h0 : ((cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
      cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆ FmpzPolyArrayAt st bc B ⋆
      FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length)) ⋆ R) m :=
    sep_iff.mpr ⟨mB, mR, huB, hdB, hB, hmR⟩
  rw [h1] at h0; unfold BivBFrame; fperm h0

public theorem bivBFrame_pack {st : PoolState} {bPtr bc : BitVec 64} {ba : Nat} {B : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hBn : bivIsNormal B) (hBne : B ≠ [])
    (hLe : B.length ≤ ba) (h56 : ba < 2 ^ 56) (hm : (BivBFrame bPtr bc ba B st ⋆ R) m) :
    (BivPolyAt st bPtr B ⋆ R) m := by
  have hBPos : 0 < B.length := by cases B with | nil => exact absurd rfl hBne | cons _ _ => simp
  have h1 := fmpzPolyArrayAt_split_idx (st := st) (F := B) bc (i := B.length - 1) (by omega)
  rw [List.drop_of_length_le (by omega), FmpzPolyArrayAt, ← list_getD_lt (d := []) (by omega)] at h1
  unfold BivBFrame at hm
  have h0 : ((cell64 bPtr bc ⋆ cell64 (bPtr + 8#64) (BitVec.ofNat 64 B.length) ⋆
      cell64 (bPtr + 16#64) (BitVec.ofNat 64 ba) ⋆ FmpzPolyArrayAt st bc B ⋆
      FmpzPolySlotsAt (bc + BitVec.ofNat 64 (24 * B.length)) (ba - B.length)) ⋆ R) m := by
    rw [h1]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hBn, bc, ba, hLe, h56, hma⟩, hmb⟩

@[expose] public def subresOptRegion (p : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  if p = (0 : BitVec 64) then emp else region p n

private theorem subres_pack_raw {st : PoolState} {rPtr rcPtr : BitVec 64} {raCap len : Nat}
    {Rdiv : BivZPoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : Rdiv.length = len) (hLe : len ≤ raCap) (h56 : raCap < 2 ^ 56)
    (hm : (cell64 rPtr rcPtr ⋆ cell64 (rPtr + 8#64) (BitVec.ofNat 64 len) ⋆
      cell64 (rPtr + 16#64) (BitVec.ofNat 64 raCap) ⋆ FmpzPolyArrayAt st rcPtr Rdiv ⋆
      FmpzPolySlotsAt (rcPtr + BitVec.ofNat 64 (24 * len)) (raCap - len) ⋆ R) m) :
    (BivPolyRawAt st rPtr Rdiv ⋆ R) m := by
  have h0 : ((cell64 rPtr rcPtr ⋆ cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rdiv.length) ⋆
      cell64 (rPtr + 16#64) (BitVec.ofNat 64 raCap) ⋆ FmpzPolyArrayAt st rcPtr Rdiv ⋆
      FmpzPolySlotsAt (rcPtr + BitVec.ofNat 64 (24 * Rdiv.length))
        (raCap - Rdiv.length)) ⋆ R) m := by
    rw [hLen]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rcPtr, raCap, by omega, h56, hma⟩, hmb⟩

/-! ## 2. Pure Algebraic Helpers for `brep_biv_subresultant_res_t_wp` -/

private theorem zPolyMul_eq_ne_nil {Qp B A : FmpzPoly}
    (hEq : zPolyMul Qp B = A) (hAne : A ≠ []) : Qp ≠ [] := by
  intro h0; subst h0
  exact hAne (hEq.symm.trans (by simp [zPolyMul, zPolyMulRaw, zPolyNormalise]))

private theorem biv_rat_pow_step {init cur base : FmpzPoly} {k : Nat}
    (h : ∀ n : Int, (evalZPolyInt cur n : Rat) =
      (evalZPolyInt init n : Rat) * (evalZPolyInt base n : Rat) ^ k) :
    ∀ n : Int, (evalZPolyInt (zPolyMul cur base) n : Rat) =
      (evalZPolyInt init n : Rat) * (evalZPolyInt base n : Rat) ^ (k + 1) := fun n => by
  rw [evalZPolyInt_mul, Rat.intCast_mul, h n, Rat.pow_succ]; grind

private theorem biv_rat_div_step {Qp cur base : FmpzPoly} {k : Nat} {tgt : Int → Rat}
    (hMul : zPolyMul Qp base = cur)
    (h : ∀ n : Int, (evalZPolyInt cur n : Rat) * (evalZPolyInt base n : Rat) ^ k = tgt n) :
    ∀ n : Int, (evalZPolyInt Qp n : Rat) * (evalZPolyInt base n : Rat) ^ (k + 1) =
      tgt n := fun n => by
  have h1 : evalZPolyInt Qp n * evalZPolyInt base n = evalZPolyInt cur n := by
    rw [← evalZPolyInt_mul, hMul]
  have h2 : (evalZPolyInt Qp n : Rat) * (evalZPolyInt base n : Rat) =
      (evalZPolyInt cur n : Rat) := by
    rw [← Rat.intCast_mul, h1]
  rw [Rat.pow_succ, ← h n, ← h2]; grind

public theorem subres_case5a_sign0 {F G A0 : BivZPoly} {b0 : FmpzPoly} {sign0 : BitVec 64}
    (hCase0 : (F.length ≥ G.length ∧ A0 = F ∧ [b0] = G ∧ sign0 = 0#64) ∨
      (F.length < G.length ∧ A0 = G ∧ [b0] = F ∧
        sign0 = if ((BitVec.ofNat 64 (F.length - 1) &&&
          BitVec.ofNat 64 (G.length - 1)) &&& 1#64) ≠ 0#64 then 1#64 else 0#64)) :
    sign0 = 0#64 := by
  rcases hCase0 with ⟨_, _, _, hs⟩ | ⟨_, _, hBF, hs⟩
  · exact hs
  · subst hBF; simp at hs; exact hs

public theorem subres_case5a_post {F G A0 : BivZPoly} {b0 ResP : FmpzPoly} {sign0 : BitVec 64}
    (hFne : F ≠ []) (hGne : G ≠ [])
    (hCase0 : (F.length ≥ G.length ∧ A0 = F ∧ [b0] = G ∧ sign0 = 0#64) ∨
      (F.length < G.length ∧ A0 = G ∧ [b0] = F ∧
        sign0 = if ((BitVec.ofNat 64 (F.length - 1) &&&
          BitVec.ofNat 64 (G.length - 1)) &&& 1#64) ≠ 0#64 then 1#64 else 0#64))
    (hInt : ∀ n : Int, evalZPolyInt ResP n = polyIntPow (evalZPolyInt b0 n) (A0.length - 1))
    (hReal : ∀ s : CReal, evalZPolyCReal ResP s = crealPow (evalZPolyCReal b0 s) (A0.length - 1)) :
    bivIsResultantT F G ResP ∧
    ((F.length ≠ 1 ∨ G.length ≠ 1) →
      ∀ s t : CReal, evalBivZPolyCReal F s t = (0 : CReal) →
        evalBivZPolyCReal G s t = (0 : CReal) → evalZPolyCReal ResP s = (0 : CReal)) := by
  constructor
  · rcases hCase0 with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩
    · exact bivIsResultantT_const_right hFne hInt
    · exact bivIsResultantT_const_left hGne hInt
  · intro hNot11 s t hF0 hG0
    have hA2 : 2 ≤ A0.length := by
      rcases hCase0 with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩
      · cases A0 with
        | nil => exact absurd rfl hFne
        | cons _ xs => cases xs with | nil => simp at hNot11 | cons _ _ => simp
      · cases A0 with
        | nil => exact absurd rfl hGne
        | cons _ xs => cases xs with | nil => simp at hNot11 | cons _ _ => simp
    have hb0s : evalZPolyCReal b0 s = (0 : CReal) := by
      have hB0ev : evalBivZPolyCReal [b0] s t = (0 : CReal) := by
        rcases hCase0 with ⟨_, _, hBG, _⟩ | ⟨_, _, hBF, _⟩
        · rwa [hBG]
        · rwa [hBF]
      simp only [evalBivZPolyCReal] at hB0ev; grind
    rw [hReal s, hb0s, crealPow_zero_pos (by omega)]

/-! ## 3. Reusable `AlgPoolMono` & OOM-Short-Circuiting WP Combinators -/

public class AlgPoolMono (P : PoolState → Mem 64 → Prop) : Prop where
  mono : ∀ ⦃s1 s2 : PoolState⦄ ⦃m : Mem 64⦄, s1.Extends s2 → P s1 m → P s2 m

private theorem algPoolMono_sep {R : PoolState → Mem 64 → Prop} [AlgPoolMono R] {P : Mem 64 → Prop}
    {s1 s2 : PoolState} {m : Mem 64} (hExt : s1.Extends s2) (hm : (R s1 ⋆ P) m) :
    (R s2 ⋆ P) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, AlgPoolMono.mono hExt h1, h2⟩

public instance (priority := low) (P : Mem 64 → Prop) : AlgPoolMono (fun _ => P) :=
  ⟨fun _ _ _ _ h => h⟩

public instance (P Q : PoolState → Mem 64 → Prop) [AlgPoolMono P] [AlgPoolMono Q] :
    AlgPoolMono (fun st => P st ⋆ Q st) :=
  ⟨fun _ _ _ hExt hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, AlgPoolMono.mono hExt h1, AlgPoolMono.mono hExt h2⟩⟩

public instance (p : BitVec 64) (P : FmpzPoly) : AlgPoolMono (fun st => FmpzPolyAt st p P) :=
  ⟨fun _ _ _ hExt hm => FmpzPolyAt.mono hExt hm⟩

public instance (p : BitVec 64) (F : BivZPoly) : AlgPoolMono (fun st => FmpzPolyArrayAt st p F) :=
  ⟨fun _ _ _ hExt hm => fmpzPolyArrayAt_mono hExt hm⟩

public instance (p : BitVec 64) (F : BivZPoly) : AlgPoolMono (fun st => BivPolyAt st p F) :=
  ⟨fun _ _ _ hExt hm => bivPolyAt_mono hExt hm⟩

public abbrev ifZeroRet0 (next : Expr Val Cont [i64]) : Tup Val [i64] → Expr Val Cont [i64] :=
  fun p => Expr.let_ (ts := [.bool]) ⟨.cmp .eq i64, (Arg.var p.fst, Arg.imm 0, ())⟩
    (fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 0, ())) next)

public abbrev ifNeOneRet0 (next : Expr Val Cont [i64]) : Tup Val [i64] → Expr Val Cont [i64] :=
  fun p => Expr.let_ (ts := [.bool]) ⟨.cmp .ne i64, (Arg.var p.fst, Arg.imm 1, ())⟩
    (fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 0, ())) next)

public abbrev loadField8 (ptr : BitVec 64) (k : BitVec 64 → Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var ptr, Arg.imm 8, ())⟩ fun p =>
    Expr.load i64 (Arg.var p.fst) k

public abbrev subresPowExpr (ctxPtr tmpPtr dstPtr basePtr lim : BitVec 64)
    (after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons
      (fun p =>
        Expr.let_ (ts := [.bool]) ⟨.cmp .ult i64, (Arg.var p.fst, Arg.var lim, ())⟩ fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
              (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var dstPtr, Arg.var basePtr, ())
              (ifZeroRet0 (loadField8 ctxPtr fun v =>
                Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                  (Arg.var v, Arg.var dstPtr, Arg.var tmpPtr, ())
                  (ifZeroRet0 (Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩
                    fun k1 => Expr.jump Js.fst (Arg.var k1.fst, ()))))))
            after)
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

public abbrev subresDivPowExpr (ctxPtr tmpPtr dstPtr basePtr lim : BitVec 64)
    (after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons
      (fun p =>
        Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p1 =>
          Expr.let_ (ts := [.bool]) ⟨.cmp .ult i64, (Arg.var p1.fst, Arg.var lim, ())⟩ fun c =>
            Expr.jnz (Arg.var c.fst)
              (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_divexact"
                (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var dstPtr, Arg.var basePtr, ())
                (ifZeroRet0 (loadField8 ctxPtr fun v =>
                  Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                    (Arg.var v, Arg.var dstPtr, Arg.var tmpPtr, ())
                    (ifZeroRet0 (Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩
                      fun p2 => Expr.jump Js.fst (Arg.var p2.fst, ()))))))
              after)
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

public abbrev subresPowArr0Expr (ctxPtr tmpPtr resPtr bPtr lim : BitVec 64)
    (after : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons
      (fun p =>
        Expr.let_ (ts := [.bool]) ⟨.cmp .ult i64, (Arg.var p.fst, Arg.var lim, ())⟩ fun c =>
          Expr.jnz (Arg.var c.fst)
            (Expr.load i64 (Arg.var bPtr) fun bc =>
              Expr.let_ (ts := [i64]) ⟨.sext 32 64, (Arg.imm 0, ())⟩ fun z64 =>
                Expr.let_ (ts := [i64]) ⟨.mul i64, (Arg.var z64.fst, Arg.imm 24, ())⟩ fun off =>
                  Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var bc, Arg.var off.fst, ())⟩ fun p0 =>
                    Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
                      (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var resPtr, Arg.var p0.fst, ())
                      (ifZeroRet0 (loadField8 ctxPtr fun v =>
                        Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                          (Arg.var v, Arg.var resPtr, Arg.var tmpPtr, ())
                          (ifZeroRet0 (Expr.let_ (ts := [i64])
                            ⟨.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun pf1 =>
                              Expr.jump Js.fst (Arg.var pf1.fst, ()))))))
            after)
      Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

public abbrev subresOptNegRet1Expr (ctxPtr tmpPtr resPtr sign : BitVec 64) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 1, ())) Blocks.nil)
    (fun Js =>
      Expr.let_ (ts := [.bool]) ⟨.cmp .ne i64, (Arg.var sign, Arg.imm 0, ())⟩ fun c =>
        Expr.jnz (Arg.var c.fst)
          (Expr.call (as := [i64, i64, i64]) "fmpz_poly_neg"
            (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var resPtr, ())
            (ifZeroRet0 (loadField8 ctxPtr fun v =>
              Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                (Arg.var v, Arg.var resPtr, Arg.var tmpPtr, ())
                (ifZeroRet0 (Expr.jump Js.fst ())))))
          (Expr.jump Js.fst ()))

private theorem wp_ifZeroRet0_one {Γ : Env} {Q : Post [i64]} {X : XPost}
    {next : Expr Val Cont [i64]} {m : Mem 64} (h : wp Γ Q X next m) :
    wp Γ Q X (ifZeroRet0 next (1#64, ())) m := by
  dsimp only [ifZeroRet0]; wp_unfold; exact ⟨fun h0 => absurd h0 (by decide), fun _ => h⟩

private theorem wp_ifZeroRet0_zero {Γ : Env} {Q : Post [i64]} {X : XPost}
    {next : Expr Val Cont [i64]} {m : Mem 64} (h : Q (0#64, ()) m) :
    wp Γ Q X (ifZeroRet0 next (0#64, ())) m := by
  dsimp only [ifZeroRet0]; wp_unfold; exact ⟨fun _ => h, fun h0 => absurd rfl h0⟩

public theorem wp_ifNeOneRet0_one {Γ : Env} {Q : Post [i64]} {X : XPost}
    {next : Expr Val Cont [i64]} {m : Mem 64} (h : wp Γ Q X next m) :
    wp Γ Q X (ifNeOneRet0 next (1#64, ())) m := by
  dsimp only [ifNeOneRet0]; wp_unfold; exact ⟨fun h0 => absurd rfl h0, fun _ => h⟩

public theorem wp_ifNeOneRet0_ne {Γ : Env} {Q : Post [i64]} {X : XPost}
    {next : Expr Val Cont [i64]} {rc : BitVec 64} {m : Mem 64} (hne : rc ≠ 1#64)
    (h : Q (0#64, ()) m) : wp Γ Q X (ifNeOneRet0 next (rc, ())) m := by
  dsimp only [ifNeOneRet0]; wp_unfold; exact ⟨fun _ => h, fun h0 => absurd h0 hne⟩

public theorem wp_arena_alloc_ctx24 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr : BitVec 64} {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ R) m)
    (hCont : ∀ p ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ subresOptRegion p 24 ⋆ R) m' →
      wp Γ Q X (k (p, ())) m') :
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
      (by unfold subresOptRegion; rw [ite_eq_left (by decide)]; fperm hRep)
  · have hRep := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using hm')
    exact hCont p (ar.bump 24) m' hAr'Wf hArStep
      (by unfold subresOptRegion; rw [ite_eq_right (by simpa using hpNe)]; fperm hRep)

public theorem wp_zpoly_zero_sep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pPtr : BitVec 64} {st : PoolState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hZero : Γ.Has "fmpz_poly_zero" fmpzPolyZeroSpec) (hStWf : st.Wf)
    (hm : (FmpzPolySlot pPtr ⋆ R) m)
    (hCont : ∀ m', (FmpzPolyAt st pPtr [] ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64]) "fmpz_poly_zero" (Arg.var pPtr, ()) k) m := by
  apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
  exact ⟨st, R, hStWf, hm, fun m' hm' => hCont m' hm'⟩

private theorem wp_zpoly_is_zero_sep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pPtr : BitVec 64} {st : PoolState} {P : FmpzPoly} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec) (hStWf : st.Wf)
    (hm : (FmpzPolyAt st pPtr P ⋆ R) m)
    (hZeroP : P = [] → wp Γ Q X (k (1#64, ())) m)
    (hNzP : P ≠ [] → wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64]) "fmpz_poly_is_zero" (Arg.var pPtr, ()) k) m := by
  apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
  refine ⟨st, P, R, hStWf, hm, ?_⟩
  by_cases hP : P = []
  · rw [ite_eq_left hP]; exact hZeroP hP
  · rw [ite_eq_right hP]; exact hNzP hP

public theorem wp_subres_one_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} {next : Expr Val Cont [i64]}
    (hOne : Γ.Has "fmpz_poly_one" fmpzPolyOneSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆ R) m)
    (hOom : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ FmpzPolySlot dstPtr ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ FmpzPolyAt st dstPtr zPolyOne ⋆ R) m' → wp Γ Q X next m') :
    ∃ v, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v ∧
      wp Γ Q X (Expr.call (as := [i64, i64]) "fmpz_poly_one"
        (Arg.var v, Arg.var dstPtr, ()) (ifZeroRet0 next)) m := by
  obtain ⟨poolPtr, arenaPtr, hmUnp⟩ := flintPolyCtx_unpack
    (by fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆ (FmpzPolySlot dstPtr ⋆ R)) m)
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hmUnp : (FmpzPolySlot dstPtr ⋆ _) m)
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hmUnp), ?_⟩
  apply wp_call_of_spec; apply hOne; dsimp only [vals, Arg.val]
  refine ⟨st, ar, alD, dD, _, hStWf, hArWf, by framecalc using hmDom, ?_⟩
  intro rc ar' al' d' m' _ hAr'Wf hArStep _ _; constructor
  · intro _ hm'
    have h2 := withDom_atCap_to_at (m := m') (by framecalc using hm')
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact wp_ifZeroRet0_one (hOk ar' m' hAr'Wf hArStep (by fperm h3))
  · intro _ hm'
    have h2 := withDom_slotCap_to_slot (m := m') (by framecalc using hm')
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact wp_ifZeroRet0_zero (hOom ar' m' hAr'Wf hArStep (by fperm h3))

public theorem wp_subres_set_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr srcPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {R : Mem 64 → Prop} {m : Mem 64} {next : Expr Val Cont [i64]}
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆ FmpzPolyAt st srcPtr A ⋆ R) m)
    (hOom : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ FmpzPolySlot dstPtr ⋆ FmpzPolyAt st srcPtr A ⋆ R) m' →
      Q (0#64, ()) m')
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ FmpzPolyAt st dstPtr A ⋆ FmpzPolyAt st srcPtr A ⋆ R) m' →
      wp Γ Q X next m') :
    ∃ v, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
        (Arg.var v, Arg.var dstPtr, Arg.var srcPtr, ()) (ifZeroRet0 next)) m := by
  obtain ⟨poolPtr, arenaPtr, hmUnp⟩ := flintPolyCtx_unpack
    (by fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆
      (FmpzPolySlot dstPtr ⋆ FmpzPolyAt st srcPtr A ⋆ R)) m)
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hmUnp : (FmpzPolySlot dstPtr ⋆ _) m)
  obtain ⟨hNe, hmPre⟩ := fmpzPolyUnaryPre_disjoint (by framecalc using hmDom :
    (WithDom (FmpzPolySlotCap dstPtr alD) dD ⋆ FmpzPolyAt st srcPtr A ⋆ _) m)
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hmUnp), ?_⟩
  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, alD, dD, _, hStWf, hArWf, by framecalc using hmPre, ?_⟩
  intro rc ar' al' d' m' _ hAr'Wf hArStep _ _; constructor
  · intro _ hm'
    have h1 := fmpzPolyUnaryPost_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_atCap_to_at (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact wp_ifZeroRet0_one (hOk ar' m' hAr'Wf hArStep (by fperm h3))
  · intro _ hm'
    have h1 := fmpzPolyUnaryFail_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_slotCap_to_slot (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact wp_ifZeroRet0_zero (hOom ar' m' hAr'Wf hArStep (by fperm h3))

private theorem wp_subres_set_arr_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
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
          (ifZeroRet0 next)) m := by
  obtain ⟨poolPtr, arenaPtr, hmUnp⟩ := flintPolyCtx_unpack
    (by fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆ (cell64 rPtr rcPtr ⋆
      FmpzPolyAt st (rcPtr + idx * (24 : BitVec 64)) oldA ⋆ FmpzPolyAt st srcPtr A ⋆ R)) m)
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolyAt_to_withDom_slotCap
    (by framecalc using hmUnp : (FmpzPolyAt st (rcPtr + idx * (24 : BitVec 64)) oldA ⋆ _) m)
  obtain ⟨hNe, hmPre⟩ := fmpzPolyUnaryPre_disjoint (by framecalc using hmDom :
    (WithDom (FmpzPolySlotCap (rcPtr + idx * (24 : BitVec 64)) alD) dD ⋆
      FmpzPolyAt st srcPtr A ⋆ _) m)
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hmUnp),
    rcPtr, loadVal_cell64 (by framecalc using hmUnp), ?_⟩
  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, alD, dD, _, hStWf, hArWf, by framecalc using hmPre, ?_⟩
  intro rc ar' al' d' m' _ hAr'Wf hArStep _ _; constructor
  · intro _ hm'
    have h1 := fmpzPolyUnaryPost_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_atCap_to_at (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact wp_ifZeroRet0_one (hOk ar' m' hAr'Wf hArStep (by fperm h3))
  · intro _ hm'
    have h1 := fmpzPolyUnaryFail_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_slotCap_to_slot (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact wp_ifZeroRet0_zero (hOom ar' m' hAr'Wf hArStep (by fperm h3))

public theorem wp_subres_set_from_arr_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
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
          (ifZeroRet0 next)) m := by
  obtain ⟨poolPtr, arenaPtr, hmUnp⟩ := flintPolyCtx_unpack
    (by fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆ (FmpzPolySlot dstPtr ⋆ cell64 srcBase srcC ⋆
      FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ R)) m)
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hmUnp : (FmpzPolySlot dstPtr ⋆ _) m)
  obtain ⟨hNe, hmPre⟩ := fmpzPolyUnaryPre_disjoint (by framecalc using hmDom :
    (WithDom (FmpzPolySlotCap dstPtr alD) dD ⋆
      FmpzPolyAt st (srcC + idx * (24 : BitVec 64)) A ⋆ _) m)
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hmUnp),
    srcC, loadVal_cell64 (by framecalc using hmUnp), ?_⟩
  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, alD, dD, _, hStWf, hArWf, by framecalc using hmPre, ?_⟩
  intro rc ar' al' d' m' _ hAr'Wf hArStep _ _; constructor
  · intro _ hm'
    have h1 := fmpzPolyUnaryPost_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_atCap_to_at (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact wp_ifZeroRet0_one (hOk ar' m' hAr'Wf hArStep (by fperm h3))
  · intro _ hm'
    have h1 := fmpzPolyUnaryFail_disjoint (m := m') hNe (by framecalc using hm')
    have h2 := withDom_slotCap_to_slot (m := m') (by framecalc using h1)
    have h3 := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using h2)
    exact wp_ifZeroRet0_zero (hOom ar' m' hAr'Wf hArStep (by fperm h3))

private theorem wp_subres_biv_set_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr srcPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {F : BivZPoly} {R : Mem 64 → Prop} {m : Mem 64} {next : Expr Val Cont [i64]}
    (hBivSet : Γ.Has "brep_biv_set" brepBivSetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyEmptySlot dstPtr ⋆ BivPolyAt st srcPtr F ⋆ R) m)
    (hOom : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ BivPolyEmptySlot dstPtr ⋆ BivPolyAt st srcPtr F ⋆ R) m' →
      Q (0#64, ()) m')
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ BivPolyAt st dstPtr F ⋆ BivPolyAt st srcPtr F ⋆ R) m' →
      wp Γ Q X next m') :
    ∃ v, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "brep_biv_set"
        (Arg.var v, Arg.var dstPtr, Arg.var srcPtr, ()) (ifNeOneRet0 next)) m := by
  obtain ⟨poolPtr, arenaPtr, hmUnp⟩ := flintPolyCtx_unpack
    (by fperm hm : (FlintPolyCtxAt ctxPtr st ar ⋆
      (BivPolyEmptySlot dstPtr ⋆ BivPolyAt st srcPtr F ⋆ R)) m)
  refine ⟨arenaPtr, loadVal_cell64 (by framecalc using hmUnp), ?_⟩
  apply wp_call_of_spec; apply hBivSet; dsimp only [vals, Arg.val]
  refine ⟨st, ar, F, _, hStWf, hArWf, by framecalc using hmUnp, ?_⟩
  intro rc ar' m' _ hAr'Wf hArStep; constructor
  · intro h1 hm'; subst h1
    have hRep := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using hm')
    exact wp_ifNeOneRet0_one (hOk ar' m' hAr'Wf hArStep (by fperm hRep))
  · intro h0 hm'; subst h0
    have hRep := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
      (by framecalc using hm')
    exact wp_ifNeOneRet0_ne (by decide) (hOom ar' m' hAr'Wf hArStep (by fperm hRep))

private theorem wp_subres_mul_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {R : PoolState → Mem 64 → Prop} [AlgPoolMono R] {m : Mem 64}
    {next : Expr Val Cont [i64]}
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R st) m)
    (hOom : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' dstPtr (zPolyMul A B) ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
      (Arg.var ctxPtr, Arg.var dstPtr, Arg.var aPtr, Arg.var bPtr, ()) (ifZeroRet0 next)) m := by
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hm : (FmpzPolySlot dstPtr ⋆ _) m)
  obtain ⟨h1, h2, h3, hmPre⟩ := fmpzPolyBinPre_disjoint (by framecalc using hmDom :
    (WithDom (FmpzPolySlotCap dstPtr alD) dD ⋆ FmpzPolyAt st aPtr A ⋆
      FmpzPolyAt st bPtr B ⋆ _) m)
  apply wp_call_of_spec; apply hMul; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, B, alD, dD, R st, hStWf, hArWf, by fperm hmPre, ?_⟩
  intro rc st' ar' al' d' m' _ hSt'Wf hStStep hAr'Wf hArStep _ _; constructor
  · intro _ hm'
    have hp0 := fmpzPolyBinPost_disjoint (m := m') h1 h2 h3 (by framecalc using hm')
    have hp1 := withDom_atCap_to_at (m := m') (by framecalc using hp0)
    have hp2 := algPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact wp_ifZeroRet0_one (hOk st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2))
  · intro _ hm'
    have hp0 := fmpzPolyBinFail_disjoint (m := m') h1 h2 h3 (by framecalc using hm')
    have hp1 := withDom_slotCap_to_slot (m := m') (by framecalc using hp0)
    have hp2 := algPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact wp_ifZeroRet0_zero (hOom st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2))

private theorem wp_subres_divexact_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr aPtr bPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {R : PoolState → Mem 64 → Prop} [AlgPoolMono R] {m : Mem 64}
    {next : Expr Val Cont [i64]}
    (hDiv : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆
      FmpzPolyAt st aPtr A ⋆ FmpzPolyAt st bPtr B ⋆ R st) m)
    (hOom : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' Qp m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (B ≠ [] → zPolyMul Qp B = A) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' dstPtr Qp ⋆
       FmpzPolyAt st' aPtr A ⋆ FmpzPolyAt st' bPtr B ⋆ R st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_divexact"
      (Arg.var ctxPtr, Arg.var dstPtr, Arg.var aPtr, Arg.var bPtr, ()) (ifZeroRet0 next)) m := by
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hm : (FmpzPolySlot dstPtr ⋆ _) m)
  obtain ⟨h1, h2, h3, hmPre⟩ := fmpzPolyBinPre_disjoint (by framecalc using hmDom :
    (WithDom (FmpzPolySlotCap dstPtr alD) dD ⋆ FmpzPolyAt st aPtr A ⋆
      FmpzPolyAt st bPtr B ⋆ _) m)
  apply wp_call_of_spec; apply hDiv; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, B, alD, dD, R st, hStWf, hArWf, by fperm hmPre, ?_⟩
  dsimp only; intro rc st' ar' al' d' m' _ hSt'Wf hStStep hAr'Wf hArStep _ _; constructor
  · intro _ Qp hBne hMulEq hm'
    have hp0 := fmpzPolyBinPost_disjoint (m := m') h1 h2 h3 (by framecalc using hm')
    have hp1 := withDom_atCap_to_at (m := m') (by framecalc using hp0)
    have hp2 := algPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact wp_ifZeroRet0_one
      (hOk st' ar' Qp m' hSt'Wf hStStep hAr'Wf hArStep (fun _ => hMulEq) (by fperm hp2))
  · intro _ hm'
    have hp0 := fmpzPolyBinFail_disjoint (m := m') h1 h2 h3 (by framecalc using hm')
    have hp1 := withDom_slotCap_to_slot (m := m') (by framecalc using hp0)
    have hp2 := algPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact wp_ifZeroRet0_zero (hOom st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2))

private theorem wp_subres_neg_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr dstPtr aPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {R : PoolState → Mem 64 → Prop} [AlgPoolMono R] {m : Mem 64}
    {next : Expr Val Cont [i64]}
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot dstPtr ⋆ FmpzPolyAt st aPtr A ⋆ R st) m)
    (hOom : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆
       FmpzPolyAt st' aPtr A ⋆ R st') m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' dstPtr (zPolyNeg A) ⋆
       FmpzPolyAt st' aPtr A ⋆ R st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_neg"
      (Arg.var ctxPtr, Arg.var dstPtr, Arg.var aPtr, ()) (ifZeroRet0 next)) m := by
  obtain ⟨alD, dD, hmDom⟩ := fmpzPolySlot_to_withDom_slotCap
    (by framecalc using hm : (FmpzPolySlot dstPtr ⋆ _) m)
  obtain ⟨hNe, hmPre⟩ := fmpzPolyUnaryPre_disjoint (by framecalc using hmDom :
    (WithDom (FmpzPolySlotCap dstPtr alD) dD ⋆ FmpzPolyAt st aPtr A ⋆ _) m)
  apply wp_call_of_spec; apply hNeg; dsimp only [vals, Arg.val]
  refine ⟨st, ar, A, alD, dD, R st, hStWf, hArWf, by fperm hmPre, ?_⟩
  intro rc st' ar' al' d' m' _ hSt'Wf hStStep hAr'Wf hArStep _ _; constructor
  · intro _ hm'
    have hp0 := fmpzPolyUnaryPost_disjoint (m := m') hNe (by framecalc using hm')
    have hp1 := withDom_atCap_to_at (m := m') (by framecalc using hp0)
    have hp2 := algPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact wp_ifZeroRet0_one (hOk st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2))
  · intro _ hm'
    have hp0 := fmpzPolyUnaryFail_disjoint (m := m') hNe (by framecalc using hm')
    have hp1 := withDom_slotCap_to_slot (m := m') (by framecalc using hp0)
    have hp2 := algPoolMono_sep hStStep (by framecalc using hp1 : (R st ⋆ _) m')
    exact wp_ifZeroRet0_zero (hOom st' ar' m' hSt'Wf hStStep hAr'Wf hArStep (by fperm hp2))

/-! ### Two-Step Combo Combinators (`op` into `tmp`, then `set` back to target) -/

private theorem wp_subres_mul_copy_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr dstPtr srcPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest] {m : Mem 64}
    {next : Expr Val Cont [i64]}
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot tmpPtr ⋆
      FmpzPolyAt st dstPtr A ⋆ FmpzPolyAt st srcPtr B ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot tmpPtr ⋆
       FmpzPolyAt st' dstPtr (zPolyMul A B) ⋆ FmpzPolyAt st' srcPtr B ⋆ Rest st') m' →
      wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
      (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var dstPtr, Arg.var srcPtr, ())
      (ifZeroRet0 (loadField8 ctxPtr fun v =>
        Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
          (Arg.var v, Arg.var dstPtr, Arg.var tmpPtr, ()) (ifZeroRet0 next)))) m := by
  apply wp_subres_mul_oom (R := Rest) hMul hStWf hArWf hm
    (fun st1 ar1 m1 h1 h2 h3 h4 hm1 => by
      have hSl := fmpzPolyAt_to_slot_sep (by framecalc using hm1 : (FmpzPolyAt st1 dstPtr A ⋆ _) m1)
      exact hOom h1 h2 h3 h4 (by framecalc using hSl))
  intro st1 ar1 m1 hSt1Wf hStS1 hAr1Wf hArS1 hm1; wp_unfold
  have hSl := fmpzPolyAt_to_slot_sep (by framecalc using hm1 : (FmpzPolyAt st1 dstPtr A ⋆ _) m1)
  apply wp_subres_set_oom hSet hSt1Wf hAr1Wf (by fperm hSl)
    (fun ar2 m2 hAr2Wf hArS2 hm2 => by
      exact hOom hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2)
        (by framecalc using hm2))
  intro ar2 m2 hAr2Wf hArS2 hm2
  have hTmp := fmpzPolyAt_to_slot_sep
    (by framecalc using hm2 : (FmpzPolyAt st1 tmpPtr (zPolyMul A B) ⋆ _) m2)
  exact hOk st1 ar2 m2 hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2) (by fperm hTmp)

private theorem wp_subres_div_copy_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr dstPtr srcPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest] {m : Mem 64}
    {next : Expr Val Cont [i64]}
    (hDiv : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot tmpPtr ⋆
      FmpzPolyAt st dstPtr A ⋆ FmpzPolyAt st srcPtr B ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' Qp m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (B ≠ [] → zPolyMul Qp B = A) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot tmpPtr ⋆
       FmpzPolyAt st' dstPtr Qp ⋆ FmpzPolyAt st' srcPtr B ⋆ Rest st') m' →
      wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_divexact"
      (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var dstPtr, Arg.var srcPtr, ())
      (ifZeroRet0 (loadField8 ctxPtr fun v =>
        Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
          (Arg.var v, Arg.var dstPtr, Arg.var tmpPtr, ()) (ifZeroRet0 next)))) m := by
  apply wp_subres_divexact_oom (R := Rest) hDiv hStWf hArWf hm
    (fun st1 ar1 m1 h1 h2 h3 h4 hm1 => by
      have hSl := fmpzPolyAt_to_slot_sep (by framecalc using hm1 : (FmpzPolyAt st1 dstPtr A ⋆ _) m1)
      exact hOom h1 h2 h3 h4 (by framecalc using hSl))
  intro st1 ar1 Qp m1 hSt1Wf hStS1 hAr1Wf hArS1 hQpMul hm1; wp_unfold
  have hSl := fmpzPolyAt_to_slot_sep (by framecalc using hm1 : (FmpzPolyAt st1 dstPtr A ⋆ _) m1)
  apply wp_subres_set_oom hSet hSt1Wf hAr1Wf (by fperm hSl)
    (fun ar2 m2 hAr2Wf hArS2 hm2 => by
      exact hOom hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2)
        (by framecalc using hm2))
  intro ar2 m2 hAr2Wf hArS2 hm2
  have hTmp := fmpzPolyAt_to_slot_sep (by framecalc using hm2 : (FmpzPolyAt st1 tmpPtr Qp ⋆ _) m2)
  exact hOk st1 ar2 Qp m2 hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2) hQpMul
    (by fperm hTmp)

private theorem wp_subres_neg_copy_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr dstPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest] {m : Mem 64}
    {next : Expr Val Cont [i64]}
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot tmpPtr ⋆
      FmpzPolyAt st dstPtr A ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot tmpPtr ⋆
       FmpzPolyAt st' dstPtr (zPolyNeg A) ⋆ Rest st') m' → wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) "fmpz_poly_neg"
      (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var dstPtr, ())
      (ifZeroRet0 (loadField8 ctxPtr fun v =>
        Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
          (Arg.var v, Arg.var dstPtr, Arg.var tmpPtr, ()) (ifZeroRet0 next)))) m := by
  apply wp_subres_neg_oom (R := Rest) hNeg hStWf hArWf hm
    (fun st1 ar1 m1 h1 h2 h3 h4 hm1 => by
      have hSl := fmpzPolyAt_to_slot_sep (by framecalc using hm1 : (FmpzPolyAt st1 dstPtr A ⋆ _) m1)
      exact hOom h1 h2 h3 h4 (by framecalc using hSl))
  intro st1 ar1 m1 hSt1Wf hStS1 hAr1Wf hArS1 hm1; wp_unfold
  have hSl := fmpzPolyAt_to_slot_sep (by framecalc using hm1 : (FmpzPolyAt st1 dstPtr A ⋆ _) m1)
  apply wp_subres_set_oom hSet hSt1Wf hAr1Wf (by fperm hSl)
    (fun ar2 m2 hAr2Wf hArS2 hm2 => by
      exact hOom hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2)
        (by framecalc using hm2))
  intro ar2 m2 hAr2Wf hArS2 hm2
  have hTmp := fmpzPolyAt_to_slot_sep
    (by framecalc using hm2 : (FmpzPolyAt st1 tmpPtr (zPolyNeg A) ⋆ _) m2)
  exact hOk st1 ar2 m2 hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2) (by fperm hTmp)

private theorem wp_subres_div_arr_oom {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr rPtr rcPtr j divPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A D : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest] {m : Mem 64}
    {next : Expr Val Cont [i64]}
    (hDiv : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot tmpPtr ⋆ cell64 rPtr rcPtr ⋆
      FmpzPolyAt st (rcPtr + j * (24 : BitVec 64)) A ⋆ FmpzPolyAt st divPtr D ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' Qp m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (D ≠ [] → zPolyMul Qp D = A) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot tmpPtr ⋆ cell64 rPtr rcPtr ⋆
       FmpzPolyAt st' (rcPtr + j * (24 : BitVec 64)) Qp ⋆ FmpzPolyAt st' divPtr D ⋆ Rest st') m' →
      wp Γ Q X next m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_divexact"
      (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var (rcPtr + j * (24 : BitVec 64)), Arg.var divPtr, ())
      (ifZeroRet0 (loadField8 ctxPtr fun v1 =>
        Expr.load i64 (Arg.var rPtr) fun v2 =>
          Expr.let_ (ts := [i64]) ⟨.mul i64, (Arg.var j, Arg.imm 24, ())⟩ fun off =>
            Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var v2, Arg.var off.fst, ())⟩ fun dst =>
              Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                (Arg.var v1, Arg.var dst.fst, Arg.var tmpPtr, ()) (ifZeroRet0 next)))) m := by
  let R1 : PoolState → Mem 64 → Prop := fun st_ => cell64 rPtr rcPtr ⋆ Rest st_
  apply wp_subres_divexact_oom (R := R1) hDiv hStWf hArWf (by dsimp only [R1]; fperm hm)
    (fun st1 ar1 m1 h1 h2 h3 h4 hm1 => by
      dsimp only [R1] at hm1; exact hOom h1 h2 h3 h4 (by framecalc using hm1))
  intro st1 ar1 Qp m1 hSt1Wf hStS1 hAr1Wf hArS1 hQpMul hm1; dsimp only [R1] at hm1; wp_unfold
  apply wp_subres_set_arr_oom hSet hSt1Wf hAr1Wf (by fperm hm1)
    (fun ar2 m2 hAr2Wf hArS2 hm2 => by
      exact hOom hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2)
        (by framecalc using hm2))
  intro ar2 m2 hAr2Wf hArS2 hm2
  have hTmp := fmpzPolyAt_to_slot_sep (by framecalc using hm2 : (FmpzPolyAt st1 tmpPtr Qp ⋆ _) m2)
  exact hOk st1 ar2 Qp m2 hSt1Wf hStS1 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2) hQpMul
    (by fperm hTmp)

public theorem wp_subres_pow_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr dstPtr basePtr lim : BitVec 64} {st : PoolState} {ar : ArenaState}
    {initP baseP : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest]
    {m : Mem 64} {after : Expr Val Cont [i64]}
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hLim56 : lim.toNat < 2 ^ 56) (hInitN : zPolyIsNormal initP) (hInitNe : initP ≠ [])
    (hBaseN : zPolyIsNormal baseP) (hBaseNe : baseP ≠ [])
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot tmpPtr ⋆
      FmpzPolyAt st dstPtr initP ⋆ FmpzPolyAt st basePtr baseP ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hDone : ∀ st' ar' resP m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      zPolyIsNormal resP → resP ≠ [] →
      (∀ n : Int, (evalZPolyInt resP n : Rat) =
        (evalZPolyInt initP n : Rat) * (evalZPolyInt baseP n : Rat) ^ lim.toNat) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot tmpPtr ⋆
       FmpzPolyAt st' dstPtr resP ⋆ FmpzPolyAt st' basePtr baseP ⋆ Rest st') m' →
      wp Γ Q X after m') :
    wp Γ Q X (subresPowExpr ctxPtr tmpPtr dstPtr basePtr lim after) m := by
  apply wp_loop_vars1 (t1 := i64) (μ := fun (k : BitVec 64) => lim.toNat - k.toNat)
    (Inv := fun (k : BitVec 64) mK => k.toNat ≤ lim.toNat ∧
      ∃ (stK : PoolState) (arK : ArenaState) (curP : FmpzPoly),
        stK.Wf ∧ st.Extends stK ∧ arK.Wf ∧ ar.Extends arK ∧
        zPolyIsNormal curP ∧ curP ≠ [] ∧
        (∀ n : Int, (evalZPolyInt curP n : Rat) =
          (evalZPolyInt initP n : Rat) * (evalZPolyInt baseP n : Rat) ^ k.toNat) ∧
        (FlintPolyCtxAt ctxPtr stK arK ⋆ FmpzPolySlot tmpPtr ⋆
         FmpzPolyAt stK dstPtr curP ⋆ FmpzPolyAt stK basePtr baseP ⋆ Rest stK) mK)
  · intro _ k mK ihK ⟨hkLe, stK, arK, curP, hStKWf, hStKExt, hArKWf, hArKExt,
      hCurN, hCurNe, hCurEv, hmK⟩; wp_unfold; constructor
    · intro hkLt
      have hkLtNat : k.toNat < lim.toNat := bv_ult_eq_true_lt hkLt
      apply wp_subres_mul_copy_oom (Rest := Rest) hMul hSet hStKWf hArKWf hmK
        (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 =>
          hOom h1 (PoolState.Extends.trans hStKExt h2) h3 (ArenaState.Extends.trans hArKExt h4) hm1)
      intro stK1 arK2 mK2 hStK1Wf hStKS1 hArK2Wf hArKS2 hmK2; wp_unfold
      have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := bv_add1_toNat (by omega)
      exact ihK (k + (1 : BitVec 64)) mK2 (by rw [hk1]; omega)
        ⟨by rw [hk1]; omega, stK1, arK2, zPolyMul curP baseP, hStK1Wf,
          PoolState.Extends.trans hStKExt hStKS1, hArK2Wf,
          ArenaState.Extends.trans hArKExt hArKS2,
          fmpzPolyAt_isNormal (by framecalc using hmK2 : (FmpzPolyAt stK1 dstPtr _ ⋆ _) mK2),
          zPolyMul_ne_nil_of_normal hCurN hBaseN hCurNe hBaseNe,
          by rw [hk1]; exact biv_rat_pow_step hCurEv, hmK2⟩
    · intro hkGe
      have hkEq : k.toNat = lim.toNat := by have h1 := bv_ult_eq_false_le hkGe; omega
      exact hDone stK arK curP mK hStKWf hStKExt hArKWf hArKExt hCurN hCurNe
        (by simpa [hkEq] using hCurEv) hmK
  · intro _ hJK; wp_unfold
    exact hJK 0#64 m ⟨Nat.zero_le _, st, ar, initP, hStWf, PoolState.Extends.refl st, hArWf,
      ArenaState.Extends.refl ar, hInitN, hInitNe,
      fun n => by rw [BitVec.toNat_zero, Rat.pow_zero, Rat.mul_one], hm⟩

private theorem wp_subres_div_pow_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr dstPtr basePtr lim : BitVec 64} {st : PoolState} {ar : ArenaState}
    {initP baseP : FmpzPoly} {tgt : Int → Rat} {Rest : PoolState → Mem 64 → Prop}
    [AlgPoolMono Rest] {m : Mem 64} {after : Expr Val Cont [i64]}
    (hDiv : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hLimPos : 1 ≤ lim.toNat) (hLim56 : lim.toNat < 2 ^ 56)
    (hInitN : zPolyIsNormal initP) (hBaseNe : baseP ≠ [])
    (hInitEv : ∀ n : Int, (evalZPolyInt initP n : Rat) = tgt n)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot tmpPtr ⋆
      FmpzPolyAt st dstPtr initP ⋆ FmpzPolyAt st basePtr baseP ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot dstPtr ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hDone : ∀ st' ar' resP m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      zPolyIsNormal resP → (initP ≠ [] → resP ≠ []) →
      (∀ n : Int, (evalZPolyInt resP n : Rat) *
        (evalZPolyInt baseP n : Rat) ^ (lim.toNat - 1) = tgt n) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot tmpPtr ⋆
       FmpzPolyAt st' dstPtr resP ⋆ FmpzPolyAt st' basePtr baseP ⋆ Rest st') m' →
      wp Γ Q X after m') :
    wp Γ Q X (subresDivPowExpr ctxPtr tmpPtr dstPtr basePtr lim after) m := by
  apply wp_loop_vars1 (t1 := i64) (μ := fun (p : BitVec 64) => (lim.toNat - 1) - p.toNat)
    (Inv := fun (p : BitVec 64) mP => p.toNat + 1 ≤ lim.toNat ∧
      ∃ (stP : PoolState) (arP : ArenaState) (curP : FmpzPoly),
        stP.Wf ∧ st.Extends stP ∧ arP.Wf ∧ ar.Extends arP ∧
        zPolyIsNormal curP ∧ (initP ≠ [] → curP ≠ []) ∧
        (∀ n : Int, (evalZPolyInt curP n : Rat) * (evalZPolyInt baseP n : Rat) ^ p.toNat = tgt n) ∧
        (FlintPolyCtxAt ctxPtr stP arP ⋆ FmpzPolySlot tmpPtr ⋆
         FmpzPolyAt stP dstPtr curP ⋆ FmpzPolyAt stP basePtr baseP ⋆ Rest stP) mP)
  · intro _ p mP ihP ⟨hpLe, stP, arP, curP, hStPWf, hStPExt, hArPWf, hArPExt,
      hCurN, hCurNe, hCurEv, hmP⟩; wp_unfold
    have hp1 : (p + (1 : BitVec 64)).toNat = p.toNat + 1 := bv_add1_toNat (by omega)
    constructor
    · intro hpLt
      have hpLtNat : p.toNat + 1 < lim.toNat := by
        have h1 := bv_ult_eq_true_lt hpLt; rw [hp1] at h1; exact h1
      apply wp_subres_div_copy_oom (Rest := Rest) hDiv hSet hStPWf hArPWf hmP
        (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 =>
          hOom h1 (PoolState.Extends.trans hStPExt h2) h3 (ArenaState.Extends.trans hArPExt h4) hm1)
      intro stP1 arP2 Qp mP2 hStP1Wf hStPS1 hArP2Wf hArPS2 hQpMul hmP2; wp_unfold
      have hQpN : zPolyIsNormal Qp := fmpzPolyAt_isNormal
        (by framecalc using hmP2 : (FmpzPolyAt stP1 dstPtr Qp ⋆ _) mP2)
      exact ihP (p + (1 : BitVec 64)) mP2 (by rw [hp1]; omega)
        ⟨by rw [hp1]; omega, stP1, arP2, Qp, hStP1Wf, PoolState.Extends.trans hStPExt hStPS1,
          hArP2Wf, ArenaState.Extends.trans hArPExt hArPS2, hQpN,
          fun hI => zPolyMul_eq_ne_nil (hQpMul hBaseNe) (hCurNe hI),
          by rw [hp1]; exact biv_rat_div_step (hQpMul hBaseNe) hCurEv, hmP2⟩
    · intro hpGe
      have hpEq : p.toNat = lim.toNat - 1 := by
        have h1 := bv_ult_eq_false_le hpGe; rw [hp1] at h1; omega
      exact hDone stP arP curP mP hStPWf hStPExt hArPWf hArPExt hCurN hCurNe
        (by simpa [hpEq] using hCurEv) hmP
  · intro _ hJP; wp_unfold
    exact hJP 0#64 m ⟨by simp; omega, st, ar, initP, hStWf, PoolState.Extends.refl st, hArWf,
      ArenaState.Extends.refl ar, hInitN, id,
      fun n => by rw [BitVec.toNat_zero, Rat.pow_zero, Rat.mul_one]; exact hInitEv n, hm⟩

private theorem wp_subres_pow_arr0_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr resPtr bPtr bcF lim : BitVec 64} {st : PoolState} {ar : ArenaState}
    {b0 : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest]
    {m : Mem 64} {after : Expr Val Cont [i64]}
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hLim56 : lim.toNat < 2 ^ 56)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot tmpPtr ⋆
      FmpzPolyAt st resPtr zPolyOne ⋆ cell64 bPtr bcF ⋆ FmpzPolyAt st bcF b0 ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hDone : ∀ st' ar' resD m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      zPolyIsNormal resD →
      (∀ n : Int, (evalZPolyInt resD n : Rat) = (evalZPolyInt b0 n : Rat) ^ lim.toNat) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot tmpPtr ⋆
       FmpzPolyAt st' resPtr resD ⋆ cell64 bPtr bcF ⋆ FmpzPolyAt st' bcF b0 ⋆ Rest st') m' →
      wp Γ Q X after m') :
    wp Γ Q X (subresPowArr0Expr ctxPtr tmpPtr resPtr bPtr lim after) m := by
  apply wp_loop_vars1 (t1 := i64) (μ := fun (pf : BitVec 64) => lim.toNat - pf.toNat)
    (Inv := fun (pf : BitVec 64) mD => pf.toNat ≤ lim.toNat ∧
      ∃ (stD : PoolState) (arD : ArenaState) (resD : FmpzPoly),
        stD.Wf ∧ st.Extends stD ∧ arD.Wf ∧ ar.Extends arD ∧ zPolyIsNormal resD ∧
        (∀ n : Int, (evalZPolyInt resD n : Rat) = (evalZPolyInt b0 n : Rat) ^ pf.toNat) ∧
        (FlintPolyCtxAt ctxPtr stD arD ⋆ FmpzPolySlot tmpPtr ⋆
         FmpzPolyAt stD resPtr resD ⋆ cell64 bPtr bcF ⋆ FmpzPolyAt stD bcF b0 ⋆ Rest stD) mD)
  · intro _ pf mD ihD ⟨hpfLe, stD, arD, resD, hStDWf, hStDExt, hArDWf, hArDExt,
      hResDN, hResDEv, hmD⟩; wp_unfold; constructor
    · intro hpfLt
      have hpfLtNat : pf.toNat < lim.toNat := bv_ult_eq_true_lt hpfLt
      refine ⟨bcF, loadVal_cell64 (by framecalc using hmD), ?_⟩
      let R1 : PoolState → Mem 64 → Prop := fun st_ => cell64 bPtr bcF ⋆ Rest st_
      apply wp_subres_mul_copy_oom (Rest := R1) hMul hSet hStDWf hArDWf
        (by dsimp only [R1]
            rw [show bcF + BitVec.signExtend 64 (0 : BitVec 32) * (24 : BitVec 64) = bcF by
              rw [show BitVec.signExtend 64 (0 : BitVec 32) * (24 : BitVec 64) = 0#64 by decide,
                BitVec.add_zero]]
            fperm hmD)
        (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
          dsimp only [R1] at hm1
          exact hOom h1 (PoolState.Extends.trans hStDExt h2) h3
            (ArenaState.Extends.trans hArDExt h4) (by framecalc using hm1))
      intro stD1 arD2 mD2 hStD1Wf hStDS1 hArD2Wf hArDS2 hmD2; dsimp only [R1] at hmD2; wp_unfold
      have hpf1 : (pf + (1 : BitVec 64)).toNat = pf.toNat + 1 := bv_add1_toNat (by omega)
      rw [show bcF + BitVec.signExtend 64 (0 : BitVec 32) * (24 : BitVec 64) = bcF by
        rw [show BitVec.signExtend 64 (0 : BitVec 32) * (24 : BitVec 64) = 0#64 by decide,
          BitVec.add_zero]] at hmD2
      exact ihD (pf + (1 : BitVec 64)) mD2 (by rw [hpf1]; omega)
        ⟨by rw [hpf1]; omega, stD1, arD2, zPolyMul resD b0, hStD1Wf,
          PoolState.Extends.trans hStDExt hStDS1, hArD2Wf, ArenaState.Extends.trans hArDExt hArDS2,
          fmpzPolyAt_isNormal (by framecalc using hmD2 : (FmpzPolyAt stD1 resPtr _ ⋆ _) mD2),
          fun n => by rw [hpf1, evalZPolyInt_mul, Rat.intCast_mul, hResDEv n, Rat.pow_succ],
          by fperm hmD2⟩
    · intro hpfGe
      have hpfEq : pf.toNat = lim.toNat := by have h1 := bv_ult_eq_false_le hpfGe; omega
      exact hDone stD arD resD mD hStDWf hStDExt hArDWf hArDExt hResDN
        (by simpa [hpfEq] using hResDEv) hmD
  · intro _ hJD; wp_unfold
    exact hJD 0#64 m ⟨Nat.zero_le _, st, ar, zPolyOne, hStWf, PoolState.Extends.refl st, hArWf,
      ArenaState.Extends.refl ar, rfl,
      fun n => by rw [BitVec.toNat_zero, Rat.pow_zero, evalZPolyInt_one]; rfl, hm⟩

public theorem wp_subres_div_r_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr rPtr rcPtr divPtr : BitVec 64} {raCap : Nat} {st : PoolState}
    {ar : ArenaState} {Rcur : BivZPoly} {divV : FmpzPoly} {Rest : PoolState → Mem 64 → Prop}
    [AlgPoolMono Rest] {m : Mem 64} {after : Expr Val Cont [i64]}
    (hIsZero : Γ.Has "fmpz_poly_is_zero" fmpzPolyIsZeroSpec)
    (hDiv : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hRLe : Rcur.length ≤ raCap) (hRA56 : raCap < 2 ^ 56) (hDivNe : divV ≠ [])
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot tmpPtr ⋆ cell64 rPtr rcPtr ⋆
      cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rcur.length) ⋆
      cell64 (rPtr + 16#64) (BitVec.ofNat 64 raCap) ⋆ FmpzPolyArrayAt st rcPtr Rcur ⋆
      FmpzPolySlotsAt (rcPtr + BitVec.ofNat 64 (24 * Rcur.length)) (raCap - Rcur.length) ⋆
      FmpzPolyAt st divPtr divV ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hDone : ∀ st' ar' Rdiv m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      Rdiv.length = Rcur.length →
      (∀ (idx : Nat) (h1 : idx < Rdiv.length) (h2 : idx < Rcur.length),
        zPolyIsNormal (Rdiv[idx]'h1) ∧ zPolyMul (Rdiv[idx]'h1) divV = Rcur[idx]'h2) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot tmpPtr ⋆ BivPolyRawAt st' rPtr Rdiv ⋆
       FmpzPolyAt st' divPtr divV ⋆ Rest st') m' → wp Γ Q X after m') :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun Js => Blocks.cons
        (fun p =>
          loadField8 rPtr fun rl =>
            Expr.let_ (ts := [.bool]) ⟨.cmp .ult i64, (Arg.var p.fst, Arg.var rl, ())⟩ fun c =>
              Expr.jnz (Arg.var c.fst)
                (Expr.group (sig := [[]])
                  (fun _ => Blocks.cons
                    (fun _ => Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩
                      fun j1 => Expr.jump Js.fst (Arg.var j1.fst, ()))
                    Blocks.nil)
                  (fun Jj =>
                    Expr.load i64 (Arg.var rPtr) fun rc =>
                      Expr.let_ (ts := [i64]) ⟨.mul i64, (Arg.var p.fst, Arg.imm 24, ())⟩
                        fun off =>
                        Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var rc, Arg.var off.fst, ())⟩
                          fun ej =>
                            Expr.call (as := [i64]) (bs := [i64]) "fmpz_poly_is_zero"
                              (Arg.var ej.fst, ()) fun iz =>
                              Expr.let_ (ts := [.bool])
                                ⟨.cmp .eq i64, (Arg.var iz.fst, Arg.imm 0, ())⟩ fun c2 =>
                                  Expr.jnz (Arg.var c2.fst)
                                    (Expr.load i64 (Arg.var rPtr) fun rc2 =>
                                      Expr.let_ (ts := [i64])
                                        ⟨.mul i64, (Arg.var p.fst, Arg.imm 24, ())⟩ fun o2 =>
                                        Expr.let_ (ts := [i64])
                                          ⟨.add i64, (Arg.var rc2, Arg.var o2.fst, ())⟩ fun e2 =>
                                          Expr.call (as := [i64, i64, i64, i64])
                                            "fmpz_poly_divexact"
                                            (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var e2.fst,
                                              Arg.var divPtr, ())
                                            (ifZeroRet0
                                              (loadField8 ctxPtr fun v1 =>
                                                Expr.load i64 (Arg.var rPtr) fun v2 =>
                                                  Expr.let_ (ts := [i64])
                                                    ⟨.mul i64, (Arg.var p.fst, Arg.imm 24, ())⟩
                                                    fun o3 =>
                                                    Expr.let_ (ts := [i64])
                                                      ⟨.add i64, (Arg.var v2, Arg.var o3.fst, ())⟩
                                                      fun dst =>
                                                      Expr.call (as := [i64, i64, i64])
                                                        "fmpz_poly_set"
                                                        (Arg.var v1, Arg.var dst.fst,
                                                          Arg.var tmpPtr, ())
                                                        (ifZeroRet0 (Expr.jump Jj.fst ())))))
                                    (Expr.jump Jj.fst ())))
                after)
        Blocks.nil)
      (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  apply wp_loop_vars1 (t1 := i64) (μ := fun (j : BitVec 64) => Rcur.length - j.toNat)
    (Inv := fun (j : BitVec 64) mJ => j.toNat ≤ Rcur.length ∧
      ∃ (stJ : PoolState) (arJ : ArenaState) (Rdiv : BivZPoly),
        stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar.Extends arJ ∧ Rdiv.length = j.toNat ∧
        (∀ (idx : Nat) (h1 : idx < Rdiv.length) (h2 : idx < Rcur.length),
          zPolyIsNormal (Rdiv[idx]'h1) ∧ zPolyMul (Rdiv[idx]'h1) divV = Rcur[idx]'h2) ∧
        (FlintPolyCtxAt ctxPtr stJ arJ ⋆ FmpzPolySlot tmpPtr ⋆ cell64 rPtr rcPtr ⋆
         cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rcur.length) ⋆
         cell64 (rPtr + 16#64) (BitVec.ofNat 64 raCap) ⋆ FmpzPolyArrayAt stJ rcPtr Rdiv ⋆
         FmpzPolyArrayAt stJ (rcPtr + BitVec.ofNat 64 (24 * j.toNat)) (Rcur.drop j.toNat) ⋆
         FmpzPolySlotsAt (rcPtr + BitVec.ofNat 64 (24 * Rcur.length)) (raCap - Rcur.length) ⋆
         FmpzPolyAt stJ divPtr divV ⋆ Rest stJ) mJ)
  · intro _ j mJ ihJ ⟨hjLe, stJ, arJ, Rdiv, hStJWf, hStJExt, hArJWf, hArJExt,
      hRdivLen, hRdivEnt, hmJ⟩; wp_unfold
    refine ⟨BitVec.ofNat 64 Rcur.length, loadVal_cell64 (by framecalc using hmJ), ?_⟩
    constructor
    · intro hjLtBv
      have hjLt : j.toNat < Rcur.length := by
        have h1 := bv_ult_eq_true_lt hjLtBv
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
      have hLdRCJ : loadVal mJ i64 rPtr = some rcPtr := loadVal_cell64 (by framecalc using hmJ)
      have hmJSp : (FlintPolyCtxAt ctxPtr stJ arJ ⋆ FmpzPolySlot tmpPtr ⋆ cell64 rPtr rcPtr ⋆
          cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rcur.length) ⋆
          cell64 (rPtr + 16#64) (BitVec.ofNat 64 raCap) ⋆ FmpzPolyArrayAt stJ rcPtr Rdiv ⋆
          FmpzPolyAt stJ (rcPtr + j * (24 : BitVec 64)) (Rcur[j.toNat]'hjLt) ⋆
          FmpzPolyArrayAt stJ (rcPtr + BitVec.ofNat 64 (24 * (j.toNat + 1)))
            (Rcur.drop (j.toNat + 1)) ⋆
          FmpzPolySlotsAt (rcPtr + BitVec.ofNat 64 (24 * Rcur.length)) (raCap - Rcur.length) ⋆
          FmpzPolyAt stJ divPtr divV ⋆ Rest stJ) mJ := by
        rw [bv24_mul_eq]; have h0 := hmJ
        rw [List.drop_eq_getElem_cons hjLt, FmpzPolyArrayAt, bv24_step] at h0; fperm h0
      apply wp_join0 (P := fun mJJ =>
        ∃ (stJJ : PoolState) (arJJ : ArenaState) (cj' : FmpzPoly),
          stJJ.Wf ∧ st.Extends stJJ ∧ arJJ.Wf ∧ ar.Extends arJJ ∧
          zPolyIsNormal cj' ∧ zPolyMul cj' divV = Rcur[j.toNat]'hjLt ∧
          (FlintPolyCtxAt ctxPtr stJJ arJJ ⋆ FmpzPolySlot tmpPtr ⋆ cell64 rPtr rcPtr ⋆
           cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rcur.length) ⋆
           cell64 (rPtr + 16#64) (BitVec.ofNat 64 raCap) ⋆
           FmpzPolyArrayAt stJJ rcPtr (Rdiv ++ [cj']) ⋆
           FmpzPolyArrayAt stJJ (rcPtr + BitVec.ofNat 64 (24 * (j.toNat + 1)))
             (Rcur.drop (j.toNat + 1)) ⋆
           FmpzPolySlotsAt (rcPtr + BitVec.ofNat 64 (24 * Rcur.length)) (raCap - Rcur.length) ⋆
           FmpzPolyAt stJJ divPtr divV ⋆ Rest stJJ) mJJ)
      · intro _ mJJ ⟨stJJ, arJJ, cj', hStJJWf, hStJJExt, hArJJWf, hArJJExt,
          hcjN, hcjMul, hmJJ⟩; wp_unfold
        have hj1 : (j + (1 : BitVec 64)).toNat = j.toNat + 1 := bv_add1_toNat (by omega)
        refine ihJ (j + (1 : BitVec 64)) mJJ (by rw [hj1]; omega)
          ⟨by rw [hj1]; omega, stJJ, arJJ, Rdiv ++ [cj'], hStJJWf, hStJJExt, hArJJWf, hArJJExt,
            by rw [hj1]; simp [hRdivLen], ?_, by rw [hj1]; exact hmJJ⟩
        intro idx h1 h2
        by_cases hlt : idx < j.toNat
        · rw [List.getElem_append_left (by omega)]; exact hRdivEnt idx (by omega) h2
        · have heq : idx = j.toNat := by simp [hRdivLen] at h1; omega
          subst heq; rw [List.getElem_append_right (by omega)]
          simp only [hRdivLen, Nat.sub_self, List.getElem_cons_zero]; exact ⟨hcjN, hcjMul⟩
      · intro _ hJoinJ; wp_unfold; refine ⟨rcPtr, hLdRCJ, ?_⟩
        apply wp_zpoly_is_zero_sep hIsZero hStJWf (by framecalc using hmJSp)
        · intro hElem0; wp_unfold
          refine ⟨fun h => absurd h (by decide), fun _ => hJoinJ mJ ?_⟩
          refine ⟨stJ, arJ, [], hStJWf, hStJExt, hArJWf, hArJExt, rfl,
            by rw [hElem0]; simp [zPolyMul, zPolyMulRaw, zPolyNormalise], ?_⟩
          rw [fmpzPolyArrayAt_snoc, hRdivLen]; rw [hElem0, bv24_mul_eq] at hmJSp; fperm hmJSp
        · intro _; wp_unfold; refine ⟨fun _ => ⟨rcPtr, hLdRCJ, ?_⟩, fun h => absurd rfl h⟩
          let RFj : PoolState → Mem 64 → Prop := fun st_ =>
            cell64 (rPtr + 8#64) (BitVec.ofNat 64 Rcur.length) ⋆
            cell64 (rPtr + 16#64) (BitVec.ofNat 64 raCap) ⋆ FmpzPolyArrayAt st_ rcPtr Rdiv ⋆
            FmpzPolyArrayAt st_ (rcPtr + BitVec.ofNat 64 (24 * (j.toNat + 1)))
              (Rcur.drop (j.toNat + 1)) ⋆
            FmpzPolySlotsAt (rcPtr + BitVec.ofNat 64 (24 * Rcur.length)) (raCap - Rcur.length) ⋆
            Rest st_
          apply wp_subres_div_arr_oom (Rest := RFj) hDiv hSet hStJWf hArJWf
            (by dsimp only [RFj]; fperm hmJSp)
            (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
              dsimp only [RFj] at hm1
              exact hOom h1 (PoolState.Extends.trans hStJExt h2) h3
                (ArenaState.Extends.trans hArJExt h4) (by framecalc using hm1))
          intro stJ1 arJ2 Qp mJ2 hStJ1Wf hStJS1 hArJ2Wf hArJS2 hQpMul hmJ2
          dsimp only [RFj] at hmJ2; wp_unfold
          have hQpN : zPolyIsNormal Qp := fmpzPolyAt_isNormal
            (by framecalc using hmJ2 : (FmpzPolyAt stJ1 _ Qp ⋆ _) mJ2)
          refine hJoinJ mJ2 ⟨stJ1, arJ2, Qp, hStJ1Wf, PoolState.Extends.trans hStJExt hStJS1,
            hArJ2Wf, ArenaState.Extends.trans hArJExt hArJS2, hQpN, hQpMul hDivNe, ?_⟩
          rw [fmpzPolyArrayAt_snoc, hRdivLen]; rw [bv24_mul_eq] at hmJ2; fperm hmJ2
    · intro hjGe
      have hjEq : j.toNat = Rcur.length := by
        have h1 := bv_ult_eq_false_le hjGe
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
      rw [hjEq, List.drop_of_length_le (Nat.le_refl _), FmpzPolyArrayAt] at hmJ
      have hmRawJ := subres_pack_raw (Rdiv := Rdiv) (len := Rcur.length) (by omega) hRLe hRA56
        (by fperm hmJ)
      exact hDone stJ arJ Rdiv mJ hStJWf hStJExt hArJWf hArJExt (by omega)
        (fun idx h1 h2 => hRdivEnt idx h1 h2) (by fperm hmRawJ)
  · intro _ hJJ; wp_unfold
    exact hJJ 0#64 m ⟨Nat.zero_le _, st, ar, [], hStWf, PoolState.Extends.refl st, hArWf,
      ArenaState.Extends.refl ar, rfl, fun _ h1 => by simp at h1, by
        simp only [BitVec.toNat_zero, List.drop_zero, FmpzPolyArrayAt, bv24_zero]; fperm hm⟩

public theorem subres_mono4 {st1 st2 : PoolState} {fPtr gPtr gpPtr hpPtr : BitVec 64}
    {F G : BivZPoly} {gP hP : FmpzPoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st1.Extends st2)
    (hm : (BivPolyAt st1 fPtr F ⋆ BivPolyAt st1 gPtr G ⋆
      FmpzPolyAt st1 gpPtr gP ⋆ FmpzPolyAt st1 hpPtr hP ⋆ R) m) :
    (BivPolyAt st2 fPtr F ⋆ BivPolyAt st2 gPtr G ⋆
     FmpzPolyAt st2 gpPtr gP ⋆ FmpzPolyAt st2 hpPtr hP ⋆ R) m := by
  have h1 := bivPolyAt_mono_sep hExt (by framecalc using hm : (BivPolyAt st1 fPtr F ⋆ _) m)
  have h2 := bivPolyAt_mono_sep hExt (by framecalc using h1 : (BivPolyAt st1 gPtr G ⋆ _) m)
  have h3 := FmpzPolyAt.mono_sep hExt (by framecalc using h2 : (FmpzPolyAt st1 gpPtr gP ⋆ _) m)
  have h4 := FmpzPolyAt.mono_sep hExt (by framecalc using h3 : (FmpzPolyAt st1 hpPtr hP ⋆ _) m)
  fperm h4

public theorem subres_delta_toNat {nA nB : Nat} (hB2 : 2 ≤ nB) (hBA : nB ≤ nA)
    (hA56 : nA < 2 ^ 56) (hB56 : nB < 2 ^ 56) :
    ((BitVec.ofNat 64 nA - (1 : BitVec 64)) -
      (BitVec.ofNat 64 nB - (1 : BitVec 64))).toNat = nA - nB := by
  rw [bv_ofNat_sub1 (by omega) hA56, bv_ofNat_sub1 (by omega) hB56, bv_sub_toNat] <;>
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] <;> omega

public theorem subres_alloc7_reg {aPtr bPtr rPtr gpPtr hpPtr tmpPtr divPtr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (ha : aPtr ≠ 0#64) (hb : bPtr ≠ 0#64) (hr : rPtr ≠ 0#64)
    (hgp : gpPtr ≠ 0#64) (hhp : hpPtr ≠ 0#64) (htmp : tmpPtr ≠ 0#64) (hdiv : divPtr ≠ 0#64)
    (hm : (subresOptRegion aPtr 24 ⋆ subresOptRegion bPtr 24 ⋆ subresOptRegion rPtr 24 ⋆
      subresOptRegion gpPtr 24 ⋆ subresOptRegion hpPtr 24 ⋆ subresOptRegion tmpPtr 24 ⋆
      subresOptRegion divPtr 24 ⋆ R) m) :
    (region gpPtr 24 ⋆ region hpPtr 24 ⋆ region tmpPtr 24 ⋆ region divPtr 24 ⋆
     (BivPolyEmptySlot aPtr ⋆ BivPolyEmptySlot bPtr ⋆ BivPolyEmptySlot rPtr ⋆ R)) m := by
  unfold subresOptRegion at hm
  have h0 : (0 : BitVec 64) = 0#64 := rfl
  rw [h0, ite_eq_right ha, ite_eq_right hb, ite_eq_right hr, ite_eq_right hgp, ite_eq_right hhp,
    ite_eq_right htmp, ite_eq_right hdiv] at hm
  have h1 := region24_to_bivEmptySlot_sep (by framecalc using hm : (region aPtr 24 ⋆ _) m)
  have h2 := region24_to_bivEmptySlot_sep (by framecalc using h1 : (region bPtr 24 ⋆ _) m)
  have h3 := region24_to_bivEmptySlot_sep (by framecalc using h2 : (region rPtr 24 ⋆ _) m)
  fperm h3

public theorem wp_subres_biv_set2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr d1 s1 d2 s2 : BitVec 64} {st : PoolState} {ar : ArenaState}
    {F1 F2 : BivZPoly} {R : Mem 64 → Prop} {m : Mem 64} {next : Expr Val Cont [i64]}
    (hBivSet : Γ.Has "brep_biv_set" brepBivSetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyEmptySlot d1 ⋆ BivPolyEmptySlot d2 ⋆
      BivPolyAt st s1 F1 ⋆ BivPolyAt st s2 F2 ⋆ R) m)
    (hOom : ∀ {ar' P m'}, ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ BivPolyAt st s1 F1 ⋆ BivPolyAt st s2 F2 ⋆ R ⋆ P) m' →
      Q (0#64, ()) m')
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ BivPolyAt st d1 F1 ⋆ BivPolyAt st d2 F2 ⋆
       BivPolyAt st s1 F1 ⋆ BivPolyAt st s2 F2 ⋆ R) m' → wp Γ Q X next m') :
    ∃ v1, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v1 ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "brep_biv_set"
        (Arg.var v1, Arg.var d1, Arg.var s1, ())
        (ifNeOneRet0 (loadField8 ctxPtr fun v2 =>
          Expr.call (as := [i64, i64, i64]) "brep_biv_set"
            (Arg.var v2, Arg.var d2, Arg.var s2, ()) (ifNeOneRet0 next)))) m := by
  apply wp_subres_biv_set_oom hBivSet hStWf hArWf (by framecalc using hm)
    (fun ar1 m1 h1 h2 hm1 => by exact hOom h1 h2 (by framecalc using hm1))
  intro ar1 m1 hAr1Wf hArS1 hm1; wp_unfold
  apply wp_subres_biv_set_oom hBivSet hStWf hAr1Wf (by framecalc using hm1)
    (fun ar2 m2 h1 h2 hm2 => by
      exact hOom h1 (ArenaState.Extends.trans hArS1 h2) (by framecalc using hm2))
  intro ar2 m2 hAr2Wf hArS2 hm2
  exact hOk ar2 m2 hAr2Wf (ArenaState.Extends.trans hArS1 hArS2) (by fperm hm2)

public theorem wp_subres_ab_shift {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr aPtr bPtr rPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A B Rdiv : BivZPoly} {R : Mem 64 → Prop} {m : Mem 64} {next : Expr Val Cont [i64]}
    (hBivSet : Γ.Has "brep_biv_set" brepBivSetSpec) (hStWf : st.Wf) (hArWf : ar.Wf)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyAt st aPtr A ⋆
      BivPolyAt st bPtr B ⋆ BivPolyAt st rPtr Rdiv ⋆ R) m)
    (hOom : ∀ {ar' P m'}, ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ R ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ ar' m', ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆ BivPolyAt st aPtr B ⋆
       BivPolyAt st bPtr Rdiv ⋆ BivPolyEmptySlot rPtr ⋆ R) m' → wp Γ Q X next m') :
    ∃ v1, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v1 ∧
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) "brep_biv_set"
        (Arg.var v1, Arg.var aPtr, Arg.var bPtr, ())
        (ifNeOneRet0 (loadField8 ctxPtr fun v2 =>
          Expr.call (as := [i64, i64, i64]) "brep_biv_set"
            (Arg.var v2, Arg.var bPtr, Arg.var rPtr, ()) (ifNeOneRet0 next)))) m := by
  obtain ⟨arRa, hArRaWf, hArRaS, hmRa⟩ := bivPolyAt_retire_to_empty hArWf
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyAt st aPtr A ⋆ _) m)
  apply wp_subres_biv_set_oom hBivSet hStWf hArRaWf (by framecalc using hmRa)
    (fun ar1 m1 h1 h2 hm1 => by
      exact hOom h1 (ArenaState.Extends.trans hArRaS h2) (by framecalc using hm1))
  intro arS1 mS1 hArS1Wf hArS1S hmS1; wp_unfold
  have hArS1E := ArenaState.Extends.trans hArRaS hArS1S
  obtain ⟨arRb, hArRbWf, hArRbS, hmRb⟩ := bivPolyAt_retire_to_empty hArS1Wf
    (by framecalc using hmS1 : (FlintPolyCtxAt ctxPtr st arS1 ⋆ BivPolyAt st bPtr B ⋆ _) mS1)
  have hArRbE := ArenaState.Extends.trans hArS1E hArRbS
  apply wp_subres_biv_set_oom hBivSet hStWf hArRbWf (by framecalc using hmRb)
    (fun ar2 m2 h1 h2 hm2 => by
      exact hOom h1 (ArenaState.Extends.trans hArRbE h2) (by framecalc using hm2))
  intro arS2 mS2 hArS2Wf hArS2S hmS2
  have hArS2E := ArenaState.Extends.trans hArRbE hArS2S
  obtain ⟨arRr, hArRrWf, hArRrS, hmRr⟩ := bivPolyAt_retire_to_empty hArS2Wf
    (by framecalc using hmS2 : (FlintPolyCtxAt ctxPtr st arS2 ⋆ BivPolyAt st rPtr Rdiv ⋆ _) mS2)
  exact hOk arRr mS2 hArRrWf (ArenaState.Extends.trans hArS2E hArRrS) (by fperm hmRr)

public theorem wp_subres_hp_gt1 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr tmpPtr divPtr gpPtr hpPtr delta : BitVec 64} {st : PoolState} {ar : ArenaState}
    {gP' hP : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest] {m : Mem 64}
    {after : Expr Val Cont [i64]}
    (hOne : Γ.Has "fmpz_poly_one" fmpzPolyOneSpec)
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hDiv : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec)
    (hStWf : st.Wf) (hArWf : ar.Wf) (hDelGt1 : 1 < delta.toNat) (hDel56 : delta.toNat < 2 ^ 56)
    (hgP'N : zPolyIsNormal gP') (hgP'Ne : gP' ≠ []) (hhPne : hP ≠ [])
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyAt st gpPtr gP' ⋆ FmpzPolyAt st hpPtr hP ⋆
      FmpzPolySlot tmpPtr ⋆ FmpzPolySlot divPtr ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hDone : ∀ st' ar' hP' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      zPolyIsNormal hP' → hP' ≠ [] →
      (∀ n : Int, (evalZPolyInt hP' n : Rat) * (evalZPolyInt hP n : Rat) ^ (delta.toNat - 1) =
        (evalZPolyInt gP' n : Rat) ^ delta.toNat) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' gpPtr gP' ⋆ FmpzPolyAt st' hpPtr hP' ⋆
       FmpzPolySlot tmpPtr ⋆ FmpzPolySlot divPtr ⋆ Rest st') m' → wp Γ Q X after m') :
    ∃ v0, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v0 ∧
      wp Γ Q X (Expr.call (as := [i64, i64]) "fmpz_poly_one" (Arg.var v0, Arg.var divPtr, ())
        (ifZeroRet0 (subresPowExpr ctxPtr tmpPtr divPtr gpPtr delta
          (subresDivPowExpr ctxPtr tmpPtr divPtr hpPtr delta
            (loadField8 ctxPtr fun v =>
              Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                (Arg.var v, Arg.var hpPtr, Arg.var divPtr, ()) (ifZeroRet0 after)))))) m := by
  apply wp_subres_one_oom hOne hStWf hArWf (by framecalc using hm)
    (fun ar0 m0 h1 h2 hm0 => by
      exact hOom hStWf (PoolState.Extends.refl st) h1 h2 (by framecalc using hm0))
  intro arP0 mP0 hArP0Wf hArP0S hmP0
  let RFc : PoolState → Mem 64 → Prop := fun st_ => FmpzPolyAt st_ hpPtr hP ⋆ Rest st_
  apply wp_subres_pow_loop (initP := zPolyOne) (Rest := RFc) hMul hSet hStWf hArP0Wf hDel56 rfl
    (by decide) hgP'N hgP'Ne (by dsimp only [RFc]; fperm hmP0)
    (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
      dsimp only [RFc] at hm1
      exact hOom h1 h2 h3 (ArenaState.Extends.trans hArP0S h4) (by framecalc using hm1))
  intro stC arC divC mC hStCWf hStCS hArCWf hArCS hDivCN hDivCNe hDivCEv hmC
  dsimp only [RFc] at hmC
  have hArCE := ArenaState.Extends.trans hArP0S hArCS
  let RFe : PoolState → Mem 64 → Prop := fun st_ => FmpzPolyAt st_ gpPtr gP' ⋆ Rest st_
  apply wp_subres_div_pow_loop (Rest := RFe)
    (tgt := fun n => (evalZPolyInt gP' n : Rat) ^ delta.toNat) hDiv hSet hStCWf hArCWf
    (by omega) hDel56 hDivCN hhPne
    (fun n => by have h := hDivCEv n; rw [evalZPolyInt_one] at h; simpa using h)
    (by dsimp only [RFe]; fperm hmC)
    (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
      dsimp only [RFe] at hm1
      exact hOom h1 (PoolState.Extends.trans hStCS h2) h3 (ArenaState.Extends.trans hArCE h4)
        (by framecalc using hm1))
  intro stE arE divE mE hStEWf hStES hArEWf hArES hDivEN hDivENe hDivEEv hmE
  dsimp only [RFe] at hmE; wp_unfold
  have hStEE := PoolState.Extends.trans hStCS hStES
  have hArEE := ArenaState.Extends.trans hArCE hArES
  have hmHpSl := fmpzPolyAt_to_slot_sep (by framecalc using hmE : (FmpzPolyAt stE hpPtr hP ⋆ _) mE)
  apply wp_subres_set_oom hSet hStEWf hArEWf (by framecalc using hmHpSl)
    (fun ar3 m3 h1 h2 hm3 => by
      exact hOom hStEWf hStEE h1 (ArenaState.Extends.trans hArEE h2) (by framecalc using hm3))
  intro arE3 mE3 hArE3Wf hArE3S hmE3
  have hmSl := fmpzPolyAt_to_slot_sep
    (by framecalc using hmE3 : (FmpzPolyAt stE divPtr divE ⋆ _) mE3)
  exact hDone stE arE3 divE mE3 hStEWf hStEE hArE3Wf (ArenaState.Extends.trans hArEE hArE3S)
    hDivEN (hDivENe hDivCNe) hDivEEv (by fperm hmSl)

public theorem wp_subres_final_exit {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr resPtr bPtr bcF hpPtr tmpPtr daFin sign : BitVec 64} {st : PoolState}
    {ar : ArenaState} {b0 hP : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest]
    {m : Mem 64}
    (hOne : Γ.Has "fmpz_poly_one" fmpzPolyOneSpec)
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hDiv : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactSpec)
    (hNeg : Γ.Has "fmpz_poly_neg" fmpzPolyNegSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec)
    (hStWf : st.Wf) (hArWf : ar.Wf) (hDaPos : 1 ≤ daFin.toNat) (hDa56 : daFin.toNat < 2 ^ 56)
    (hhPne : hP ≠ [])
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot resPtr ⋆ cell64 bPtr bcF ⋆
      FmpzPolyAt st bcF b0 ⋆ FmpzPolyAt st hpPtr hP ⋆ FmpzPolySlot tmpPtr ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' ResFin m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (∀ n : Int, (evalZPolyInt ResFin n : Rat) * (evalZPolyInt hP n : Rat) ^ (daFin.toNat - 1) =
        (if sign = 0#64 then (1 : Rat) else -1) * (evalZPolyInt b0 n : Rat) ^ daFin.toNat) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr ResFin ⋆ Rest st' ⋆
       (cell64 bPtr bcF ⋆ FmpzPolyAt st' bcF b0 ⋆ FmpzPolyAt st' hpPtr hP ⋆
        FmpzPolySlot tmpPtr)) m' → Q (1#64, ()) m') :
    ∃ v0, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v0 ∧
      wp Γ Q X (Expr.call (as := [i64, i64]) "fmpz_poly_one" (Arg.var v0, Arg.var resPtr, ())
        (ifZeroRet0 (subresPowArr0Expr ctxPtr tmpPtr resPtr bPtr daFin
          (subresDivPowExpr ctxPtr tmpPtr resPtr hpPtr daFin
            (subresOptNegRet1Expr ctxPtr tmpPtr resPtr sign))))) m := by
  apply wp_subres_one_oom hOne hStWf hArWf (by framecalc using hm)
    (fun ar1 m1 h1 h2 hm1 => by
      exact hOom hStWf (PoolState.Extends.refl st) h1 h2 (by framecalc using hm1))
  intro arF1 mF1 hArF1Wf hArF1S hmF1
  let RFd : PoolState → Mem 64 → Prop := fun st_ => FmpzPolyAt st_ hpPtr hP ⋆ Rest st_
  apply wp_subres_pow_arr0_loop (Rest := RFd) hMul hSet hStWf hArF1Wf hDa56
    (by dsimp only [RFd]; fperm hmF1)
    (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
      dsimp only [RFd] at hm1
      exact hOom h1 h2 h3 (ArenaState.Extends.trans hArF1S h4) (by framecalc using hm1))
  intro stD arD resD mD hStDWf hStDS hArDWf hArDS hResDN hResDEv hmD; dsimp only [RFd] at hmD
  have hArDE := ArenaState.Extends.trans hArF1S hArDS
  let RFf : PoolState → Mem 64 → Prop := fun st_ =>
    cell64 bPtr bcF ⋆ FmpzPolyAt st_ bcF b0 ⋆ Rest st_
  apply wp_subres_div_pow_loop (Rest := RFf)
    (tgt := fun n => (evalZPolyInt b0 n : Rat) ^ daFin.toNat) hDiv hSet hStDWf hArDWf hDaPos
    hDa56 hResDN hhPne hResDEv (by dsimp only [RFf]; fperm hmD)
    (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
      dsimp only [RFf] at hm1
      exact hOom h1 (PoolState.Extends.trans hStDS h2) h3 (ArenaState.Extends.trans hArDE h4)
        (by framecalc using hm1))
  intro stF arF resF mF hStFWf hStFS hArFWf hArFS _ _ hResFEv hmF; dsimp only [RFf] at hmF
  have hStFE := PoolState.Extends.trans hStDS hStFS
  have hArFE := ArenaState.Extends.trans hArDE hArFS
  apply wp_join0 (P := fun mFin =>
    ∃ (stFin : PoolState) (arFin : ArenaState) (ResFin : FmpzPoly),
      stFin.Wf ∧ st.Extends stFin ∧ arFin.Wf ∧ ar.Extends arFin ∧
      (∀ n : Int, (evalZPolyInt ResFin n : Rat) * (evalZPolyInt hP n : Rat) ^ (daFin.toNat - 1) =
        (if sign = 0#64 then (1 : Rat) else -1) * (evalZPolyInt b0 n : Rat) ^ daFin.toNat) ∧
      (FlintPolyCtxAt ctxPtr stFin arFin ⋆ FmpzPolyAt stFin resPtr ResFin ⋆ Rest stFin ⋆
       (cell64 bPtr bcF ⋆ FmpzPolyAt stFin bcF b0 ⋆ FmpzPolyAt stFin hpPtr hP ⋆
        FmpzPolySlot tmpPtr)) mFin)
  · intro _ mFin ⟨stFin, arFin, ResFin, h1, h2, h3, h4, hEq, hmFin⟩; wp_unfold
    exact hOk stFin arFin ResFin mFin h1 h2 h3 h4 hEq hmFin
  · intro _ hJFin; wp_unfold; constructor
    · intro hSignNe
      let RFn : PoolState → Mem 64 → Prop := fun st_ =>
        cell64 bPtr bcF ⋆ FmpzPolyAt st_ bcF b0 ⋆ FmpzPolyAt st_ hpPtr hP ⋆ Rest st_
      apply wp_subres_neg_copy_oom (Rest := RFn) hNeg hSet hStFWf hArFWf
        (by dsimp only [RFn]; fperm hmF)
        (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
          dsimp only [RFn] at hm1
          exact hOom h1 (PoolState.Extends.trans hStFE h2) h3 (ArenaState.Extends.trans hArFE h4)
            (by framecalc using hm1))
      intro stN arN mN hStNWf hStNS hArNWf hArNS hmN; dsimp only [RFn] at hmN; wp_unfold
      exact hJFin mN ⟨stN, arN, zPolyNeg resF, hStNWf, PoolState.Extends.trans hStFE hStNS,
        hArNWf, ArenaState.Extends.trans hArFE hArNS, fun n => by
          rw [evalZPolyInt_neg, Rat.intCast_neg, ite_eq_right (by simpa using hSignNe)]
          have h := hResFEv n; grind, by fperm hmN⟩
    · intro hSignEq
      exact hJFin mF ⟨stF, arF, resF, hStFWf, hStFE, hArFWf, hArFE, fun n => by
        rw [ite_eq_left (by simpa using hSignEq), Rat.one_mul]; exact hResFEv n, by fperm hmF⟩

public theorem wp_subres_base_b1 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctxPtr resPtr aPtr bPtr bc0 tmpPtr sign0 : BitVec 64} {st : PoolState} {ar : ArenaState}
    {A0 : BivZPoly} {b0 : FmpzPoly} {Rest : PoolState → Mem 64 → Prop} [AlgPoolMono Rest]
    {m : Mem 64}
    (hOne : Γ.Has "fmpz_poly_one" fmpzPolyOneSpec)
    (hMul : Γ.Has "fmpz_poly_mul" fmpzPolyMulSpec)
    (hSet : Γ.Has "fmpz_poly_set" fmpzPolySetSpec)
    (hStWf : st.Wf) (hArWf : ar.Wf) (hA0pos : 0 < A0.length) (hA056 : A0.length < 2 ^ 56)
    (hSign0Zero : sign0 = 0#64)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolySlot resPtr ⋆ BivPolyAt st aPtr A0 ⋆
      cell64 bPtr bc0 ⋆ FmpzPolyAt st bc0 b0 ⋆ FmpzPolySlot tmpPtr ⋆ Rest st) m)
    (hOom : ∀ {st' ar' P m'}, st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolySlot resPtr ⋆ Rest st' ⋆ P) m' → Q (0#64, ()) m')
    (hOk : ∀ st' ar' ResP m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (∀ n : Int, evalZPolyInt ResP n = polyIntPow (evalZPolyInt b0 n) (A0.length - 1)) →
      (∀ s : CReal, evalZPolyCReal ResP s = crealPow (evalZPolyCReal b0 s) (A0.length - 1)) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzPolyAt st' resPtr ResP ⋆ Rest st' ⋆
       (BivPolyAt st' aPtr A0 ⋆ cell64 bPtr bc0 ⋆ FmpzPolyAt st' bc0 b0 ⋆
        FmpzPolySlot tmpPtr)) m' → Q (1#64, ()) m') :
    ∃ v0, loadVal m i64 (ctxPtr + (8 : BitVec 64)) = some v0 ∧
      wp Γ Q X (Expr.call (as := [i64, i64]) "fmpz_poly_one" (Arg.var v0, Arg.var resPtr, ())
        (ifZeroRet0 (Expr.group (sig := [[i64]])
          (fun Js => Blocks.cons
            (fun p =>
              loadField8 aPtr fun al =>
                Expr.let_ (ts := [i64]) ⟨.sub i64, (Arg.var al, Arg.imm 1, ())⟩ fun lim =>
                  Expr.let_ (ts := [.bool]) ⟨.cmp .ult i64, (Arg.var p.fst, Arg.var lim.fst, ())⟩
                    fun c =>
                    Expr.jnz (Arg.var c.fst)
                      (Expr.load i64 (Arg.var bPtr) fun bc =>
                        Expr.let_ (ts := [i64]) ⟨.sext 32 64, (Arg.imm 0, ())⟩ fun z64 =>
                          Expr.let_ (ts := [i64]) ⟨.mul i64, (Arg.var z64.fst, Arg.imm 24, ())⟩
                            fun off =>
                            Expr.let_ (ts := [i64]) ⟨.add i64, (Arg.var bc, Arg.var off.fst, ())⟩
                              fun p0 =>
                              Expr.call (as := [i64, i64, i64, i64]) "fmpz_poly_mul"
                                (Arg.var ctxPtr, Arg.var tmpPtr, Arg.var resPtr, Arg.var p0.fst, ())
                                (ifZeroRet0 (loadField8 ctxPtr fun v =>
                                  Expr.call (as := [i64, i64, i64]) "fmpz_poly_set"
                                    (Arg.var v, Arg.var resPtr, Arg.var tmpPtr, ())
                                    (ifZeroRet0 (Expr.let_ (ts := [i64])
                                      ⟨.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p1 =>
                                        Expr.jump Js.fst (Arg.var p1.fst, ()))))))
                      (subresOptNegRet1Expr ctxPtr tmpPtr resPtr sign0))
            Blocks.nil)
          (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))))) m := by
  apply wp_subres_one_oom hOne hStWf hArWf (by framecalc using hm)
    (fun ar1 m1 h1 h2 hm1 => by
      exact hOom hStWf (PoolState.Extends.refl st) h1 h2 (by framecalc using hm1))
  intro arO1 mO1 hArO1Wf hArO1S hmO1
  apply wp_loop_vars1 (t1 := i64) (μ := fun (p : BitVec 64) => (A0.length - 1) - p.toNat)
    (Inv := fun (p : BitVec 64) mP => p.toNat ≤ A0.length - 1 ∧
      ∃ (stP : PoolState) (arP : ArenaState) (ResP : FmpzPoly),
        stP.Wf ∧ st.Extends stP ∧ arP.Wf ∧ ar.Extends arP ∧
        (∀ n : Int, evalZPolyInt ResP n = polyIntPow (evalZPolyInt b0 n) p.toNat) ∧
        (∀ s : CReal, evalZPolyCReal ResP s = crealPow (evalZPolyCReal b0 s) p.toNat) ∧
        (FlintPolyCtxAt ctxPtr stP arP ⋆ FmpzPolyAt stP resPtr ResP ⋆ BivPolyAt stP aPtr A0 ⋆
         cell64 bPtr bc0 ⋆ FmpzPolyAt stP bc0 b0 ⋆ FmpzPolySlot tmpPtr ⋆ Rest stP) mP)
  · intro _ p mP ihP ⟨hpLe, stP, arP, ResP, hStPWf, hStPExt, hArPWf, hArPExt,
      hResPInt, hResPEv, hmP⟩; wp_unfold
    obtain ⟨_, _, hLdALenP⟩ := bivPolyAt_load_len
      (by framecalc using hmP : (BivPolyAt stP aPtr A0 ⋆ _) mP)
    refine ⟨BitVec.ofNat 64 A0.length, hLdALenP, ?_⟩
    have hA0Sub1 : (BitVec.ofNat 64 A0.length - (1 : BitVec 64)).toNat = A0.length - 1 := by
      rw [bv_ofNat_sub1 hA0pos hA056, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hpLt
      have hpLtNat : p.toNat < A0.length - 1 := by
        have h1 := bv_ult_eq_true_lt hpLt; rw [hA0Sub1] at h1; exact h1
      refine ⟨bc0, loadVal_cell64 (by framecalc using hmP), ?_⟩
      let RFp : PoolState → Mem 64 → Prop := fun st_ =>
        BivPolyAt st_ aPtr A0 ⋆ cell64 bPtr bc0 ⋆ Rest st_
      have hBc0Z : bc0 + BitVec.signExtend 64 (0 : BitVec 32) * (24 : BitVec 64) = bc0 := by
        rw [show BitVec.signExtend 64 (0 : BitVec 32) * (24 : BitVec 64) = 0#64 by decide,
          BitVec.add_zero]
      apply wp_subres_mul_copy_oom (Rest := RFp) hMul hSet hStPWf hArPWf
        (by dsimp only [RFp]; rw [hBc0Z]; fperm hmP)
        (fun {st1 ar1 P m1} h1 h2 h3 h4 hm1 => by
          dsimp only [RFp] at hm1
          exact hOom h1 (PoolState.Extends.trans hStPExt h2) h3
            (ArenaState.Extends.trans hArPExt h4) (by framecalc using hm1))
      intro stP1 arP2 mP2 hStP1Wf hStPS1 hArP2Wf hArPS2 hmP2; dsimp only [RFp] at hmP2; wp_unfold
      have hp1 : (p + (1 : BitVec 64)).toNat = p.toNat + 1 := bv_add1_toNat (by omega)
      rw [hBc0Z] at hmP2
      exact ihP (p + (1 : BitVec 64)) mP2 (by rw [hp1]; omega)
        ⟨by rw [hp1]; omega, stP1, arP2, zPolyMul ResP b0, hStP1Wf,
          PoolState.Extends.trans hStPExt hStPS1, hArP2Wf, ArenaState.Extends.trans hArPExt hArPS2,
          fun n => by rw [hp1, evalZPolyInt_mul, hResPInt n, polyIntPow]; grind,
          fun s => by rw [hp1, evalZPolyCReal_mul, hResPEv s, crealPow_succ]; grind, by fperm hmP2⟩
    · intro hpGe
      have hpEq : p.toNat = A0.length - 1 := by
        have h1 := bv_ult_eq_false_le hpGe; rw [hA0Sub1] at h1; omega
      apply wp_join0 (P := fun mN => mP = mN)
      · intro _ mN hEq; subst hEq; wp_unfold
        exact hOk stP arP ResP mP hStPWf hStPExt hArPWf hArPExt
          (by simpa [hpEq] using hResPInt) (by simpa [hpEq] using hResPEv) (by fperm hmP)
      · intro _ hJN; wp_unfold; exact ⟨fun h => absurd hSign0Zero h, fun _ => hJN mP rfl⟩
  · intro _ hJP; wp_unfold
    exact hJP 0#64 mO1 ⟨Nat.zero_le _, st, arO1, zPolyOne, hStWf, PoolState.Extends.refl st,
      hArO1Wf, hArO1S, fun n => by rw [evalZPolyInt_one, BitVec.toNat_zero]; rfl,
      fun s => by rw [evalZPolyCReal_one, BitVec.toNat_zero, crealPow_zero], by fperm hmO1⟩


#assert_std3 bv24_mul_eq
#assert_std3 bv_ult_eq_true_lt
#assert_std3 bv_ult_eq_false_le
#assert_std3 bv_ule_eq_true_le
#assert_std3 bv_ule_eq_false_lt
#assert_std3 bv_add1_toNat
#assert_std3 bv_ofNat_sub1
#assert_std3 subres_init_4slots
#assert_std3 ctx_retire_pred
#assert_std3 fmpzPolyAt_to_slot_sep
#assert_std3 fmpzPolyEmptySlot_to_slot_sep
#assert_std3 bivPolyAt_load_len
#assert_std3 bivPolyAt_singleton_unpack
#assert_std3 bivBFrame_unpack
#assert_std3 bivBFrame_pack
#assert_std3 subres_case5a_sign0
#assert_std3 subres_case5a_post
#assert_std3 wp_ifNeOneRet0_one
#assert_std3 wp_ifNeOneRet0_ne
#assert_std3 wp_arena_alloc_ctx24
#assert_std3 wp_zpoly_zero_sep
#assert_std3 wp_subres_one_oom
#assert_std3 wp_subres_set_oom
#assert_std3 wp_subres_set_from_arr_oom
#assert_std3 wp_subres_pow_loop
#assert_std3 wp_subres_div_r_loop
#assert_std3 subres_mono4
#assert_std3 subres_delta_toNat
#assert_std3 subres_alloc7_reg
#assert_std3 wp_subres_biv_set2
#assert_std3 wp_subres_ab_shift
#assert_std3 wp_subres_hp_gt1
#assert_std3 wp_subres_final_exit
#assert_std3 wp_subres_base_b1

end LeanQbe.T.Examples.BRep.Proofs
