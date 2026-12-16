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
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10b WP Proofs — Exact Rational Specializations (`BRep/Proofs/BivPolyEvalWp.lean`)

`Γ`-parametric `FrameCalc` V2.10b (`<= std3`, `0 sorry`, `#assert_std3`) WP proofs for the `2`
rational specialization kernels in `BRep/Src/BivPoly.lean`:
1. `brep_biv_eval_t_rat_wp`
2. `brep_biv_eval_s_rat_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.BivPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## Private WP, Nat/BitVec/CReal Micro-Kit, & Heap Helpers -/

private theorem wp_ld64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (h : (cell64 p v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, loadVal_cell64 h, hk⟩

private theorem wp_ld64_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st64_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : Val i64} {p : BitVec 64} {k : Expr Val Cont rs}
    (hs : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (Arg.imm v) (Arg.var p) k) m := ⟨hs, hk⟩

private theorem wp_st64_var {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : Val i64} {p : BitVec 64} {k : Expr Val Cont rs}
    (hs : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (Arg.var v) (Arg.var p) k) m := ⟨hs, hk⟩

private theorem creal_mul_zero (x : CReal) : x * (0 : CReal) = (0 : CReal) := by
  have h1 : x * 0 + x * 0 = x * 0 := by rw [← CReal.mul_add, CReal.add_zero]
  have h2 := congrArg (· + -(x * 0)) h1
  rwa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h2

private theorem creal_zero_mul (x : CReal) : (0 : CReal) * x = (0 : CReal) := by
  rw [CReal.mul_comm]; exact creal_mul_zero x

private theorem n_lt64_of_56 {n : Nat} (h : n < 2 ^ 56) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem n_lt64_of_58 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem bv_ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt h]

private theorem bv_ofNat_mul8_toNat {n : Nat} (h : n < 2 ^ 56) :
    (BitVec.ofNat 64 n * (8 : BitVec 64)).toNat = 8 * n := by
  rw [BitVec.toNat_mul, bv_ofNat_toNat_lt (n_lt64_of_56 h),
    show (8 : BitVec 64).toNat = 8 by decide, Nat.mul_comm]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))

private theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)

private theorem n_pred_lt {a b : Nat} (h0 : 0 < a) (hle : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt h0 (Nat.zero_lt_one)) hle

private theorem n_sub1_sub_pred {a b : Nat} (h0 : 0 < b) : a - b = a - 1 - (b - 1) := by
  cases b with
  | zero => exact absurd h0 (Nat.lt_irrefl 0)
  | succ k => rw [Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 k]

private theorem n_sub_pred_eq_succ {a b : Nat} (h0 : 0 < b) (hle : b ≤ a) :
    a - (b - 1) = (a - b) + 1 := by
  cases b with
  | zero => exact absurd h0 (Nat.lt_irrefl 0)
  | succ k =>
    rw [Nat.add_sub_cancel, Nat.sub_succ, ← Nat.succ_eq_add_one,
      Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hle)]

private theorem n_al8_mul8 {n : Nat} (h : 0 < n) :
    (((if 8 * n = 0 then 8 else 8 * n) + 7) / 8) * 8 = 8 * n := by
  have hne : 8 * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) h)
  rw [ite_eq_right hne, show 8 * n + 7 = 7 + n * 8 by rw [Nat.add_comm, Nat.mul_comm],
    Nat.add_mul_div_right _ _ (by decide), show 7 / 8 = 0 by decide, Nat.zero_add, Nat.mul_comm]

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

private theorem bv_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

private theorem bv_ofNat_sub1_toNat {n : Nat} (h0 : 0 < n) (h64 : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
  rw [bv_sub1_toNat (by rw [bv_ofNat_toNat_lt h64]; exact h0), bv_ofNat_toNat_lt h64]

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
  obtain ⟨hst0, hm1⟩ := store_cell64 0#64 (fperm% hflat : (cell64 p w0 ⋆ _) m)
  let m1' := storeMem m i64 p 0#64
  obtain ⟨hst1, hm2'⟩ := store_cell64 0#64 (fperm% hm1 : (cell64 (p + 8#64) w1 ⋆ _) m1')
  let m2' := storeMem m1' i64 (p + 8#64) 0#64
  obtain ⟨hst2, hm3⟩ := store_cell64 0#64 (fperm% hm2' : (cell64 (p + 16#64) w2 ⋆ _) m2')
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
  rw [h1, fmpzPolyArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)]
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
  have h1 := fmpzPolyArrayAt_mono_sep hExt (fperm% hB : (FmpzPolyArrayAt st cPtr F ⋆ _) m)
  fperm h1

private theorem bigRatAt_load_num_den {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ hNum hDen : BitVec 64,
      BigInt.Denotes st hNum q.num ∧ BigInt.Denotes st hDen (Int.ofNat q.den) ∧
      loadVal m i64 p = some hNum ∧ loadVal m i64 (p + 8#64) = some hDen := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hNum, hDen, hCells, hDn, hDd⟩, hm2⟩
  have hFlat : (cell64 p hNum ⋆ cell64 (p + 8#64) hDen ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hCells, hm2⟩; fperm h0
  exact ⟨hNum, hDen, hDn, hDd, loadVal_cell64 (fperm% hFlat), loadVal_cell64 (fperm% hFlat)⟩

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
  Or.inl ⟨by unfold isInlineInt; decide, by decide⟩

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
      have hkPos : 0 < k := Nat.pos_of_ne_zero hk0
      have hne := hlast.resolve_left hk0
      have hlen : (zs.take k).length = k := List.length_take_of_le hk
      have hkm1 : k - 1 < k := Nat.sub_lt hkPos Nat.zero_lt_one
      rw [list_getD_lt (by rw [hlen]; exact hkm1)]; simp only [hlen, List.getElem_take]
      rw [← list_getD_lt (d := 0) (Nat.lt_of_lt_of_le hkm1 hk)]; exact hne
  rw [hNormTake]
  apply zPolyNormalise_eq_of_getD; intro i
  by_cases hik : i < k
  · rw [list_getD_lt (Nat.lt_of_lt_of_le hik hk),
      list_getD_lt (by rw [List.length_take_of_le hk]; exact hik), List.getElem_take]
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    rw [list_getD_eq_zero_of_le (l := zs.take k) (by rw [List.length_take_of_le hk]; exact hki)]
    by_cases hil : i < zs.length
    · exact hdrop i hki hil
    · exact list_getD_eq_zero_of_le (Nat.le_of_not_lt hil)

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

private theorem wp_eval_alloc24 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctxPtr arena1 : BitVec 64} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) (hArWf : ar.Wf)
    (hm : (FlintArenaAt arena1 ar ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ R) m)
    (hCont : ∀ p ar' m', ar'.Wf → ar.Extends ar' →
      (FlintArenaAt arena1 ar' ⋆ evalOptRegion p 24 ⋆ cell64 (ctxPtr + 8#64) arena1 ⋆ R) m' →
      wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.load i64 (Arg.var (ctxPtr + 8#64)) fun a =>
      Expr.call (as := [i64, i64]) "fmpz_poly_arena_alloc" (Arg.var a, Arg.imm 24, ()) k) m := by
  refine wp_ld64 (p := ctxPtr + 8#64) (fperm% hm) ?_
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hArWf, fperm% hm, ?_⟩
  dsimp only; intro p m' hAl
  have hal24 :
      (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 = 24 := rfl
  rw [hal24] at hAl
  rcases hAl with ⟨rfl, hm'⟩ | ⟨_, hNe, _, hWf', hExt', hm'⟩
  · exact hCont 0#64 ar m' hArWf (ArenaState.Extends.refl ar)
      (by unfold evalOptRegion; simp only [↓reduceIte]; fperm hm')
  · exact hCont p (ar.bump 24) m' hWf' hExt'
      (by unfold evalOptRegion; simp only [hNe, ↓reduceIte]; fperm hm')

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
    wp Γ Q X (.load i64 (Arg.var ctxPtr) fun poolPtr =>
      Expr.call (as := [i64, i64, i64]) "bi_mul"
        (Arg.var poolPtr, Arg.var ha, Arg.var hb, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (fperm% hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  refine wp_ld64 (p := ctxPtr) (fperm% hmCtx) ?_
  apply wp_call_of_spec; apply hBiMul; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, _, hStWf, haD, hbD, fperm% hmCtx, ?_⟩
  intro r st' m' hSt'Wf hStep hRD hm'
  have hmCtx' := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
    (fperm% hm')
  fsep_apply [FmpzPolyAt.mono hStep, bivPolyAt_mono hStep, BigRat.At.mono hStep] at hmCtx'
  exact hK r st' m' hSt'Wf hStep hRD (fperm% hmCtx')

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
      BigRat.At st t0Ptr t0 ⋆ R)) m := fperm% hm
  rcases sep_iff.mp hmF with ⟨mF, mR0, huF, hdF, ⟨hFnorm, fc0, fa0, hFLe0, hF560, hFB0⟩, hmR0⟩
  have hFlat0 : (cell64 fPtr fc0 ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
      cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa0) ⋆ FmpzPolyArrayAt st fc0 F ⋆
      FmpzPolySlotsAt (fc0 + BitVec.ofNat 64 (24 * F.length)) (fa0 - F.length) ⋆
      FlintPolyCtxAt ctxPtr st ar ⋆ FmpzPolyEmptySlot outPtr ⋆ BigRat.At st t0Ptr t0 ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mF, mR0, huF, hdF, hFB0, hmR0⟩; fperm h0
  have hFLenLt : F.length < 2 ^ 56 := Nat.lt_of_le_of_lt hFLe0 hF560
  have hFLen64 : F.length < 2 ^ 64 := n_lt64_of_56 hFLenLt
  have hFLenToNat : (BitVec.ofNat 64 F.length).toNat = F.length := bv_ofNat_toNat_lt hFLen64
  unfold Func.wp brep_biv_eval_t_rat_body
  fsteps_straight
  apply wp_ld64; · fperm hFlat0
  fsteps_straight
  have hmSlot0 := fmpzPolyEmptySlot_to_slot_sep (fperm% hm :
    (FmpzPolyEmptySlot outPtr ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆
      BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R)) m)
  apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
  refine ⟨st, FlintPolyCtxAt ctxPtr st ar ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R,
    hStWf, hmSlot0, ?_⟩
  intro m1 hm1
  by_cases hFnil : F = []
  · subst hFnil; fguard; fsteps_straight
    exact (hQ 1#64 st ar zPolyZero m1 (Or.inr rfl) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar)).1 rfl
      (fun s => by
        simp only [zPolyZero, evalZPolyCReal, evalBivZPolyCReal]; exact (creal_mul_zero _).symm)
      (fperm% hm1)
  · have hFLenNe0 : BitVec.ofNat 64 F.length ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      rw [hFLenToNat] at h1
      exact hFnil (List.eq_nil_of_length_eq_zero h1)
    have hFPos : 0 < F.length := by cases F with | nil => exact absurd rfl hFnil | cons _ _ => simp
    have hDToNat : (BitVec.ofNat 64 F.length - 1#64).toNat = F.length - 1 :=
      bv_ofNat_sub1_toNat hFPos hFLen64
    fguard; fsteps_straight
    obtain ⟨pool1, arena1, hm1Ctx⟩ := flintPolyCtx_unpack (fperm% hm1 :
      (FlintPolyCtxAt ctxPtr st ar ⋆ (FmpzPolyAt st outPtr zPolyZero ⋆
        BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R)) m1)
    refine wp_eval_alloc24 hAlloc hArWf (fperm% hm1Ctx) fun term ar1 m2 hAr1Wf hArExt1 hm2 => ?_
    fsteps_straight
    refine wp_eval_alloc24 hAlloc hAr1Wf (fperm% hm2) fun sum ar2 m3 hAr2Wf hArExt12 hm3 => ?_
    have hArExt2 := ArenaState.Extends.trans hArExt1 hArExt12
    have hEarlyOom : Q (0#64, ()) m3 := by
      obtain ⟨ar3, hAr3Wf, hArExt3, hmRet⟩ := arena_retire_pred hAr2Wf (fperm% hm3 :
        (FlintArenaAt arena1 ar2 ⋆ (evalOptRegion sum 24 ⋆ evalOptRegion term 24) ⋆ _) m3)
      have hCtx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := m3)
        (fperm% hmRet)
      fsep_apply [fmpzPolyAt_to_slot] at hCtx
      exact (hQ 0#64 st ar3 [] m3 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
        hAr3Wf (ArenaState.Extends.trans hArExt2 hArExt3)).2 rfl (fperm% hCtx)
    fsteps_straight
    fguard_ok hEarlyOom => hTermNe
    fguard_ok hEarlyOom => hSumNe
    fsteps_straight
    unfold evalOptRegion at hm3; simp only [hTermNe, hSumNe, ↓reduceIte] at hm3
    obtain ⟨hstT0, hstT1, hstT2, hmT⟩ := region24_init_slot (fperm% hm3 : (region term 24 ⋆ _) m3)
    let mT := storeMem (storeMem (storeMem m3 i64 term 0#64) i64 (term + 8#64) 0#64)
      i64 (term + 16#64) 0#64
    obtain ⟨hstS0, hstS1, hstS2, hmS⟩ := region24_init_slot (fperm% hmT : (region sum 24 ⋆ _) mT)
    let mS := storeMem (storeMem (storeMem mT i64 sum 0#64) i64 (sum + 8#64) 0#64)
      i64 (sum + 16#64) 0#64
    refine wp_st64_imm hstT0 ?_; fsteps_straight
    refine wp_st64_imm hstT1 ?_; fsteps_straight
    refine wp_st64_imm hstT2 ?_; fsteps_straight
    refine wp_st64_imm hstS0 ?_; fsteps_straight
    refine wp_st64_imm hstS1 ?_; fsteps_straight
    refine wp_st64_imm hstS2 ?_; fsteps_straight
    have hmInitLoop : (FlintPolyCtxAt ctxPtr st ar2 ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
        FmpzPolyAt st outPtr zPolyZero ⋆ BivPolyAt st fPtr F ⋆ BigRat.At st t0Ptr t0 ⋆ R) mS :=
      fperm% (flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := mS) (fperm% hmS))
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
        obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hAw (fperm% hmO :
          (FlintPolyCtxAt ctxPtr stO arO ⋆ (FmpzPolySlot term ⋆ FmpzPolySlot sum) ⋆ _) mO)
        exact (hQ 0#64 stO arRet [] mO (Or.inl rfl) hSw hSe hArRetWf
          (ArenaState.Extends.trans hAe hArRetStep)).2 rfl (fperm% hmRet)
      fguard => hLt hGe
      · fsteps_straight
        have hjLt : j.toNat < F.length := by rwa [hFLenToNat] at hLt
        have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
          bv_add1_toNat (Nat.lt_of_le_of_lt hjLt hFLen64)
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
          fsteps_straight
          apply ih (j + 1#64) mJ (by rw [hj1]; exact n_sub_succ_lt hjLt)
          exact ⟨by rw [hj1]; exact hjLt, stJ, arJ, OutJ, hStJWf, hStJExt, hArJWf, hArJExt,
            by rw [hj1]; exact hEvJ, hmJ⟩
        · intro _ hJoin; fsteps_straight
          have hmLF : (BivPolyAt stCur fPtr F ⋆
              (FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
               FmpzPolyAt stCur outPtr Out ⋆ BigRat.At stCur t0Ptr t0 ⋆ R)) ml := fperm% hmL
          rcases sep_iff.mp hmLF with
            ⟨mFL, mRL, huFL, hdFL, ⟨_, fcL, faL, hFLLe, hFL56, hFLB⟩, hmRL⟩
          have hFlatL : (cell64 fPtr fcL ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
              cell64 (fPtr + 16#64) (BitVec.ofNat 64 faL) ⋆ FmpzPolyArrayAt stCur fcL F ⋆
              FmpzPolySlotsAt (fcL + BitVec.ofNat 64 (24 * F.length)) (faL - F.length) ⋆
              FlintPolyCtxAt ctxPtr stCur arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
              FmpzPolyAt stCur outPtr Out ⋆ BigRat.At stCur t0Ptr t0 ⋆ R) ml := by
            have h0 := sep_iff.mpr ⟨mFL, mRL, huFL, hdFL, hFLB, hmRL⟩; fperm h0
          apply wp_ld64; · fperm hFlatL
          fsteps_straight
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
          by_cases hFj0 : F[j.toNat]'hjLt = []
          · simp only [hFj0, ↓reduceIte]; fguard; fsteps_straight
            apply hJoin ml
            refine ⟨stCur, arCur, Out, hStCurWf, hStCurExt, hArCurWf, hArCurExt, ?_, hmL⟩
            intro s
            rw [List.take_succ_eq_append_getElem hjLt, evalBivZPolyCReal_snoc, hFj0,
              evalZPolyCReal_nil, hOutEv s, creal_mul_zero, CReal.add_zero]
          · simp only [hFj0, ↓reduceIte]; fguard; fsteps_straight
            obtain ⟨poolL, arenaL, hmCtxL⟩ := flintPolyCtx_unpack
              (fperm% hmL : (FlintPolyCtxAt ctxPtr stCur arCur ⋆ _) ml)
            obtain ⟨hNum, hDen, hNumD, hDenD, hLdNum, hLdDen⟩ := bigRatAt_load_num_den
              (fperm% hmL : (BigRat.At stCur t0Ptr t0 ⋆ _) ml)
            apply wp_ld64; · fperm hmCtxL
            fsteps_straight
            refine wp_ld64_eq hLdNum ?_; fsteps_straight
            apply wp_call_of_spec; apply hPowBi; dsimp only [vals, Arg.val]
            refine ⟨stCur, t0.num, _, hStCurWf, hNumD, fperm% hmCtxL, ?_⟩
            intro pn st2 m2 hSt2Wf hStStep2 hPnD hm2
            have hStTot2 := PoolState.Extends.trans hStCurExt hStStep2
            fsep_apply [FmpzPolyAt.mono hStStep2, bivPolyAt_mono hStStep2,
              BigRat.At.mono hStStep2] at hm2
            obtain ⟨_, hDen2, _, hDenD2, _, hLdDen2⟩ := bigRatAt_load_num_den
              (fperm% hm2 : (BigRat.At st2 t0Ptr t0 ⋆ _) m2)
            fsteps_straight
            apply wp_ld64; · fperm hm2
            fsteps_straight
            refine wp_ld64_eq hLdDen2 ?_; fsteps_straight
            apply wp_call_of_spec; apply hPowBi; dsimp only [vals, Arg.val]
            refine ⟨st2, Int.ofNat t0.den, _, hSt2Wf, hDenD2, fperm% hm2, ?_⟩
            intro pd st3 m3 hSt3Wf hStStep3 hPdD hm3
            have hStTot3 := PoolState.Extends.trans hStTot2 hStStep3
            have hm3Ctx := flintPolyCtx_repack (poolPtr := poolL) (arenaPtr := arenaL) (m := m3)
              (fperm% hm3)
            fsep_apply [FmpzPolyAt.mono hStStep3, bivPolyAt_mono hStStep3,
              BigRat.At.mono hStStep3] at hm3Ctx
            have hOom3 : Q (0#64, ()) m3 := by
              have hSl := hm3Ctx; fsep_apply [fmpzPolyAt_to_slot] at hSl
              exact hRetOom hSt3Wf hStTot3 hArCurWf hArCurExt (fperm% hSl)
            fsteps_straight
            fguard_ok hOom3 => hPnNe
            fguard_ok hOom3 => hPdNe
            fsteps_straight
            have hPnOk : BigInt.Denotes st3 pn (polyIntPow t0.num j.toNat) :=
              BigInt.Denotes.mono hStStep3 (hPnD.resolve_left hPnNe)
            have hjLeDm1 : j.toNat ≤ F.length - 1 := Nat.le_sub_one_of_lt hjLt
            have hPdOk :
                BigInt.Denotes st3 pd (polyIntPow (Int.ofNat t0.den) (F.length - 1 - j.toNat)) := by
              have hdj : ((BitVec.ofNat 64 F.length - 1#64) - j).toNat =
                  F.length - 1 - j.toNat := by
                rw [bv_sub_toNat (by rw [hDToNat]; exact hjLeDm1), hDToNat]
              rw [← hdj]; exact hPdD.resolve_left hPdNe
            refine eval_t_step_pow_mul (term := term) (sum := sum) hBiMul hSt3Wf hPnOk hPdOk
              (fperm% hm3Ctx) fun sc st4 m4 hSt4Wf hStStep4 hScD hm4L3 => ?_
            have hStTot4 := PoolState.Extends.trans hStTot3 hStStep4
            rcases hScD with rfl | hScOk
            · fguard; fsteps_straight
              have hSl := hm4L3; fsep_apply [fmpzPolyAt_to_slot] at hSl
              exact hRetOom hSt4Wf hStTot4 hArCurWf hArCurExt (fperm% hSl)
            · have hScNe : sc ≠ 0#64 := BigInt.Denotes.ne_zero hScOk
              fguard; fsteps_straight
              have hm4F : (BivPolyAt st4 fPtr F ⋆
                  (FlintPolyCtxAt ctxPtr st4 arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
                   FmpzPolyAt st4 outPtr Out ⋆ BigRat.At st4 t0Ptr t0 ⋆ R)) m4 := fperm% hm4L3
              rcases sep_iff.mp hm4F with
                ⟨mF4, mR4, huF4, hdF4, ⟨_, fc4, fa4, hF4Le, hF456, hF4B⟩, hmR4⟩
              have hFlat4 : (cell64 fPtr fc4 ⋆ cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
                  cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa4) ⋆ FmpzPolyArrayAt st4 fc4 F ⋆
                  FmpzPolySlotsAt (fc4 + BitVec.ofNat 64 (24 * F.length)) (fa4 - F.length) ⋆
                  FlintPolyCtxAt ctxPtr st4 arCur ⋆ FmpzPolySlot term ⋆ FmpzPolySlot sum ⋆
                  FmpzPolyAt st4 outPtr Out ⋆ BigRat.At st4 t0Ptr t0 ⋆ R) m4 := by
                have h0 := sep_iff.mpr ⟨mF4, mR4, huF4, hdF4, hF4B, hmR4⟩; fperm h0
              apply wp_ld64; · fperm hFlat4
              fsteps_straight
              obtain ⟨alT, dT, hmTDom⟩ := fmpzPolySlot_to_withDom_slotCap
                (fperm% hFlat4 : (FmpzPolySlot term ⋆ _) m4)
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
                by fperm hmPreSc, ?_⟩
              intro rcSc st5 ar5 alT5 dT5 m5 _ hSt5Wf hStStep5 hAr5Wf hArStep5 _ _
              have hStTot5 := PoolState.Extends.trans hStTot4 hStStep5
              have hArTot5 := ArenaState.Extends.trans hArCurExt hArStep5
              constructor
              · intro _ hm5
                fguard; fsteps_straight
                have hm5Post0 := fmpzPolyUnaryPost_disjoint (m := m5) hNeTF (fperm% hm5)
                have hm5Post := withDom_atCap_to_at (m := m5) (fperm% hm5Post0)
                fsep_apply [* fmpzPolyArrayAt_mono hStStep5, FmpzPolyAt.mono hStStep5,
                  BigRat.At.mono hStStep5] at hm5Post
                have hm5F := biv_pack_split_idx (st := st5) (fPtr := fPtr) (fc := fc4)
                  hFnorm hF4Le hF456 hjLt (m := m5) (by rw [bv24_mul_eq] at hm5Post; fperm hm5Post)
                obtain ⟨alS, dS, hmSDom⟩ := fmpzPolySlot_to_withDom_slotCap
                  (fperm% hm5F : (FmpzPolySlot sum ⋆ _) m5)
                obtain ⟨hNeSO, hNeST, hNeOT, hmPreAdd⟩ := fmpzPolyBinPre_disjoint (fperm% hmSDom :
                  (WithDom (FmpzPolySlotCap sum alS) dS ⋆ FmpzPolyAt st5 outPtr Out ⋆
                   FmpzPolyAt st5 term (zPolyScale scZ (F[j.toNat]'hjLt)) ⋆ _) m5)
                apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val]
                refine ⟨st5, ar5, Out, zPolyScale scZ (F[j.toNat]'hjLt), alS, dS, _, hSt5Wf, hAr5Wf,
                  by fperm hmPreAdd, ?_⟩
                intro rcAdd st6 ar6 alS6 dS6 m6 _ hSt6Wf hStStep6 hAr6Wf hArStep6 _ _
                have hStTot6 := PoolState.Extends.trans hStTot5 hStStep6
                have hArTot6 := ArenaState.Extends.trans hArTot5 hArStep6
                constructor
                · intro _ hm6
                  fguard; fsteps_straight
                  have hm6Post0 := fmpzPolyBinPost_disjoint (m := m6) hNeSO hNeST hNeOT
                    (fperm% hm6)
                  have hm6Post := withDom_atCap_to_at (m := m6) (fperm% hm6Post0)
                  fsep_apply [bivPolyAt_mono hStStep6, BigRat.At.mono hStStep6,
                    fmpzPolyAt_to_slot (p := term)] at hm6Post
                  obtain ⟨pool6, arena6, hm6Ctx⟩ := flintPolyCtx_unpack
                    (fperm% hm6Post : (FlintPolyCtxAt ctxPtr st6 ar6 ⋆ _) m6)
                  apply wp_ld64; · fperm hm6Ctx
                  fsteps_straight
                  obtain ⟨alO, dO, hmODom⟩ := fmpzPolyAt_to_withDom_slotCap
                    (fperm% hm6Ctx : (FmpzPolyAt st6 outPtr Out ⋆ _) m6)
                  let OutNew := zPolyAdd Out (zPolyScale scZ (F[j.toNat]'hjLt))
                  obtain ⟨hNeOS6, hmPreSet6⟩ := fmpzPolyUnaryPre_disjoint (fperm% hmODom :
                    (WithDom (FmpzPolySlotCap outPtr alO) dO ⋆ FmpzPolyAt st6 sum OutNew ⋆ _) m6)
                  apply wp_call_of_spec; apply hPolySet; dsimp only [vals, Arg.val]
                  refine ⟨st6, ar6, OutNew, alO, dO, _, hSt6Wf, hAr6Wf, by fperm hmPreSet6, ?_⟩
                  intro rcS7 ar7 alO7 dO7 m7 _ hAr7Wf hArStep7 _ _
                  have hArTot7 := ArenaState.Extends.trans hArTot6 hArStep7
                  constructor
                  · intro _ hm7
                    fguard; fsteps_straight
                    have hm7Post0 := fmpzPolyUnaryPost_disjoint (m := m7) hNeOS6 (fperm% hm7)
                    have hm7Post := withDom_atCap_to_at (m := m7) (fperm% hm7Post0)
                    fsep_apply [fmpzPolyAt_to_slot (p := sum)] at hm7Post
                    have hm7Ctx := flintPolyCtx_repack (poolPtr := pool6) (arenaPtr := arena6)
                      (m := m7) (fperm% hm7Post)
                    apply hJoin m7
                    refine ⟨st6, ar7, OutNew, hSt6Wf, hStTot6, hAr7Wf, hArTot7, ?_, fperm% hm7Ctx⟩
                    intro s; dsimp only [OutNew, scZ]
                    rw [evalZPolyCReal_add, evalZPolyCReal_scale, hOutEv s,
                      biv_eval_t_rat_term t0 (F[j.toNat]'hjLt) (F.length - 1) j.toNat hjLeDm1 s,
                      List.take_succ_eq_append_getElem hjLt, evalBivZPolyCReal_snoc,
                      List.length_take_of_le (Nat.le_of_lt hjLt), CReal.mul_add]
                  · intro _ hm7
                    fguard; fsteps_straight
                    have hm7Fail0 := fmpzPolyUnaryFail_disjoint (m := m7) hNeOS6 (fperm% hm7)
                    have hm7Fail := withDom_slotCap_to_slot (m := m7) (fperm% hm7Fail0)
                    fsep_apply [fmpzPolyAt_to_slot (p := sum)] at hm7Fail
                    have hm7Ctx := flintPolyCtx_repack (poolPtr := pool6) (arenaPtr := arena6)
                      (m := m7) (fperm% hm7Fail)
                    exact hRetOom hSt6Wf hStTot6 hAr7Wf hArTot7 (fperm% hm7Ctx)
                · intro _ hm6
                  fguard; fsteps_straight
                  have hm6Fail0 := fmpzPolyBinFail_disjoint (m := m6) hNeSO hNeST hNeOT
                    (fperm% hm6)
                  have hm6Fail := withDom_slotCap_to_slot (m := m6) (fperm% hm6Fail0)
                  fsep_apply [bivPolyAt_mono hStStep6, BigRat.At.mono hStStep6,
                    * fmpzPolyAt_to_slot] at hm6Fail
                  exact hRetOom hSt6Wf hStTot6 hAr6Wf hArTot6 (fperm% hm6Fail)
              · intro _ hm5
                fguard; fsteps_straight
                have hm5Fail0 := fmpzPolyUnaryFail_disjoint (m := m5) hNeTF (fperm% hm5)
                have hm5Fail := withDom_slotCap_to_slot (m := m5) (fperm% hm5Fail0)
                fsep_apply [* fmpzPolyArrayAt_mono hStStep5, BigRat.At.mono hStStep5] at hm5Fail
                have hm5F := biv_pack_split_idx (st := st5) (fPtr := fPtr) (fc := fc4)
                  hFnorm hF4Le hF456 hjLt (m := m5) (by rw [bv24_mul_eq] at hm5Fail; fperm hm5Fail)
                fsep_apply [fmpzPolyAt_to_slot (p := outPtr)] at hm5F
                exact hRetOom hSt5Wf hStTot5 hAr5Wf hArTot5 (fperm% hm5F)
      · fsteps_straight
        have hjEq : j.toNat = F.length := Nat.le_antisymm hjLe (by rwa [hFLenToNat] at hGe)
        rw [hjEq, List.take_of_length_le (Nat.le_refl _)] at hOutEv
        obtain ⟨arRet, hArRetWf, hArRetStep, hmRet⟩ := ctx_retire_pred hArCurWf (fperm% hmL :
          (FlintPolyCtxAt ctxPtr stCur arCur ⋆ (FmpzPolySlot term ⋆ FmpzPolySlot sum) ⋆ _) ml)
        exact (hQ 1#64 stCur arRet Out ml (Or.inr rfl) hStCurWf hStCurExt
          hArRetWf (ArenaState.Extends.trans hArCurExt hArRetStep)).1 rfl hOutEv (fperm% hmRet)
    · intro _ hJ; fsteps_straight
      apply hJ 0#64 mS
      refine ⟨Nat.zero_le _, st, ar2, zPolyZero, hStWf, PoolState.Extends.refl st, hAr2Wf, hArExt2,
        fun s => by simp only [zPolyZero, evalZPolyCReal]
                    exact (creal_mul_zero _).symm, hmInitLoop⟩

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
  exact ⟨Nat.lt_of_le_of_lt (hLa ▸ Nat.le_add_right _ _) hAa, loadVal_cell64 hFl⟩

private theorem eval_s_load_coeff_elem {st : PoolState} {fPtr j k : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hjLt : j.toNat < F.length) (hkPos : 0 < k.toNat)
    (hk'Lt : k.toNat - 1 < (F[j.toNat]'hjLt).length) (hm : (BivPolyAt st fPtr F ⋆ R) m) :
    ∃ fc cjPtr cjk : BitVec 64,
      loadVal m i64 fPtr = some fc ∧
      loadVal m i64 (fc + j * (24 : BitVec 64)) = some cjPtr ∧
      loadVal m i64 (cjPtr + (k - 1#64) * (8 : BitVec 64)) = some cjk ∧
      BigInt.Denotes st cjk ((F[j.toNat]'hjLt)[k.toNat - 1]'hk'Lt) := by
  have hk'ToNat : (k - 1#64).toNat = k.toNat - 1 := bv_sub1_toNat hkPos
  rcases sep_iff.mp hm with ⟨mBF, mRF, huBF, hdBF, ⟨_, fc, fa, _, _, hBFB⟩, hmRF⟩
  have hFl1 : (cell64 fPtr fc ⋆ FmpzPolyArrayAt st fc F ⋆
      (cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆
       FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mBF, mRF, huBF, hdBF, hBFB, hmRF⟩; fperm h0
  have hLdF := loadVal_cell64 (fperm% hFl1 : (cell64 fPtr fc ⋆ _) m)
  rw [fmpzPolyArrayAt_split_idx fc hjLt] at hFl1
  have hAt : (FmpzPolyAt st (fc + BitVec.ofNat 64 (24 * j.toNat)) (F[j.toNat]'hjLt) ⋆
      (cell64 fPtr fc ⋆ FmpzPolyArrayAt st fc (F.take j.toNat) ⋆
       FmpzPolyArrayAt st (fc + BitVec.ofNat 64 (24 * (j.toNat + 1))) (F.drop (j.toNat + 1)) ⋆
       cell64 (fPtr + 8#64) (BitVec.ofNat 64 F.length) ⋆
       cell64 (fPtr + 16#64) (BitVec.ofNat 64 fa) ⋆
       FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R)) m := fperm% hFl1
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
    rw [bv24_mul_eq]; exact loadVal_cell64 (fperm% hFl2)
  have hk'Hs : k.toNat - 1 < hs.length := hLs.symm ▸ hk'Lt
  have hIdxApp : k.toNat - 1 < (hs ++ tl).length := by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le hk'Hs (Nat.le_add_right _ _)
  have hLdElem : loadVal m i64 (cjPtr + (k - 1#64) * (8 : BitVec 64)) =
      some (hs[k.toNat - 1]'hk'Hs) := by
    rw [bv8_mul_eq, hk'ToNat]
    have h1 := loadVal_array64 hIdxApp (fperm% hFl2 : (array64 cjPtr (hs ++ tl) ⋆ _) m)
    simpa [List.getElem_append_left hk'Hs] using h1
  exact ⟨fc, cjPtr, hs[k.toNat - 1]'hk'Hs, hLdF, hLdCjPtr, hLdElem,
    BigIntListDenotes.getElem hDen (k.toNat - 1) hk'Hs hk'Lt⟩

private theorem eval_s_take_set {ws : List (BitVec 64)} {j : Nat} {v : BitVec 64}
    (hj : j < ws.length) :
    (ws.set j v).take (j + 1) = ws.take j ++ [v] := by
  rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hj)]
  simp only [List.getElem_set_self]; congr 1
  apply List.ext_getElem
  · simp
  · intro u hu1 hu2
    simp only [List.getElem_take]
    rw [List.length_take, List.length_set] at hu1
    exact List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hu1 (Nat.min_le_left _ _))) _

private theorem eval_s_pack_out {st : PoolState} {outPtr cbuf : BitVec 64}
    {ws : List (BitVec 64)} {zs : FmpzPoly} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnLe : n ≤ ws.length) (hzLen : zs.length = ws.length) (h58 : ws.length < 2 ^ 58)
    (hDen : BigIntListDenotes st ws zs) (hNormEq : zPolyNormalise zs = zs.take n)
    (hm : (cell64 outPtr cbuf ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cbuf ws ⋆ R) m) :
    (FmpzPolyAt st outPtr (zPolyNormalise zs) ⋆ R) m := by
  have hnLeZ : n ≤ zs.length := hzLen.symm ▸ hnLe
  have hTakeLen : (zPolyNormalise zs).length = n := by
    rw [hNormEq, List.length_take_of_le hnLeZ]
  have hSumLen : (ws.take n).length + (ws.drop n).length = ws.length := by
    rw [List.length_take_of_le hnLe, List.length_drop, Nat.add_sub_cancel' hnLe]
  have h0 : ((cell64 outPtr cbuf ⋆
      cell64 (outPtr + 8#64) (BitVec.ofNat 64 (zPolyNormalise zs).length) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 ((ws.take n).length + (ws.drop n).length)) ⋆
      array64 cbuf (ws.take n ++ ws.drop n)) ⋆ R) m := by
    rw [hTakeLen, List.take_append_drop, hSumLen]; fperm hm
  rcases sep_iff.mp h0 with ⟨ma, mb, hua, hda, hma, hmb⟩
  refine sep_iff.mpr ⟨ma, mb, hua, hda,
    ⟨zPolyIsNormal_normalise zs, cbuf, ws.take n, ws.drop n,
     by rw [List.length_take_of_le hnLe, hTakeLen],
     hSumLen.symm ▸ h58,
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
    wp Γ Q X (.load i64 (Arg.var ctxPtr) fun poolPtr =>
      Expr.call (as := [i64, i64, i64]) "bi_mul"
        (Arg.var poolPtr, Arg.var ha, Arg.var hb, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (fperm% hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  refine wp_ld64 (p := ctxPtr) (fperm% hmCtx) ?_
  apply wp_call_of_spec; apply hBiMul; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, _, hStWf, haD, hbD, fperm% hmCtx, ?_⟩
  intro r st' m' hSt'Wf hStep hRD hm'
  have hmCtx' := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
    (fperm% hm')
  fsep_apply [FmpzPolyAt.mono hStep, bivPolyAt_mono hStep, BigRat.At.mono hStep] at hmCtx'
  exact hK r st' m' hSt'Wf hStep hRD (fperm% hmCtx')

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
    wp Γ Q X (.load i64 (Arg.var ctxPtr) fun poolPtr =>
      Expr.call (as := [i64, i64, i64]) "bi_add"
        (Arg.var poolPtr, Arg.var ha, Arg.var hb, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (fperm% hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  refine wp_ld64 (p := ctxPtr) (fperm% hmCtx) ?_
  apply wp_call_of_spec; apply hBiAdd; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, bVal, _, hStWf, haD, hbD, fperm% hmCtx, ?_⟩
  intro r st' m' hSt'Wf hStep hRD hm'
  have hmCtx' := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
    (fperm% hm')
  fsep_apply [FmpzPolyAt.mono hStep, bivPolyAt_mono hStep, BigRat.At.mono hStep] at hmCtx'
  exact hK r st' m' hSt'Wf hStep hRD (fperm% hmCtx')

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
    wp Γ Q X (.load i64 (Arg.var ctxPtr) fun poolPtr =>
      Expr.call (as := [i64, i64, i64]) "fmpz_poly_pow_bi"
        (Arg.var poolPtr, Arg.var ha, Arg.var expBv, ()) k) m := by
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := flintPolyCtx_unpack
    (fperm% hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  refine wp_ld64 (p := ctxPtr) (fperm% hmCtx) ?_
  apply wp_call_of_spec; apply hPowBi; dsimp only [vals, Arg.val]
  refine ⟨st, aVal, _, hStWf, haD, fperm% hmCtx, ?_⟩
  intro r st' m' hSt'Wf hStep hRD hm'
  have hmCtx' := flintPolyCtx_repack (poolPtr := poolPtr) (arenaPtr := arenaPtr) (m := m')
    (fperm% hm')
  fsep_apply [FmpzPolyAt.mono hStep, bivPolyAt_mono hStep, BigRat.At.mono hStep] at hmCtx'
  exact hK r st' m' hSt'Wf hStep hRD (fperm% hmCtx')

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
  obtain ⟨h58, hLdLen⟩ :=
    eval_s_load_coeff_len hjLt (fperm% hFlat : (FmpzPolyArrayAt st fc F ⋆ _) m)
  refine ⟨fc, fa, hLe, h56, loadVal_cell64 (fperm% hFlat), h58,
    by rw [bv24_mul_eq]; exact hLdLen, ?_⟩
  rw [bv24_mul_eq]; rw [fmpzPolyArrayAt_split_idx fc hjLt] at hFlat; fperm hFlat

private theorem eval_s_horner_ev_step (s0 : BigRat) (cj : FmpzPoly) {k : Nat}
    (hkPos : 0 < k) (hkLe : k ≤ cj.length) (accZ : Int)
    (hTop : k = cj.length → accZ = 0)
    (hMid : k < cj.length → CReal.ofRat (Rat.ofInt accZ) =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (cj.length - 1 - k) *
        evalZPolyCReal (cj.drop k) (bigRatToCReal s0)) :
    CReal.ofRat (Rat.ofInt (accZ * s0.num + (cj[k - 1]'(n_pred_lt hkPos hkLe)) *
        polyIntPow (Int.ofNat s0.den) (cj.length - 1 - (k - 1)))) =
      crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (cj.length - 1 - (k - 1)) *
        evalZPolyCReal (cj.drop (k - 1)) (bigRatToCReal s0) := by
  apply biv_eval_s_rat_horner_step s0 cj (k - 1) (n_pred_lt hkPos hkLe) accZ
  have hksub : (k - 1) + 1 = k := Nat.sub_add_cancel hkPos
  rw [hksub]
  by_cases hktop : k = cj.length
  · rw [hTop hktop, hktop, List.drop_of_length_le (Nat.le_refl _), evalZPolyCReal_nil]
    have h0r : CReal.ofRat (Rat.ofInt 0) = (0 : CReal) := rfl
    rw [h0r, creal_zero_mul, creal_mul_zero]
  · have hkl : k < cj.length := Nat.lt_of_le_of_ne hkLe hktop
    rw [hMid hkl]
    have hexp : cj.length - 1 - (k - 1) = (cj.length - 1 - k) + 1 :=
      n_sub_pred_eq_succ hkPos (Nat.le_sub_one_of_lt hkl)
    rw [hexp, crealPow_add, crealPow_succ, crealPow_zero, CReal.mul_one, CReal.mul_assoc,
      CReal.mul_comm (evalZPolyCReal _ _), ← CReal.mul_assoc]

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
  have hmUnp : (FmpzPolyAt st outPtr zPolyZero ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆ R)) m := fperm% hm
  rcases sep_iff.mp hmUnp with ⟨mO, mRO, huO, hdO, ⟨_, oldC, oldHs, oldTail, _, _, _, hOMem⟩, hmRO⟩
  have hFlat : (FlintPolyCtxAt ctxPtr st ar ⋆ array64 oldC (oldHs ++ oldTail) ⋆
      (cell64 outPtr oldC ⋆ cell64 (outPtr + 8#64) 0#64 ⋆
       cell64 (outPtr + 16#64) (BitVec.ofNat 64 (oldHs.length + oldTail.length)) ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mO, mRO, huO, hdO, hOMem, hmRO⟩; fperm h0
  obtain ⟨ar', hAr'Wf, hExt, hmNoOld⟩ := ctx_retire_pred hArWf hFlat
  obtain ⟨hst0, hmO1⟩ := store_cell64 cbuf (fperm% hmNoOld : (cell64 outPtr oldC ⋆ _) m)
  let mO1 := storeMem m i64 outPtr cbuf
  obtain ⟨hst1, hmO2⟩ := store_cell64 (BitVec.ofNat 64 len)
    (fperm% hmO1 : (cell64 (outPtr + 8#64) 0#64 ⋆ _) mO1)
  let mO2 := storeMem mO1 i64 (outPtr + 8#64) (BitVec.ofNat 64 len)
  obtain ⟨hst2, hmO3⟩ := store_cell64 (BitVec.ofNat 64 len) (fperm% hmO2 :
    (cell64 (outPtr + 16#64) (BitVec.ofNat 64 (oldHs.length + oldTail.length)) ⋆ _) mO2)
  exact ⟨ar', hAr'Wf, hExt, hst0, hst1, hst2, fperm% hmO3⟩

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
    wp Γ Q X (.load i64 (Arg.var ctxPtr) fun poolPtr =>
      .load i64 (Arg.var s0Ptr) fun hNum =>
        Expr.call (as := [i64, i64, i64]) "bi_mul"
          (Arg.var poolPtr, Arg.var ha, Arg.var hNum, ()) k) m := by
  obtain ⟨hNum, _, hNumD, _, hLdNum, _⟩ := bigRatAt_load_num_den
    (fperm% hm : (BigRat.At st s0Ptr s0 ⋆ _) m)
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
    wp Γ Q X (.load i64 (Arg.var ctxPtr) fun poolPtr =>
      .let_ ⟨.add i64, (Arg.var s0Ptr, Arg.imm 8, ())⟩ fun p8 =>
        .load i64 (Arg.var p8.1) fun hDen =>
          Expr.call (as := [i64, i64, i64]) "bi_mul"
            (Arg.var poolPtr, Arg.var ha, Arg.var hDen, ()) k) m := by
  obtain ⟨_, hDen, _, hDenD, _, hLdDen⟩ := bigRatAt_load_num_den
    (fperm% hm : (BigRat.At st s0Ptr s0 ⋆ _) m)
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
    wp Γ Q X (.load i64 (Arg.var ctxPtr) fun poolPtr =>
      .let_ ⟨.add i64, (Arg.var s0Ptr, Arg.imm 8, ())⟩ fun p8 =>
        .load i64 (Arg.var p8.1) fun hDen =>
          Expr.call (as := [i64, i64, i64]) "fmpz_poly_pow_bi"
            (Arg.var poolPtr, Arg.var hDen, Arg.var expBv, ()) k) m := by
  obtain ⟨_, hDen, _, hDenD, _, hLdDen⟩ := bigRatAt_load_num_den
    (fperm% hm : (BigRat.At st s0Ptr s0 ⋆ _) m)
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
    wp Γ Q X (.load i64 (Arg.var ctxPtr) fun poolPtr =>
      .load i64 (Arg.var fPtr) fun fc =>
        .let_ ⟨.mul i64, (Arg.var j, Arg.imm 24, ())⟩ fun o1 =>
        .let_ ⟨.add i64, (Arg.var fc, Arg.var o1.1, ())⟩ fun a1 =>
        .load i64 (Arg.var a1.1) fun cjPtr =>
        .let_ ⟨.sub i64, (Arg.var kv, Arg.imm 1, ())⟩ fun km1 =>
        .let_ ⟨.mul i64, (Arg.var km1.1, Arg.imm 8, ())⟩ fun o2 =>
        .let_ ⟨.add i64, (Arg.var cjPtr, Arg.var o2.1, ())⟩ fun a2 =>
        .load i64 (Arg.var a2.1) fun cjk =>
        Expr.call (as := [i64, i64, i64]) "bi_mul"
          (Arg.var poolPtr, Arg.var cjk, Arg.var hb, ()) k) m := by
  obtain ⟨fc, cjPtr, cjk, hLdF, hLdCj, hLdCjk, hCjkD⟩ := eval_s_load_coeff_elem hjLt hkPos hk'Lt
    (fperm% hm : (BivPolyAt st fPtr F ⋆ _) m)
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
    refine ⟨?_, hMax58⟩
    rw [bivMaxDegS_take_step hjLt, hEm]; simp only [↓reduceIte]
    rw [Nat.max_eq_left (Nat.zero_le _)]; exact hMaxEq
  · intro hPos
    have hNe : (F[j.toNat]'hjLt).isEmpty = false := by
      cases h : F[j.toNat]'hjLt with | nil => rw [h] at hPos; simp at hPos | cons _ _ => rfl
    have hDj : (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64).toNat =
        (F[j.toNat]'hjLt).length - 1 := bv_ofNat_sub1_toNat hPos (n_lt64_of_58 hCj58)
    refine ⟨fun hGt => ⟨?_, by rw [hDj]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCj58⟩,
      fun hLe => ⟨?_, hMax58⟩⟩
    · rw [bivMaxDegS_take_step hjLt, hNe]; simp only [Bool.false_eq_true, ↓reduceIte, hDj]
      rw [← hMaxEq]; exact (Nat.max_eq_right (Nat.le_of_lt hGt)).symm
    · rw [bivMaxDegS_take_step hjLt, hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hMaxEq]; exact (Nat.max_eq_left hLe).symm

private theorem eval_s_cbuf_to_array {ctxPtr pool1 arena1 cbuf : BitVec 64} {st : PoolState}
    {ar : ArenaState} {len : Nat} {R : Mem 64 → Prop} {m : Mem 64} (h56 : len < 2 ^ 56)
    (hm : (FlintArenaAt arena1 ar ⋆ region cbuf (8 * len) ⋆ cell64 ctxPtr pool1 ⋆
      cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆ R) m) :
    ∃ ws0 : List (BitVec 64), ws0.length = len ∧
      (FlintPolyCtxAt ctxPtr st ar ⋆ array64 cbuf ws0 ⋆ R) m := by
  have hmReg : (region cbuf (8 * len) ⋆ (FlintArenaAt arena1 ar ⋆ cell64 ctxPtr pool1 ⋆
      cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆ R)) m := fperm% hm
  rcases sep_iff.mp hmReg with ⟨mA, mR, huA, hdA, hReg, hmR⟩
  have h8len : 8 * len ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h56 (by decide)) (by decide))
  obtain ⟨ws0, hLen, hArr⟩ := region_to_array64 len h8len hReg
  have hmArr : (array64 cbuf ws0 ⋆ FlintArenaAt arena1 ar ⋆ cell64 ctxPtr pool1 ⋆
      cell64 (ctxPtr + 8#64) arena1 ⋆ BiPool.At pool1 st ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mA, mR, huA, hdA, hArr, hmR⟩; fperm h0
  exact ⟨ws0, hLen, fperm% (flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1)
    (m := m) (fperm% hmArr))⟩

private theorem eval_s_load_len {st : PoolState} {p : BitVec 64} {F : BivZPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BivPolyAt st p F ⋆ R) m) :
    F.length < 2 ^ 56 ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 F.length) := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨_, fc, fa, hLe, h56, hB⟩, hm2⟩
  have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hB, hm2⟩
  exact ⟨Nat.lt_of_le_of_lt hLe h56, loadVal_cell64 (fperm% h0)⟩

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
       FmpzPolySlotsAt (fc + BitVec.ofNat 64 (24 * F.length)) (fa - F.length) ⋆ R)) m :=
    fperm% hFlat
  exact ⟨fc, loadVal_cell64 (fperm% hFlat), fun j hj => eval_s_load_coeff_len hj hArr⟩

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
  obtain ⟨hFLenLt, hLdLen⟩ := eval_s_load_len (fperm% hm : (BivPolyAt st fPtr F ⋆ _) m)
  have hFLen64 : F.length < 2 ^ 64 := n_lt64_of_56 hFLenLt
  have hFLenToNat : (BitVec.ofNat 64 F.length).toNat = F.length := bv_ofNat_toNat_lt hFLen64
  unfold Func.wp brep_biv_eval_s_rat_body
  fsteps_straight; refine wp_ld64_eq hLdLen ?_; fsteps_straight
  have hmSlot0 := fmpzPolyEmptySlot_to_slot_sep (fperm% hm :
    (FmpzPolyEmptySlot outPtr ⋆ (FlintPolyCtxAt ctxPtr st ar ⋆
      BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R)) m)
  apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
  refine ⟨st, _, hStWf, hmSlot0, fun m1 hm1 => ?_⟩
  by_cases hFnil : F = []
  · subst hFnil; fguard; fsteps_straight
    exact (hQ 1#64 st ar zPolyZero m1 (Or.inr rfl) hStWf (PoolState.Extends.refl st)
      hArWf (ArenaState.Extends.refl ar)).1 rfl
      (fun t => by
        simp only [zPolyZero, evalZPolyCReal, evalBivZPolyCReal]; exact (creal_mul_zero _).symm)
      (fperm% hm1)
  · have hFLenNe0 : BitVec.ofNat 64 F.length ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h; rw [hFLenToNat] at h1
      exact hFnil (List.eq_nil_of_length_eq_zero h1)
    have hFPos : 0 < F.length := by cases F with | nil => exact absurd rfl hFnil | cons _ _ => simp
    have hNotOob :
        ¬ (1152921504606846975 : BitVec 64).toNat < (BitVec.ofNat 64 F.length).toNat := by
      rw [hFLenToNat]; exact Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_trans hFLenLt (by decide)))
    fguard; fsteps_straight; fguard; fsteps_straight
    obtain ⟨fc1, hLdFC, hCjLenFn⟩ :=
      eval_s_load_fc_and_jlen (fperm% hm1 : (BivPolyAt st fPtr F ⋆ _) m1)
    apply wp_loop_vars2 (t1 := i64) (t2 := i64) (μ := fun (_ j : BitVec 64) => F.length - j.toNat)
      (Inv := fun (maxDs j : BitVec 64) ml =>
        m1 = ml ∧ j.toNat ≤ F.length ∧ maxDs.toNat = bivMaxDegS (F.take j.toNat) ∧
        maxDs.toNat < 2 ^ 58)
    · intro _ maxDs j ml ih ⟨rfl, hjLe, hMaxEq, hMax58⟩
      fguard => hLt hGe
      · fsteps_straight
        have hjLt : j.toNat < F.length := by rwa [hFLenToNat] at hLt
        have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
          bv_add1_toNat (Nat.lt_of_le_of_lt hjLt hFLen64)
        obtain ⟨hCj58, hLdCjLen⟩ := hCjLenFn j.toNat hjLt
        have hCjToNat : (BitVec.ofNat 64 (F[j.toNat]'hjLt).length).toNat =
            (F[j.toNat]'hjLt).length := bv_ofNat_toNat_lt (n_lt64_of_58 hCj58)
        apply wp_join_vars1 (t1 := i64) (Inv := fun maxDs' ml' =>
          m1 = ml' ∧ maxDs'.toNat = bivMaxDegS (F.take (j.toNat + 1)) ∧ maxDs'.toNat < 2 ^ 58)
        · intro _ maxDs' ml' ⟨rfl, hMax', h58'⟩; fsteps_straight
          exact ih maxDs' (j + 1#64) m1 (by rw [hj1]; exact n_sub_succ_lt hjLt)
            ⟨rfl, by rw [hj1]; exact hjLt, by rw [hj1]; exact hMax', h58'⟩
        · intro _ hJoinMax; fsteps_straight
          refine wp_ld64_eq hLdFC ?_; fsteps_straight
          refine wp_ld64_eq (by rw [bv24_mul_eq]; exact hLdCjLen) ?_; fsteps_straight
          have hUpd := eval_s_max_deg_update hjLt hMaxEq hMax58 hCj58
          fguard => hLenPos hLen0
          · fsteps_straight
            have hCjPos : 0 < (F[j.toNat]'hjLt).length := by rwa [hCjToNat] at hLenPos
            have hDj : (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64).toNat =
                (F[j.toNat]'hjLt).length - 1 := bv_ofNat_sub1_toNat hCjPos (n_lt64_of_58 hCj58)
            refine wp_ld64_eq hLdFC ?_; fsteps_straight
            refine wp_ld64_eq (by rw [bv24_mul_eq]; exact hLdCjLen) ?_; fsteps_straight
            apply wp_join_vars1 (t1 := i64) (Inv := fun maxDs' ml' =>
              m1 = ml' ∧ maxDs'.toNat = bivMaxDegS (F.take (j.toNat + 1)) ∧ maxDs'.toNat < 2 ^ 58)
            · intro _ maxDs' ml' hP; fsteps_straight; exact hJoinMax maxDs' ml' hP
            · intro _ hInnerMax; fguard => hGt hLe
              · fsteps_straight; have h := (hUpd.2 hCjPos).1 (by rwa [hDj] at hGt)
                exact hInnerMax (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64) m1 ⟨rfl, h.1, h.2⟩
              · fsteps_straight; have h := (hUpd.2 hCjPos).2 (by rwa [hDj] at hLe)
                exact hInnerMax maxDs m1 ⟨rfl, h.1, h.2⟩
          · fsteps_straight
            have h := hUpd.1 (Nat.eq_zero_of_le_zero (by rwa [hCjToNat] at hLen0))
            exact hJoinMax maxDs m1 ⟨rfl, h.1, h.2⟩
      · fsteps_straight
        have hjEq : j.toNat = F.length := Nat.le_antisymm hjLe (by rwa [hFLenToNat] at hGe)
        rw [hjEq, List.take_of_length_le (Nat.le_refl _)] at hMaxEq
        obtain ⟨pool1, arena1, hm1Ctx⟩ := flintPolyCtx_unpack (fperm% hm1 :
          (FlintPolyCtxAt ctxPtr st ar ⋆ (FmpzPolyAt st outPtr zPolyZero ⋆
            BivPolyAt st fPtr F ⋆ BigRat.At st s0Ptr s0 ⋆ R)) m1)
        apply wp_ld64; · fperm hm1Ctx
        fsteps_straight
        have hAl8 : (((if (BitVec.ofNat 64 F.length * (8 : BitVec 64)).toNat = 0 then 8
            else (BitVec.ofNat 64 F.length * (8 : BitVec 64)).toNat) + 7) / 8) * 8 =
            8 * F.length := by rw [bv_ofNat_mul8_toNat hFLenLt]; exact n_al8_mul8 hFPos
        apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
        refine ⟨ar, _, hArWf, by fperm hm1Ctx, fun cbuf m2 hAl1 => ?_⟩
        rw [hAl8] at hAl1
        rcases hAl1 with ⟨rfl, hm2⟩ | ⟨_, hCbufNe, _, hAr1Wf, hArExt1, hm2⟩
        · fguard; fsteps_straight
          have hCtx := flintPolyCtx_repack (poolPtr := pool1) (arenaPtr := arena1) (m := m2)
            (fperm% hm2)
          fsep_apply [fmpzPolyAt_to_slot] at hCtx
          exact (hQ 0#64 st ar [] m2 (Or.inl rfl) hStWf (PoolState.Extends.refl st)
            hArWf (ArenaState.Extends.refl ar)).2 rfl (fperm% hCtx)
        · let ar1 := ar.bump (8 * F.length); fguard; fsteps_straight
          obtain ⟨ws0, hws0Len, hm2Ctx⟩ := eval_s_cbuf_to_array hFLenLt (fperm% hm2)
          apply wp_loop_vars1 (t1 := i64) (μ := fun (j : BitVec 64) => F.length - j.toNat)
            (Inv := fun (j : BitVec 64) ml =>
              j.toNat ≤ F.length ∧ ∃ (stCur : PoolState) (ws : List (BitVec 64)) (zs : FmpzPoly),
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
                (fperm% hmO : (FlintPolyCtxAt ctxPtr stO ar1 ⋆ array64 cbuf wsO ⋆ _) mO)
              fsep_apply [fmpzPolyAt_to_slot] at hmRet
              exact (hQ 0#64 stO arRet [] mO (Or.inl rfl) hSw hSe hArRetWf
                (ArenaState.Extends.trans hArExt1 hArRetStep)).2 rfl (fperm% hmRet)
            fguard => hLt hGe
            · fsteps_straight
              have hjLt : j.toNat < F.length := by rwa [hFLenToNat] at hLt
              have hj1 : (j + 1#64).toNat = j.toNat + 1 :=
                bv_add1_toNat (Nat.lt_of_le_of_lt hjLt hFLen64)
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
                fsteps_straight
                apply ih (j + 1#64) mJ (by rw [hj1]; exact n_sub_succ_lt hjLt)
                refine ⟨by rw [hj1]; exact hjLt, stJ, wsJ, zs ++ [zJ], hStJWf, hStJExt, hwsJLen,
                  by simp [hzsLen, hj1], by rw [hj1]; exact hDenJ, ?_, hmJ⟩
                intro idx h1 h2
                by_cases hlt : idx < j.toNat
                · have hltZ : idx < zs.length := hzsLen.symm ▸ hlt
                  rw [List.getElem_append_left hltZ]; exact hEvL idx hltZ h2
                · have hlenA : (zs ++ [zJ]).length = j.toNat + 1 := by simp [hzsLen]
                  have h1' : idx < j.toNat + 1 := hlenA ▸ h1
                  have heq : idx = j.toNat :=
                    Nat.le_antisymm (Nat.le_of_lt_succ h1') (Nat.le_of_not_lt hlt)
                  subst heq; rw [List.getElem_append_right (hzsLen ▸ Nat.le_refl _)]
                  simp only [hzsLen, Nat.sub_self, List.getElem_cons_zero]; exact hEvJ
              · intro _ hJoinJ; fsteps_straight
                obtain ⟨fcL, _, _, _, hLdFC, hcjLen58, hLdCjLen, hmSplitL⟩ := eval_s_unpack_split_j
                  hjLt (fperm% hmL : (BivPolyAt stCur fPtr F ⋆ _) ml)
                refine wp_ld64_eq hLdFC ?_; fsteps_straight
                apply wp_call_of_spec; apply hIsZero; dsimp only [vals, Arg.val]
                refine ⟨stCur, F[j.toNat]'hjLt, _, hStCurWf, hmSplitL, ?_⟩
                by_cases hFj0 : F[j.toNat]'hjLt = []
                · simp only [hFj0, ↓reduceIte]; fguard; fsteps_straight
                  have hjWs : j.toNat < ws.length := hwsLen.symm ▸ hjLt
                  obtain ⟨hst, hmSt⟩ :=
                    store_array64 1#64 hjWs (fperm% hmL : (array64 cbuf ws ⋆ _) ml)
                  rw [← bv8_mul_eq] at hst hmSt
                  refine wp_st64_imm hst ?_; fsteps_straight
                  exact hJoinJ _ ⟨stCur, ws.set j.toNat 1#64, 0, hStCurWf, hStCurExt,
                    by simp [hwsLen], by
                      rw [eval_s_take_set hjWs]
                      exact BigIntListDenotes.append hDenL ⟨biDenotes_zero stCur, trivial⟩,
                    by rw [hFj0, evalZPolyCReal_nil]; exact (creal_mul_zero _).symm, fperm% hmSt⟩
                · simp only [hFj0, ↓reduceIte]; fguard; fsteps_straight
                  let cj := F[j.toNat]'hjLt
                  have hcjPos : 0 < cj.length := by
                    cases h : cj with | nil => exact absurd h hFj0 | cons _ _ => simp
                  have hcjDegLe : cj.length - 1 ≤ bivMaxDegS F := bivMaxDegS_ge hjLt hFj0
                  have hcj64 : cj.length < 2 ^ 64 := n_lt64_of_58 hcjLen58
                  have hCjToNat : (BitVec.ofNat 64 cj.length).toNat = cj.length :=
                    bv_ofNat_toNat_lt hcj64
                  refine wp_ld64_eq hLdFC ?_; fsteps_straight; refine wp_ld64_eq hLdCjLen ?_
                  fsteps_straight
                  apply wp_loop_vars3 (t1 := i64) (t2 := i64) (t3 := i64)
                    (μ := fun (_ k _ : BitVec 64) => k.toNat)
                    (Inv := fun (acc k powD : BitVec 64) mH =>
                      k.toNat ≤ cj.length ∧ ∃ (stH : PoolState) (accZ : Int),
                        stH.Wf ∧ stCur.Extends stH ∧ BigInt.Denotes stH acc accZ ∧
                        (k.toNat = cj.length → accZ = 0 ∧ powD = 3#64) ∧
                        (k.toNat < cj.length → CReal.ofRat (Rat.ofInt accZ) =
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
                    fguard => hkGt0 hkEq0
                    · fsteps_straight
                      have hkPos : 0 < k.toNat := hkGt0
                      have hk'Lt : k.toNat - 1 < cj.length := n_pred_lt hkPos hkLe
                      have hk'ToNat : (k - 1#64).toNat = k.toNat - 1 := bv_sub1_toNat hkPos
                      refine eval_s_biMul_s0num hBiMul hStHWf hAccD hmH
                        fun t1 stH1 mH1 hStH1Wf hStHStep1 hT1D hmH1L3 => ?_
                      have hStH1Ext := PoolState.Extends.trans hStHExt hStHStep1
                      have hStH1Tot := PoolState.Extends.trans hStHTot hStHStep1
                      have hPowD1 := BigInt.Denotes.mono hStHStep1 (hPowCase hkPos)
                      fsteps_straight
                      refine eval_s_biMul_coeff hBiMul hStH1Wf hPowD1 hjLt hkPos hk'Lt hmH1L3
                        fun t2 stH2 mH2 hStH2Wf hStHStep2 hT2D hmH2L3 => ?_
                      have hStH2Ext := PoolState.Extends.trans hStH1Ext hStHStep2
                      have hStH2Tot := PoolState.Extends.trans hStH1Tot hStHStep2
                      have hOomH2 := hOomLoop (wsO := ws) hStH2Wf hStH2Tot (fperm% hmH2L3)
                      fsteps_straight; fguard_ok hOomH2 => hT1Ne; fguard_ok hOomH2 => hT2Ne
                      fsteps_straight
                      have hT1Ok : BigInt.Denotes stH2 t1 (accZ * s0.num) :=
                        BigInt.Denotes.mono hStHStep2 (hT1D.resolve_left hT1Ne)
                      have hT2Ok : BigInt.Denotes stH2 t2
                          ((cj[k.toNat - 1]'hk'Lt) * polyIntPow (Int.ofNat s0.den)
                            (cj.length - 1 - (k.toNat - 1))) := by
                        rw [← n_sub1_sub_pred hkPos]; exact hT2D.resolve_left hT2Ne
                      let accZ' := accZ * s0.num + (cj[k.toNat - 1]'hk'Lt) *
                        polyIntPow (Int.ofNat s0.den) (cj.length - 1 - (k.toNat - 1))
                      refine eval_s_biAdd_step hBiAdd hStH2Wf hT1Ok hT2Ok hmH2L3
                        fun acc' stH3 mH3 hStH3Wf hStHStep3 hAcc'D hmH3L3 => ?_
                      have hStH3Ext := PoolState.Extends.trans hStH2Ext hStHStep3
                      have hStH3Tot := PoolState.Extends.trans hStH2Tot hStHStep3
                      rcases hAcc'D with rfl | hAcc'Ok
                      · fguard; fsteps_straight
                        exact hOomLoop (wsO := ws) hStH3Wf hStH3Tot (fperm% hmH3L3)
                      · have hAcc'Ne : acc' ≠ 0#64 := BigInt.Denotes.ne_zero hAcc'Ok
                        fguard; fsteps_straight
                        have hAcc'Ev := eval_s_horner_ev_step s0 cj hkPos hkLe accZ
                          (fun h => (hTopCase h).1) hMidCase
                        apply wp_join_vars1 (t1 := i64) (Inv := fun powD' mJ =>
                          ∃ stJ : PoolState, stJ.Wf ∧ stCur.Extends stJ ∧
                            BigInt.Denotes stJ acc' accZ' ∧
                            (0 < k.toNat - 1 → BigInt.Denotes stJ powD'
                              (polyIntPow (Int.ofNat s0.den) (cj.length - (k.toNat - 1)))) ∧
                            (FlintPolyCtxAt ctxPtr stJ ar1 ⋆ array64 cbuf ws ⋆
                             FmpzPolyAt stJ outPtr zPolyZero ⋆ BivPolyAt stJ fPtr F ⋆
                             BigRat.At stJ s0Ptr s0 ⋆ R) mJ)
                        · intro _ powD' mJ ⟨stJ, hStJWf, hStJExt, hAccJ, hPowJ, hmJ⟩
                          fsteps_straight
                          apply ihH acc' (k - 1#64) powD' mJ
                            (by rw [hk'ToNat]; exact Nat.sub_lt hkPos Nat.zero_lt_one)
                          refine ⟨by rw [hk'ToNat]; exact Nat.le_of_lt hk'Lt, stJ, accZ',
                            hStJWf, hStJExt, hAccJ,
                            fun h => absurd (hk'ToNat ▸ h) (Nat.ne_of_lt hk'Lt),
                            fun _ => by rw [hk'ToNat]; exact hAcc'Ev,
                            fun h => by rw [hk'ToNat] at h ⊢; exact hPowJ h, hmJ⟩
                        · intro _ hJoinPow; fguard => hk'Pos0 hk'Eq0
                          · fsteps_straight
                            have hk'Pos : 0 < k.toNat - 1 := by rwa [hk'ToNat] at hk'Pos0
                            have hPowD3 := BigInt.Denotes.mono
                              (PoolState.Extends.trans hStHStep2 hStHStep3) hPowD1
                            refine eval_s_biMul_s0den hBiMul hStH3Wf hPowD3 hmH3L3
                              fun powD' stH4 mH4 hStH4Wf hStHStep4 hPow'D hmH4L3 => ?_
                            have hStH4Ext := PoolState.Extends.trans hStH3Ext hStHStep4
                            have hStH4Tot := PoolState.Extends.trans hStH3Tot hStHStep4
                            rcases hPow'D with rfl | hPow'Ok
                            · fguard; fsteps_straight
                              exact hOomLoop (wsO := ws) hStH4Wf hStH4Tot (fperm% hmH4L3)
                            · have hPow'Ne : powD' ≠ 0#64 := BigInt.Denotes.ne_zero hPow'Ok
                              fguard; fsteps_straight
                              apply hJoinPow powD' mH4
                              refine ⟨stH4, hStH4Wf, hStH4Ext,
                                BigInt.Denotes.mono hStHStep4 hAcc'Ok, fun _ => ?_, fperm% hmH4L3⟩
                              rw [n_sub_pred_eq_succ hkPos hkLe, polyIntPow, Int.mul_comm]
                              exact hPow'Ok
                          · fsteps_straight
                            have hk'Z : k.toNat - 1 = 0 :=
                              Nat.eq_zero_of_le_zero (by rwa [hk'ToNat] at hk'Eq0)
                            exact hJoinPow powD mH3 ⟨stH3, hStH3Wf, hStH3Ext, hAcc'Ok,
                              fun h => absurd h (hk'Z ▸ Nat.lt_irrefl 0), fperm% hmH3L3⟩
                    · fsteps_straight
                      have hk0 : k.toNat = 0 := Nat.eq_zero_of_le_zero hkEq0
                      have hAccEv0 : CReal.ofRat (Rat.ofInt accZ) =
                          crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (cj.length - 1) *
                            evalZPolyCReal cj (bigRatToCReal s0) := by
                        simpa [hk0] using hMidCase (hk0 ▸ hcjPos)
                      apply wp_join_vars1 (t1 := i64) (Inv := fun accF mF =>
                        ∃ (stF : PoolState) (accZF : Int),
                          stF.Wf ∧ stCur.Extends stF ∧ BigInt.Denotes stF accF accZF ∧
                          CReal.ofRat (Rat.ofInt accZF) =
                            crealPow (CReal.ofRat (Rat.ofInt (Int.ofNat s0.den))) (bivMaxDegS F) *
                              evalZPolyCReal cj (bigRatToCReal s0) ∧
                          (FlintPolyCtxAt ctxPtr stF ar1 ⋆ array64 cbuf ws ⋆
                           FmpzPolyAt stF outPtr zPolyZero ⋆ BivPolyAt stF fPtr F ⋆
                           BigRat.At stF s0Ptr s0 ⋆ R) mF)
                      · intro _ accF mF ⟨stF, accZF, hStFWf, hStFExt, hAccFD, hAccFEv, hmF⟩
                        fsteps_straight
                        have hjWs : j.toNat < ws.length := hwsLen.symm ▸ hjLt
                        obtain ⟨hst, hmSt⟩ :=
                          store_array64 accF hjWs (fperm% hmF : (array64 cbuf ws ⋆ _) mF)
                        rw [← bv8_mul_eq] at hst hmSt
                        refine wp_st64_var hst ?_; fsteps_straight
                        exact hJoinJ _ ⟨stF, ws.set j.toNat accF, accZF, hStFWf,
                          PoolState.Extends.trans hStCurExt hStFExt, by simp [hwsLen], by
                            rw [eval_s_take_set hjWs]
                            exact BigIntListDenotes.append (BigIntListDenotes.mono hStFExt hDenL)
                              ⟨hAccFD, trivial⟩, hAccFEv, fperm% hmSt⟩
                      · intro _ hJoinAcc
                        have hDegToNat : (BitVec.ofNat 64 (F[j.toNat]'hjLt).length - 1#64).toNat =
                            cj.length - 1 := bv_ofNat_sub1_toNat hcjPos hcj64
                        fguard => hGt hNotGt
                        · fsteps_straight
                          have hMaxGt : cj.length - 1 < bivMaxDegS F := by
                            rwa [hDegToNat, hMaxEq] at hGt
                          refine eval_s_powBi_s0den hPowBi hStHWf hmH
                            fun extra stE1 mE1 hStE1Wf hStEStep1 hExtraD hmE1L3 => ?_
                          have hStE1Tot := PoolState.Extends.trans hStHTot hStEStep1
                          rcases hExtraD with rfl | hExtraOk
                          · fguard; fsteps_straight
                            exact hOomLoop (wsO := ws) hStE1Wf hStE1Tot (fperm% hmE1L3)
                          · have hExtraNe : extra ≠ 0#64 := BigInt.Denotes.ne_zero hExtraOk
                            fguard; fsteps_straight
                            have hDiffToNat :
                                (maxDs - (BitVec.ofNat 64 (F[j.toNat]'hjLt).length -
                                  1#64)).toNat = bivMaxDegS F - (cj.length - 1) := by
                              rw [bv_sub_toNat (by rw [hDegToNat, hMaxEq]; exact hcjDegLe),
                                hMaxEq, hDegToNat]
                            change BigInt.Denotes stE1 extra (polyIntPow (Int.ofNat s0.den)
                              (maxDs - (BitVec.ofNat 64 (F[j.toNat]'hjLt).length -
                                1#64)).toNat) at hExtraOk
                            rw [hDiffToNat] at hExtraOk
                            refine eval_s_biMul_step hBiMul hStE1Wf
                              (BigInt.Denotes.mono hStEStep1 hAccD) hExtraOk hmE1L3
                              fun accF stE2 mE2 hStE2Wf hStEStep2 hAccFD hmE2L3 => ?_
                            have hStE2Tot := PoolState.Extends.trans hStE1Tot hStEStep2
                            rcases hAccFD with rfl | hAccFOk
                            · fguard; fsteps_straight
                              exact hOomLoop (wsO := ws) hStE2Wf hStE2Tot (fperm% hmE2L3)
                            · have hAccFNe : accF ≠ 0#64 := BigInt.Denotes.ne_zero hAccFOk
                              fguard; fsteps_straight
                              exact hJoinAcc accF mE2 ⟨stE2, accZ * polyIntPow (Int.ofNat s0.den)
                                (bivMaxDegS F - (cj.length - 1)), hStE2Wf,
                                PoolState.Extends.trans hStHExt
                                  (PoolState.Extends.trans hStEStep1 hStEStep2), hAccFOk,
                                biv_eval_s_rat_scale_extra s0 cj (bivMaxDegS F) hcjDegLe accZ
                                  hAccEv0, fperm% hmE2L3⟩
                        · fsteps_straight
                          have hMaxEqDeg : bivMaxDegS F = cj.length - 1 :=
                            Nat.le_antisymm (by rwa [hDegToNat, hMaxEq] at hNotGt) hcjDegLe
                          exact hJoinAcc acc mH ⟨stH, accZ, hStHWf, hStHExt, hAccD,
                            by rw [hMaxEqDeg]; exact hAccEv0, hmH⟩
                  · intro _ hJH; fsteps_straight
                    apply hJH 1#64 (BitVec.ofNat 64 cj.length) 3#64 ml
                    refine ⟨by rw [hCjToNat]; exact Nat.le_refl _, stCur, 0, hStCurWf,
                      PoolState.Extends.refl stCur, biDenotes_zero stCur, fun _ => ⟨rfl, rfl⟩,
                      fun h => absurd (hCjToNat ▸ h) (Nat.lt_irrefl _),
                      fun _ => by rw [hCjToNat, Nat.sub_self]; exact biDenotes_one stCur, hmL⟩
            · fsteps_straight
              have hjEq : j.toNat = F.length := Nat.le_antisymm hjLe (by rwa [hFLenToNat] at hGe)
              have hzsEqF : zs.length = F.length := hzsLen.trans hjEq
              have hzsEqWs : zs.length = ws.length := hzsEqF.trans hwsLen.symm
              rw [hjEq, List.take_of_length_le (hwsLen ▸ Nat.le_refl _)] at hDenL
              obtain ⟨ar2, hAr2Wf, hArExt2, hst0, hst1, hst2, hmO3⟩ := eval_s_init_out_stores
                (cbuf := cbuf) (len := F.length) hAr1Wf
                (fperm% hmL : (FlintPolyCtxAt ctxPtr stCur ar1 ⋆
                  FmpzPolyAt stCur outPtr zPolyZero ⋆ _) ml)
              have hArTot2 := ArenaState.Extends.trans hArExt1 hArExt2
              refine wp_st64_var hst0 ?_; fsteps_straight; refine wp_st64_var hst1 ?_
              fsteps_straight; refine wp_st64_var hst2 ?_; fsteps_straight
              apply wp_loop_group (ts := []) (Inv := fun (n : Nat) _ mN =>
                n ≤ F.length ∧ (∀ i, n ≤ i → i < F.length → zs.getD i 0 = 0) ∧
                (cell64 outPtr cbuf ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n) ⋆
                 cell64 (outPtr + 16#64) (BitVec.ofNat 64 F.length) ⋆ array64 cbuf ws ⋆
                 FlintPolyCtxAt ctxPtr stCur ar2 ⋆ BivPolyAt stCur fPtr F ⋆
                 BigRat.At stCur s0Ptr s0 ⋆ R) mN)
              · intro _ n ⟨⟩ mN ihN ⟨hnLe, hDropZ, hmN⟩
                have hn64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hnLe hFLen64
                have hnToNat : (BitVec.ofNat 64 n).toNat = n := bv_ofNat_toNat_lt hn64
                have hReturnNorm : (n = 0 ∨ zs.getD (n - 1) 0 ≠ 0) → Q (1#64, ()) mN := by
                  intro hLast
                  have hNormEq := zPolyNormalise_of_take_zero (hzsEqF.symm ▸ hnLe)
                    (fun i h1 h2 => hDropZ i h1 (hzsEqF ▸ h2)) hLast
                  have hOutAt := eval_s_pack_out (hwsLen.symm ▸ hnLe) hzsEqWs
                    (hwsLen.symm ▸ Nat.lt_trans hFLenLt (by decide)) hDenL hNormEq
                    (by rw [hwsLen]; fperm hmN)
                  exact (hQ 1#64 stCur ar2 (zPolyNormalise zs) mN (Or.inr rfl) hStCurWf hStCurExt
                    hAr2Wf hArTot2).1 rfl (fun t =>
                    evalZPolyCReal_of_biv_eval_s F zs _ (bigRatToCReal s0) t hzsEqF hEvL)
                    (fperm% hOutAt)
                have hLdN : loadVal mN i64 (outPtr + 8#64) = some (BitVec.ofNat 64 n) :=
                  loadVal_cell64 (fperm% hmN)
                fsteps_straight; refine wp_ld64_eq hLdN ?_; fsteps_straight
                fguard => hGt0 hLe0
                · fsteps_straight
                  have hnPos : 0 < n := by rwa [hnToNat] at hGt0
                  have hIdxF : n - 1 < F.length := n_pred_lt hnPos hnLe
                  have hIdxWs : n - 1 < ws.length := hwsLen.symm ▸ hIdxF
                  have hIdxZs : n - 1 < zs.length := hzsEqF.symm ▸ hIdxF
                  have hSubToNat : (BitVec.ofNat 64 n - 1#64).toNat = n - 1 :=
                    bv_ofNat_sub1_toNat hnPos hn64
                  have hLdW : loadVal mN i64 (cbuf + (BitVec.ofNat 64 n - 1#64) * (8 : BitVec 64)) =
                      some (ws[n - 1]'hIdxWs) := by
                    rw [bv8_mul_eq, hSubToNat]
                    exact loadVal_array64 hIdxWs (fperm% hmN : (array64 cbuf ws ⋆ _) mN)
                  apply wp_ld64; · fperm hmN
                  fsteps_straight; refine wp_ld64_eq hLdN ?_; fsteps_straight
                  refine wp_ld64_eq hLdW ?_; fsteps_straight
                  have hDenElem := BigIntListDenotes.getElem hDenL (n - 1) hIdxWs hIdxZs
                  fguard => hEqZero hNeZero
                  · fsteps_straight
                    have hz0 := (biDenotes_eq_biZero_iff hDenElem).mp hEqZero
                    obtain ⟨hstN, hmN1⟩ := store_cell64 (BitVec.ofNat 64 n - 1#64)
                      (fperm% hmN : (cell64 (outPtr + 8#64) (BitVec.ofNat 64 n) ⋆ _) mN)
                    refine wp_ld64_eq hLdN ?_; fsteps_straight; refine wp_st64_var hstN ?_
                    fsteps_straight
                    refine ihN (n - 1) () _ (Nat.sub_lt hnPos Nat.zero_lt_one)
                      ⟨Nat.le_of_lt hIdxF, fun i hi1 hi2 => ?_, ?_⟩
                    · by_cases heq : i = n - 1
                      · subst heq; rw [list_getD_lt hIdxZs]; exact hz0
                      · exact hDropZ i
                          (Nat.sub_add_cancel hnPos ▸ Nat.lt_of_le_of_ne hi1 (Ne.symm heq)) hi2
                    · have hSubBv : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [hSubToNat, bv_ofNat_toNat_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn64)]
                      rw [← hSubBv]; fperm hmN1
                  · fsteps_straight
                    exact hReturnNorm (Or.inr (by
                      rw [list_getD_lt hIdxZs]
                      exact fun h0 => hNeZero ((biDenotes_eq_biZero_iff hDenElem).mpr h0)))
                · fsteps_straight
                  exact hReturnNorm (Or.inl (Nat.eq_zero_of_le_zero (by rwa [hnToNat] at hLe0)))
              · intro _ hJN; fsteps_straight
                exact hJN F.length () _
                  ⟨Nat.le_refl _, fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1), fperm% hmO3⟩
          · intro _ hJL; fsteps_straight
            exact hJL 0#64 m2 ⟨Nat.zero_le _, st, ws0, [], hStWf, PoolState.Extends.refl st,
              hws0Len, rfl, trivial, fun _ h1 => by simp at h1, fperm% hm2Ctx⟩
    · intro _ hJM; fsteps_straight; exact hJM 0#64 0#64 m1 ⟨rfl, Nat.zero_le _, rfl, by decide⟩

#assert_std3 brep_biv_eval_s_rat_wp

end LeanQbe.T.Examples.BRep.Proofs
