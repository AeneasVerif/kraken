/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Calcium Evaluation Helpers & `ca_field_eval_ext_acb_wp`
(`Flint/Proofs/CaFieldEvalBody.lean`)

Shared `Arb`/`Acb` slot/region helpers and `ca_field_eval_ext_acb_wp` (Fn 28),
factored out of `CaFieldEval.lean` and re-exported publicly by `CaFieldEval.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

public section


/-! ## Shared `Arb`/`Acb` Slot, Region, & `CaCtxSubPtrs` Helpers -/

theorem region_merge {a : BitVec 64} {n1 n2 : Nat} {m : Mem 64}
    (h2 : n1 + n2 ≤ 2 ^ 64)
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) :
    region a (n1 + n2) m := by
  rw [← region_merge_eq rfl h2]; exact hm

theorem region40_to_arbSlotC {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 5 p (by omega) hm
  rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [array64, array] at harr
  have hcells : ((cell64 p w1 ⋆ cell64 (p + 8#64) w2 ⋆ cell64 (p + 16#64) w3) ⋆
      (cell64 (p + 24#64) w4 ⋆ cell64 (p + 24#64 + 8#64) w5)) m := fperm!% harr
  obtain ⟨mA, mB, hEq, hdAB, hA, hB⟩ := sep_iff.mp hcells
  exact sep_iff.mpr ⟨mA, mB, hEq, hdAB, ⟨w1, w2, w3, hA⟩, ⟨w4, w5, hB⟩⟩

theorem region80_to_acbSlotC {p : BitVec 64} {m : Mem 64} (hm : region p 80 m) :
    AcbSlot p m := by
  have hsp : (region p 40 ⋆ region (p + 40#64) 40) m :=
    (region_split (a := p) (n1 := 40) (n2 := 40) (by omega)) ▸ hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, region40_to_arbSlotC h1, region40_to_arbSlotC h2⟩

theorem arbSlot_to_region40C {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  obtain ⟨m1, m2, rfl, hd, ⟨w1, w2, w3, hA⟩, ⟨w4, w5, hB⟩⟩ := sep_iff.mp hm
  have hB' : (cell64 (p + 24#64) w4 ⋆ cell64 (p + 32#64) w5) m2 := by
    rw [show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at hB; exact hB
  have harr : array64 p [w1, w2, w3, w4, w5] (m1.union m2) := by
    have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hA, hB'⟩
    dsimp only [array64, array]; fperm! h0
  exact array64_to_region (by simp) harr

theorem acbSlot_to_region80C {p : BitVec 64} {m : Mem 64} (hm : AcbSlot p m) :
    region p 80 m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  exact region_merge (a := p) (n1 := 40) (n2 := 40) (by omega)
    (sep_iff.mpr ⟨m1, m2, rfl, hd, arbSlot_to_region40C h1, arbSlot_to_region40C h2⟩)

theorem arbAt_to_arbSlot {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbSlot p m := by
  obtain ⟨mv, rv, _, h1⟩ := hm
  obtain ⟨m1, m2, rfl, hd, hA, hB⟩ := sep_iff.mp h1
  obtain ⟨w1, w2, w3, _, hAc⟩ := hA
  obtain ⟨w4, w5, _, hBc⟩ := hB
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, ⟨w1, w2, w3, hAc⟩, ⟨w4, w5, hBc.2⟩⟩

theorem acbAt_to_acbSlot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : AcbSlot p m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, arbAt_to_arbSlot h1, arbAt_to_arbSlot h2⟩

theorem acbAt_to_region80 {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : region p 80 m :=
  acbSlot_to_region80C (acbAt_to_acbSlot hm)

theorem acbSlot_unpackC {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ F) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ F) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ F) (m1.union m2) :=
    sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩
  fperm h0

theorem acbAt_packC {st : PoolState} {p : BitVec 64} {vr vi : ArbVal} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (ArbAt st p vr ⋆ ArbAt st (p + 40#64) vi ⋆ F) m) :
    (AcbAt st p (vr, vi) ⋆ F) m := by
  have h0 : ((ArbAt st p vr ⋆ ArbAt st (p + 40#64) vi) ⋆ F) m := fperm% hm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩

theorem acbAt_to_acbReads {st : PoolState} {p : BitVec 64} {v : AcbVal} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : AcbReads st m p v := by
  obtain ⟨m1, m2, rfl, hd, h1, _⟩ := sep_iff.mp hm
  exact ⟨m1, memSub_union_left hd, h1⟩

theorem arena_release_region {arenaPtr : BitVec 64} {ar0 : ArenaState} {k : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf0 : ar0.Wf) (hk : k ≤ ar0.cap - ar0.top) (hk8 : k % 8 = 0)
    (hm : (FlintArenaAt arenaPtr (ar0.clearRetired.bump k) ⋆
           region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) k ⋆
           MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr ar0 ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  have hwfC : ar0.clearRetired.Wf := ArenaState.Wf.clearRetired hwf0
  have hwfF : (ar0.clearRetired.bump k).Wf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwfC
    dsimp only [ArenaState.clearRetired] at h1 h2 h3 h4 h5
    refine ⟨by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h2,
      by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h4, h5⟩
  have hreg : (FlintArenaAt arenaPtr (ar0.clearRetired.bump k) ⋆
      MemDom (inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) k) ⋆
      MemDom ar0.retired ⋆ R) m := by
    have hkLe : k ≤ 2 ^ 64 := by have := hwf0.2.1; omega
    rw [region_eq_memDom hkLe] at hm
    exact hm
  refine arena_release_frame hwfF rfl rfl
    (by dsimp [ArenaState.clearRetired, ArenaState.bump]; omega)
    (fun x => by
      dsimp [ArenaState.clearRetired, ArenaState.bump]
      rw [Nat.add_sub_cancel_left]; simp) hreg

theorem arena_release_zero {arenaPtr : BitVec 64} {ar0 : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hwf0 : ar0.Wf)
    (hm : (FlintArenaAt arenaPtr ar0.clearRetired ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (FlintArenaAt arenaPtr ar0 ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  have hb0 : ar0.clearRetired.bump 0 = ar0.clearRetired := by
    simp [ArenaState.bump, ArenaState.clearRetired]
  have hm' : (FlintArenaAt arenaPtr (ar0.clearRetired.bump 0) ⋆
      region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) 0 ⋆ MemDom ar0.retired ⋆ R) m := by
    rw [hb0, region_zero]; fperm hm
  exact arena_release_region hwf0 (Nat.zero_le _) rfl hm'

private theorem sep_reassoc_alloc {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ (C ⋆ D ⋆ E)) m) : ((C ⋆ B) ⋆ (A ⋆ D ⋆ E)) m := fperm% hm

theorem arena_alloc_step_used {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {arenaPtr : BitVec 64} {ar0 : ArenaState} {k sz : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : Tup Val [i64] → Expr Val Cont rs}
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hwf0 : ar0.Wf) (hk : k ≤ ar0.cap - ar0.top) (hk8 : k % 8 = 0)
    (hszPos : 0 < sz) (hsz8 : sz % 8 = 0) (hszLt : sz < 2 ^ 64)
    (hm : (FlintArenaAt arenaPtr (ar0.clearRetired.bump k) ⋆
           region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) k ⋆ MemDom ar0.retired ⋆ R) m)
    (hCont : ∀ (ret : BitVec 64) (k' : Nat) (m' : Mem 64),
      k' ≤ ar0.cap - ar0.top → k' % 8 = 0 →
      ((ret = 0#64 ∧ k' = k) ∨
       (ret = ar0.bufPtr + BitVec.ofNat 64 (ar0.top + k) ∧ ret ≠ 0#64 ∧ k' = k + sz)) →
      (FlintArenaAt arenaPtr (ar0.clearRetired.bump k') ⋆
       region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) k' ⋆ MemDom ar0.retired ⋆ R) m' →
      wp Γ Q X (cont (ret, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
      (Arg.var arenaPtr, Arg.imm (BitVec.ofNat 64 sz), ()) cont) m := by
  have hwfC : ar0.clearRetired.Wf := ArenaState.Wf.clearRetired hwf0
  have hwfK : (ar0.clearRetired.bump k).Wf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwfC
    dsimp only [ArenaState.clearRetired] at h1 h2 h3 h4 h5
    refine ⟨by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h2,
      by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h4, h5⟩
  have hAl : ((if (BitVec.ofNat 64 sz).toNat = 0 then 8 else (BitVec.ofNat 64 sz).toNat) + 7) /
      8 * 8 = sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hszLt]
    have hnz : sz ≠ 0 := by omega
    simp only [hnz, ↓reduceIte]; omega
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar0.clearRetired.bump k,
    region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) k ⋆ MemDom ar0.retired ⋆ R,
    hwfK, fperm% hm, ?_⟩
  dsimp only; rw [hAl]
  rintro ret m' (⟨rfl, hm'⟩ | ⟨hptr, hne, hcap, _hwf', _hExt', hm'⟩)
  · exact hCont 0#64 k m' hk hk8 (Or.inl ⟨rfl, rfl⟩) (fperm% hm')
  · have hk'Le : k + sz ≤ ar0.cap - ar0.top := by
      dsimp [ArenaState.clearRetired, ArenaState.bump] at hcap; omega
    have hk'8 : (k + sz) % 8 = 0 := by omega
    have hbEq : (ar0.clearRetired.bump k).bump sz = ar0.clearRetired.bump (k + sz) := by
      simp [ArenaState.bump, Nat.add_assoc]
    have hptrEq : ret = ar0.bufPtr + BitVec.ofNat 64 (ar0.top + k) := by
      simpa [ArenaState.clearRetired, ArenaState.bump] using hptr
    have hptrStep : ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 k = ret := by
      rw [hptrEq, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hMerge : (region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (k + sz) ⋆
        (FlintArenaAt arenaPtr (ar0.clearRetired.bump (k + sz)) ⋆ MemDom ar0.retired ⋆ R)) m' := by
      have hpre0 := sep_reassoc_alloc hm'
      rw [hbEq, ← hptrStep] at hpre0
      have hfit : k + sz ≤ 2 ^ 64 := by have := hwf0.2.1; omega
      exact sep_mono (P := region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) k ⋆
          region (ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 k) sz)
        (P' := region (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (k + sz))
        (fun _ h => region_merge hfit h) hpre0
    exact hCont ret (k + sz) m' hk'Le hk'8 (Or.inr ⟨hptrEq, hne, rfl⟩)
      (fperm% hMerge)

theorem region_split_left {a : BitVec 64} {n1 n2 : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : n1 + n2 ≤ 2 ^ 64) (hm : (region a (n1 + n2) ⋆ F) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ F) m := by
  rw [region_split h] at hm; fperm hm

theorem caAcbIsReal_point_zero (q : Rat) :
    caAcbIsReal (.ball (RatBall.point q), .ball (RatBall.point 0)) = true := by
  simp [caAcbIsReal, caArbIsExactZero, RatBall.point]

theorem arbVal_point_contains_rat (q : Rat) :
    (ArbVal.ball (RatBall.point q)).contains (CReal.ofRat q) := by
  simp only [ArbVal.contains, CReal.inBall, RatBall.point]
  have h1 : q - 0 = q := by grind
  have h2 : q + 0 = q := by grind
  rw [h1, h2]
  exact ⟨CReal.le_refl _, CReal.le_refl _⟩

theorem acbVal_int_contains (c : Int) :
    AcbVal.contains (CReal.ofRat (c : Rat), 0)
      (ArbVal.ball (RatBall.point (c : Rat)), ArbVal.ball (RatBall.point 0)) :=
  ⟨arbVal_point_contains_rat (c : Rat), arbVal_point_contains_rat 0⟩

theorem evalZPolyC_horner_step (P : FmpzPoly) (i : Nat) (hi : i < P.length) (z : CComplex) :
    evalZPolyC (P.drop i) z =
      CComplex.cAdd (CComplex.cMul (evalZPolyC (P.drop (i + 1)) z) z)
        (CReal.ofRat ((P[i]'hi : Int) : Rat), 0) := by
  have hdrop : P.drop i = (P[i]'hi) :: P.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hdrop]
  simp only [evalZPolyC]
  rw [CComplex.cAdd_comm, CComplex.cMul_comm]

theorem evalZPolyC_drop_last (P : FmpzPoly) (hne : P ≠ []) :
    let i := P.length - 1
    ∀ z : CComplex,
      evalZPolyC (P.drop i) z =
        (CReal.ofRat ((P[i]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) : Int) : Rat),
         0) := by
  intro i z
  have hi : i < P.length := Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos
  have hdrop : P.drop i = [P[i]'hi] := by
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]
  rw [hdrop]
  simp only [evalZPolyC]
  rw [show (0, 0) = CComplex.zero from rfl, CComplex.cMul_zero, CComplex.cAdd_zero]


theorem fmpzPolyReads_mono_mem' {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64}
    {P : FmpzPoly} (hsub : memSub m1 m2) (h : FmpzPolyReads st m1 p P) :
    FmpzPolyReads st m2 p P := by
  obtain ⟨cPtr, hs, alloc, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨cPtr, hs, alloc, h1, h2, h3, h4, h5,
    loadVal_of_memSub hsub h6, loadVal_of_memSub hsub h7, loadVal_of_memSub hsub h8,
    fun i hi => loadVal_of_memSub hsub (h9 i hi)⟩


theorem acbSlot_ne_acbReads_eval {st : PoolState} {p q : BitVec 64} {v : AcbVal}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ (fun mR => AcbReads st mR q v ∧ P mR)) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨mA, mB, _, hd, hA, ⟨mSub, hsub, hAcbS⟩, _⟩ := sep_iff.mp hm
  obtain ⟨mArb, mB1, hSubEq, _, ⟨mv, rv, _, hAM⟩, _⟩ := sep_iff.mp hAcbS
  obtain ⟨mArf, mB2, hArbEq, _, ⟨mant, _, _, _, hC⟩, _⟩ := sep_iff.mp hAM
  obtain ⟨mCell, mB3, hArfEq, _, hCell, _⟩ := sep_iff.mp
    (fperm% hC : (cell64 p mant ⋆ _) mArf)
  obtain ⟨mAS1, mA2, hAEq, _, hAS1, _⟩ := sep_iff.mp hA
  obtain ⟨mASf, mA3, hAS1Eq, _, ⟨w, _, _, hSC⟩, _⟩ := sep_iff.mp hAS1
  obtain ⟨mSCell, mA4, hASfEq, _, hSCell, _⟩ := sep_iff.mp
    (fperm% hSC : (cell64 p w ⋆ _) mASf)
  have hp1 : p ∈ mSCell := by
    rw [← hSCell, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ mCell := by
    rw [← hCell, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hmemA : p ∈ mA := by
    rw [← hAEq, ← hAS1Eq, ← hASfEq]; simp only [union_eq, mem_union_iff]
    exact Or.inl (Or.inl (Or.inl hp1))
  have hmemSub : p ∈ mSub := by
    rw [← hSubEq, ← hArbEq, ← hArfEq]; simp only [union_eq, mem_union_iff]
    exact Or.inl (Or.inl (Or.inl hp2))
  have hmemB : p ∈ mB := by
    obtain ⟨b, hb⟩ :=
      Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmemSub)
    exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hsub _ b hb]; rfl)
  exact (eq_empty_iff_forall_not_mem.mp hd p)
    (by rw [inter_eq, mem_inter_iff]; exact ⟨hmemA, hmemB⟩)


theorem array64_loadVal_idx : ∀ (ws : List (BitVec 64)) (p : BitVec 64)
    (F : Mem 64 → Prop) (m : Mem 64), (array64 p ws ⋆ F) m →
    ∀ (i : Nat) (hi : i < ws.length), loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi)
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | w :: ws, p, F, m, hm, 0, _ => by
    dsimp only [array64, array] at hm
    simpa using loadVal_cell64 (fperm% hm : (cell64 p w ⋆ _) m)
  | w :: ws, p, F, m, hm, i + 1, hi => by
    dsimp only [array64, array] at hm
    have hrec := array64_loadVal_idx ws (p + 8#64) (cell64 p w ⋆ F) m
      (fperm% hm) i (Nat.lt_of_succ_lt_succ hi)
    have haddr : p + 8#64 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    simpa [haddr] using hrec


theorem fmpzPolyAt_to_fmpzPolyReads {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {m : Mem 64} (hm : FmpzPolyAt st p P m) : FmpzPolyReads st m p P := by
  obtain ⟨hNorm, cPtr, hs, tail, hLen, hAllocLt, hDen, hMem⟩ := hm
  refine ⟨cPtr, hs, hs.length + tail.length, hNorm, hLen, by omega, hAllocLt, hDen,
    loadVal_cell64 (fperm% hMem),
    loadVal_cell64 (fperm% hMem),
    loadVal_cell64 (fperm% hMem), fun i hi => ?_⟩
  have harr : (array64 cPtr (hs ++ tail) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)))) m := fperm% hMem
  have hget := array64_loadVal_idx (hs ++ tail) cPtr _ m harr i (by simp; omega)
  simpa [List.getElem_append_left hi] using hget


/-! ## 28. `ca_field_eval_ext_acb_wp` (Fn 28) -/

private theorem caCtxState_set_ext_enc {L : CaCtxLayout} {cs : CaCtxState} {j : Nat}
    (hwf : cs.Wf L) (hj : j < cs.exts.length)
    (newEnc : AcbVal) (newPrec : Nat)
    (hCont : newEnc.contains (cs.exts[j]'hj).kind.denote)
    (hReal : ∀ p z, (cs.exts[j]'hj).kind = .qqbar p z →
      caAcbIsReal (cs.exts[j]'hj).enc = true → caAcbIsReal newEnc = true) :
    let e' : CaExtEntry := { cs.exts[j]'hj with enc := newEnc, prec := newPrec }
    let cs' : CaCtxState := { cs with exts := cs.exts.set j e' }
    cs'.Wf L ∧ cs.Extends cs' ∧ (cs.CanonQuad → cs'.CanonQuad) ∧
    (cs.LogNonzero → cs'.LogNonzero) := by
  intro e' cs'
  have hExt : cs.Extends cs' := by
    refine ⟨by simp [cs'], Nat.le_refl _, Nat.le_refl _, fun i hi => ?_,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    by_cases hij : i = j
    · subst hij
      refine ⟨cs.exts[i]'hi, e', List.getElem?_eq_getElem hi,
        by simp [cs', List.getElem?_set_self hi], rfl, rfl, rfl, hReal⟩
    · refine ⟨cs.exts[i]'hi, cs.exts[i]'hi, List.getElem?_eq_getElem hi,
        by simp [cs', List.getElem?_set_ne (Ne.symm hij)], rfl, rfl, rfl, fun _ _ _ h => h⟩
  have hKindEq : ∀ (i : Nat) (hi : i < cs.exts.length),
      (cs'.exts[i]'(by simp [cs']; exact hi)).kind = (cs.exts[i]'hi).kind := fun i hi => by
    dsimp only [cs']
    by_cases hij : i = j
    · subst hij; simp [e']
    · simp [List.getElem_set_ne (Ne.symm hij)]
  have hToRef : cs'.toRef = cs.toRef := by
    unfold CaCtxState.toRef
    congr 1; apply List.map_congr_left; intro f hf
    exact caFieldEntry_toRef_mono hExt (hwf.2.2.2.2.2.2.1 f hf)
  have hWf' : cs'.Wf L := by
    refine ⟨hwf.1, by simpa [cs'] using hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1,
      fun i hi => ?_, fun f hf => ?_, fun a ha => ?_, hwf.2.2.2.2.2.2.2.2⟩
    · have hi0 : i < cs.exts.length := by simpa [cs'] using hi
      have hOld := hwf.2.2.2.2.2.1 i hi0
      have hToR : cs'.toRef = cs.toRef := hToRef
      by_cases hij : i = j
      · subst hij
        have heq : cs'.exts[i]'hi = e' := by simp [cs']
        rw [heq]
        refine ⟨hOld.1, hCont, ?_⟩
        have h3 := hOld.2.2
        cases hk : (cs.exts[i]'hi0).kind with
        | qqbar p z => rw [hk] at h3; exact h3
        | constPi | constLog2 => rw [hk] at h3; exact h3
        | expOf arg | logOf arg | sqrtOf arg =>
          rw [hk] at h3
          obtain ⟨aidx, argElem, h1, h2, h3a, h4, h5, h6⟩ := h3
          exact ⟨aidx, argElem, h1, h2, caElemWf_mono_ctx hExt h3a, h4, by rw [hToR]; exact h5, h6⟩
        | atanOf _ | atanhOf _ => rw [hk] at h3; exact h3
      · have heq : cs'.exts[i]'hi = cs.exts[i]'hi0 := by
          simp [cs', List.getElem_set_ne (Ne.symm hij)]
        rw [heq]
        refine ⟨hOld.1, hOld.2.1, ?_⟩
        have h3 := hOld.2.2
        cases hk : (cs.exts[i]'hi0).kind with
        | qqbar p z => rw [hk] at h3; exact h3
        | constPi | constLog2 => rw [hk] at h3; exact h3
        | expOf arg | logOf arg | sqrtOf arg =>
          rw [hk] at h3
          obtain ⟨aidx, argElem, h1, h2, h3a, h4, h5, h6⟩ := h3
          exact ⟨aidx, argElem, h1, h2, caElemWf_mono_ctx hExt h3a, h4, by rw [hToR]; exact h5, h6⟩
        | atanOf _ | atanhOf _ => rw [hk] at h3; exact h3
    · have hOld := hwf.2.2.2.2.2.2.1 f hf
      refine ⟨by rw [caFieldEntry_toRef_mono hExt hOld]; exact hOld.1, ?_⟩
      cases f with
      | qq => trivial
      | nf eIdx nfMod =>
        obtain ⟨P, z, ent, hent, hk, hm, hl, hr⟩ := hOld.2
        have heLt : eIdx < cs.exts.length := by
          cases h : decide (eIdx < cs.exts.length)
          · rw [List.getElem?_eq_none (by simp at h; omega)] at hent; cases hent
          · simpa using h
        obtain ⟨ea, eb, hea, heb, hk2, _, _, _⟩ := hExt.2.2.2.1 eIdx heLt
        have heq : ea = ent := Option.some.inj (hea.symm.trans hent); subst heq
        exact ⟨P, z, eb, heb, hk2.trans hk, hm, hl, hr⟩
      | mpoly es ideal iv s vp =>
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hOld.2
        exact ⟨fun i hi => by simpa [cs'] using h1 i hi, h2, h3, h4, h5, h6, h7⟩
    · exact caElemWf_mono_ctx hExt (hwf.2.2.2.2.2.2.2.1 a ha)
  refine ⟨hWf', hExt, fun hCQ e he => ?_, fun hLN e he arg hk => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi0 : i < cs.exts.length := by simpa [cs'] using hi
    have hOld := hCQ _ (List.getElem_mem hi0)
    unfold CaExtEntry.CanonQuad at hOld ⊢
    rw [hKindEq i hi0]; exact hOld
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi0 : i < cs.exts.length := by simpa [cs'] using hi
    have hOld := hLN _ (List.getElem_mem hi0) arg
    rw [hKindEq i hi0] at hk; exact hOld hk

private theorem caCtxFullAt_release_160 {L : CaCtxLayout} {ctxPtr argB tmp : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hCap : 160 ≤ ar.cap - ar.top)
    (hArg : argB = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hTmp : tmp = argB + 80#64)
    (hm : (CaCtxFullAt L ctxPtr st (ar.clearRetired.bump 160) cs ⋆
           AcbSlot argB ⋆ AcbSlot tmp ⋆ MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctxPtr st ar cs ⋆ R)
      (storeMem m i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  fsep_apply! [acbSlot_to_region80C] at hm
  rw [hTmp] at hm
  have h3 := sep_mono (P := region argB 80 ⋆ region (argB + 80#64) 80) (P' := region argB 160)
    (fun _ h => region_merge (a := argB) (n1 := 80) (n2 := 80) (by omega) h)
    (fperm% hm : ((region argB 80 ⋆ region (argB + 80#64) 80) ⋆ _) m)
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena
    (fperm% h3 : (CaCtxFullAt L ctxPtr st (ar.clearRetired.bump 160) cs ⋆ _) m)
  obtain ⟨hok, hm1⟩ := arena_release_region (m := m) har hCap rfl
    (by rw [← hArg]; fperm hSpA)
  exact ⟨hok, hReA ar R _ (fperm% hm1)⟩

private theorem caCtxFullAt_split_ext_only {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {j : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hj : j < cs.exts.length) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ (F : Mem 64 → Prop),
      let e := cs.exts[j]'hj
      let ep := L.extsPtr + BitVec.ofNat 64 (224 * j)
      (CaExtFullAt st ep e ⋆ F ⋆ R) m ∧
      (∀ (e' : CaExtEntry) (R' : Mem 64 → Prop) (m' : Mem 64),
        CaCtxState.Wf L { cs with exts := cs.exts.set j e' } →
        (CaExtFullAt st ep e' ⋆ F ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st ar { cs with exts := cs.exts.set j e' } ⋆ R') m') := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨mE, mRest, hEqE, hdE, hExtArr, hRest⟩ := sep_iff.mp
    (fperm% hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨FExt, hSpE, _, hReE⟩ := caExtArrayAt_split_idx hj
    (fperm% hExtArr : (CaExtArrayAt st L.extsPtr cs.exts ⋆ emp) mE)
  let F : Mem 64 → Prop :=
    FExt st ⋆
    CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_⟩
  · have hAll := sep_iff.mpr ⟨mE, mRest, hEqE, hdE, hSpE, hRest⟩
    dsimp only [F]; fperm hAll
  · intro e' R' m' hwf' hm'
    dsimp only [F] at hm'
    have hE2 := sep_mono
      (P := CaExtFullAt st (L.extsPtr + BitVec.ofNat 64 (224 * j)) e' ⋆ FExt st)
      (P' := CaExtArrayAt st L.extsPtr (cs.exts.set j e') ⋆ emp)
      (fun _ h => hReE st e' _ h)
      (fperm% hm' :
        ((CaExtFullAt st (L.extsPtr + BitVec.ofNat 64 (224 * j)) e' ⋆ FExt st) ⋆ _) m')
    have hLenSet : (cs.exts.set j e').length = cs.exts.length := List.length_set
    exact caCtxFullAt_pack (cs := { cs with exts := cs.exts.set j e' }) hwf'
      (by dsimp only; rw [hLenSet]; fperm hE2)

private theorem caCtxFullAt_split_ext_sub {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {j : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hj : j < cs.exts.length) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ (F : PoolState → Mem 64 → Prop),
      let e := cs.exts[j]'hj
      let ep := L.extsPtr + BitVec.ofNat 64 (224 * j)
      (CaCtxSubPtrs L ctxPtr st ar ⋆ CaExtFullAt st ep e ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      (∀ (st' : PoolState) (e' : CaExtEntry) (R' : Mem 64 → Prop) (m' : Mem 64),
        CaCtxState.Wf L { cs with exts := cs.exts.set j e' } →
        (CaCtxSubPtrs L ctxPtr st' ar ⋆ CaExtFullAt st' ep e' ⋆ F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar { cs with exts := cs.exts.set j e' } ⋆ R') m') := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨h1, h2, h3, hQ⟩ := caQqbarCtxPtrs_unpack
    (fperm% hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆ _)
        m)
  obtain ⟨mCtxE, mRest, hEqE, hdE, hExtArr, hRest⟩ := sep_iff.mp
    (fperm% hQ :
      (CaExtArrayAt st L.extsPtr cs.exts ⋆
       (cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
        cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
        cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st ⋆ FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆
        cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
        cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
        cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
        cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
        cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
        cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
        cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
        cell64 (ctxPtr + 72#64) L.argsPtr ⋆
        cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
        cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
        cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
        cell64 (ctxPtr + 112#64) cs.trigForm ⋆
        region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
          (224 * (L.extCap - cs.exts.length)) ⋆
        CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
        region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
          (96 * (L.fieldCap - cs.fields.length)) ⋆
        CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
        region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
          (144 * (L.argCap - cs.args.length)) ⋆ R)) m)
  obtain ⟨FExt, hSpE, hMonoE, hReE⟩ := caExtArrayAt_split_idx hj
    (fperm% hExtArr : (CaExtArrayAt st L.extsPtr cs.exts ⋆ emp) mCtxE)
  let F : PoolState → Mem 64 → Prop := fun s =>
    FExt s ⋆ cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, ?_⟩
  · have hAll := sep_iff.mpr ⟨mCtxE, mRest, hEqE, hdE, hSpE, hRest⟩
    have hsp : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st ⋆ region L.scrPtr L.scrCap) ⋆
        (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr ar ⋆
         CaExtFullAt st (L.extsPtr + BitVec.ofNat 64 (224 * j)) (cs.exts[j]'hj) ⋆ F st ⋆ R)) m := by
      dsimp only [F]; fperm hAll
    obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hsp
    have hArb : CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st mA := ⟨h1, h2, h3, hA⟩
    have h0 := sep_iff.mpr ⟨mA, mB, rfl, hd, hArb, hB⟩
    fperm [CaCtxSubPtrs] h0
  · intro s1 s2 m0 hExt hF
    dsimp only [F] at hF ⊢
    fsep_apply [hMonoE s1 s2 _ hExt, CaFieldArrayAt.mono hExt, CaArgArrayAt.mono hExt] at hF
    fperm hF
  · intro st' e' R' m' hwf' hm'
    have hsp : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆
        (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr ar ⋆
         CaExtFullAt st' (L.extsPtr + BitVec.ofNat 64 (224 * j)) e' ⋆ F st' ⋆ R')) m' :=
      fperm% [CaCtxSubPtrs] hm'
    obtain ⟨mA, mB, rfl, hd, ⟨_, _, _, hA⟩, hB⟩ := sep_iff.mp hsp
    have h0 : ((cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
        cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
        BiPool.At L.poolPtr st' ⋆ region L.scrPtr L.scrCap) ⋆
        (cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆
         cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
         FlintArenaAt L.arenaPtr ar ⋆
         CaExtFullAt st' (L.extsPtr + BitVec.ofNat 64 (224 * j)) e' ⋆ F st' ⋆ R')) (mA.union mB) :=
      sep_iff.mpr ⟨mA, mB, rfl, hd, hA, hB⟩
    dsimp only [F] at h0
    have hE2 := sep_mono
      (P := CaExtFullAt st' (L.extsPtr + BitVec.ofNat 64 (224 * j)) e' ⋆ FExt st')
      (P' := CaExtArrayAt st' L.extsPtr (cs.exts.set j e') ⋆ emp)
      (fun _ h => hReE st' e' _ h)
      (fperm% h0 :
        ((CaExtFullAt st' (L.extsPtr + BitVec.ofNat 64 (224 * j)) e' ⋆ FExt st') ⋆ _) (mA.union mB))
    have hq := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      (st := st') (ar := ar) (m := mA.union mB) h1 h2 h3 (fperm% hE2)
    have hLenSet : (cs.exts.set j e').length = cs.exts.length := List.length_set
    exact caCtxFullAt_pack (cs := { cs with exts := cs.exts.set j e' }) hwf'
      (by dsimp only; rw [hLenSet]; fperm hq)

private theorem ca_field_eval_ext_store_tmp {Γ : Env} {L : CaCtxLayout}
    {ctx ep tmp prec : BitVec 64} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {j : Nat} {vTmp : AcbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (hAcbSet : Γ.Has "acb_set" CaDeps.acbSetReadsSpec)
    (hst : st.Wf) (hj : j < cs.exts.length)
    (hEp : ep = L.extsPtr + BitVec.ofNat 64 (224 * j))
    (hCont : vTmp.contains (cs.exts[j]'hj).kind.denote)
    (hNotQq : ∀ p z, (cs.exts[j]'hj).kind ≠ .qqbar p z)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ AcbAt st tmp vTmp ⋆ R) m)
    (hContK : ∀ (cs' : CaCtxState) (m' : Mem 64),
      cs.Extends cs' → (cs.CanonQuad → cs'.CanonQuad) → (cs.LogNonzero → cs'.LogNonzero) →
      cs'.exts.length = cs.exts.length →
      (CaCtxFullAt L ctx st ar cs' ⋆ AcbSlot tmp ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.call "acb_set" (as := [i64, i64]) (bs := []) (Arg.var (ep + 136#64), Arg.var tmp, ())
        (fun _ =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ep, Arg.imm 8#64, ()) }
         (fun pPrec =>
       Expr.store (t := i64) (Arg.var prec) (Arg.var pPrec.fst) k))) m := by
  have hwf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨FE, hSpE, hReE⟩ := caCtxFullAt_split_ext_only hj
    (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  obtain ⟨mE, mR0, hEqE0, hdE0, ⟨hash, auxFlag, hE0⟩, hR0⟩ := sep_iff.mp
    (fperm% hSpE :
      (CaExtFullAt st (L.extsPtr + BitVec.ofNat 64 (224 * j)) (cs.exts[j]'hj) ⋆ _) m)
  have hE0' : (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j)) (caExtTag (cs.exts[j]'hj).kind) ⋆
      cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64) (BitVec.ofNat 64 (cs.exts[j]'hj).prec) ⋆
      cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 16#64) (match (cs.exts[j]'hj).argIdx with
        | some i => BitVec.ofNat 64 i | none => 0xFFFFFFFFFFFFFFFF#64) ⋆
      cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 24#64) hash ⋆
      (FmpzPolyEmptySlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 32#64) ⋆
       AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 56#64) (cs.exts[j]'hj).qEnc) ⋆
      AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) (cs.exts[j]'hj).enc ⋆
      cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 216#64) auxFlag) mE := by
    cases hk : (cs.exts[j]'hj).kind with
    | qqbar p z => exact absurd hk (hNotQq p z)
    | _ => rw [hk] at hE0; exact hE0
  generalize hArgW : (match (cs.exts[j]'hj).argIdx with
    | some i => BitVec.ofNat 64 i | none => 0xFFFFFFFFFFFFFFFF#64) = argW at hE0'
  have hSlEnc : (AcbSlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) ⋆
      (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j)) (caExtTag (cs.exts[j]'hj).kind) ⋆
       cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64)
         (BitVec.ofNat 64 (cs.exts[j]'hj).prec) ⋆
       cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 16#64) argW ⋆
       cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 24#64) hash ⋆
       FmpzPolyEmptySlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 32#64) ⋆
       AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 56#64) (cs.exts[j]'hj).qEnc ⋆
       cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 216#64) auxFlag)) mE :=
    sep_mono (P := AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) (cs.exts[j]'hj).enc)
      (P' := AcbSlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64))
      (fun _ h => acbAt_to_acbSlot h) (fperm% hE0')
  have hAll := sep_iff.mpr ⟨mE, mR0, hEqE0, hdE0, hSlEnc, hR0⟩
  have hNe : L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64 ≠ tmp := by
    intro hEq; subst hEq
    have hsp : (AcbSlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) ⋆
        (AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) vTmp ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j)) (caExtTag (cs.exts[j]'hj).kind) ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64)
           (BitVec.ofNat 64 (cs.exts[j]'hj).prec) ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 16#64) argW ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 24#64) hash ⋆
         FmpzPolyEmptySlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 32#64) ⋆
         AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 56#64) (cs.exts[j]'hj).qEnc ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 216#64) auxFlag ⋆ FE ⋆ R)) m := fperm% hAll
    obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
    exact acbSlot_ne_acbReads_eval
      (sep_iff.mpr ⟨ma, mb, rfl, hd, ha,
        ⟨acbAt_to_acbReads (fperm% hb :
          (AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) vTmp ⋆ _) mb), hb⟩⟩) rfl
  refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
  have hPre : (AcbSlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) ⋆
      (fun mR => AcbReads st mR tmp vTmp ∧
        (AcbAt st tmp vTmp ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j)) (caExtTag (cs.exts[j]'hj).kind) ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64)
           (BitVec.ofNat 64 (cs.exts[j]'hj).prec) ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 16#64) argW ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 24#64) hash ⋆
         FmpzPolyEmptySlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 32#64) ⋆
         AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 56#64) (cs.exts[j]'hj).qEnc ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 216#64) auxFlag ⋆ FE ⋆ R) mR)) m := by
    have hsp : (AcbSlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) ⋆
        (AcbAt st tmp vTmp ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j)) (caExtTag (cs.exts[j]'hj).kind) ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64)
           (BitVec.ofNat 64 (cs.exts[j]'hj).prec) ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 16#64) argW ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 24#64) hash ⋆
         FmpzPolyEmptySlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 32#64) ⋆
         AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 56#64) (cs.exts[j]'hj).qEnc ⋆
         cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 216#64) auxFlag ⋆ FE ⋆ R)) m := fperm% hAll
    obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
    exact sep_iff.mpr ⟨ma, mb, rfl, hd, ha,
      ⟨acbAt_to_acbReads (fperm% hb : (AcbAt st tmp vTmp ⋆ _) mb), hb⟩⟩
  refine ⟨st, vTmp, _, hst, by rw [hEp]; simpa [hNe] using hPre, fun m1 hm1 => ?_⟩
  obtain ⟨hokP, hm2⟩ := store_cell64 prec
    (fperm% hm1 : (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64)
      (BitVec.ofNat 64 (cs.exts[j]'hj).prec) ⋆ _) m1)
  fsteps_straight; refine wp_st (by rw [hEp]; exact hokP) ?_; fsteps_straight
  have ⟨hwf', hExt', hCQ', hLN'⟩ := caCtxState_set_ext_enc hwf hj vTmp prec.toNat hCont
    (fun p z hk => absurd hk (hNotQq p z))
  have hTmpSl := sep_mono (P := AcbAt st tmp vTmp) (P' := AcbSlot tmp)
    (fun _ h => acbAt_to_acbSlot h)
    (fperm% hm2 : (AcbAt st tmp vTmp ⋆ _)
      (storeMem m1 i64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64) prec))
  have hExtP : (CaExtFullAt st (L.extsPtr + BitVec.ofNat 64 (224 * j))
      { cs.exts[j]'hj with enc := vTmp, prec := prec.toNat } ⋆ FE ⋆ (AcbSlot tmp ⋆ R))
      (storeMem m1 i64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64) prec) := by
    have hsp : ((cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j)) (caExtTag (cs.exts[j]'hj).kind) ⋆
        cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64) prec ⋆
        cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 16#64) argW ⋆
        cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 24#64) hash ⋆
        FmpzPolyEmptySlot (L.extsPtr + BitVec.ofNat 64 (224 * j) + 32#64) ⋆
        AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 56#64) (cs.exts[j]'hj).qEnc ⋆
        AcbAt st (L.extsPtr + BitVec.ofNat 64 (224 * j) + 136#64) vTmp ⋆
        cell64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 216#64) auxFlag) ⋆
        (FE ⋆ (AcbSlot tmp ⋆ R)))
        (storeMem m1 i64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64) prec) := fperm!% hTmpSl
    obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
    have h0 : (CaExtFullAt st (L.extsPtr + BitVec.ofNat 64 (224 * j))
        { cs.exts[j]'hj with enc := vTmp, prec := prec.toNat } ⋆
        (FE ⋆ (AcbSlot tmp ⋆ R)))
        (storeMem m1 i64 (L.extsPtr + BitVec.ofNat 64 (224 * j) + 8#64) prec) :=
      sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨hash, auxFlag, by
        dsimp only; rw [bv64_ofNat_toNat_eq]
        rw [← hArgW] at ha
        cases hk : (cs.exts[j]'hj).kind with
        | qqbar p z => exact absurd hk (hNotQq p z)
        | _ =>
          dsimp only; rw [hk] at ha
          cases hAi : (cs.exts[j]'hj).argIdx with
          | none => rw [hAi] at ha; fperm ha
          | some ai => rw [hAi] at ha; fperm ha⟩, hb⟩
    fperm h0
  have hm2C := hReE _ (AcbSlot tmp ⋆ R) _ hwf' hExtP
  rw [hEp]
  exact hContK _ _ hExt' hCQ' hLN' List.length_set (fperm% hm2C)



private theorem ca_field_eval_ext_split_argB {L : CaCtxLayout} {ctx argB res : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {FA R : Mem 64 → Prop} {m1 : Mem 64}
    (har : ar.Wf) (hk1 : 160 ≤ ar.cap - ar.top)
    (hArgPtr' : argB = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hReA : ∀ (ar' : ArenaState) (F : Mem 64 → Prop) (m' : Mem 64),
      (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ F) m' → (CaCtxFullAt L ctx st ar' cs ⋆ F) m')
    (hm1 : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 160) ⋆
      region (ar.bufPtr + BitVec.ofNat 64 ar.top) 160 ⋆ MemDom ar.retired ⋆
      (FA ⋆ AcbSlot res ⋆ R)) m1) :
    (ar.clearRetired.bump 160).Wf ∧
    (CaCtxFullAt L ctx st (ar.clearRetired.bump 160) cs ⋆
      AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) m1 := by
  have hAr160Wf : (ar.clearRetired.bump 160).Wf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := ArenaState.Wf.clearRetired har
    dsimp only [ArenaState.clearRetired] at h1 h2 h3 h4 h5
    refine ⟨by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h2,
      by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega, h4, h5⟩
  have h0 := hReA (ar.clearRetired.bump 160)
    (region (ar.bufPtr + BitVec.ofNat 64 ar.top) 160 ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)
    m1 (fperm% hm1)
  rw [← hArgPtr'] at h0
  have hs := sep_mono (P := region argB 160)
    (P' := region argB 80 ⋆ region (argB + 80#64) 80)
    (fun _ h => (region_split (a := argB) (n1 := 80) (n2 := 80) (by omega)) ▸ h)
    (fperm% h0 : (region argB 160 ⋆ _) m1)
  fsep_apply! [region80_to_acbSlotC] at hs
  exact ⟨hAr160Wf, fperm% hs⟩

private theorem ca_field_eval_ext_loads {L : CaCtxLayout} {ctx : BitVec 64}
    {stl : PoolState} {ar : ArenaState} {csl : CaCtxState} {jv : BitVec 64}
    {F : Mem 64 → Prop} {ml : Mem 64} (hjLt : jv.toNat < csl.exts.length)
    (hEpAddr : L.extsPtr + jv * 224#64 = L.extsPtr + BitVec.ofNat 64 (224 * jv.toNat))
    (hml : (CaCtxFullAt L ctx stl ar csl ⋆ F) ml) :
    let e := csl.exts[jv.toNat]'hjLt
    loadVal ml i64 (L.extsPtr + jv * 224#64 + 8#64) = some (BitVec.ofNat 64 e.prec) ∧
    loadVal ml i64 (L.extsPtr + jv * 224#64) = some (caExtTag e.kind) ∧
    loadVal ml i64 (L.extsPtr + jv * 224#64 + 16#64) =
      some (match e.argIdx with | some i => BitVec.ofNat 64 i | none => 0xFFFFFFFFFFFFFFFF#64) := by
  dsimp only
  obtain ⟨_, hSpEO, _⟩ := caCtxFullAt_split_ext_only hjLt hml
  obtain ⟨mE, _, hEqE0, hdE0, ⟨_, _, hE0⟩, _⟩ := sep_iff.mp
    (fperm% hSpEO :
      (CaExtFullAt stl (L.extsPtr + BitVec.ofNat 64 (224 * jv.toNat))
        (csl.exts[jv.toNat]'hjLt) ⋆ _) ml)
  refine ⟨?_, ?_, ?_⟩
  · rw [hEpAddr, ← hEqE0]
    exact loadVal_of_memSub (memSub_union_left hdE0) (loadVal_cell64 (fperm% hE0))
  · rw [hEpAddr, ← hEqE0]
    exact loadVal_of_memSub (memSub_union_left hdE0) (loadVal_cell64 (fperm% hE0))
  · rw [hEpAddr, ← hEqE0]
    cases hAi : (csl.exts[jv.toNat]'hjLt).argIdx with
    | none =>
      rw [hAi] at hE0
      exact loadVal_of_memSub (memSub_union_left hdE0) (loadVal_cell64 (fperm% hE0))
    | some ai =>
      rw [hAi] at hE0
      exact loadVal_of_memSub (memSub_union_left hdE0) (loadVal_cell64 (fperm% hE0))

private theorem ca_field_eval_ext_kind_cases {csl : CaCtxState} {j : Nat} {e : CaExtEntry}
    (hExtWf : e.WfAt csl j) :
    e.kind = .constPi ∨ e.kind = .constLog2 ∨
    (∃ poly val, e.kind = .qqbar poly val) ∨
    (∃ arg, e.kind = .expOf arg ∨ e.kind = .logOf arg ∨ e.kind = .sqrtOf arg) := by
  cases hk : e.kind with
  | constPi => exact Or.inl rfl
  | constLog2 => exact Or.inr (Or.inl rfl)
  | qqbar p z => exact Or.inr (Or.inr (Or.inl ⟨p, z, rfl⟩))
  | expOf arg => exact Or.inr (Or.inr (Or.inr ⟨arg, Or.inl rfl⟩))
  | logOf arg => exact Or.inr (Or.inr (Or.inr ⟨arg, Or.inr (Or.inl rfl)⟩))
  | sqrtOf arg => exact Or.inr (Or.inr (Or.inr ⟨arg, Or.inr (Or.inr rfl)⟩))
  | atanOf _ | atanhOf _ =>
    have hFalse := hExtWf.2.2; rw [hk] at hFalse; exact False.elim hFalse

private theorem ca_field_eval_ext_const_ok_pack {L : CaCtxLayout} {ctx argB res : BitVec 64}
    {stl st1 : PoolState} {ar : ArenaState} {csl : CaCtxState} {vr : ArbVal}
    {FA2 : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hExt : stl.Extends st1)
    (hMonoA2 : ∀ s1 s2 m, s1.Extends s2 → FA2 s1 m → FA2 s2 m)
    (hReA2 : ∀ st' F m', (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FA2 st' ⋆ F) m' →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 160) csl ⋆ F) m')
    (hm3 : (ArbAt st1 (argB + 80#64 + 40#64) (ArbVal.ball (RatBall.point 0)) ⋆
      CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆
      ArbAt st1 (argB + 80#64) vr ⋆ FA2 stl ⋆ AcbSlot argB ⋆ MemDom ar.retired ⋆
      AcbSlot res ⋆ R) m3) :
    (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 160) csl ⋆
      AcbAt st1 (argB + 80#64) (vr, .ball (RatBall.point 0)) ⋆
      AcbSlot argB ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) m3 := by
  have hAcbP := acbAt_packC (st := st1) (p := argB + 80#64) (vr := vr)
    (vi := .ball (RatBall.point 0)) (m := m3) (fperm% hm3)
  have hF2 := sep_mono (P := FA2 stl) (P' := FA2 st1)
    (fun _ h => hMonoA2 stl st1 _ hExt h) (fperm% hAcbP : (FA2 stl ⋆ _) m3)
  have hres := hReA2 st1 (AcbAt st1 (argB + 80#64) (vr, .ball (RatBall.point 0)) ⋆
    AcbSlot argB ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) m3 (fperm% hF2)
  fperm hres

private theorem ca_field_eval_ext_const_fail_release {L : CaCtxLayout} {ctx argB res : BitVec 64}
    {stl st1 : PoolState} {ar : ArenaState} {csl : CaCtxState}
    {FA2 : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    (har : ar.Wf) (hk1 : 160 ≤ ar.cap - ar.top)
    (hArgPtr' : argB = ar.bufPtr + BitVec.ofNat 64 ar.top) (hExt : stl.Extends st1)
    (hMonoA2 : ∀ s1 s2 m, s1.Extends s2 → FA2 s1 m → FA2 s2 m)
    (hReA2 : ∀ st' F m', (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FA2 st' ⋆ F) m' →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 160) csl ⋆ F) m')
    (hm2 : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆
      ArbSlot (argB + 80#64) ⋆ ArbSlot (argB + 80#64 + 40#64) ⋆
      FA2 stl ⋆ AcbSlot argB ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) m2) :
    storeOk m2 i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st1 ar csl ⋆ AcbSlot res ⋆ R)
      (storeMem m2 i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hTmpSl : (AcbSlot (argB + 80#64) ⋆
      (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ FA2 stl ⋆
       AcbSlot argB ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) m2 :=
    sep_mono (P := ArbSlot (argB + 80#64) ⋆ ArbSlot (argB + 80#64 + 40#64))
      (P' := AcbSlot (argB + 80#64)) (fun _ h => h) (fperm% hm2)
  have hF2 := sep_mono (P := FA2 stl) (P' := FA2 st1)
    (fun _ h => hMonoA2 stl st1 _ hExt h) (fperm% hTmpSl : (FA2 stl ⋆ _) m2)
  have hm2C := hReA2 st1 (AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆
    MemDom ar.retired ⋆ AcbSlot res ⋆ R) m2 (fperm% hF2)
  obtain ⟨hok, hmEnd⟩ := caCtxFullAt_release_160 (m := m2) har hk1 hArgPtr' rfl
    (fperm% hm2C : (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 160) csl ⋆
      AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ (AcbSlot res ⋆ R)) m2)
  exact ⟨hok, fperm% hmEnd⟩

private theorem ca_field_eval_ext_qqbar_pre {L : CaCtxLayout}
  {ctx ep argB res hashS auxS : BitVec 64}
    {stl : PoolState} {ar : ArenaState} {poly : FmpzPoly} {e : CaExtEntry}
    {FSub : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64}
    (hAllS : ((cell64 ep 0#64 ⋆ cell64 (ep + 8#64) (BitVec.ofNat 64 e.prec) ⋆
      cell64 (ep + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆ cell64 (ep + 24#64) hashS ⋆
      (FmpzPolyAt stl (ep + 32#64) poly ⋆ AcbAt stl (ep + 56#64) e.qEnc) ⋆
      AcbAt stl (ep + 136#64) e.enc ⋆ cell64 (ep + 216#64) auxS) ⋆
      (CaCtxSubPtrs L ctx stl (ar.clearRetired.bump 160) ⋆ FSub stl ⋆
       AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) ml) :
    (CaCtxSubPtrs L ctx stl (ar.clearRetired.bump 160) ⋆ AcbAt stl (ep + 136#64) e.enc ⋆
      (fun mR => FmpzPolyReads stl mR (ep + 32#64) poly ∧
        (FmpzPolyAt stl (ep + 32#64) poly ⋆ cell64 ep 0#64 ⋆
         cell64 (ep + 8#64) (BitVec.ofNat 64 e.prec) ⋆ cell64 (ep + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆
         cell64 (ep + 24#64) hashS ⋆ AcbAt stl (ep + 56#64) e.qEnc ⋆
         cell64 (ep + 216#64) auxS ⋆ FSub stl ⋆ AcbSlot argB ⋆
         AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) mR)) ml := by
  have hsp : ((CaCtxSubPtrs L ctx stl (ar.clearRetired.bump 160) ⋆ AcbAt stl (ep + 136#64) e.enc) ⋆
      (FmpzPolyAt stl (ep + 32#64) poly ⋆ cell64 ep 0#64 ⋆
       cell64 (ep + 8#64) (BitVec.ofNat 64 e.prec) ⋆ cell64 (ep + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆
       cell64 (ep + 24#64) hashS ⋆ AcbAt stl (ep + 56#64) e.qEnc ⋆
       cell64 (ep + 216#64) auxS ⋆ FSub stl ⋆ AcbSlot argB ⋆
       AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) ml := fperm% hAllS
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
  obtain ⟨m1a, _, rfl, hda, hpa, _⟩ := sep_iff.mp
    (fperm% hb : (FmpzPolyAt stl (ep + 32#64) poly ⋆ _) mb)
  have hPR : FmpzPolyReads stl (m1a.union _) (ep + 32#64) poly :=
    fmpzPolyReads_mono_mem' (memSub_union_left hda) (fmpzPolyAt_to_fmpzPolyReads hpa)
  exact sep_iff.mpr ⟨ma, _, rfl, hd, ha, ⟨hPR, hb⟩⟩

private theorem ca_field_eval_ext_qqbar_repack {L : CaCtxLayout}
    {ctx ep argB res hashS auxS precW : BitVec 64}
    {st1 : PoolState} {ar : ArenaState} {poly : FmpzPoly} {val : CComplex}
    {e : CaExtEntry} {vz1 : AcbVal} {FSub : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {newPrec : Nat}
    (hk : e.kind = .qqbar poly val) (hArgNone : e.argIdx = none)
    (hPrecW : precW = BitVec.ofNat 64 newPrec)
    (hm : (cell64 ep 0#64 ⋆ cell64 (ep + 8#64) precW ⋆
      cell64 (ep + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆ cell64 (ep + 24#64) hashS ⋆
      FmpzPolyAt st1 (ep + 32#64) poly ⋆ AcbAt st1 (ep + 56#64) e.qEnc ⋆
      AcbAt st1 (ep + 136#64) vz1 ⋆ cell64 (ep + 216#64) auxS ⋆
      CaCtxSubPtrs L ctx st1 (ar.clearRetired.bump 160) ⋆ FSub st1 ⋆
      AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) m) :
    (CaExtFullAt st1 ep { e with enc := vz1, prec := newPrec } ⋆
      (CaCtxSubPtrs L ctx st1 (ar.clearRetired.bump 160) ⋆ FSub st1 ⋆
       (AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R))) m := by
  have hsp : ((cell64 ep 0#64 ⋆ cell64 (ep + 8#64) precW ⋆
      cell64 (ep + 16#64) 0xFFFFFFFFFFFFFFFF#64 ⋆ cell64 (ep + 24#64) hashS ⋆
      FmpzPolyAt st1 (ep + 32#64) poly ⋆ AcbAt st1 (ep + 56#64) e.qEnc ⋆
      AcbAt st1 (ep + 136#64) vz1 ⋆ cell64 (ep + 216#64) auxS) ⋆
      (CaCtxSubPtrs L ctx st1 (ar.clearRetired.bump 160) ⋆ FSub st1 ⋆
       (AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R))) m :=
    fperm% hm
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨ma, mb, rfl, hd, ⟨hashS, auxS, by
    dsimp only; rw [hk, hArgNone, ← hPrecW]; dsimp only [caExtTag]; fperm ha⟩, hb⟩

private theorem ca_field_eval_ext_unary_arg_info {L : CaCtxLayout} {csl : CaCtxState}
    {j : Nat} {e : CaExtEntry} {arg : CComplex}
    (hwfL : csl.Wf L) (hExtWf : e.WfAt csl j)
    (hKindDisj : e.kind = .expOf arg ∨ e.kind = .logOf arg ∨ e.kind = .sqrtOf arg) :
    ∃ aidx argElem, e.argIdx = some aidx ∧ csl.args[aidx]? = some argElem ∧
      aidx < csl.args.length ∧ BitVec.ofNat 64 aidx ≠ 0xFFFFFFFFFFFFFFFF#64 ∧
      CaElemWf csl argElem ∧ caDen csl.toRef argElem = some arg ∧
      (∀ p z, e.kind ≠ .qqbar p z) := by
  have hArgInfo : ∃ aidx argElem, e.argIdx = some aidx ∧ csl.args[aidx]? = some argElem ∧
      CaElemWf csl argElem ∧ caFieldScale csl (caElemFieldIdx argElem) = 1 ∧
      caDen csl.toRef argElem = some arg ∧
      (∀ (f : CaFieldEntry), csl.fields[caElemFieldIdx argElem]? = some f →
        ∀ k ∈ f.extIdxs, k < j) := by
    rcases hKindDisj with hk | hk | hk <;> (have h := hExtWf.2.2; rw [hk] at h; exact h)
  obtain ⟨aidx, argElem, hArgIdxEq, hArgGet, hArgWf, _, hArgDen, _⟩ := hArgInfo
  have haidxLt : aidx < csl.args.length := (List.getElem?_eq_some_iff.mp hArgGet).1
  have haidxBound : aidx < 2 ^ 64 - 1 := by
    have := hwfL.2.2.2.1; have := hwfL.1.2.2.2.2.2.2.2; omega
  have hArgIdxNe : BitVec.ofNat 64 aidx ≠ 0xFFFFFFFFFFFFFFFF#64 := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    have h2 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  exact ⟨aidx, argElem, hArgIdxEq, hArgGet, haidxLt, hArgIdxNe, hArgWf, hArgDen,
    fun p z hk => by rcases hKindDisj with h1 | h1 | h1 <;> rw [h1] at hk <;> cases hk⟩

private theorem ca_field_eval_ext_unary_pre {L : CaCtxLayout} {ctx argB res jv : BitVec 64}
    {st1 : PoolState} {ar : ArenaState} {csl : CaCtxState} {vArg : AcbVal}
    {FA2 : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hjLt : jv.toNat < csl.exts.length)
    (hEpAddr : L.extsPtr + jv * 224#64 = L.extsPtr + BitVec.ofNat 64 (224 * jv.toNat))
    (hm2 : (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 160) csl ⋆
      AcbAt st1 argB vArg ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) m2)
    (hSpA2 : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ FA2 st1 ⋆
      (AcbAt st1 argB vArg ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) m2) :
    loadVal m2 i64 (L.extsPtr + jv * 224#64) = some (caExtTag (csl.exts[jv.toNat]'hjLt).kind) ∧
    (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot (argB + 80#64) ⋆
      (fun mR => AcbReads st1 mR argB vArg ∧
        (AcbAt st1 argB vArg ⋆ FA2 st1 ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) mR)) m2 := by
  have hldKind2 : loadVal m2 i64 (L.extsPtr + jv * 224#64) =
      some (caExtTag (csl.exts[jv.toNat]'hjLt).kind) :=
    (ca_field_eval_ext_loads hjLt hEpAddr (fperm% hm2)).2.1
  have hsp : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot (argB + 80#64)) ⋆
      (AcbAt st1 argB vArg ⋆ FA2 st1 ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) m2 := fperm% hSpA2
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
  exact ⟨hldKind2, sep_iff.mpr ⟨ma, mb, rfl, hd, ha,
    ⟨acbAt_to_acbReads (fperm% hb : (AcbAt st1 argB vArg ⋆ _) mb), hb⟩⟩⟩

private theorem ca_field_eval_ext_unary_repack_ok {L : CaCtxLayout} {ctx argB res : BitVec 64}
    {st1 st2 : PoolState} {ar : ArenaState} {csl : CaCtxState} {vArg vTmp : AcbVal}
    {FA2 : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hExt : st1.Extends st2)
    (hMonoA2 : ∀ s1 s2 m, s1.Extends s2 → FA2 s1 m → FA2 s2 m)
    (hReA2 : ∀ st' F m', (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FA2 st' ⋆ F) m' →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 160) csl ⋆ F) m')
    (hm3 : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆
      AcbAt st2 (argB + 80#64) vTmp ⋆
      (AcbAt st1 argB vArg ⋆ FA2 st1 ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) m3) :
    (CaCtxFullAt L ctx st2 (ar.clearRetired.bump 160) csl ⋆
      AcbAt st2 (argB + 80#64) vTmp ⋆ AcbSlot argB ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) m3 := by
  fsep_apply [hMonoA2 st1 st2 _ hExt, acbAt_to_acbSlot (p := argB)] at hm3
  have hres := hReA2 st2 (AcbAt st2 (argB + 80#64) vTmp ⋆ AcbSlot argB ⋆
    MemDom ar.retired ⋆ AcbSlot res ⋆ R) m3 (fperm% hm3)
  fperm hres

private theorem ca_field_eval_ext_unary_repack_fail {L : CaCtxLayout} {ctx argB res : BitVec 64}
    {st1 st2 : PoolState} {ar : ArenaState} {csl : CaCtxState} {vArg : AcbVal}
    {FA2 : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hExt : st1.Extends st2)
    (hMonoA2 : ∀ s1 s2 m, s1.Extends s2 → FA2 s1 m → FA2 s2 m)
    (hReA2 : ∀ st' F m', (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st' ⋆ FA2 st' ⋆ F) m' →
      (CaCtxFullAt L ctx st' (ar.clearRetired.bump 160) csl ⋆ F) m')
    (hm3 : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆
      AcbSlot (argB + 80#64) ⋆
      (AcbAt st1 argB vArg ⋆ FA2 st1 ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) m3) :
    (CaCtxFullAt L ctx st2 (ar.clearRetired.bump 160) csl ⋆
      AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) m3 := by
  fsep_apply [hMonoA2 st1 st2 _ hExt, acbAt_to_acbSlot] at hm3
  have hres := hReA2 st2 (AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆
    MemDom ar.retired ⋆ AcbSlot res ⋆ R) m3 (fperm% hm3)
  fperm hres

private theorem ca_field_eval_ext_exit_pre {L : CaCtxLayout} {ctx argB res extIdx : BitVec 64}
    {stl : PoolState} {ar : ArenaState} {csl : CaCtxState} {R : Mem 64 → Prop} {ml : Mem 64}
    (hExtLt : extIdx.toNat < csl.exts.length)
    (hExtAddr : L.extsPtr + extIdx * 224#64 = L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat))
    (hml : (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆
      AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) ml) :
    let eF := csl.exts[extIdx.toNat]'hExtLt
    res ≠ L.extsPtr + extIdx * 224#64 + 136#64 ∧
    (AcbSlot res ⋆
      (fun mR => AcbReads stl mR (L.extsPtr + extIdx * 224#64 + 136#64) eF.enc ∧
        (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆
         AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ R) mR)) ml := by
  dsimp only
  have hsp : (AcbSlot res ⋆
      (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆
       AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ R)) ml := fperm% hml
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
  obtain ⟨_, hSpF, _⟩ := caCtxFullAt_split_ext_only hExtLt
    (fperm% hb : (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆ _) mb)
  obtain ⟨mEf, _, hEqF, hdF, ⟨_, _, hEf⟩, _⟩ := sep_iff.mp
    (fperm% hSpF :
      (CaExtFullAt stl (L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat))
        (csl.exts[extIdx.toNat]'hExtLt) ⋆ _) mb)
  have hEncB : AcbReads stl mb (L.extsPtr + extIdx * 224#64 + 136#64)
      (csl.exts[extIdx.toNat]'hExtLt).enc := by
    rw [hExtAddr, ← hEqF]
    exact AcbReads.mono_mem (memSub_union_left hdF) (acbAt_to_acbReads (fperm% hEf))
  have hPre : (AcbSlot res ⋆
      (fun mR => AcbReads stl mR (L.extsPtr + extIdx * 224#64 + 136#64)
        (csl.exts[extIdx.toNat]'hExtLt).enc ∧
        (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆
         AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ R) mR)) (ma.union mb) :=
    sep_iff.mpr ⟨ma, mb, rfl, hd, ha, ⟨hEncB, hb⟩⟩
  refine ⟨fun hEq => ?_, hPre⟩
  rw [← hEq] at hPre; exact acbSlot_ne_acbReads_eval hPre rfl



theorem ca_field_eval_ext_acb_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hArbPi : Γ.Has "arb_const_pi" CaDeps.arbConstPiSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hArbLog2 : Γ.Has "arb_const_log2" CaDeps.arbConstLog2Spec)
    (hRefine : Γ.Has "ca_qqbar_refine_acb" caQqbarRefineAcbFullSpec)
    (hEvalCached : Γ.Has "ca_eval_ca_from_cached" caEvalCaFromCachedFullSpec)
    (hAcbExp : Γ.Has "acb_exp" CaDeps.acbExpSpec)
    (hAcbLog : Γ.Has "acb_log" CaDeps.acbLogSpec)
    (hAcbSqrt : Γ.Has "acb_sqrt" CaDeps.acbSqrtSpec)
    (hAcbSet : Γ.Has "acb_set" CaDeps.acbSetReadsSpec) :
    ∀ xs m Q X, caFieldEvalExtAcbFullSpec xs m Q X →
      Func.wp Γ ca_field_eval_ext_acb.body xs m Q X := by
  rintro ⟨ctx, res, extIdx, prec, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hExtLenLt : cs.exts.length < 2 ^ 64 := by
    have := hctxWf.2.1; have := hctxWf.1.2.2.2.2.1; omega
  have hExtLenNat : (BitVec.ofNat 64 cs.exts.length).toNat = cs.exts.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hExtLenLt]
  have hldExtLen := caCtxFullAt_load_extLen (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  dsimp only [Func.wp, ca_field_eval_ext_acb, ca_field_eval_ext_acb_body]
  fsteps_straight; refine wp_ld hldExtLen ?_
  fbranch hOob hInb
  · fsteps_straight
    exact (hQ 0#64 st cs (.indet, .indet) m (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl hm
  · rw [hExtLenNat] at hInb
    fbranch hPrecHi hPrecOk
    · fsteps_straight
      exact (hQ 0#64 st cs (.indet, .indet) m (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl hm
    have hWpLe25 : (prec + 24#64).toNat ≤ 2 ^ 25 := by
      have h1 : prec.toNat ≤ 16777216 := by simpa using hPrecOk
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hWpLe27 : (prec + 24#64).toNat ≤ 2 ^ 27 := by omega
    have hldPoly := caCtxFullAt_load_poly (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have hldArena := caCtxFullAt_load_arena (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    obtain ⟨FA, hSpA, hReA⟩ :=
      caCtxFullAt_split_arena (fperm% hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) :=
      loadVal_cell64 (fperm% [FlintArenaAt] hSpA)
    have hmEnter : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 0) ⋆
        region (ar.bufPtr + BitVec.ofNat 64 ar.top) 0 ⋆ MemDom ar.retired ⋆
        (FA ⋆ AcbSlot res ⋆ R)) m := by
      have h1 := arena_enter_frame (fperm% hSpA : (FlintArenaAt L.arenaPtr ar ⋆ _) m)
      have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
        simp [ArenaState.bump, ArenaState.clearRetired]
      rw [hb0, region_zero]; fperm h1
    fsteps_straight; refine wp_ld hldPoly ?_; fsteps_straight; refine wp_ld hldArena ?_
    fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
    refine arena_alloc_step_used (sz := 160) hAlloc har (Nat.zero_le _) rfl (by omega) rfl
      (by omega) hmEnter ?_
    intro argB k1 m1 hk1 hk18 hArgB hm1
    fbranch hArgZ hArgNe
    · rcases hArgB with ⟨_, rfl⟩ | ⟨_, hne, _⟩
      · have hb0 : ar.clearRetired.bump 0 = ar.clearRetired := by
          simp [ArenaState.bump, ArenaState.clearRetired]
        rw [hb0, region_zero] at hm1
        have hm1A : (FlintArenaAt L.arenaPtr ar ⋆ (FA ⋆ AcbSlot res ⋆ R)) m1 := by
          unfold FlintArenaAt at hm1 ⊢; dsimp only [ArenaState.clearRetired] at hm1
          rw [memDom_empty] at hm1; fperm hm1
        have hm1C := hReA ar (AcbSlot res ⋆ R) m1 (fperm% hm1A)
        fsteps_straight
        exact (hQ 0#64 st cs (.indet, .indet) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
          (fperm% hm1C)
      · exact absurd hArgZ hne
    · rcases hArgB with ⟨h0, _⟩ | ⟨hArgPtr, _, rfl⟩
      · exact absurd h0 hArgNe
      have hArgPtr' : argB = ar.bufPtr + BitVec.ofNat 64 ar.top := by simpa using hArgPtr
      obtain ⟨hAr160Wf, hm1C⟩ := ca_field_eval_ext_split_argB har hk1 hArgPtr' hReA hm1
      fsteps_straight
      fwhile_vars (μ := fun jv => extIdx.toNat + 1 - jv.toNat)
        (inv := fun jv ml => ∃ (stl : PoolState) (csl : CaCtxState),
          CaStep st stl ar ar cs csl ∧ csl.exts.length = cs.exts.length ∧
          jv.toNat ≤ extIdx.toNat + 1 ∧
          (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆
           AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) ml)
      · rintro ⟨stl, csl, hStepL, hExtsLenL, hjLe, hml⟩
        have hwfL : csl.Wf L := (caCtxFullAt_unpack (fperm% hml :
          (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆ _) ml)).1
        fbranch hjLeExt hjGtExt
        · have hjLt : jv.toNat < csl.exts.length := by omega
          have hj1 : (jv + 1#64).toNat = jv.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
          have hldExts := caCtxFullAt_load_exts (m := ml) (fperm% hml)
          have hEpAddr : L.extsPtr + jv * 224#64 = L.extsPtr + BitVec.ofNat 64 (224 * jv.toNat) :=
            by
            rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, bv64_ofNat_toNat_eq, BitVec.mul_comm]
          fsteps_straight; refine wp_ld hldExts ?_; fsteps_straight
          let InvNext : Tup Val [] → Mem 64 → Prop := fun _ mN =>
            ∃ (stN : PoolState) (csN : CaCtxState),
              CaStep st stN ar ar cs csN ∧ csN.exts.length = cs.exts.length ∧
              (CaCtxFullAt L ctx stN (ar.clearRetired.bump 160) csN ⋆
               AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R) mN
          refine wp_join_group InvNext
            (fun _ _ mN ⟨stN, csN, hSN, hLN, hmN⟩ => by
              fsteps_straight
              exact hBack (jv + 1#64) mN (by omega) ⟨stN, csN, hSN, hLN, by omega, hmN⟩)
            (fun JNext hNext => ?_)
          let e := csl.exts[jv.toNat]'hjLt
          let ep := L.extsPtr + BitVec.ofNat 64 (224 * jv.toNat)
          have hExtWf : e.WfAt csl jv.toNat := hwfL.2.2.2.2.2.1 jv.toNat hjLt
          obtain ⟨hldPrec, hldKind, hldArgIdx⟩ :=
            ca_field_eval_ext_loads (ml := ml) hjLt hEpAddr (fperm% hml)
          fsteps_straight; refine wp_ld hldPrec ?_
          fbranch hPrecLt hPrecGe
          · fsteps_straight
            refine wp_join_group InvNext (fun _ _ mN h => by fsteps_straight; exact hNext () mN h)
              (fun _ hNext => ?_)
            fsteps_straight; refine wp_ld hldKind ?_
            rcases ca_field_eval_ext_kind_cases hExtWf with hk | hk | ⟨poly, val, hk⟩ |
              ⟨arg, hKindDisj⟩
            · rw [hk]; dsimp only [caExtTag]
              fguard
              have hldArb := caCtxFullAt_load_arb (m := ml) (fperm% hml)
              obtain ⟨FA2, hSpA2, hMonoA2, hReA2⟩ := caCtxFullAt_split_arb
                (fperm% hml :
                  (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆ _) ml)
              have hTmpU := acbSlot_unpackC
                (fperm% hSpA2 : (AcbSlot (argB + 80#64) ⋆ _) ml)
              fsteps_straight; refine wp_ld hldArb ?_; fsteps_straight
              refine wp_call_spec hArbPi ?_; dsimp only [vals, Arg.val, CaDeps.arbConstPiSpec,
                CaDeps.arbConstCtxSpec]
              refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stl, _, hStepL.1, hWpLe27,
                fperm% hTmpU,
                fun rc1 st1 vr m2 _ hStep1 => ⟨fun _ hPiC hm2 => ?_, fun _ hm2 => ?_⟩⟩
              · fguard; fsteps_straight
                refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, _, hStep1.1, fperm% hm2, fun m3 hm3 => ?_⟩
                have hm3C := ca_field_eval_ext_const_ok_pack (m3 := m3) hStep1.2 hMonoA2 hReA2
                  (fperm!% hm3)
                fsteps_straight
                exact ca_field_eval_ext_store_tmp (m := m3)
                  (vTmp := (vr, .ball (RatBall.point 0)))
                  hAcbSet hStep1.1 hjLt hEpAddr
                  (by rw [hk]; exact ⟨hPiC, arbVal_point_contains_rat 0⟩)
                  (fun _ _ h => by rw [hk] at h; cases h) (fperm% hm3C)
                  (fun cs' m' hExt' hCQ' hLN' hLen' hm' =>
                    hNext () m' ⟨st1, cs',
                      CaStep.trans hStepL ⟨hStep1.1, hStep1.2, har, ArenaState.Extends.refl ar,
                        hExt', hCQ', hLN'⟩, hLen'.trans hExtsLenL, fperm% hm'⟩)
              · fguard; fsteps_straight
                obtain ⟨hok, hmEnd⟩ := ca_field_eval_ext_const_fail_release (m2 := m2) har hk1
                  hArgPtr' hStep1.2 hMonoA2 hReA2 (fperm% hm2)
                refine wp_st hok ?_; fsteps_straight
                exact (hQ 0#64 st1 csl (.indet, .indet) _ (Or.inl rfl)
                  (CaStep.trans hStepL ⟨hStep1.1, hStep1.2, har, ArenaState.Extends.refl ar,
                    CaCtxState.Extends.refl csl, id, id⟩)).2 rfl hmEnd
            · rw [hk]; dsimp only [caExtTag]
              fguard; fsteps_straight
              refine wp_join_group InvNext (fun _ _ mN h => hNext () mN h) (fun _ hNext => ?_)
              fsteps_straight
              refine wp_ld (v := 2#64) (by rw [hk] at hldKind; exact hldKind) ?_
              fguard
              have hldArb := caCtxFullAt_load_arb (m := ml) (fperm% hml)
              obtain ⟨FA2, hSpA2, hMonoA2, hReA2⟩ := caCtxFullAt_split_arb
                (fperm% hml :
                  (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆ _) ml)
              have hTmpU := acbSlot_unpackC
                (fperm% hSpA2 : (AcbSlot (argB + 80#64) ⋆ _) ml)
              fsteps_straight; refine wp_ld hldArb ?_; fsteps_straight
              refine wp_call_spec hArbLog2 ?_; dsimp only [vals, Arg.val, CaDeps.arbConstLog2Spec,
                CaDeps.arbConstCtxSpec]
              refine ⟨L.poolPtr, L.scrPtr, L.scrCap, stl, _, hStepL.1, hWpLe27,
                fperm% hTmpU,
                fun rc1 st1 vr m2 _ hStep1 => ⟨fun _ hL2C hm2 => ?_, fun _ hm2 => ?_⟩⟩
              · fguard; fsteps_straight
                refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, _, hStep1.1, fperm% hm2, fun m3 hm3 => ?_⟩
                have hm3C := ca_field_eval_ext_const_ok_pack (m3 := m3) hStep1.2 hMonoA2 hReA2
                  (fperm!% hm3)
                fsteps_straight
                exact ca_field_eval_ext_store_tmp (m := m3)
                  (vTmp := (vr, .ball (RatBall.point 0)))
                  hAcbSet hStep1.1 hjLt hEpAddr
                  (by rw [hk]; exact ⟨hL2C, arbVal_point_contains_rat 0⟩)
                  (fun _ _ h => by rw [hk] at h; cases h) (fperm% hm3C)
                  (fun cs' m' hExt' hCQ' hLN' hLen' hm' =>
                    hNext () m' ⟨st1, cs',
                      CaStep.trans hStepL ⟨hStep1.1, hStep1.2, har, ArenaState.Extends.refl ar,
                        hExt', hCQ', hLN'⟩, hLen'.trans hExtsLenL, fperm% hm'⟩)
              · fguard; fsteps_straight
                obtain ⟨hok, hmEnd⟩ := ca_field_eval_ext_const_fail_release (m2 := m2) har hk1
                  hArgPtr' hStep1.2 hMonoA2 hReA2 (fperm% hm2)
                refine wp_st hok ?_; fsteps_straight
                exact (hQ 0#64 st1 csl (.indet, .indet) _ (Or.inl rfl)
                  (CaStep.trans hStepL ⟨hStep1.1, hStep1.2, har, ArenaState.Extends.refl ar,
                    CaCtxState.Extends.refl csl, id, id⟩)).2 rfl hmEnd
            · rw [hk]; dsimp only [caExtTag]
              fguard; fsteps_straight
              refine wp_join_group InvNext (fun _ _ mN h => hNext () mN h) (fun _ hNext => ?_)
              fsteps_straight
              refine wp_ld (v := 0#64) (by rw [hk] at hldKind; exact hldKind) ?_
              fguard; fsteps_straight
              refine wp_join_group InvNext (fun _ _ mN h => hNext () mN h) (fun _ hNext => ?_)
              fsteps_straight
              refine wp_ld (v := 0#64) (by rw [hk] at hldKind; exact hldKind) ?_
              fguard
              obtain ⟨FSub, hSpSub, hMonoSub, hReSub⟩ := caCtxFullAt_split_ext_sub hjLt
                (fperm% hml :
                  (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆ _) ml)
              obtain ⟨mEs, mRs, hEqEs, hdEs, ⟨hashS, auxS, hEs⟩, hRs⟩ := sep_iff.mp
                (fperm% hSpSub : (CaExtFullAt stl ep e ⋆ _) ml)
              rw [hk] at hEs; dsimp only [caExtTag] at hEs
              have hAllS := sep_iff.mpr ⟨mEs, mRs, hEqEs, hdEs, hEs, hRs⟩
              have hArgNone : e.argIdx = none := by have h := hExtWf.2.2; rw [hk] at h; exact h.1
              rw [hArgNone] at hAllS; dsimp only at hAllS
              have hPreRef := ca_field_eval_ext_qqbar_pre (ml := ml) (FSub := FSub)
                (argB := argB) (res := res) (R := R) (ep := ep) (e := e)
                (by dsimp only [ep] at hAllS ⊢; fperm hAllS)
              fsteps_straight
              refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stl, ar.clearRetired.bump 160, poly, e.enc, _, hStepL.1, hAr160Wf,
                by dsimp only [ep] at hPreRef; rw [← hEpAddr] at hPreRef; exact hPreRef,
                fun rc1 st1 vz1 m2 _ hStep1 hRoot hReal hm2 => ?_⟩
              have hValNew : vz1.contains val :=
                hRoot val (by have h := hExtWf.1; rw [hk] at h; exact h.2)
                  (by have h := hExtWf.2.1; rw [hk] at h; exact h)
              fsep_apply [hMonoSub stl st1 _ hStep1.2, FmpzPolyAt.mono hStep1.2,
                AcbAt.mono hStep1.2] at hm2
              rw [show (224 : BitVec 64) = 224#64 from rfl, hEpAddr] at hm2
              fbranch hRcZ hRcNe
              · have ⟨hwf', hExt', hCQ', hLN'⟩ := caCtxState_set_ext_enc hwfL hjLt vz1 e.prec
                  (by rw [hk]; exact hValNew) (fun _ _ _ hr => hReal hr)
                have hm2C := hReSub st1 _ _ m2 hwf' (by
                  have hP := ca_field_eval_ext_qqbar_repack (m := m2) (ep := ep) (vz1 := vz1)
                    (FSub := FSub) (argB := argB) (res := res) (R := R) (hashS := hashS)
                    (auxS := auxS) hk hArgNone rfl (fperm% hm2)
                  fperm hP)
                obtain ⟨hok, hmEnd⟩ := caCtxFullAt_release_160 (m := m2) har hk1 hArgPtr' rfl
                  (fperm% hm2C : (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 160)
                    { csl with exts :=
                      csl.exts.set jv.toNat { e with enc := vz1, prec := e.prec } } ⋆
                    AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆
                      (AcbSlot res ⋆ R)) m2)
                fsteps_straight; refine wp_st hok ?_; fsteps_straight
                exact (hQ 0#64 st1 _ (.indet, .indet) _ (Or.inl rfl)
                  (CaStep.trans hStepL ⟨hStep1.1, hStep1.2, har, ArenaState.Extends.refl ar,
                    hExt', hCQ', hLN'⟩)).2 rfl (fperm% hmEnd)
              · obtain ⟨hokP, hm3⟩ := store_cell64 prec
                  (fperm% hm2 : (cell64 (ep + 8#64) (BitVec.ofNat 64 e.prec) ⋆ _) m2)
                fsteps_straight
                refine wp_st (by dsimp only [ep] at hokP; rw [← hEpAddr] at hokP; exact hokP) ?_
                fsteps_straight
                have ⟨hwf', hExt', hCQ', hLN'⟩ := caCtxState_set_ext_enc hwfL hjLt vz1 prec.toNat
                  (by rw [hk]; exact hValNew) (fun _ _ _ hr => hReal hr)
                have hm3C := hReSub st1 _ _ (storeMem m2 i64 (ep + 8#64) prec) hwf' (by
                  have hP := ca_field_eval_ext_qqbar_repack
                    (m := storeMem m2 i64 (ep + 8#64) prec) (ep := ep) (vz1 := vz1)
                    (FSub := FSub) (argB := argB) (res := res) (R := R) (hashS := hashS)
                    (auxS := auxS) hk hArgNone (bv64_ofNat_toNat_eq _).symm
                    (fperm% hm3)
                  fperm hP)
                exact hNext () _ ⟨st1, _,
                  CaStep.trans hStepL ⟨hStep1.1, hStep1.2, har, ArenaState.Extends.refl ar,
                    hExt', hCQ', hLN'⟩, by simp [hExtsLenL],
                  by dsimp only [ep] at hm3C; rw [← hEpAddr] at hm3C; fperm hm3C⟩
            · obtain ⟨aidx, argElem, hArgIdxEq, hArgGet, haidxLt, hArgIdxNe, hArgWf, hArgDen,
                hNotQq⟩ := ca_field_eval_ext_unary_arg_info hwfL hExtWf hKindDisj
              fbranch hbad1 _h1
              · rcases hKindDisj with hk | hk | hk <;>
                  (rw [hk] at hbad1; dsimp only [caExtTag] at hbad1; cases hbad1)
              fsteps_straight
              refine wp_join_group InvNext (fun _ _ mN h => by fsteps_straight; exact hNext () mN h)
                (fun _ hNext => ?_)
              fsteps_straight; refine wp_ld hldKind ?_
              fbranch hbad2 _h2
              · rcases hKindDisj with hk | hk | hk <;>
                  (rw [hk] at hbad2; dsimp only [caExtTag] at hbad2; cases hbad2)
              fsteps_straight
              refine wp_join_group InvNext (fun _ _ mN h => by fsteps_straight; exact hNext () mN h)
                (fun _ hNext => ?_)
              fsteps_straight; refine wp_ld hldKind ?_
              fbranch hbad0 _h0
              · rcases hKindDisj with hk | hk | hk <;>
                  (rw [hk] at hbad0; dsimp only [caExtTag] at hbad0; cases hbad0)
              fsteps_straight
              refine wp_join_group InvNext (fun _ _ mN h => by fsteps_straight; exact hNext () mN h)
                (fun _ hNext => ?_)
              fsteps_straight
              refine wp_ld (by rw [hArgIdxEq] at hldArgIdx; exact hldArgIdx) ?_
              fguard
              have hldArgs := caCtxFullAt_load_args (m := ml) (fperm% hml)
              fsteps_straight; refine wp_ld hldArgs ?_; fsteps_straight
              refine wp_ld (by rw [hArgIdxEq] at hldArgIdx; exact hldArgIdx) ?_; fsteps_straight
              have hArgAddr : L.argsPtr + BitVec.ofNat 64 aidx * 144#64 =
                  L.argsPtr + BitVec.ofNat 64 (144 * aidx) := by
                rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, BitVec.mul_comm]
              refine wp_call_spec hEvalCached ?_; dsimp only [vals, Arg.val]
              have hPreEval :
                (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆ AcbSlot argB ⋆
                  CaReadPre L stl csl (L.argsPtr + BitVec.ofNat 64 aidx * 144#64) argElem
                    (AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) ml := by
                obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp
                  (fperm% hml :
                    ((CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆
                    AcbSlot argB) ⋆
                      (AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) ml)
                exact sep_iff.mpr ⟨ma, mb, rfl, hd, ha,
                  ⟨Or.inr (Or.inl ⟨aidx, haidxLt, hArgAddr, hArgGet⟩), hb⟩⟩
              refine ⟨L, stl, ar.clearRetired.bump 160, csl, argElem, _, hStepL.1, hAr160Wf,
                hArgWf, hPreEval, fun rcA st1 vArg m2 _ hStep1 =>
                  ⟨fun _ hArgCont hm2 => ?_, fun _ hm2 => ?_⟩⟩
              · have hvArgCont : vArg.contains arg := hArgCont arg hArgDen
                fguard
                have hldArb2 := caCtxFullAt_load_arb (m := m2) (fperm% hm2)
                obtain ⟨FA2, hSpA2, hMonoA2, hReA2⟩ := caCtxFullAt_split_arb
                  (fperm% hm2 :
                    (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 160) csl ⋆ _) m2)
                obtain ⟨hldKind2, hPreUn⟩ := ca_field_eval_ext_unary_pre (m2 := m2) (FA2 := FA2)
                  hjLt hEpAddr (fperm% hm2) (fperm% hSpA2)
                let InvOk : Tup Val [i64] → Mem 64 → Prop := fun (okv, ()) m3 =>
                  ∃ (st2 : PoolState) (vTmp : AcbVal),
                    CaPoolStep st1 st2 ∧ (okv = 0#64 ∨ okv = 1#64) ∧
                    (okv = 1#64 → vTmp.contains e.kind.denote ∧
                      (CaCtxFullAt L ctx st2 (ar.clearRetired.bump 160) csl ⋆
                       AcbAt st2 (argB + 80#64) vTmp ⋆ AcbSlot argB ⋆ MemDom ar.retired ⋆
                       AcbSlot res ⋆ R) m3) ∧
                    (okv = 0#64 →
                      (CaCtxFullAt L ctx st2 (ar.clearRetired.bump 160) csl ⋆
                       AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆
                       AcbSlot res ⋆ R) m3)
                fsteps_straight
                refine wp_join_group InvOk
                  (fun _ (okv, ()) m3 ⟨st2, vTmp, hStep2, hok01, hOk1, hOk0⟩ => by
                    have hStep12 := CaPoolStep.trans hStep1 hStep2
                    fbranch hokZ hokNe
                    · obtain ⟨hok, hmEnd⟩ := caCtxFullAt_release_160 (m := m3) har hk1 hArgPtr' rfl
                        (fperm% (hOk0 hokZ) : (CaCtxFullAt L ctx st2 (ar.clearRetired.bump 160) csl
                          ⋆ AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆
                          (AcbSlot res ⋆ R)) m3)
                      fsteps_straight; refine wp_st hok ?_; fsteps_straight
                      exact (hQ 0#64 st2 csl (.indet, .indet) _ (Or.inl rfl)
                        (CaStep.trans hStepL ⟨hStep12.1, hStep12.2, har,
                          ArenaState.Extends.refl ar, CaCtxState.Extends.refl csl, id, id⟩)).2
                        rfl (fperm% hmEnd)
                    · obtain ⟨hTmpC, hm3C⟩ := hOk1 (hok01.resolve_left hokNe)
                      fsteps_straight
                      exact ca_field_eval_ext_store_tmp (m := m3) hAcbSet hStep2.1 hjLt hEpAddr
                        hTmpC hNotQq (fperm% hm3C)
                        (fun cs' m' hExt' hCQ' hLN' hLen' hm' =>
                          hNext () m' ⟨st2, cs',
                            CaStep.trans hStepL ⟨hStep12.1, hStep12.2, har,
                              ArenaState.Extends.refl ar, hExt', hCQ', hLN'⟩,
                            hLen'.trans hExtsLenL, fperm% hm'⟩))
                  (fun JOk hJOk => ?_)
                fsteps_straight; refine wp_ld hldKind2 ?_
                have hMkOk : ∀ st2 vTmp m3, CaPoolStep st1 st2 → vTmp.contains e.kind.denote →
                    (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆
                     AcbAt st2 (argB + 80#64) vTmp ⋆
                     (AcbAt st1 argB vArg ⋆ FA2 st1 ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) m3 →
                    InvOk (1#64, ()) m3 := fun st2 vTmp m3 hS hC hm3 =>
                  ⟨st2, vTmp, hS, Or.inr rfl, fun _ =>
                    ⟨hC, ca_field_eval_ext_unary_repack_ok hS.2 hMonoA2 hReA2 hm3⟩,
                   fun h => absurd h (by decide)⟩
                have hMkFail : ∀ st2 m3, CaPoolStep st1 st2 →
                    (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st2 ⋆
                     AcbSlot (argB + 80#64) ⋆
                     (AcbAt st1 argB vArg ⋆ FA2 st1 ⋆ MemDom ar.retired ⋆ AcbSlot res ⋆ R)) m3 →
                    InvOk (0#64, ()) m3 := fun st2 m3 hS hm3 =>
                  ⟨st2, (.indet, .indet), hS, Or.inl rfl, fun h => absurd h (by decide),
                   fun _ => ca_field_eval_ext_unary_repack_fail hS.2 hMonoA2 hReA2 hm3⟩
                rcases hKindDisj with hk | hk | hk
                · rw [hk]; dsimp only [caExtTag]; fguard; fsteps_straight
                  refine wp_ld hldArb2 ?_; fsteps_straight
                  refine wp_call_spec hAcbExp ?_; dsimp only [vals, Arg.val, CaDeps.acbExpSpec,
                    CaDeps.acbUnaryCtxSpec]
                  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st1, vArg, _, hStep1.1,
                    fun pb hpb => by cases hpb; exact hWpLe27, hPreUn,
                    fun rc2 st2 vTmp m3 _ hS => ⟨fun _ hC hm3 => by
                      fsteps_straight; exact hJOk (1#64, ()) m3 (hMkOk st2 vTmp m3 hS
                        (by rw [hk]; exact hC arg hvArgCont trivial) hm3),
                    fun _ hm3 => by
                      fsteps_straight; exact hJOk (0#64, ()) m3 (hMkFail st2 m3 hS hm3)⟩⟩
                · rw [hk]; dsimp only [caExtTag]; fguard; fsteps_straight
                  refine wp_join_group InvOk (fun _ okv m3 h => hJOk okv m3 h) (fun _ hJOk => ?_)
                  fsteps_straight
                  refine wp_ld (v := 4#64) (by rw [hk] at hldKind2; exact hldKind2) ?_
                  fguard; fsteps_straight; refine wp_ld hldArb2 ?_; fsteps_straight
                  refine wp_call_spec hAcbLog ?_; dsimp only [vals, Arg.val, CaDeps.acbLogSpec,
                    CaDeps.acbUnaryCtxSpec]
                  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st1, vArg, _, hStep1.1,
                    fun pb hpb => by cases hpb; exact hWpLe25, hPreUn,
                    fun rc2 st2 vTmp m3 _ hS => ⟨fun _ hC hm3 => by
                      fsteps_straight; exact hJOk (1#64, ()) m3 (hMkOk st2 vTmp m3 hS
                        (by rw [hk]; exact hC arg hvArgCont trivial) hm3),
                    fun _ hm3 => by
                      fsteps_straight; exact hJOk (0#64, ()) m3 (hMkFail st2 m3 hS hm3)⟩⟩
                · rw [hk]; dsimp only [caExtTag]; fguard; fsteps_straight
                  refine wp_join_group InvOk (fun _ okv m3 h => hJOk okv m3 h) (fun _ hJOk => ?_)
                  fsteps_straight
                  refine wp_ld (v := 5#64) (by rw [hk] at hldKind2; exact hldKind2) ?_
                  fguard; fsteps_straight
                  refine wp_join_group InvOk (fun _ okv m3 h => hJOk okv m3 h) (fun _ hJOk => ?_)
                  fsteps_straight
                  refine wp_ld (v := 5#64) (by rw [hk] at hldKind2; exact hldKind2) ?_
                  fguard; fsteps_straight; refine wp_ld hldArb2 ?_; fsteps_straight
                  refine wp_call_spec hAcbSqrt ?_
                  dsimp only [vals, Arg.val, CaDeps.acbSqrtSpec,
                    CaDeps.acbUnaryCtxSpec]
                  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st1, vArg, _, hStep1.1,
                    (fun _ h => by cases h), hPreUn,
                    fun rc2 st2 vTmp m3 _ hS => ⟨fun _ hC hm3 => by
                      fsteps_straight; exact hJOk (1#64, ()) m3 (hMkOk st2 vTmp m3 hS
                        (by rw [hk]; exact hC arg hvArgCont trivial) hm3),
                    fun _ hm3 => by
                      fsteps_straight; exact hJOk (0#64, ()) m3 (hMkFail st2 m3 hS hm3)⟩⟩
              · fguard; fsteps_straight
                obtain ⟨hok, hmEnd⟩ := caCtxFullAt_release_160 (m := m2) har hk1 hArgPtr' rfl
                  (fperm% hm2 :
                    (CaCtxFullAt L ctx st1 (ar.clearRetired.bump 160) csl ⋆
                    AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆
                    (AcbSlot res ⋆ R)) m2)
                refine wp_st hok ?_; fsteps_straight
                exact (hQ 0#64 st1 csl (.indet, .indet) _ (Or.inl rfl)
                  (CaStep.trans hStepL ⟨hStep1.1, hStep1.2, har, ArenaState.Extends.refl ar,
                    CaCtxState.Extends.refl csl, id, id⟩)).2 rfl (fperm% hmEnd)
          · fsteps_straight; exact hNext () ml ⟨stl, csl, hStepL, hExtsLenL, hml⟩
        · have hExtLt : extIdx.toNat < csl.exts.length := by omega
          let eF := csl.exts[extIdx.toNat]'hExtLt
          have hldExtsF := caCtxFullAt_load_exts (m := ml) (fperm% hml)
          have hExtAddr : L.extsPtr + extIdx * 224#64 =
              L.extsPtr + BitVec.ofNat 64 (224 * extIdx.toNat) := by
            rw [Nat.mul_comm, ← bv64_mul_nat_ofNat, bv64_ofNat_toNat_eq, BitVec.mul_comm]
          fsteps_straight; refine wp_ld hldExtsF ?_; fsteps_straight
          obtain ⟨hResNe, hPreRes⟩ := ca_field_eval_ext_exit_pre hExtLt hExtAddr hml
          refine wp_call_spec hAcbSet ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, eF.enc, _, hStepL.1, by simpa [hResNe] using hPreRes, fun mEnd0 hmEnd0 => ?_⟩
          obtain ⟨hok, hmEnd⟩ := caCtxFullAt_release_160 (m := mEnd0) har hk1 hArgPtr' rfl
            (fperm% hmEnd0 : (CaCtxFullAt L ctx stl (ar.clearRetired.bump 160) csl ⋆
              AcbSlot argB ⋆ AcbSlot (argB + 80#64) ⋆ MemDom ar.retired ⋆
              (AcbAt stl res eF.enc ⋆ R)) mEnd0)
          fsteps_straight; refine wp_st hok ?_; fsteps_straight
          have hContF : ∀ e' : CaExtEntry, csl.exts[extIdx.toNat]? = some e' →
              eF.enc.contains e'.kind.denote := by
            intro e' he'; rw [List.getElem?_eq_getElem hExtLt] at he'
            have heq := Option.some.inj he'; subst heq
            exact (hwfL.2.2.2.2.2.1 extIdx.toNat hExtLt).2.1
          exact (hQ 1#64 stl csl eF.enc _ (Or.inr rfl) hStepL).1 rfl hContF
            (fperm% hmEnd)
      · fsteps_straight; exact hJ 0#64 m1 ⟨st, cs, CaStep.refl cs hst har, rfl, Nat.zero_le _, hm1C⟩

#assert_std3 ca_field_eval_ext_acb_wp

end

end LeanQbe.T.Examples.Flint.Proofs
