/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaMat
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium `CaMat` Charpoly (`Flint/Proofs/CaMatSpec.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_mat_charpoly` (Fn 106) of `Flint/Src/CaMat.lean`.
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
open LeanQbe.T.Examples.Flint.Src.CaMat
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Shared Spectral / Polynomial Helpers -/

private theorem qPolyOfZPoly_eq_map {cs : FmpzPoly} {den : Nat} (hn : zPolyIsNormal cs)
    (hd : 0 < den) :
    qPolyOfZPoly cs den = cs.map fun c : Int => (c : Rat) / (den : Rat) := by
  have hdNe : (den : Rat) ≠ 0 := by
    intro h; have := congrArg Rat.num h; simp at this; omega
  have hGo : ∀ l : FmpzPoly, zPolyNormalise l = l →
      qPolyNormalise (l.map fun c : Int => (c : Rat) / (den : Rat)) =
        l.map fun c : Int => (c : Rat) / (den : Rat) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro hnorm
      simp only [zPolyNormalise] at hnorm
      simp only [List.map_cons, qPolyNormalise]
      cases hzn : zPolyNormalise rest with
      | nil =>
        rw [hzn] at hnorm
        by_cases hc : c = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at hnorm; cases hnorm
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at hnorm
          have hrest : rest = [] := by cases hnorm; rfl
          subst hrest; simp only [List.map_nil, qPolyNormalise]
          have hne : (c : Rat) / (den : Rat) ≠ 0 := by
            intro h0
            have h1 : (c : Rat) = 0 := by
              have := congrArg (· * (den : Rat)) h0
              rwa [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdNe, Rat.mul_one,
                Rat.zero_mul] at this
            exact hc (by have := congrArg Rat.num h1; simpa using this)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      | cons r rs =>
        rw [hzn] at hnorm
        have hrest : rest = r :: rs := by cases hnorm; rfl
        have hih := ih (by rw [hzn, hrest])
        rw [hih, hrest]; rfl
  exact hGo cs hn.symm

private theorem evalCaPolyD_map_rat (ctx : CaCtxRef) (P : FmpqPoly) (z : CComplex) :
    evalCaPolyD ctx (P.map CaElemRef.rat) z = evalQPolyC P z := by
  induction P with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, evalCaPolyD, caDen, Option.getD_some, evalQPolyC, ih]

private theorem bigRat_mkNorm_eq_ofRat (z : Int) (d : Nat) (_hdPos : 0 < d)
    (hdNe : (d : Int) ≠ 0) :
    BigRat.mkNorm z (d : Int) hdNe = BigRat.ofRat ((z : Rat) / (d : Rat)) := by
  rw [← BigRat.ofRat_toRat (BigRat.mkNorm z (d : Int) hdNe), BigRat.toRat_mkNorm]
  congr 1; simp [Rat.divInt_eq_div]; rfl

theorem store_region32_fmpqPolyEmpty {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 32 ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 0#64) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) 0#64)
      i64 (p + 24#64) ∧
    (FmpqPolyEmptySlot p ⋆ R)
      (storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 3#64)
        i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64) := by
  obtain ⟨m0, mR, rfl, hd, hreg, hR⟩ := sep_iff.mp hm
  rw [show (32 : Nat) = 24 + 8 by decide, region_split (by decide)] at hreg
  obtain ⟨m24, m8, rfl, hd24, h24, h8⟩ := sep_iff.mp hreg
  obtain ⟨w0, w1, w2, hcs⟩ := region24_to_cells64 h24
  obtain ⟨w3, hw3⟩ := region8_to_cell64 h8
  have h0 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ R)) ((m24.union m8).union mR) := by
    have ht :=
      sep_iff.mpr ⟨m24.union m8, mR, rfl, hd, sep_iff.mpr ⟨m24, m8, rfl, hd24, hcs, hw3⟩, hR⟩
    framecalc using ht
  obtain ⟨hok0, h1⟩ := store_cell64 0#64 h0
  let m1 := storeMem ((m24.union m8).union mR) i64 p 0#64
  have h1' : (cell64 p 0#64 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ R)) m1 := h1
  obtain ⟨hok1, h2⟩ := store_cell64 (m := m1) 3#64 (by framecalc using h1' :
    (cell64 (p + 8#64) w1 ⋆ _) m1)
  let m2 := storeMem m1 i64 (p + 8#64) 3#64
  have h2' : (cell64 (p + 8#64) 3#64 ⋆ (cell64 p 0#64 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ R)) m2 := by
    have h : (cell64 (p + 8#64) 3#64 ⋆ _) m2 := h2; framecalc using h
  obtain ⟨hok2, h3⟩ := store_cell64 (m := m2) 0#64 (by framecalc using h2' :
    (cell64 (p + 16#64) w2 ⋆ _) m2)
  let m3 := storeMem m2 i64 (p + 16#64) 0#64
  have h3' : (cell64 (p + 16#64) 0#64 ⋆ (cell64 (p + 8#64) 3#64 ⋆ cell64 p 0#64 ⋆
      cell64 (p + 24#64) w3 ⋆ R)) m3 := by
    have h : (cell64 (p + 16#64) 0#64 ⋆ _) m3 := h3; framecalc using h
  obtain ⟨hok3, h4⟩ := store_cell64 (m := m3) 0#64 (by framecalc using h3' :
    (cell64 (p + 24#64) w3 ⋆ _) m3)
  let m4 := storeMem m3 i64 (p + 24#64) 0#64
  have h4' : (cell64 (p + 24#64) 0#64 ⋆ (cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 8#64) 3#64 ⋆ cell64 p 0#64 ⋆ R)) m4 := by
    have h : (cell64 (p + 24#64) 0#64 ⋆ _) m4 := h4; framecalc using h
  refine ⟨hok0, hok1, hok2, hok3, ?_⟩
  obtain ⟨mP, mO, hu, hdO, hP, hO⟩ := sep_iff.mp
    (by framecalc using h4' :
      ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 3#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
        cell64 (p + 24#64) 0#64) ⋆ R) m4)
  exact sep_iff.mpr ⟨mP, mO, hu, hdO, ⟨0#64, 3#64, hP⟩, hO⟩

private theorem store_region24_matSlot {p ePtr : BitVec 64} {r c : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hr : r < 2 ^ 16) (hc : c < 2 ^ 16)
    (hm : (region p 24 ⋆ CaFullSlotsAt ePtr (r * c) ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p ePtr) i64 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p ePtr) i64 (p + 8#64) (BitVec.ofNat 64 r)) i64 (p + 16#64) ∧
    (CaMatFullSlot p r c ⋆ R)
      (storeMem (storeMem (storeMem m i64 p ePtr) i64 (p + 8#64) (BitVec.ofNat 64 r))
        i64 (p + 16#64) (BitVec.ofNat 64 c)) := by
  obtain ⟨m0, mR, rfl, hd, hreg, hR⟩ := sep_iff.mp
    (by framecalc using hm : (region p 24 ⋆ (CaFullSlotsAt ePtr (r * c) ⋆ R)) m)
  obtain ⟨w0, w1, w2, hcs⟩ := region24_to_cells64 hreg
  have h0 : (cell64 p w0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      CaFullSlotsAt ePtr (r * c) ⋆ R)) (m0.union mR) := by
    have ht := sep_iff.mpr ⟨m0, mR, rfl, hd, hcs, hR⟩; framecalc using ht
  obtain ⟨hok0, h1⟩ := store_cell64 ePtr h0
  let m1 := storeMem (m0.union mR) i64 p ePtr
  have h1' : (cell64 p ePtr ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      CaFullSlotsAt ePtr (r * c) ⋆ R)) m1 := h1
  obtain ⟨hok1, h2⟩ := store_cell64 (m := m1) (BitVec.ofNat 64 r)
    (by framecalc using h1' : (cell64 (p + 8#64) w1 ⋆ _) m1)
  let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 r)
  have h2' : (cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆ (cell64 p ePtr ⋆
      cell64 (p + 16#64) w2 ⋆ CaFullSlotsAt ePtr (r * c) ⋆ R)) m2 := by
    have h : (cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆ _) m2 := h2; framecalc using h
  obtain ⟨hok2, h3⟩ := store_cell64 (m := m2) (BitVec.ofNat 64 c)
    (by framecalc using h2' : (cell64 (p + 16#64) w2 ⋆ _) m2)
  let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 c)
  have h3' : (cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆
      (cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 p ePtr ⋆
       CaFullSlotsAt ePtr (r * c) ⋆ R)) m3 := by
    have h : (cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ _) m3 := h3; framecalc using h
  refine ⟨hok0, hok1, hok2, ?_⟩
  obtain ⟨mM, mO, hu, hdO, hM, hO⟩ := sep_iff.mp
    (by framecalc using h3' :
      ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt ePtr (r * c)) ⋆ R) m3)
  exact sep_iff.mpr ⟨mM, mO, hu, hdO, ⟨ePtr, hr, hc, hM⟩, hO⟩

private theorem caMatCharpoly_setQ_pre {L : CaCtxLayout} {ctx dst cr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {q : Rat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ BigRat.AtRat st cr q ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆
      fun mR => BigRatReads st mR cr q ∧ (BigRat.AtRat st cr q ⋆ F) mR) m := by
  obtain ⟨mCtx, mR, hu, hd, hCtx, hR⟩ := sep_iff.mp
    (by framecalc using hm :
      ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst) ⋆ (BigRat.AtRat st cr q ⋆ F)) m)
  have hRd : BigRatReads st mR cr q := by
    obtain ⟨m1, _, rfl, hd1, h1, _⟩ := sep_iff.mp hR
    exact ⟨m1, memSub_union_left hd1, h1⟩
  have hTot : ((CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst) ⋆
      fun mR => BigRatReads st mR cr q ∧ (BigRat.AtRat st cr q ⋆ F) mR) m :=
    sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hR⟩⟩
  framecalc using hTot

private theorem caMatCharpoly_fast_step_repack {st : PoolState} {cpPtr cR : BitVec 64}
    {oldLen allocR i : Nat} {P : FmpqPoly} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : i < P.length) (_hAlloc : P.length ≤ allocR)
    (hm : (cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 oldLen) ⋆
      cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
      CaFullArrayAt st cR ((P.map CaElemRef.rat).take i) ⋆
      CaFullAt st (cR + BitVec.ofNat 64 (144 * i)) (.rat (P[i]'hi)) ⋆
      CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1)) ⋆ F) m) :
    (CaPolyRaw st cpPtr cR oldLen allocR ((P.map CaElemRef.rat).take (i + 1)) ⋆ F) m := by
  obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
    (by framecalc using hm :
      ((cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 oldLen) ⋆
        cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
        CaFullArrayAt st cR ((P.map CaElemRef.rat).take i) ⋆
        CaFullAt st (cR + BitVec.ofNat 64 (144 * i)) (.rat (P[i]'hi)) ⋆
        CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (i + 1))) (allocR - (i + 1))) ⋆ F) m)
  refine sep_iff.mpr ⟨mP, mO, hu, hd, ?_, hO⟩
  unfold CaPolyRaw
  rw [List.length_take_of_le (by simp; omega),
    List.take_succ_eq_append_getElem (by simp; omega), List.getElem_map,
    caFullArrayAt_append_eq, List.length_take_of_le (by simp; omega)]
  simp only [CaFullArrayAt]; framecalc using hP

/-! ## 2. `ca_mat_charpoly` Fast Rational Path Helper -/

private theorem caMatCharpoly_fast (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hQChar : Γ.Has "fmpq_mat_charpoly" fmpqMatCharpolyCtxSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    (hPFit : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec)
    (hToQ : Γ.Has "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec)
    {L : CaCtxLayout} {ctx cpPtr matPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {n : Nat} {csOld es : List CaElemRef} {R : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hn : n < 2 ^ 16) (hlen : es.length = n * n)
    (hwfOld : ∀ c ∈ csOld, CaElemWf cs c) (hAllRat : caListAllRat es = true)
    (hMatM : (CaMatFullAt st matPtr n n es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st cpPtr csOld ⋆ R)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (cpCs : List CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → cpCs.length = n + 1 → (∀ c ∈ cpCs, CaElemWf cs' c) →
        (caListAllRat es = true → ∀ z : CComplex,
          evalCaPolyD cs'.toRef cpCs z = evalQPolyC (charpoly (caMatAsFmpq n n es)) z) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaPolyFullAt st' cpPtr cpCs ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaPolySlot cpPtr ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var L.arenaPtr, Arg.imm 24, ()) fun p9 =>
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var L.arenaPtr, Arg.imm 32, ()) fun p10 =>
      .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var L.arenaPtr, Arg.imm 16, ()) fun p11 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p9.1, Arg.imm 0, ()) } fun p12 =>
      .jnz (Arg.var p12.1) (.ret (Arg.imm 0, ()))
      (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p10.1, Arg.imm 0, ()) } fun p13 =>
      .jnz (Arg.var p13.1) (.ret (Arg.imm 0, ()))
      (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p11.1, Arg.imm 0, ()) } fun p14 =>
      .jnz (Arg.var p14.1) (.ret (Arg.imm 0, ()))
      (.store (t := i64) (Arg.imm 0) (Arg.var p10.1)
      (.let_ { code := .add i64, args := (Arg.var p10.1, Arg.imm 8, ()) } fun p15 =>
      .store (t := i64) (Arg.imm 3) (Arg.var p15.1)
      (.let_ { code := .add i64, args := (Arg.var p10.1, Arg.imm 16, ()) } fun p16 =>
      .store (t := i64) (Arg.imm 0) (Arg.var p16.1)
      (.let_ { code := .add i64, args := (Arg.var p10.1, Arg.imm 24, ()) } fun p17 =>
      .store (t := i64) (Arg.imm 0) (Arg.var p17.1)
      (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_mat_to_fmpq_mat"
        (Arg.var ctx, Arg.var p9.1, Arg.var matPtr, ()) fun p18 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p18.1, Arg.imm 0, ()) } fun p19 =>
      .jnz (Arg.var p19.1) (.ret (Arg.imm 0, ()))
      (.load i64 (Arg.var ctx) fun ld =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_mat_charpoly"
        (Arg.var ld, Arg.var p10.1, Arg.var p9.1, ()) fun p20 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p20.1, Arg.imm 0, ()) } fun p21 =>
      .jnz (Arg.var p21.1) (.ret (Arg.imm 0, ()))
      (.let_ { code := .add i64, args := (Arg.var p10.1, Arg.imm 16, ()) } fun p22 =>
      .load i64 (Arg.var p22.1) fun ld =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "ca_poly_fit_length"
        (Arg.var ctx, Arg.var cpPtr, Arg.var ld, ()) fun p23 =>
      .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p23.1, Arg.imm 0, ()) } fun p24 =>
      .jnz (Arg.var p24.1) (.ret (Arg.imm 0, ()))
      (.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p25 =>
        .let_ { code := .add i64, args := (Arg.var p10.1, Arg.imm 16, ()) } fun p26 =>
        .load i64 (Arg.var p26.1) fun ld =>
        .let_
          { code := .cmp .ult i64 .bool rfl, args := (Arg.var p25.1, Arg.var ld, ()) } fun p27 =>
        .jnz (Arg.var p27.1)
          (.load i64 (Arg.var p10.1) fun ld =>
           .let_ { code := .mul i64, args := (Arg.var p25.1, Arg.imm 8, ()) } fun p28 =>
           .let_ { code := .add i64, args := (Arg.var ld, Arg.var p28.1, ()) } fun p29 =>
           .load i64 (Arg.var p29.1) fun ld =>
           .let_ { code := .add i64, args := (Arg.var p10.1, Arg.imm 8, ()) } fun p30 =>
           .load i64 (Arg.var p30.1) fun ld6 =>
           .call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
             (Arg.var L.poolPtr, Arg.var p11.1, Arg.var ld, Arg.var ld6, ()) fun p31 =>
           .let_
             { code := .cmp .eq i64 .bool rfl, args := (Arg.var p31.1, Arg.imm 0, ()) } fun p32 =>
           .jnz (Arg.var p32.1) (.ret (Arg.imm 0, ()))
             (.load i64 (Arg.var cpPtr) fun ld =>
              .let_ { code := .mul i64, args := (Arg.var p25.1, Arg.imm 144, ()) } fun p33 =>
              .let_ { code := .add i64, args := (Arg.var ld, Arg.var p33.1, ()) } fun p34 =>
              .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_fmpq"
                (Arg.var ctx, Arg.var p34.1, Arg.var p11.1, ()) fun p =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
              .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                (.let_ { code := .add i64, args := (Arg.var p25.1, Arg.imm 1, ()) } fun p =>
                 .jump Js.1 (Arg.var p.1, ()))))
          (.let_ { code := .add i64, args := (Arg.var p10.1, Arg.imm 16, ()) } fun p28 =>
           .load i64 (Arg.var p28.1) fun ld =>
           .let_ { code := .add i64, args := (Arg.var cpPtr, Arg.imm 8, ()) } fun p =>
           .store (Arg.var ld) (Arg.var p.1) (.ret (Arg.imm 1, ())))) Blocks.nil)
        fun Js => .jump Js.1 (Arg.imm 0, ())))))))))))) m := by
  have hFailSlot : ∀ (st' : PoolState) (ar' : ArenaState) (P : Mem 64 → Prop) (m' : Mem 64),
      CaPolyStep st st' ar ar' →
      (CaCtxFullAt L ctx st' ar' cs ⋆ P ⋆ CaPolySlot cpPtr ⋆
       CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' P m' hPS hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hPS.2.2.1
        (by framecalc using hm')
      exact (hQ 0#64 st' arF cs [] m' (Or.inl rfl)
        (CaStep.of_poly ⟨hPS.1, hPS.2.1, harF, ArenaState.Extends.trans hPS.2.2.2 hExtF⟩)).2 rfl
        (by framecalc using hmF)
  have hFailFull : ∀ (st' : PoolState) (ar' : ArenaState) (P : Mem 64 → Prop) (m' : Mem 64),
      CaPolyStep st st' ar ar' →
      (CaCtxFullAt L ctx st' ar' cs ⋆ P ⋆ CaPolyFullAt st' cpPtr csOld ⋆
       CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' P m' hPS hm' => by
      have hS := sep_mono (P' := CaPolySlot cpPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
        (by framecalc using hm' : (CaPolyFullAt st' cpPtr csOld ⋆ _) m')
      exact hFailSlot st' ar' P m' hPS (by framecalc using hS)
  refine wp_ca_arena_alloc_opt (al := 24) hAlloc har rfl 24#64 rfl (by decide)
    (by framecalc using hMatM) (fun qm ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 32) hAlloc har1 rfl 32#64 rfl (by decide)
    (by framecalc using hm1) (fun qp ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 16) hAlloc har2 rfl 16#64 rfl (by decide)
    (by framecalc using hm2) (fun cr ar3 m3 har3 hExt3 hm3 => ?_)
  have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
  wp_unfold
  fbranch hqm0 hqmNz
  · exact hFailFull st ar3 _ m3 ⟨hst, PoolState.Extends.refl st, har3, hExt03⟩
      (by framecalc using hm3)
  fbranch hqp0 hqpNz
  · exact hFailFull st ar3 _ m3 ⟨hst, PoolState.Extends.refl st, har3, hExt03⟩
      (by framecalc using hm3)
  fbranch hcr0 hcrNz
  · exact hFailFull st ar3 _ m3 ⟨hst, PoolState.Extends.refl st, har3, hExt03⟩
      (by framecalc using hm3)
  simp only [show qm ≠ 0#64 from hqmNz, show qp ≠ 0#64 from hqpNz,
    show cr ≠ 0#64 from hcrNz, ↓reduceIte] at hm3
  obtain ⟨hok0, hok1, hok2, hok3, hm4⟩ := store_region32_fmpqPolyEmpty
    (by framecalc using hm3 : (region qp 32 ⋆ _) m3)
  rw [show (0 : BitVec 64) = 0#64 from rfl, show (8 : BitVec 64) = 8#64 from rfl,
    show (3 : BitVec 64) = 3#64 from rfl, show (16 : BitVec 64) = 16#64 from rfl,
    show (24 : BitVec 64) = 24#64 from rfl]
  refine ⟨hok0, hok1, hok2, hok3, ?_⟩
  let m4 := storeMem (storeMem (storeMem (storeMem m3 i64 qp 0#64) i64 (qp + 8#64) 3#64)
    i64 (qp + 16#64) 0#64) i64 (qp + 24#64) 0#64
  have hm4' : (FmpqPolyEmptySlot qp ⋆ (CaCtxFullAt L ctx st ar3 cs ⋆ region qm 24 ⋆
      region cr 16 ⋆ CaPolyFullAt st cpPtr csOld ⋆ CaMatFullAt st matPtr n n es ⋆ R))
      (storeMem (storeMem (storeMem (storeMem m3 i64 qp 0#64) i64 (qp + 8#64) 3#64)
        i64 (qp + 16#64) 0#64) i64 (qp + 24#64) 0#64) := by
    have h : (FmpqPolyEmptySlot qp ⋆ _) m4 := hm4; dsimp only [m4] at h; framecalc using h
  refine wp_call_spec hToQ ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar3, cs, n, n, es, FmpqPolyEmptySlot qp ⋆ region cr 16 ⋆
    CaPolyFullAt st cpPtr csOld ⋆ R, hst, har3, hAllRat, by framecalc using hm4',
    fun rcQ ar4 m5 hrcQ har4 hExt4 => ?_⟩
  dsimp only; refine ⟨fun h1Q hm5 => ?_, fun h0Q hm5 => ?_⟩
  · subst h1Q; fbranch hbadQ _hokQ; · exact absurd hbadQ (by decide)
    wp_unfold
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (m := m5) (by framecalc using hm5), ?_⟩
    obtain ⟨Fp, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
      (by framecalc using hm5 : (CaCtxFullAt L ctx st ar4 cs ⋆ _) m5)
    refine wp_call_spec hQChar ?_; dsimp only [vals, Arg.val]
    refine ⟨L.poolPtr, L.arenaPtr, st, ar4, caMatAsFmpq n n es, _, hst, har4,
      by simp [FmpqMat.Wf, caMatAsFmpq, hlen], rfl, by framecalc using hSpP,
      fun rcC stC arC P m6 hrcC hPSC => ?_⟩
    dsimp only
    have hPack6 : ∀ (PP : Mem 64 → Prop),
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stC arC ⋆ PP ⋆
         FmpqMatAt stC qm (caMatAsFmpq n n es) ⋆ Fp st ⋆
         (region cr 16 ⋆ CaPolyFullAt st cpPtr csOld ⋆ CaMatFullAt st matPtr n n es ⋆ R)) m6 →
        (CaCtxFullAt L ctx stC arC cs ⋆ PP ⋆ FmpqMatAt stC qm (caMatAsFmpq n n es) ⋆
         region cr 16 ⋆ CaPolyFullAt stC cpPtr csOld ⋆ CaMatFullAt stC matPtr n n es ⋆ R) m6 :=
      fun PP h => by
        have h1 := sep_mono (P' := Fp stC) (fun _ hx => hMonoP st stC _ hPSC.2.1 hx)
          (by framecalc using h : (Fp st ⋆ _) m6)
        have h2 := hReP stC arC _ m6 (by framecalc using h1)
        have h3 := sep_mono (P' := CaPolyFullAt stC cpPtr csOld)
          (fun _ hx => CaPolyFullAt.mono hPSC.2.1 hx)
          (by framecalc using h2 : (CaPolyFullAt st cpPtr csOld ⋆ _) m6)
        have h4 := sep_mono (P' := CaMatFullAt stC matPtr n n es)
          (fun _ hx => CaMatFullAt.mono hPSC.2.1 hx)
          (by framecalc using h3 : (CaMatFullAt st matPtr n n es ⋆ _) m6)
        framecalc using h4
    have hPS06 : CaPolyStep st stC ar arC :=
      ⟨hPSC.1, hPSC.2.1, hPSC.2.2.1, ArenaState.Extends.trans hExt03
        (ArenaState.Extends.trans hExt4 hPSC.2.2.2)⟩
    refine ⟨fun h1C hPeq _ hPlen hm6 => ?_, fun h0C hm6 => ?_⟩
    · subst h1C; fbranch hbadC _hokC; · exact absurd hbadC (by decide)
      have hm6' := hPack6 _ (by framecalc using hm6)
      obtain ⟨mQp, mRest6, hu6, hd6, ⟨zcs, den, hdenPos, hzNorm, _, _, hPofZ,
        cQPtr, hdH, hs, tail, hdenNe, hhsLen, htotLt, hListDen, hDenH, hQpCells⟩, hRest6⟩ :=
        sep_iff.mp (by framecalc using hm6' : (FmpqPolyAt stC qp P ⋆ _) m6)
      have hPmap : P = zcs.map (fun c : Int => (c : Rat) / (den : Rat)) := by
        rw [hPofZ, qPolyOfZPoly_eq_map hzNorm hdenPos]
      have hProws : (caMatAsFmpq n n es).rows = n := rfl
      rw [hProws] at hPlen
      have hcsLen : zcs.length = n + 1 := by
        rw [hPmap] at hPlen; simp at hPlen; exact hPlen
      have hm6Flat : (CaCtxFullAt L ctx stC arC cs ⋆ CaPolyFullAt stC cpPtr csOld ⋆
          cell64 qp cQPtr ⋆ cell64 (qp + 8#64) hdH ⋆
          cell64 (qp + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
          cell64 (qp + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
          array64 cQPtr (hs ++ tail) ⋆ FmpqMatAt stC qm (caMatAsFmpq n n es) ⋆
          BigRat.Slot cr ⋆ CaMatFullAt stC matPtr n n es ⋆ R) m6 := by
        rw [hcsLen] at hQpCells
        have h0 := sep_iff.mpr ⟨mQp, mRest6, hu6, hd6, hQpCells, hRest6⟩
        have hCr := sep_mono (P' := BigRat.Slot cr) (fun _ h => region16_to_bigRatSlot h)
          (by framecalc using h0 : (region cr 16 ⋆ _) m6)
        framecalc using hCr
      wp_unfold
      refine ⟨BitVec.ofNat 64 (n + 1), loadVal_cell64 (by framecalc using hm6Flat), ?_⟩
      refine wp_call_spec hPFit ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stC, arC, cs, csOld, _, hPSC.1, hPSC.2.2.1, hwfOld,
        by framecalc using hm6Flat, fun rcF arF m7 hrcF harF hExtF => ?_⟩
      dsimp only; refine ⟨fun h1F ⟨cR, allocR, hleR, hn1Le, hltR, hm7⟩ => ?_, fun h0F hm7 => ?_⟩
      · subst h1F; fbranch hbadF _hokF; · exact absurd hbadF (by decide)
        have hn1Nat : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hn1Nat] at hn1Le
        have hRawR : (CaPolyRaw stC cpPtr cR csOld.length allocR csOld ⋆
            (CaCtxFullAt L ctx stC arF cs ⋆ cell64 qp cQPtr ⋆ cell64 (qp + 8#64) hdH ⋆
             cell64 (qp + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
             cell64 (qp + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
             array64 cQPtr (hs ++ tail) ⋆ FmpqMatAt stC qm (caMatAsFmpq n n es) ⋆
             BigRat.Slot cr ⋆ CaMatFullAt stC matPtr n n es ⋆ R)) m7 := by
          unfold CaPolyRaw; framecalc using hm7
        have hSlR := caPolyRaw_to_slots hleR hRawR
        have hPS07 : CaPolyStep st stC ar arF :=
          ⟨hPS06.1, hPS06.2.1, harF, ArenaState.Extends.trans hPS06.2.2.2 hExtF⟩
        let InvF : Nat × PoolState × ArenaState → Prop :=
          fun ⟨i, stI, arI⟩ => i ≤ n + 1 ∧ CaPolyStep st stI ar arI ∧ stC.Extends stI
        let MemF : Nat × PoolState × ArenaState → Mem 64 → Prop := fun ⟨i, stI, arI⟩ =>
          CaCtxFullAt L ctx stI arI cs ⋆
            CaPolyRaw stI cpPtr cR csOld.length allocR ((P.map .rat).take i) ⋆
          cell64 qp cQPtr ⋆ cell64 (qp + 8#64) hdH ⋆
          cell64 (qp + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
          cell64 (qp + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
          array64 cQPtr (hs ++ tail) ⋆ FmpqMatAt stI qm (caMatAsFmpq n n es) ⋆
          BigRat.Slot cr ⋆ CaMatFullAt stI matPtr n n es ⋆ R
        refine wp_while_record (α := Nat × PoolState × ArenaState)
          (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => (n + 1) - s.1)
          InvF MemF emp
          (fun Jf hJf => by
            wp_unfold
            refine hJf (0, stC, arF) m7 ⟨Nat.zero_le _, hPS07, PoolState.Extends.refl stC⟩ ?_
            obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
              (by framecalc using hSlR :
                ((cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
                  cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR allocR) ⋆
                    _) m7)
            have hPR : CaPolyRaw stC cpPtr cR csOld.length allocR [] mP := by
              unfold CaPolyRaw; simp only [List.length_nil, CaFullArrayAt, Nat.mul_zero,
                Nat.sub_zero, BitVec.add_zero]; framecalc using hP
            have hTot := sep_iff.mpr ⟨mP, mO, hu, hd, hPR, hO⟩
            dsimp only [MemF]; rw [List.take_zero]; framecalc using hTot)
          (fun Jf ⟨i, stI, arI⟩ mlF ⟨hiLe, hPSI, hExtCI⟩ hmlF ihF => ?_)
        have hiNat : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [Blocks.get]; wp_unfold; dsimp only [MemF] at hmlF
        refine ⟨BitVec.ofNat 64 (n + 1), loadVal_cell64 (by framecalc using hmlF), ?_⟩
        fbranch hiLt hiGe
        · have hiLtN : i < n + 1 := by rw [hiNat, hn1Nat] at hiLt; exact hiLt
          have hldArr : loadVal mlF i64 (cQPtr + BitVec.ofNat 64 (8 * i)) =
            some (hs[i]'(by omega)) := by
            have h := loadVal_array64 (i := i) (by simp; omega : i < (hs ++ tail).length)
              (by framecalc using hmlF : (array64 cQPtr (hs ++ tail) ⋆ _) mlF)
            rwa [List.getElem_append_left (by omega)] at h
          refine ⟨cQPtr, loadVal_cell64 (by framecalc using hmlF), ?_⟩
          rw [bv64_mul_8_eq i]
          refine ⟨hs[i]'(by omega), hldArr, hdH, loadVal_cell64 (by framecalc using hmlF), ?_⟩
          obtain ⟨FpI, hSpPI, hMonoPI, hRePI⟩ := caCtxFullAt_split_pool
            (by framecalc using hmlF : (CaCtxFullAt L ctx stI arI cs ⋆ _) mlF)
          refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
          refine ⟨stI, zcs[i]'(by omega), (den : Int), _, hPSI.1,
            BigInt.Denotes.mono hExtCI (bigIntListDenotes_getElem hListDen i (by omega) (by omega)),
            BigInt.Denotes.mono hExtCI hDenH, by framecalc using hSpPI,
            fun rcB stB mB hrcB hstB hExtB => ?_⟩
          dsimp only
          have hPackB : ∀ (PB : Mem 64 → Prop),
              (BiPool.At L.poolPtr stB ⋆ PB ⋆ FpI stI ⋆
               (CaPolyRaw stI cpPtr cR csOld.length allocR ((P.map .rat).take i) ⋆
                cell64 qp cQPtr ⋆ cell64 (qp + 8#64) hdH ⋆
                cell64 (qp + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
                cell64 (qp + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
                array64 cQPtr (hs ++ tail) ⋆ FmpqMatAt stI qm (caMatAsFmpq n n es) ⋆
                CaMatFullAt stI matPtr n n es ⋆ R)) mB →
              (CaCtxFullAt L ctx stB arI cs ⋆ PB ⋆
               CaPolyRaw stB cpPtr cR csOld.length allocR ((P.map .rat).take i) ⋆
               cell64 qp cQPtr ⋆ cell64 (qp + 8#64) hdH ⋆
               cell64 (qp + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
               cell64 (qp + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
               array64 cQPtr (hs ++ tail) ⋆ FmpqMatAt stB qm (caMatAsFmpq n n es) ⋆
               CaMatFullAt stB matPtr n n es ⋆ R) mB := fun PB h => by
            have h1 := sep_mono (P' := FpI stB) (fun _ hx => hMonoPI stI stB _ hExtB hx)
              (by framecalc using h : (FpI stI ⋆ _) mB)
            have h2 := hRePI stB _ mB (by framecalc using h1)
            have h3 :=
              sep_mono (P' := CaPolyRaw stB cpPtr cR csOld.length allocR ((P.map .rat).take i))
              (fun _ hx => CaPolyRaw.mono hExtB hx)
              (by framecalc using h2 :
                (CaPolyRaw stI cpPtr cR csOld.length allocR ((P.map .rat).take i) ⋆ _) mB)
            have h4 := sep_mono (P' := FmpqMatAt stB qm (caMatAsFmpq n n es))
              (fun _ hx => FmpqMatAt.mono hExtB hx)
              (by framecalc using h3 : (FmpqMatAt stI qm (caMatAsFmpq n n es) ⋆ _) mB)
            have h5 := sep_mono (P' := CaMatFullAt stB matPtr n n es)
              (fun _ hx => CaMatFullAt.mono hExtB hx)
              (by framecalc using h4 : (CaMatFullAt stI matPtr n n es ⋆ _) mB)
            framecalc using h5
          refine ⟨fun h1B _ hmB => ?_, fun h0B hmB => ?_⟩
          · subst h1B; fbranch hbadB _hokB; · exact absurd hbadB (by decide)
            have hmB' := hPackB _ (by framecalc using hmB)
            have hPiEq : P[i]'(by omega) = (zcs[i]'(by omega) : Rat) / (den : Rat) := by
              simp only [hPmap, List.getElem_map]
            have hAtPi : (BigRat.AtRat stB cr (P[i]'(by omega)) ⋆
                (CaCtxFullAt L ctx stB arI cs ⋆
                 CaPolyRaw stB cpPtr cR csOld.length allocR ((P.map CaElemRef.rat).take i) ⋆
                 cell64 qp cQPtr ⋆ cell64 (qp + 8#64) hdH ⋆
                 cell64 (qp + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
                 cell64 (qp + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
                 array64 cQPtr (hs ++ tail) ⋆ FmpqMatAt stB qm (caMatAsFmpq n n es) ⋆
                 CaMatFullAt stB matPtr n n es ⋆ R)) mB := by
              have hmk := bigRat_mkNorm_eq_ofRat (zcs[i]'(by omega)) den hdenPos hdenNe
              rw [← hPiEq] at hmk; unfold BigRat.AtRat; rw [← hmk]; framecalc using hmB'
            wp_unfold
            refine ⟨cR, caPolyRaw_load_coeffs stB cpPtr cR csOld.length allocR ((P.map .rat).take i)
              (m := mB) (by framecalc using hAtPi), ?_⟩
            rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
            obtain ⟨mRaw0, mO0, hu0, hd0, hRaw0, hO0⟩ := sep_iff.mp
              (by framecalc using hAtPi :
                (CaPolyRaw stB cpPtr cR csOld.length allocR ((P.map .rat).take i) ⋆ _) mB)
            unfold CaPolyRaw at hRaw0
            rw [List.length_take_of_le (by simp [hPlen]; omega),
              show allocR - i = 1 + (allocR - (i + 1)) by omega,
              caFullSlotsAt_add_eq (a := 1), show 144 * 1 = 144 by decide,
              bv64_mul_144_succ] at hRaw0
            simp only [CaFullSlotsAt] at hRaw0
            have hPeel := sep_iff.mpr ⟨mRaw0, mO0, hu0, hd0, hRaw0, hO0⟩
            refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stB, arI, cs, P[i]'(by omega), _, hstB, hPSI.2.2.1,
              caMatCharpoly_setQ_pre (m := mB) (by framecalc using hPeel),
              fun arS mS harS hExtS hmS => ?_⟩
            · dsimp only; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
              wp_unfold; rw [bv64_ofNat_add_one (by omega)]
              have hCrSl := sep_mono (P' := BigRat.Slot cr) (fun _ h => bigRatAtRat_to_slot h)
                (by framecalc using hmS : (BigRat.AtRat stB cr (P[i]'(by omega)) ⋆ _) mS)
              have hTot := caMatCharpoly_fast_step_repack (P := P) (allocR := allocR) (i := i)
                (m := mS) (by omega) (by omega) (by framecalc using hCrSl)
              exact ihF (i + 1, stB, arS) mS (by omega)
                ⟨by omega, ⟨hstB, PoolState.Extends.trans hPSI.2.1 hExtB, harS,
                  ArenaState.Extends.trans hPSI.2.2.2 hExtS⟩,
                 PoolState.Extends.trans hExtCI hExtB⟩ (by dsimp only [MemF]; framecalc using hTot)
          · subst h0B; fbranch _hokB hbadB
            · wp_unfold
              have hmB' := hPackB _ (by framecalc using hmB)
              obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
                (by framecalc using hmB' :
                  (CaPolyRaw stB cpPtr cR csOld.length allocR ((P.map CaElemRef.rat).take i) ⋆ _)
                    mB)
              have h1 :=
                caPolyRaw_to_slots (alloc := allocR) (cs := (P.map CaElemRef.rat).take i) (m := mP)
                  (R := emp)
                (by rw [List.length_take_of_le (by simp [hPlen]; omega)]; omega)
                (by framecalc using hP)
              have hSlP : CaPolySlot cpPtr mP :=
                ⟨cR, csOld.length, allocR, hleR, hltR, by framecalc using h1⟩
              have hSlCp := sep_iff.mpr ⟨mP, mO, hu, hd, hSlP, hO⟩
              exact hFailSlot stB arI _ mB
                ⟨hstB, PoolState.Extends.trans hPSI.2.1 hExtB, hPSI.2.2.1, hPSI.2.2.2⟩
                (by framecalc using hSlCp)
            · exact absurd rfl hbadB
        · have hiEq : i = n + 1 := by rw [hiNat, hn1Nat] at hiGe; omega
          subst i
          rw [show (P.map CaElemRef.rat).take (n + 1) = P.map CaElemRef.rat by
            rw [show n + 1 = (P.map CaElemRef.rat).length by simp [hPlen], List.take_length]]
              at hmlF
          obtain ⟨mRaw0, mO0, hu0, hd0, hRaw0, hO0⟩ := sep_iff.mp
            (by framecalc using hmlF :
              (CaPolyRaw stI cpPtr cR csOld.length allocR (P.map .rat) ⋆ _) mlF)
          unfold CaPolyRaw at hRaw0
          have hFlat0 := sep_iff.mpr ⟨mRaw0, mO0, hu0, hd0, hRaw0, hO0⟩
          obtain ⟨hstL, hm'⟩ := store_cell64 (m := mlF) (BitVec.ofNat 64 (n + 1))
            (by framecalc using hFlat0 :
              (cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆ _) mlF)
          refine ⟨BitVec.ofNat 64 (n + 1), loadVal_cell64 (by framecalc using hFlat0), hstL, ?_⟩
          let m' := storeMem mlF i64 (cpPtr + 8#64) (BitVec.ofNat 64 (n + 1))
          have hm'0 : (cell64 (cpPtr + 8#64) (BitVec.ofNat 64 (n + 1)) ⋆ _) m' := hm'
          obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
            (by framecalc using hm'0 :
              ((cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 (n + 1)) ⋆
                cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                CaFullArrayAt stI cR (P.map CaElemRef.rat) ⋆
                CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (P.map CaElemRef.rat).length))
                  (allocR - (P.map CaElemRef.rat).length)) ⋆ _) m')
          have hPF : CaPolyFullAt stI cpPtr (P.map CaElemRef.rat) mP :=
            ⟨cR, allocR, by simp [hPlen]; omega, hltR, by
              rw [show (P.map CaElemRef.rat).length = n + 1 by simp [hPlen]] at hP ⊢; exact hP⟩
          have hTot := sep_iff.mpr ⟨mP, mO, hu, hd, hPF, hO⟩
          obtain ⟨arRet, harRet, hExtRet, hmRet⟩ := caCtxFullAt_retire_any (m := m')
            (P := cell64 qp cQPtr ⋆ cell64 (qp + 8#64) hdH ⋆
              cell64 (qp + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
              cell64 (qp + 24#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
              array64 cQPtr (hs ++ tail) ⋆ FmpqMatAt stI qm (caMatAsFmpq n n es) ⋆ BigRat.Slot cr)
            hPSI.2.2.1 (by framecalc using hTot)
          exact (hQ 1#64 stI arRet cs (P.map .rat) m' (Or.inr rfl)
            (CaStep.of_poly ⟨hPSI.1, hPSI.2.1, harRet,
              ArenaState.Extends.trans hPSI.2.2.2 hExtRet⟩)).1 rfl
            (by simp [hPlen]) (fun c hc => by
              rcases List.mem_map.mp hc with ⟨q, _, rfl⟩; trivial)
            (fun _ z => by rw [evalCaPolyD_map_rat, hPeq]) (by framecalc using hmRet)
      · subst h0F; fbranch _hokF hbadF
        · wp_unfold
          exact hFailFull stC arF _ m7
            ⟨hPS06.1, hPS06.2.1, harF, ArenaState.Extends.trans hPS06.2.2.2 hExtF⟩
            (by framecalc using hm7)
        · exact absurd rfl hbadF
    · subst h0C; fbranch _hokC hbadC
      · wp_unfold
        have hm6' := hPack6 _ (by framecalc using hm6)
        exact hFailFull stC arC _ m6 hPS06 (by framecalc using hm6')
      · exact absurd rfl hbadC
  · subst h0Q; fbranch _hokQ hbadQ
    · wp_unfold
      exact hFailFull st ar4 _ m5
        ⟨hst, PoolState.Extends.refl st, har4, ArenaState.Extends.trans hExt03 hExt4⟩
        (by framecalc using hm5)
    · exact absurd rfl hbadQ

/-! ## 3. `ca_mat_charpoly` Faddeev-LeVerrier Loop Helper -/

private theorem caMatCharpoly_fl_add_pre {L : CaCtxLayout} {ctx p q : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {tailCs : List CaElemRef} {F : Mem 64 → Prop} {m : Mem 64} (ht : 0 < tailCs.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e ⋆ CaFullArrayAt st q tailCs ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaBinPre L st cs p p q e (tailCs[0]'ht) (CaFullArrayAt st q tailCs ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun mR hR => by
        have h := caFullArrayAt_getElem_reads (i := 0) ht (m := mR) (R := F) (by framecalc using hR)
        simpa only [Nat.mul_zero, BitVec.add_zero] using h)⟩

private theorem caMatCharpoly_fl_diag_repack {stD stA : PoolState}
    {mCurP eCurP q matPtr : BitVec 64}
    {n idx : Nat} {dEs tailCs es : List CaElemRef} {sumE : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64} (hExt : stD.Extends stA) (hidx : idx < dEs.length)
    (hm : (cell64 mCurP eCurP ⋆ cell64 (mCurP + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (mCurP + 16#64) (BitVec.ofNat 64 n) ⋆
      CaFullArrayAt stD eCurP (dEs.take idx) ⋆
      CaFullAt stA (eCurP + BitVec.ofNat 64 (144 * idx)) sumE ⋆
      CaFullArrayAt stD (eCurP + BitVec.ofNat 64 (144 * (idx + 1))) (dEs.drop (idx + 1)) ⋆
      CaFullArrayAt stD q tailCs ⋆ CaMatFullAt stD matPtr n n es ⋆ F) m) :
    (CaMatRaw stA mCurP eCurP n n (dEs.set idx sumE) ⋆
      CaFullArrayAt stA q tailCs ⋆ CaMatFullAt stA matPtr n n es ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullArrayAt stA eCurP (dEs.take idx))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt stD eCurP (dEs.take idx) ⋆ _) m)
  have h2 := sep_mono (P' := CaFullArrayAt stA
      (eCurP + BitVec.ofNat 64 (144 * (idx + 1))) (dEs.drop (idx + 1)))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h1 : (CaFullArrayAt stD
      (eCurP + BitVec.ofNat 64 (144 * (idx + 1))) (dEs.drop (idx + 1)) ⋆ _) m)
  have h3 := sep_mono (P' := CaFullArrayAt stA q tailCs)
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h2 : (CaFullArrayAt stD q tailCs ⋆ _) m)
  have h4 := sep_mono (P' := CaMatFullAt stA matPtr n n es)
    (fun _ h => CaMatFullAt.mono hExt h)
    (by framecalc using h3 : (CaMatFullAt stD matPtr n n es ⋆ _) m)
  obtain ⟨mArr, mO, hu, hd, hArr, hO⟩ := sep_iff.mp
    (by framecalc using h4 :
      ((CaFullArrayAt stA eCurP (dEs.take idx) ⋆
        CaFullAt stA (eCurP + BitVec.ofNat 64 (144 * idx)) sumE ⋆
        CaFullArrayAt stA (eCurP + BitVec.ofNat 64 (144 * (idx + 1))) (dEs.drop (idx + 1))) ⋆ _) m)
  have hTot := sep_iff.mpr ⟨mArr, mO, hu, hd, caFullArrayAt_set hidx sumE hArr, hO⟩
  obtain ⟨mMR, mOR, huR, hdR, hMR, hOR⟩ := sep_iff.mp
    (by framecalc using hTot :
      ((cell64 mCurP eCurP ⋆ cell64 (mCurP + 8#64) (BitVec.ofNat 64 n) ⋆
        cell64 (mCurP + 16#64) (BitVec.ofNat 64 n) ⋆
        CaFullArrayAt stA eCurP (dEs.set idx sumE)) ⋆ _) m)
  have hTotR := sep_iff.mpr ⟨mMR, mOR, huR, hdR,
    (by unfold CaMatRaw; exact hMR : CaMatRaw stA mCurP eCurP n n (dEs.set idx sumE) mMR), hOR⟩
  framecalc using hTotR

private theorem caMatCharpoly_slot_full_ne {st : PoolState} {p q : BitVec 64} {n : Nat}
    {es : List CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaMatFullSlot p n n ⋆ CaMatFullAt st q n n es ⋆ F) m) : p ≠ q := by
  obtain ⟨_, _, _, hm1⟩ :=
    caMatFullSlot_to_raw (by framecalc using hm : (CaMatFullSlot p n n ⋆ _) m)
  obtain ⟨_, _, _, _, hm2⟩ :=
    caMatFullAt_to_raw (by framecalc using hm1 : (CaMatFullAt st q n n es ⋆ _) m)
  unfold CaMatRaw at hm2
  exact cell64_ptr_ne (m := m) (by framecalc using hm2 : (cell64 p _ ⋆ cell64 q _ ⋆ _) m)

private theorem caMatCharpoly_unary_self {L : CaCtxLayout} {ctx p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs p p e F) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e ⋆ F)) m)
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hB
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
    unfold CaUnaryPre; simp only [↓reduceIte]
    exact sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, ⟨fun h => absurd rfl h, by framecalc using h2⟩⟩⟩

private theorem caMatCharpoly_unary_dst {L : CaCtxLayout} {ctx dst src : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st src e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst src e (CaFullAt st src e ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot dst ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun mR hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caMatCharpoly_fl_k_repack {stD stM stT stN stV : PoolState}
    {tr mNxtP mCurP matPtr cR : BitVec 64} {n k : Nat} {negE ckE : CaElemRef}
    {nxtEs dEs es tailCs : List CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hk : k ≤ n) (hNV : stN.Extends stV) (hTV : stT.Extends stV) (hMV : stM.Extends stV)
    (hDV : stD.Extends stV)
    (hm : (CaFullAt stN tr negE ⋆ CaMatFullAt stT mNxtP n n nxtEs ⋆
      CaMatFullAt stM mCurP n n dEs ⋆ CaMatFullAt stM matPtr n n es ⋆
      CaFullAt stV (cR + BitVec.ofNat 64 (144 * (n - k))) ckE ⋆
      CaFullArrayAt stD (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆ F) m) :
    (CaFullSlot tr ⋆ CaMatFullAt stV mNxtP n n nxtEs ⋆ CaMatFullSlot mCurP n n ⋆
      CaMatFullAt stV matPtr n n es ⋆
      CaFullArrayAt stV (cR + BitVec.ofNat 64 (144 * (n + 1 - (k + 1))))
        (ckE :: tailCs) ⋆ F) m := by
  have _ := hNV
  have h1 := sep_mono (P' := CaFullSlot tr) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm : (CaFullAt stN tr negE ⋆ _) m)
  have h2 := sep_mono (P' := CaMatFullAt stV mNxtP n n nxtEs)
    (fun _ h => CaMatFullAt.mono hTV h)
    (by framecalc using h1 : (CaMatFullAt stT mNxtP n n nxtEs ⋆ _) m)
  have h3 := sep_mono (P' := CaMatFullSlot mCurP n n) (fun _ h => caMatFullAt_to_slot h)
    (by framecalc using h2 : (CaMatFullAt stM mCurP n n dEs ⋆ _) m)
  have h4 := sep_mono (P' := CaMatFullAt stV matPtr n n es)
    (fun _ h => CaMatFullAt.mono hMV h)
    (by framecalc using h3 : (CaMatFullAt stM matPtr n n es ⋆ _) m)
  have h5 := sep_mono (P' := CaFullArrayAt stV (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs)
    (fun _ h => CaFullArrayAt.mono hDV h)
    (by framecalc using h4 :
      (CaFullArrayAt stD (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆ _) m)
  rw [show n + 1 - (k + 1) = n - k by omega]
  simp only [CaFullArrayAt, bv64_mul_144_succ, show n - k + 1 = n + 1 - k by omega]
  framecalc using h5

private theorem caMatCharpoly_fl_loop (Γ : Env)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    (hMMul : Γ.Has "ca_mat_mul" caMatMulFullSpec)
    (hMTrace : Γ.Has "ca_mat_trace" caMatTraceFullSpec)
    {L : CaCtxLayout} {ctx cpPtr matPtr cR mCur mNxt tr : BitVec 64}
    {st stN : PoolState} {ar arN : ArenaState} {cs csN : CaCtxState}
    {n allocR : Nat} {csOld es : List CaElemRef} {negTr : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {mN2 : Mem 64}
    (hcsWf : cs.Wf L) (hn : n < 2 ^ 16) (hnPos : 1 ≤ n)
    (_hleR : csOld.length ≤ allocR) (hn1Le : n + 1 ≤ allocR) (hltR : allocR < 2 ^ 24)
    (hNotRat : caListAllRat es = false) (hwfEs : ∀ e ∈ es, CaElemWf cs e)
    (hscEs : ∀ e ∈ es, caFieldScale cs (caElemFieldIdx e) = 1)
    (hStep0N : CaStep st stN ar arN cs csN) (hwfNeg : CaElemWf csN negTr)
    (hscNegTr : caFieldScale csN (caElemFieldIdx negTr) = 1)
    (hmN2' : (CaCtxFullAt L ctx stN arN csN ⋆ CaFullSlot tr ⋆
      CaFullArrayAt stN (cR + BitVec.ofNat 64 (144 * (n - 1))) [negTr, .rat 1] ⋆
      cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
      cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR (n - 1) ⋆
      CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
      CaMatFullAt stN mCur n n es ⋆ CaMatFullSlot mNxt n n ⋆
      CaMatFullAt stN matPtr n n es ⋆ R) mN2)
    (hMkCpSlot : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ cell64 cpPtr cR ⋆
       cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
       cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR allocR ⋆
       CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (cpCs : List CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → cpCs.length = n + 1 → (∀ c ∈ cpCs, CaElemWf cs' c) →
        (caListAllRat es = true → ∀ z : CComplex,
          evalCaPolyD cs'.toRef cpCs z = evalQPolyC (charpoly (caMatAsFmpq n n es)) z) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaPolyFullAt st' cpPtr cpCs ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaPolySlot cpPtr ⋆
         CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64]]) (fun Js => Blocks.cons (fun p43 =>
      .let_
        { code := .cmp .ule i64 .bool rfl, args :=
          (Arg.var p43.2.2.2.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p44 =>
      .jnz (Arg.var p44.1)
        (.group (sig := [[i64]]) (fun Js1 => Blocks.cons (fun p45 =>
          .let_
            { code := .cmp .ult i64 .bool rfl, args :=
              (Arg.var p45.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p46 =>
          .jnz (Arg.var p46.1)
            (.load i64 (Arg.var p43.1) fun ld8 =>
             .let_
               { code := .mul i64, args := (Arg.var p45.1, Arg.var (BitVec.ofNat 64 n), ()) }
                 fun p47 =>
             .let_ { code := .add i64, args := (Arg.var p47.1, Arg.var p45.1, ()) } fun p48 =>
             .let_ { code := .mul i64, args := (Arg.var p48.1, Arg.imm 144, ()) } fun p49 =>
             .let_ { code := .add i64, args := (Arg.var ld8, Arg.var p49.1, ()) } fun p50 =>
             .load i64 (Arg.var p43.1) fun ld9 =>
             .let_
               { code := .mul i64, args := (Arg.var p45.1, Arg.var (BitVec.ofNat 64 n), ()) }
                 fun p51 =>
             .let_ { code := .add i64, args := (Arg.var p51.1, Arg.var p45.1, ()) } fun p52 =>
             .let_ { code := .mul i64, args := (Arg.var p52.1, Arg.imm 144, ()) } fun p53 =>
             .let_ { code := .add i64, args := (Arg.var ld9, Arg.var p53.1, ()) } fun p54 =>
             .load i64 (Arg.var cpPtr) fun ld10 =>
             .let_
               { code := .sub i64, args := (Arg.var (BitVec.ofNat 64 n), Arg.var p43.2.2.2.1, ()) }
                 fun p55 =>
             .let_ { code := .add i64, args := (Arg.var p55.1, Arg.imm 1, ()) } fun p56 =>
             .let_ { code := .mul i64, args := (Arg.var p56.1, Arg.imm 144, ()) } fun p57 =>
             .let_ { code := .add i64, args := (Arg.var ld10, Arg.var p57.1, ()) } fun p58 =>
             .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
               (Arg.var ctx, Arg.var p50.1, Arg.var p54.1, Arg.var p58.1, ()) fun p =>
             .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
             .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
               (.let_ { code := .add i64, args := (Arg.var p45.1, Arg.imm 1, ()) } fun p =>
                .jump Js1.1 (Arg.var p.1, ())))
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mat_mul"
              (Arg.var ctx, Arg.var p43.2.1, Arg.var matPtr, Arg.var p43.1, ()) fun p47 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var p47.1, Arg.imm 0, ()) } fun p48 =>
             .jnz (Arg.var p48.1) (.ret (Arg.imm 0, ()))
             (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_mat_trace"
               (Arg.var ctx, Arg.var tr, Arg.var p43.2.1, ()) fun p49 =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var p49.1, Arg.imm 0, ()) }
                  fun p50 =>
              .jnz (Arg.var p50.1) (.ret (Arg.imm 0, ()))
              (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_neg"
                (Arg.var ctx, Arg.var tr, Arg.var tr, ()) fun p51 =>
               .let_
                 { code := .cmp .eq i64 .bool rfl, args := (Arg.var p51.1, Arg.imm 0, ()) }
                   fun p52 =>
               .jnz (Arg.var p52.1) (.ret (Arg.imm 0, ()))
               (.load i64 (Arg.var cpPtr) fun ld8 =>
                .let_
                  { code := .sub i64, args :=
                    (Arg.var (BitVec.ofNat 64 n), Arg.var p43.2.2.2.1, ()) } fun p53 =>
                .let_ { code := .mul i64, args := (Arg.var p53.1, Arg.imm 144, ()) } fun p54 =>
                .let_ { code := .add i64, args := (Arg.var ld8, Arg.var p54.1, ()) } fun p55 =>
                .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div_si"
                  (Arg.var ctx, Arg.var p55.1, Arg.var tr, Arg.var p43.2.2.2.1, ()) fun p =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) } fun p =>
                .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                  (.let_ { code := .add i64, args := (Arg.var p43.2.2.2.1, Arg.imm 1, ()) } fun p =>
                   .jump Js.1
                     (Arg.var p43.2.1, Arg.var p43.1, Arg.var p45.1, Arg.var p.1, ())))))))
                       Blocks.nil)
          fun Js1 => .jump Js1.1 (Arg.imm 0, ()))
        (.let_ { code := .add i64, args := (Arg.var (BitVec.ofNat 64 n), Arg.imm 1, ()) } fun p45 =>
         .let_ { code := .add i64, args := (Arg.var cpPtr, Arg.imm 8, ()) } fun p =>
         .store (Arg.var p45.1) (Arg.var p.1) (.ret (Arg.imm 1, ())))) Blocks.nil)
      fun Js =>
        .jump Js.1
          (Arg.var mCur, Arg.var mNxt, Arg.var (BitVec.ofNat 64 (n * n)), Arg.imm 2, ())) mN2 := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn1Bv : BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := bv64_ofNat_add_one (by omega)
  let InvK : BitVec 64 × BitVec 64 × BitVec 64 × Nat × PoolState × ArenaState ×
      CaCtxState × List CaElemRef × List CaElemRef → Prop :=
    fun ⟨_, _, _, k, stK, arK, csK, curEs, tailCs⟩ =>
      2 ≤ k ∧ k ≤ n + 1 ∧ tailCs.length = k ∧ CaStep st stK ar arK cs csK ∧
      (∀ e ∈ curEs, CaElemWf csK e ∧ caFieldScale csK (caElemFieldIdx e) = 1) ∧
      (∀ c ∈ tailCs, CaElemWf csK c ∧ caFieldScale csK (caElemFieldIdx c) = 1)
  let MemK : BitVec 64 × BitVec 64 × BitVec 64 × Nat × PoolState × ArenaState ×
      CaCtxState × List CaElemRef × List CaElemRef → Mem 64 → Prop :=
    fun ⟨mCurP, mNxtP, _, k, stK, arK, csK, curEs, tailCs⟩ =>
      CaCtxFullAt L ctx stK arK csK ⋆ CaFullSlot tr ⋆
      cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
      cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
      CaFullSlotsAt cR (n + 1 - k) ⋆
      CaFullArrayAt stK (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆
      CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
      CaMatFullAt stK mCurP n n curEs ⋆ CaMatFullSlot mNxtP n n ⋆
      CaMatFullAt stK matPtr n n es ⋆ R
  refine wp_while_record
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × PoolState × ArenaState ×
      CaCtxState × List CaElemRef × List CaElemRef)
    (proj := fun s => (s.1, s.2.1, s.2.2.1, BitVec.ofNat 64 s.2.2.2.1, ()))
    (μ := fun s => n + 1 - s.2.2.2.1) InvK MemK emp
    (fun Jk hJk => by
      wp_unfold
      refine hJk (mCur, mNxt, BitVec.ofNat 64 (n * n), 2, stN, arN, csN, es, [negTr, .rat 1]) mN2
        ⟨Nat.le_refl 2, by omega, rfl, hStep0N,
         fun e he => ⟨caElemWf_mono_ctx hStep0N.2.2.2.2.1 (hwfEs e he), by
           rw [caFieldScale_elem_mono hcsWf hStep0N.2.2.2.2.1 (hwfEs e he)]; exact hscEs e he⟩,
         fun c hc => by
           have hcsNWf : csN.Wf L := (caCtxFullAt_unpack
             (by framecalc using hmN2' : (CaCtxFullAt L ctx stN arN csN ⋆ _) mN2)).1
           simp at hc; rcases hc with rfl | rfl
           · exact ⟨hwfNeg, hscNegTr⟩
           · exact ⟨trivial, caFieldScale_zero hcsNWf⟩⟩ ?_
      dsimp only [MemK]; rw [show n + 1 - 2 = n - 1 by omega]; framecalc using hmN2')
    (fun Jk ⟨mCurP, mNxtP, _, k, stK, arK, csK, curEs, tailCs⟩ mlK
      ⟨hkGe2, hkLe, htailLen, hStepK, hwfCur, hwfTail⟩ hmlK ihK => ?_)
  have hkNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcsKWf : csK.Wf L := (caCtxFullAt_unpack
    (by dsimp only [MemK] at hmlK; framecalc using hmlK :
      (CaCtxFullAt L ctx stK arK csK ⋆ _) mlK)).1
  simp only [Blocks.get]; wp_unfold; fbranch hkLeN hkGtN
  · have hkLeNat : k ≤ n := by rw [hkNat, hnNat] at hkLeN; exact hkLeN
    dsimp only [MemK] at hmlK
    obtain ⟨eCurP, hcurLen, _, _, hRawCur⟩ := caMatFullAt_to_raw
      (by framecalc using hmlK : (CaMatFullAt stK mCurP n n curEs ⋆ _) mlK)
    let InvD : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
      fun ⟨ii, stD, arD, csD, dEs⟩ =>
        ii ≤ n ∧ dEs.length = n * n ∧ CaStep st stD ar arD cs csD ∧ csK.Extends csD ∧
        (∀ e ∈ dEs, CaElemWf csD e ∧ caFieldScale csD (caElemFieldIdx e) = 1)
    let MemD : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
      fun ⟨_, stD, arD, csD, dEs⟩ =>
        CaCtxFullAt L ctx stD arD csD ⋆ CaFullSlot tr ⋆
        cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
        cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
        CaFullSlotsAt cR (n + 1 - k) ⋆
        CaFullArrayAt stD (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆
        CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
        CaMatRaw stD mCurP eCurP n n dEs ⋆ CaMatFullSlot mNxtP n n ⋆
        CaMatFullAt stD matPtr n n es ⋆ R
    refine wp_while_record
      (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1)
      InvD MemD emp
      (fun Jd hJd => by
        wp_unfold
        exact hJd (0, stK, arK, csK, curEs) mlK
          ⟨Nat.zero_le _, hcurLen, hStepK, CaCtxState.Extends.refl csK, hwfCur⟩
          (by dsimp only [MemD]; framecalc using hRawCur))
      (fun Jd ⟨ii, stD, arD, csD, dEs⟩ mlD ⟨hiiLe, hdLen, hStepD, hcsKD, hwfD⟩ hmlD ihD => ?_)
    have hiiNat : (BitVec.ofNat 64 ii).toNat = ii := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcsDWf : csD.Wf L := (caCtxFullAt_unpack
      (by dsimp only [MemD] at hmlD; framecalc using hmlD :
        (CaCtxFullAt L ctx stD arD csD ⋆ _) mlD)).1
    have hFailTail : ∀ (stF : PoolState) (arF : ArenaState) (csF : CaCtxState) (stT stM : PoolState)
        (P : Mem 64 → Prop) (mF : Mem 64), CaStep st stF ar arF cs csF → stM.Extends stF →
        (CaCtxFullAt L ctx stF arF csF ⋆ P ⋆ cell64 cpPtr cR ⋆
         cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
         cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
         CaFullSlotsAt cR (n + 1 - k) ⋆
         CaFullArrayAt stT (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆
         CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
         CaMatFullAt stM matPtr n n es ⋆ R) mF → Q (0#64, ()) mF :=
      fun stF arF csF stT stM P mF hStF hExtMF hmF => by
        have h1 :=
          sep_mono (P' := CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs.length)
          (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
          (by framecalc using hmF :
            (CaFullArrayAt stT (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆ _) mF)
        have h2 := sep_mono (P' := CaMatFullAt stF matPtr n n es)
          (fun _ h => CaMatFullAt.mono hExtMF h)
          (by framecalc using h1 : (CaMatFullAt stM matPtr n n es ⋆ _) mF)
        rw [htailLen] at h2
        have hSlAll : (CaFullSlotsAt cR allocR ⋆ (CaCtxFullAt L ctx stF arF csF ⋆ P ⋆
            cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
            cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
            CaMatFullAt stF matPtr n n es ⋆ R)) mF := by
          rw [show allocR = (n + 1 - k) + (k + (allocR - (n + 1))) by omega,
            caFullSlotsAt_add_eq (a := n + 1 - k), caFullSlotsAt_add_eq (a := k),
            bv64_mul_144_add, show n + 1 - k + k = n + 1 by omega]
          framecalc using h2
        exact hMkCpSlot stF arF csF P mF hStF (by framecalc using hSlAll)
    simp only [Blocks.get]; wp_unfold; fbranch hiiLt hiiGe
    · have hiiLtN : ii < n := by rw [hiiNat, hnNat] at hiiLt; exact hiiLt
      have hdiagLt : ii * n + ii < n * n := by
        calc ii * n + ii < ii * n + n := by omega
          _ = (ii + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hnk1Bv : BitVec.ofNat 64 n - BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (n + 1 - k) := by
        apply BitVec.eq_of_toNat_eq
        have hsub : (BitVec.ofNat 64 n - BitVec.ofNat 64 k).toNat = n - k := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnNat, hkNat]; exact hkLeNat), hnNat,
            hkNat]
        rw [BitVec.toNat_add, hsub, show (1 : BitVec 64).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      dsimp only [MemD] at hmlD
      refine ⟨eCurP, caMatRaw_load_entries _ _ _ _ _ _ (by framecalc using hmlD),
        eCurP, caMatRaw_load_entries _ _ _ _ _ _ (by framecalc using hmlD),
        cR, loadVal_cell64 (by framecalc using hmlD), ?_⟩
      rw [caTail_bv64_mul_add_nat (by omega) hn (by omega), hnk1Bv,
        show BitVec.ofNat 64 (ii * n + ii) * 144 =
          BitVec.ofNat 64 (144 * (ii * n + ii)) from bv64_mul_144_eq _,
        show BitVec.ofNat 64 (n + 1 - k) * 144 =
          BitVec.ofNat 64 (144 * (n + 1 - k)) from bv64_mul_144_eq _]
      obtain ⟨mMat0, mO0, hu0, hd0, hMat0, hO0⟩ := sep_iff.mp
        (by framecalc using hmlD : (CaMatRaw stD mCurP eCurP n n dEs ⋆ _) mlD)
      unfold CaMatRaw at hMat0
      rw [caFullArrayAt_split_elem (by omega : ii * n + ii < dEs.length)] at hMat0
      have hSpD := sep_iff.mpr ⟨mMat0, mO0, hu0, hd0, hMat0, hO0⟩
      have hAddPre := caMatCharpoly_fl_add_pre (m := mlD) (by omega : 0 < tailCs.length)
        (F := cell64 mCurP eCurP ⋆ cell64 (mCurP + 8#64) (BitVec.ofNat 64 n) ⋆
          cell64 (mCurP + 16#64) (BitVec.ofNat 64 n) ⋆
          CaFullArrayAt stD eCurP (dEs.take (ii * n + ii)) ⋆
          CaFullArrayAt stD (eCurP + BitVec.ofNat 64 (144 * (ii * n + ii + 1)))
            (dEs.drop (ii * n + ii + 1)) ⋆
          CaFullSlot tr ⋆ cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
          cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR (n + 1 - k) ⋆
          CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
          CaMatFullSlot mNxtP n n ⋆ CaMatFullAt stD matPtr n n es ⋆ R)
        (by framecalc using hSpD)
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stD, arD, csD, dEs[ii * n + ii]'(by omega), tailCs[0]'(by omega), _,
        hStepD.1, hStepD.2.2.1,
        (hwfD _ (List.getElem_mem (l := dEs) (n := ii * n + ii) (by omega))).1,
        caElemWf_mono_ctx hcsKD (hwfTail _ (List.getElem_mem (l := tailCs) (n := 0) (by omega))).1,
        hAddPre, fun rcA stA arA csA sumE mA hrcA hStepA => ?_⟩
      dsimp only; refine ⟨fun h1A hwfSum hscSum _ _ hmA => ?_, fun h0A hmA => ?_⟩
      · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
        wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        have hmA' : (MemD (ii + 1, stA, arA, csA, dEs.set (ii * n + ii) sumE) ⋆ emp) mA := by
          have hTotR := caMatCharpoly_fl_diag_repack (m := mA) hStepA.2.1
            (by omega : ii * n + ii < dEs.length) (by framecalc using hmA)
          dsimp only [MemD]; framecalc using hTotR
        refine ihD (ii + 1, stA, arA, csA, dEs.set (ii * n + ii) sumE) mA (by omega)
          ⟨by omega, by simp [hdLen], CaStep.trans hStepD hStepA,
           CaCtxState.Extends.trans hcsKD hStepA.2.2.2.2.1, fun e he => ?_⟩ hmA'
        · rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
          by_cases hjeq : j = ii * n + ii
          · subst hjeq; rw [List.getElem_set_self]
            have ht0 := hwfTail _ (List.getElem_mem (l := tailCs) (n := 0) (by omega))
            exact
              ⟨hwfSum, hscSum (hwfD _ (List.getElem_mem (l := dEs) (n := ii * n + ii) (by omega))).2
              (by rw [caFieldScale_elem_mono hcsKWf hcsKD ht0.1]; exact ht0.2)⟩
          · rw [List.getElem_set_ne (by omega)]
            have h0 := hwfD _ (List.getElem_mem (by simp at hj; omega))
            exact ⟨caElemWf_mono_ctx hStepA.2.2.2.2.1 h0.1, by
              rw [caFieldScale_elem_mono hcsDWf hStepA.2.2.2.2.1 h0.1]; exact h0.2⟩
      · subst h0A; fbranch _hokA hbadA
        · wp_unfold
          exact hFailTail stA arA csA stD stD _ mA (CaStep.trans hStepD hStepA) hStepA.2.1
            (by framecalc using hmA)
        · exact absurd rfl hbadA
    · have hiiEq : ii = n := by rw [hiiNat, hnNat] at hiiGe; omega
      subst ii; dsimp only [MemD] at hmlD
      have hCurFull := caMatRaw_to_full (m := mlD) hdLen hn hn
        (by framecalc using hmlD : (CaMatRaw stD mCurP eCurP n n dEs ⋆ _) mlD)
      have hne1 : mNxtP ≠ matPtr :=
        caMatCharpoly_slot_full_ne (m := mlD) (by framecalc using hCurFull)
      have hne2 : mNxtP ≠ mCurP :=
        caMatCharpoly_slot_full_ne (m := mlD) (by framecalc using hCurFull)
      have hne3 : matPtr ≠ mCurP := caMatFullAt_ptr_ne (m := mlD) (by framecalc using hCurFull)
      refine wp_call_spec hMMul ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stD, arD, csD, n, n, n, es, dEs, _, hStepD.1, hStepD.2.2.1,
        fun e he => caElemWf_mono_ctx hStepD.2.2.2.2.1 (hwfEs e he), fun e he => (hwfD e he).1,
        fun e he =>
          by rw [caFieldScale_elem_mono hcsWf hStepD.2.2.2.2.1 (hwfEs e he)]; exact hscEs e he,
        fun e he =>
          (hwfD e he).2, by simp only [hne1, hne2, hne3, ↓reduceIte]; framecalc using hCurFull,
        fun rcM stM arM csM nxtEs mM hrcM hStepM => ?_⟩
      dsimp only; simp only [hne1, hne2, hne3, ↓reduceIte]
      refine ⟨fun h1M hnxtLen hwfNxt _ hmM => ?_, fun h0M hmM => ?_⟩
      · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
        refine wp_call_spec hMTrace ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stM, arM, csM, n, nxtEs, _, hStepM.1, hStepM.2.2.1,
          fun e he => (hwfNxt e he).1, fun e he => (hwfNxt e he).2,
          by framecalc using hmM, fun rcT stT arT csT trE mT hrcT hStepT => ?_⟩
        dsimp only; refine ⟨fun h1T hwfTr hscTr _ hmT => ?_, fun h0T hmT => ?_⟩
        · subst h1T; fbranch hbadT _hokT; · exact absurd hbadT (by decide)
          have hNegPre := caMatCharpoly_unary_self (m := mT)
            (F := CaMatFullAt stT mNxtP n n nxtEs ⋆ CaMatFullAt stM mCurP n n dEs ⋆
              CaMatFullAt stM matPtr n n es ⋆ cell64 cpPtr cR ⋆
              cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
              cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR (n + 1 - k) ⋆
              CaFullArrayAt stD (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆
              CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆ R)
            (by framecalc using hmT)
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stT, arT, csT, trE, _, hStepT.1, hStepT.2.2.1, hwfTr, hNegPre,
            fun rcN stN arN csN negE mN3 hrcN hStepN => ?_⟩
          dsimp only; refine ⟨fun h1N hwfNegN hscNegN _ _ hmN3 => ?_, fun h0N hmN3 => ?_⟩
          · subst h1N; fbranch hbadN _hokN; · exact absurd hbadN (by decide)
            wp_unfold; refine ⟨cR, loadVal_cell64 (by framecalc using hmN3), ?_⟩
            have hnkBv : BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnNat, hkNat]; exact hkLeNat),
                hnNat, hkNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [hnkBv,
              show BitVec.ofNat 64 (n - k) * 144 =
                BitVec.ofNat 64 (144 * (n - k)) from bv64_mul_144_eq _]
            rw [show n + 1 - k = (n - k) + 1 by omega, caFullSlotsAt_add_eq (a := n - k) (b := 1)]
              at hmN3
            simp only [CaFullSlotsAt] at hmN3
            have hkInt : (BitVec.ofNat 64 k).toInt = (k : Int) := by
              rw [BitVec.toInt_eq_toNat_cond, hkNat,
                ite_eq_left_iff.mpr (fun h => absurd (by omega : 2 * k < 2 ^ 64) h)]
            have hDivPre := caMatCharpoly_unary_dst (m := mN3)
              (F := CaMatFullAt stT mNxtP n n nxtEs ⋆ CaMatFullAt stM mCurP n n dEs ⋆
                CaMatFullAt stM matPtr n n es ⋆ cell64 cpPtr cR ⋆
                cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
                cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR (n - k) ⋆
                CaFullArrayAt stD (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆
                CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆ R)
              (by framecalc using hmN3)
            refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stN, arN, csN, negE, _, hStepN.1, hStepN.2.2.1, hwfNegN,
              by rw [hkInt]; omega, hDivPre, fun rcV stV arV csV ckE mV hrcV hStepV => ?_⟩
            dsimp only; refine ⟨fun h1V hwfCk hscCk _ _ hmV => ?_, fun h0V hmV => ?_⟩
            · subst h1V; fbranch hbadV _hokV; · exact absurd hbadV (by decide)
              wp_unfold; rw [bv64_ofNat_add_one (by omega)]
              have hStepMTV :=
                CaStep.trans hStepM (CaStep.trans hStepT (CaStep.trans hStepN hStepV))
              have hStepTV := CaStep.trans hStepT (CaStep.trans hStepN hStepV)
              have hStepNV := CaStep.trans hStepN hStepV
              have hMemNext : (MemK (mNxtP, mCurP, BitVec.ofNat 64 n, k + 1, stV, arV, csV,
                  nxtEs, ckE :: tailCs) ⋆ emp) mV := by
                have h5 := caMatCharpoly_fl_k_repack (m := mV) hkLeNat hStepV.2.1
                  hStepNV.2.1 hStepTV.2.1 hStepMTV.2.1 (by framecalc using hmV)
                dsimp only [MemK]; framecalc using h5
              have hcsMV := hStepTV.2.2.2.2.1
              have hcsMVWf : csM.Wf L := (caCtxFullAt_unpack
                (by framecalc using hmM : (CaCtxFullAt L ctx stM arM csM ⋆ _) mM)).1
              refine ihK (mNxtP, mCurP, BitVec.ofNat 64 n, k + 1, stV, arV, csV,
                nxtEs, ckE :: tailCs) mV (by dsimp only; omega)
                ⟨by omega, by omega, by simp [htailLen], CaStep.trans hStepD hStepMTV,
                 fun e he => ⟨caElemWf_mono_ctx hcsMV (hwfNxt e he).1, by
                   rw [caFieldScale_elem_mono hcsMVWf hcsMV (hwfNxt e he).1]; exact
                     (hwfNxt e he).2⟩,
                 fun c hc => by
                   simp at hc; rcases hc with rfl | hc'
                   · exact ⟨hwfCk, hscCk (hscNegN hscTr)⟩
                   · have h0 := hwfTail c hc'
                     have hExtKV := CaCtxState.Extends.trans hcsKD hStepMTV.2.2.2.2.1
                     exact ⟨caElemWf_mono_ctx hExtKV h0.1, by
                       rw [caFieldScale_elem_mono hcsKWf hExtKV h0.1]; exact h0.2⟩⟩ hMemNext
            · subst h0V; fbranch _hokV hbadV
              · wp_unfold
                have hSlnk : (CaFullSlotsAt cR (n + 1 - k) ⋆ (CaCtxFullAt L ctx stV arV csV ⋆
                    CaFullAt stN tr negE ⋆ CaMatFullAt stT mNxtP n n nxtEs ⋆
                      CaMatFullAt stM mCurP n n dEs ⋆
                    CaMatFullAt stM matPtr n n es ⋆ cell64 cpPtr cR ⋆
                    cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
                    cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
                    CaFullArrayAt stD (cR + BitVec.ofNat 64 (144 * (n + 1 - k))) tailCs ⋆
                    CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
                      R)) mV := by
                  rw [show n + 1 - k = (n - k) + 1 by
                      omega, caFullSlotsAt_add_eq (a := n - k) (b := 1)]
                  simp only [CaFullSlotsAt]; framecalc using hmV
                exact hFailTail stV arV csV stD stM _ mV
                  (CaStep.trans hStepD
                    (CaStep.trans hStepM (CaStep.trans hStepT (CaStep.trans hStepN hStepV))))
                  (PoolState.Extends.trans hStepT.2.1
                    (PoolState.Extends.trans hStepN.2.1 hStepV.2.1))
                  (by framecalc using hSlnk)
              · exact absurd rfl hbadV
          · subst h0N; fbranch _hokN hbadN
            · wp_unfold
              exact hFailTail stN arN csN stD stM _ mN3
                (CaStep.trans hStepD (CaStep.trans hStepM (CaStep.trans hStepT hStepN)))
                (PoolState.Extends.trans hStepT.2.1 hStepN.2.1) (by framecalc using hmN3)
            · exact absurd rfl hbadN
        · subst h0T; fbranch _hokT hbadT
          · wp_unfold
            exact hFailTail stT arT csT stD stM _ mT
              (CaStep.trans hStepD (CaStep.trans hStepM hStepT)) hStepT.2.1 (by framecalc using hmT)
          · exact absurd rfl hbadT
      · subst h0M; fbranch _hokM hbadM
        · wp_unfold
          exact hFailTail stM arM csM stD stM _ mM (CaStep.trans hStepD hStepM)
            (PoolState.Extends.refl stM) (by framecalc using hmM)
        · exact absurd rfl hbadM
  · have hkEq : k = n + 1 := by rw [hkNat, hnNat] at hkGtN; omega
    dsimp only [MemK] at hmlK
    rw [hkEq, Nat.sub_self, Nat.mul_zero, BitVec.add_zero] at hmlK
    simp only [CaFullSlotsAt] at hmlK
    rw [hkEq] at htailLen
    obtain ⟨hstL, hm'⟩ := store_cell64 (m := mlK) (BitVec.ofNat 64 (n + 1))
      (by framecalc using hmlK : (cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆ _) mlK)
    rw [hn1Bv, show (8 : BitVec 64) = 8#64 from rfl]
    refine ⟨hstL, ?_⟩
    let m' := storeMem mlK i64 (cpPtr + 8#64) (BitVec.ofNat 64 (n + 1))
    have hm'0 : (cell64 (cpPtr + 8#64) (BitVec.ofNat 64 (n + 1)) ⋆ _) m' := hm'
    obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
      (by framecalc using hm'0 :
        ((cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 (n + 1)) ⋆
          cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆
          CaFullArrayAt stK cR tailCs ⋆
          CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1))) ⋆ _) m')
    have hPF : CaPolyFullAt stK cpPtr tailCs mP :=
      ⟨cR, allocR, by omega, hltR, by rw [htailLen]; exact hP⟩
    have hTot := sep_iff.mpr ⟨mP, mO, hu, hd, hPF, hO⟩
    obtain ⟨arRet, harRet, hExtRet, hmRet⟩ := caCtxFullAt_retire_any (m := m')
      (P := CaFullSlot tr ⋆ CaMatFullAt stK mCurP n n curEs ⋆ CaMatFullSlot mNxtP n n)
      hStepK.2.2.1 (by framecalc using hTot)
    exact (hQ 1#64 stK arRet csK tailCs m' (Or.inr rfl)
      (CaStep.trans hStepK (CaStep.of_arena hStepK.1 harRet hExtRet))).1 rfl
      htailLen (fun c hc => (hwfTail c hc).1) (fun h => by rw [hNotRat] at h; cases h)
      (by framecalc using hmRet)

/-! ## 4. `ca_mat_charpoly_wp` (Fn 106) -/

theorem ca_mat_charpoly_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hQChar : Γ.Has "fmpq_mat_charpoly" fmpqMatCharpolyCtxSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    (hPFit : Γ.Has "ca_poly_fit_length" caPolyFitLengthFullSpec)
    (hPOne : Γ.Has "ca_poly_one" caPolyOneFullSpec)
    (hMSet : Γ.Has "ca_mat_set" caMatSetFullSpec)
    (hMMul : Γ.Has "ca_mat_mul" caMatMulFullSpec)
    (hMTrace : Γ.Has "ca_mat_trace" caMatTraceFullSpec)
    (hIsFmpq : Γ.Has "ca_mat_is_fmpq" caMatIsFmpqFullSpec)
    (hToQ : Γ.Has "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec) :
    ∀ xs m Q X, caMatCharpolyFullSpec xs m Q X → Func.wp Γ ca_mat_charpoly.body xs m Q X := by
  rintro ⟨ctx, cpPtr, matPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, n, csOld, es, R, hst, har, hwfOld, hwfEs, hscEs, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨ePtr, hlen, hn, _, hmRaw⟩ := caMatFullAt_to_raw
    (by framecalc using hm : (CaMatFullAt st matPtr n n es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st cpPtr csOld ⋆ R)) m)
  have hnnLt : n * n < 2 ^ 32 := caTail_nat_mul_lt_pow32 hn hn
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnnNat : (BitVec.ofNat 64 (n * n)).toNat = n * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_mat_charpoly, ca_mat_charpoly_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
    BitVec.ofNat 64 n, caMatRaw_load_c _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hbad _hok; · exact absurd rfl hbad
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hn0 hnNz
  · have hnEq0 : n = 0 := by have := congrArg BitVec.toNat hn0; rwa [hnNat] at this
    subst n
    have hMat0 := caMatRaw_to_full (m := m) hlen hn hn hmRaw
    refine wp_call_spec hPOne ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, csOld, CaMatFullAt st matPtr 0 0 es ⋆ R, hst, har, hwfOld,
      by framecalc using hMat0, fun rc1 ar1 m1 hrc1 har1 hExt1 => ?_⟩
    dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; wp_unfold
      refine (hQ 1#64 st ar1 cs [.rat 1] m1 (Or.inr rfl) (CaStep.of_arena hst har1 hExt1)).1 rfl
        rfl (fun c hc => by simp at hc; subst hc; trivial) (fun _ z => ?_) (by framecalc using hm1)
      have hcp0 : charpoly (caMatAsFmpq 0 0 es) = [1] := rfl
      rw [hcp0]; exact evalCaPolyD_map_rat cs.toRef [1] z
    · subst h0; wp_unfold
      have hS := sep_mono (P' := CaPolySlot cpPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
        (by framecalc using hm1 : (CaPolyFullAt st cpPtr csOld ⋆ _) m1)
      exact (hQ 0#64 st ar1 cs [] m1 (Or.inl rfl) (CaStep.of_arena hst har1 hExt1)).2 rfl
        (by framecalc using hS)
  · have hnPos : 1 ≤ n := by
      cases h : n with
      | zero => exact absurd (by rw [h]; rfl) hnNz
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hMatM : (CaMatFullAt st matPtr n n es ⋆
        (CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st cpPtr csOld ⋆ R)) m :=
      caMatRaw_to_full (m := m) hlen hn hn hmRaw
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hMatM),
      L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hMatM),
      L.polyPtr, caCtxFullAt_load_poly (by framecalc using hMatM),
      L.poolPtr, caCtxFullAt_load_pool (by framecalc using hMatM), ?_⟩
    refine wp_call_spec hIsFmpq ?_; dsimp only [vals, Arg.val]
    refine ⟨st, n, n, es, CaCtxFullAt L ctx st ar cs ⋆ CaPolyFullAt st cpPtr csOld ⋆ R,
      hst, fun e he => by
        have h := caTail_elemWf_to_isFmpq_bound hcsWf e (hwfEs e he)
        cases e <;> exact h, hMatM, ?_⟩
    dsimp only; wp_unfold; fbranch hFmpqNz hFmpq0
    · have hAllRat : caListAllRat es = true := by
        cases h : caListAllRat es with
        | true => rfl
        | false => rw [h] at hFmpqNz; exact absurd rfl hFmpqNz
      exact caMatCharpoly_fast Γ hAlloc hBrNorm hQChar hSetQ hPFit hToQ
        hst har hn hlen hwfOld hAllRat hMatM hQ
    · have hNotRat : caListAllRat es = false := by
        cases h : caListAllRat es with
        | false => rfl
        | true => rw [h] at hFmpq0; exact absurd hFmpq0 (by decide)
      have hn1Bv : BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := bv64_ofNat_add_one (by omega)
      have hn1Nat : (BitVec.ofNat 64 (n + 1)).toNat = n + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hn1Bv]
      refine wp_call_spec hPFit ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar, cs, csOld, CaMatFullAt st matPtr n n es ⋆ R, hst, har, hwfOld,
        by framecalc using hMatM, fun rcF arF m1 hrcF harF hExtF => ?_⟩
      dsimp only; refine ⟨fun h1F ⟨cR, allocR, hleR, hn1Le, hltR, hm1⟩ => ?_, fun h0F hm1 => ?_⟩
      · subst h1F; fbranch hbadF _hokF; · exact absurd hbadF (by decide)
        rw [hn1Nat] at hn1Le
        have hRawR : (CaPolyRaw st cpPtr cR csOld.length allocR csOld ⋆
            (CaCtxFullAt L ctx st arF cs ⋆ CaMatFullAt st matPtr n n es ⋆ R)) m1 := by
          unfold CaPolyRaw; framecalc using hm1
        have hSlR := caPolyRaw_to_slots hleR hRawR
        have hMkCpSlot : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
            (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
            (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ cell64 cpPtr cR ⋆
             cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
             cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR allocR ⋆
             CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m' :=
          fun st' ar' cs' P m' hSt' hm' => by
            obtain ⟨mP, mO, hu, hd, hP, hO⟩ := sep_iff.mp
              (by framecalc using hm' :
                ((cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
                  cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR allocR) ⋆
                    _) m')
            have hSl : CaPolySlot cpPtr mP := ⟨cR, csOld.length, allocR, hleR, hltR, hP⟩
            have ht := sep_iff.mpr ⟨mP, mO, hu, hd, hSl, hO⟩
            obtain ⟨arR, harR, hExtR, hmR⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
              (by framecalc using ht)
            exact (hQ 0#64 st' arR cs' [] m' (Or.inl rfl)
              (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harR hExtR))).2 rfl
                (by framecalc using hmR)
        wp_unfold
        rw [caTail_bv64_mul_nat hn hn]
        have halE : ((if (BitVec.ofNat 64 (144 * (n * n))).toNat = 0 then 8
            else (BitVec.ofNat 64 (144 * (n * n))).toNat) + 7) / 8 * 8 = 144 * (n * n) := by
          have hpos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
        refine wp_ca_arena_alloc_opt (al := 24) hAlloc harF rfl 24#64 rfl (by decide)
          (by framecalc using hSlR) (fun mCur ar1 m2 har1 hExt1 hm2 => ?_)
        refine wp_ca_arena_alloc_opt (al := 24) hAlloc har1 rfl 24#64 rfl (by decide)
          (by framecalc using hm2) (fun mNxt ar2 m3 har2 hExt2 hm3 => ?_)
        wp_unfold
        rw [show BitVec.ofNat 64 (n * n) * 144 =
          BitVec.ofNat 64 (144 * (n * n)) from bv64_mul_144_eq _]
        refine wp_ca_arena_alloc_opt (al := 144 * (n * n)) hAlloc har2 rfl
          (BitVec.ofNat 64 (144 * (n * n))) rfl halE
          (by framecalc using hm3) (fun eCur ar3 m4 har3 hExt3 hm4 => ?_)
        wp_unfold
        rw [show BitVec.ofNat 64 (n * n) * 144 =
          BitVec.ofNat 64 (144 * (n * n)) from bv64_mul_144_eq _]
        refine wp_ca_arena_alloc_opt (al := 144 * (n * n)) hAlloc har3 rfl
          (BitVec.ofNat 64 (144 * (n * n))) rfl halE
          (by framecalc using hm4) (fun eNxt ar4 m5 har4 hExt4 hm5 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
          (by framecalc using hm5) (fun tr ar5 m6 har5 hExt5 hm6 => ?_)
        have hExt06 := ArenaState.Extends.trans hExtF (ArenaState.Extends.trans hExt1
          (ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3
            (ArenaState.Extends.trans hExt4 hExt5))))
        have hFailAlloc : Q (0#64, ()) m6 :=
          hMkCpSlot st ar5 cs _ m6 (CaStep.of_arena hst har5 hExt06) (by framecalc using hm6)
        fbranch hmc0 hmcNz; · exact hFailAlloc
        fbranch hmn0 hmnNz; · exact hFailAlloc
        fbranch hec0 hecNz; · exact hFailAlloc
        fbranch hen0 henNz; · exact hFailAlloc
        fbranch htr0 htrNz; · exact hFailAlloc
        simp only [show mCur ≠ 0#64 from hmcNz, show mNxt ≠ 0#64 from hmnNz,
          show eCur ≠ 0#64 from hecNz, show eNxt ≠ 0#64 from henNz,
          show tr ≠ 0#64 from htrNz, ↓reduceIte] at hm6
        have hTrSl := sep_mono (P' := CaFullSlot tr) (fun _ h => caHdrSlot_to_caFullSlot h)
          (by framecalc using hm6 : (region tr 144 ⋆ _) m6)
        let InvI : Nat → Prop := fun i => i ≤ n * n
        let MemI : Nat → Mem 64 → Prop := fun i =>
          CaCtxFullAt L ctx st ar5 cs ⋆ region mCur 24 ⋆ region mNxt 24 ⋆
          CaFullSlotsAt eCur i ⋆ region (eCur + BitVec.ofNat 64 (144 * i)) (144 * (n * n - i)) ⋆
          CaFullSlotsAt eNxt i ⋆ region (eNxt + BitVec.ofNat 64 (144 * i)) (144 * (n * n - i)) ⋆
          CaFullSlot tr ⋆ cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
          cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR allocR ⋆
          CaMatFullAt st matPtr n n es ⋆ R
        refine wp_while_record (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
          (μ := fun i => n * n - i) InvI MemI emp
          (fun Ji hJi => by
            wp_unfold; refine hJi 0 m6 (Nat.zero_le _) ?_
            dsimp only [MemI]; simp only
                                 [CaFullSlotsAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
            framecalc using hTrSl)
          (fun Ji i mlI hiLe hmlI ihI => ?_)
        have hiNat : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
        · have hiLtN : i < n * n := by rw [hiNat, hnnNat] at hiLt; exact hiLt
          rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
          dsimp only [MemI] at hmlI
          rw [show 144 * (n * n - i) = 144 + 144 * (n * n - (i + 1)) by omega,
            region_split (by omega), bv64_mul_144_succ,
            region_split (by omega), bv64_mul_144_succ] at hmlI
          refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
          refine ⟨st, _, hst, by unfold CaHdrSlot; framecalc using hmlI, fun mA hmA => ?_⟩
          dsimp only; wp_unfold
          rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
          refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
          refine ⟨st, _, hst, by unfold CaHdrSlot; framecalc using hmA, fun mB hmB => ?_⟩
          dsimp only; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          have h1 := sep_mono (P' := CaFullSlot (eCur + BitVec.ofNat 64 (144 * i)))
            (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
            (by framecalc using hmB : (CaInitAt st (eCur + BitVec.ofNat 64 (144 * i)) ⋆ _) mB)
          have h2 := sep_mono (P' := CaFullSlot (eNxt + BitVec.ofNat 64 (144 * i)))
            (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
            (by framecalc using h1 : (CaInitAt st (eNxt + BitVec.ofNat 64 (144 * i)) ⋆ _) mB)
          refine ihI (i + 1) mB (by omega) (by omega) ?_
          dsimp only [MemI]
          rw [caFullSlotsAt_add_eq (a := i) (b := 1), caFullSlotsAt_add_eq (a := i) (b := 1)]
          simp only [CaFullSlotsAt]; framecalc using h2
        · have hiEq : i = n * n := by rw [hiNat, hnnNat] at hiGe; omega
          subst i; dsimp only [MemI] at hmlI
          simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hmlI
          obtain ⟨hokC0, hokC1, hokC2, hmC⟩ := store_region24_matSlot hn hn
            (by framecalc using hmlI : (region mCur 24 ⋆ CaFullSlotsAt eCur (n * n) ⋆ _) mlI)
          rw [show (8 : BitVec 64) = 8#64 from rfl, show (16 : BitVec 64) = 16#64 from rfl]
          refine ⟨hokC0, hokC1, hokC2, ?_⟩
          let mC :=
            storeMem (storeMem (storeMem mlI i64 mCur eCur) i64 (mCur + 8#64) (BitVec.ofNat 64 n))
            i64 (mCur + 16#64) (BitVec.ofNat 64 n)
          have hmC' : (CaMatFullSlot mCur n n ⋆ _) mC := hmC
          obtain ⟨hokN0, hokN1, hokN2, hmN⟩ := store_region24_matSlot (m := mC) hn hn
            (by framecalc using hmC' : (region mNxt 24 ⋆ CaFullSlotsAt eNxt (n * n) ⋆ _) mC)
          refine ⟨hokN0, hokN1, hokN2, ?_⟩
          let mN :=
            storeMem (storeMem (storeMem mC i64 mNxt eNxt) i64 (mNxt + 8#64) (BitVec.ofNat 64 n))
            i64 (mNxt + 16#64) (BitVec.ofNat 64 n)
          have hmN' : (CaMatFullSlot mNxt n n ⋆ _) mN := hmN
          have hneCurMat : mCur ≠ matPtr := by
            obtain ⟨_, _, _, hm1'⟩ :=
              caMatFullSlot_to_raw (by framecalc using hmN' : (CaMatFullSlot mCur n n ⋆ _) mN)
            obtain ⟨_, _, _, _, hm2'⟩ :=
              caMatFullAt_to_raw (by framecalc using hm1' : (CaMatFullAt st matPtr n n es ⋆ _) mN)
            unfold CaMatRaw at hm2'
            exact cell64_ptr_ne (m := mN)
              (by framecalc using hm2' : (cell64 mCur _ ⋆ cell64 matPtr _ ⋆ _) mN)
          refine wp_call_spec hMSet ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ar5, cs, n, n, es, _, hst, har5, hwfEs,
            by simp only [hneCurMat, ↓reduceIte]; dsimp only [mN, mC] at hmN'; framecalc using hmN',
            fun rcS arS mS hrcS harS hExtS => ?_⟩
          dsimp only; simp only [hneCurMat, ↓reduceIte]
          refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
          · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
            wp_unfold; refine ⟨cR, loadVal_cell64 (by framecalc using hmS), ?_⟩
            rw [show BitVec.ofNat 64 n * 144 = BitVec.ofNat 64 (144 * n) from bv64_mul_144_eq n]
            rw [show allocR = (n - 1) + (1 + (1 + (allocR - (n + 1)))) by omega,
              caFullSlotsAt_add_eq (a := n - 1), caFullSlotsAt_add_eq (a := 1),
              caFullSlotsAt_add_eq (a := 1), show 144 * 1 = 144 by decide,
              bv64_mul_144_succ, show n - 1 + 1 = n by omega, bv64_mul_144_succ] at hmS
            simp only [CaFullSlotsAt] at hmS
            refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st, arS, cs, _, hst, harS, by framecalc using hmS,
              fun arO mO harO hExtO hmO => ?_⟩
            dsimp only
            refine wp_call_spec hMTrace ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st, arO, cs, n, es, _, hst, harO, hwfEs, hscEs,
              by framecalc using hmO, fun rcT stT arT csT trE mT hrcT hStepT => ?_⟩
            dsimp only; refine ⟨fun h1T hwfTr hscTr _ hmT => ?_, fun h0T hmT => ?_⟩
            · subst h1T; fbranch hbadT _hokT; · exact absurd hbadT (by decide)
              wp_unfold; refine ⟨cR, loadVal_cell64 (by framecalc using hmT), ?_⟩
              rw [bv64_ofNat_sub_one hnPos (by omega),
                show BitVec.ofNat 64 (n - 1) * 144 =
                  BitVec.ofNat 64 (144 * (n - 1)) from bv64_mul_144_eq _]
              have hNegPre : (CaCtxFullAt L ctx stT arT csT ⋆
                  CaUnaryPre L stT csT (cR + BitVec.ofNat 64 (144 * (n - 1))) tr trE
                    (CaFullAt stT tr trE ⋆ CaFullAt st (cR + BitVec.ofNat 64 (144 * n)) (.rat 1) ⋆
                     cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
                     cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR (n - 1) ⋆
                     CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
                     CaMatFullAt stT mCur n n es ⋆ CaMatFullSlot mNxt n n ⋆
                     CaMatFullAt st matPtr n n es ⋆ R)) mT := by
                obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                  (by framecalc using hmT : (CaCtxFullAt L ctx stT arT csT ⋆
                    (CaFullSlot (cR + BitVec.ofNat 64 (144 * (n - 1))) ⋆ _)) mT)
                exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
                  caFullSlot_caReads_to_unaryPre (L := L) (st := stT) (cs := csT)
                    (by framecalc using hB)
                    (fun mR hR => caFullAt_to_caReads
                      (R := CaFullAt st (cR + BitVec.ofNat 64 (144 * n)) (.rat 1) ⋆
                        cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
                        cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR (n - 1) ⋆
                        CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
                        CaMatFullAt stT mCur n n es ⋆ CaMatFullSlot mNxt n n ⋆
                        CaMatFullAt st matPtr n n es ⋆ R) (by framecalc using hR))⟩
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stT, arT, csT, trE, _, hStepT.1, hStepT.2.2.1, hwfTr, hNegPre,
                fun rcN stN arN csN negTr mN2 hrcN hStepN => ?_⟩
              dsimp only; refine ⟨fun h1N hwfNeg hscNeg _ _ hmN2 => ?_, fun h0N hmN2 => ?_⟩
              · subst h1N; fbranch hbadN _hokN; · exact absurd hbadN (by decide)
                have hStep0N := CaStep.trans (CaStep.of_arena hst harO
                  (ArenaState.Extends.trans hExt06 (ArenaState.Extends.trans hExtS hExtO)))
                  (CaStep.trans hStepT hStepN)
                have hExt0N := PoolState.Extends.trans hStepT.2.1 hStepN.2.1
                have hmN2' : (CaCtxFullAt L ctx stN arN csN ⋆ CaFullSlot tr ⋆
                    CaFullArrayAt stN (cR + BitVec.ofNat 64 (144 * (n - 1))) [negTr, .rat 1] ⋆
                    cell64 cpPtr cR ⋆ cell64 (cpPtr + 8#64) (BitVec.ofNat 64 csOld.length) ⋆
                    cell64 (cpPtr + 16#64) (BitVec.ofNat 64 allocR) ⋆ CaFullSlotsAt cR (n - 1) ⋆
                    CaFullSlotsAt (cR + BitVec.ofNat 64 (144 * (n + 1))) (allocR - (n + 1)) ⋆
                    CaMatFullAt stN mCur n n es ⋆ CaMatFullSlot mNxt n n ⋆
                    CaMatFullAt stN matPtr n n es ⋆ R) mN2 := by
                  have h1 := sep_mono (P' := CaFullSlot tr) (fun _ h => caFullAt_to_caFullSlot h)
                    (by framecalc using hmN2 : (CaFullAt stT tr trE ⋆ _) mN2)
                  have h2 := sep_mono (P' := CaFullAt stN (cR + BitVec.ofNat 64 (144 * n)) (.rat 1))
                    (fun _ h => CaFullAt.mono hExt0N h)
                    (by framecalc using h1 :
                      (CaFullAt st (cR + BitVec.ofNat 64 (144 * n)) (.rat 1) ⋆ _) mN2)
                  have h3 := sep_mono (P' := CaMatFullAt stN mCur n n es)
                    (fun _ h => CaMatFullAt.mono hStepN.2.1 h)
                    (by framecalc using h2 : (CaMatFullAt stT mCur n n es ⋆ _) mN2)
                  have h4 := sep_mono (P' := CaMatFullAt stN matPtr n n es)
                    (fun _ h => CaMatFullAt.mono hExt0N h)
                    (by framecalc using h3 : (CaMatFullAt st matPtr n n es ⋆ _) mN2)
                  simp only [CaFullArrayAt, bv64_mul_144_succ, show n - 1 + 1 = n by omega]
                  framecalc using h4
                exact caMatCharpoly_fl_loop Γ hNeg hAdd hDivSi hMMul hMTrace hcsWf hn hnPos
                  hleR hn1Le hltR hNotRat hwfEs hscEs hStep0N hwfNeg
                    (hscNeg hscTr) hmN2' hMkCpSlot hQ
              · subst h0N; fbranch _hokN hbadN
                · wp_unfold
                  have h1 := sep_mono (P' := CaFullSlot (cR + BitVec.ofNat 64 (144 * n)))
                    (fun _ h => caFullAt_to_caFullSlot h)
                    (by framecalc using hmN2 :
                      (CaFullAt st (cR + BitVec.ofNat 64 (144 * n)) (.rat 1) ⋆ _) mN2)
                  have h2 := sep_mono (P' := CaMatFullAt stN matPtr n n es)
                    (fun _ h => CaMatFullAt.mono (PoolState.Extends.trans hStepT.2.1 hStepN.2.1) h)
                    (by framecalc using h1 : (CaMatFullAt st matPtr n n es ⋆ _) mN2)
                  refine hMkCpSlot stN arN csN
                    (CaFullAt stT tr trE ⋆ CaMatFullAt stT mCur n n es ⋆ CaMatFullSlot mNxt n n) mN2
                    (CaStep.trans (CaStep.of_arena hst harO (ArenaState.Extends.trans hExt06
                      (ArenaState.Extends.trans hExtS hExtO))) (CaStep.trans hStepT hStepN)) ?_
                  rw [show allocR = (n - 1) + (1 + (1 + (allocR - (n + 1)))) by omega,
                    caFullSlotsAt_add_eq (a := n - 1), caFullSlotsAt_add_eq (a := 1),
                    caFullSlotsAt_add_eq (a := 1), show 144 * 1 = 144 by decide,
                    bv64_mul_144_succ, show n - 1 + 1 = n by omega, bv64_mul_144_succ]
                  simp only [CaFullSlotsAt]; framecalc using h2
                · exact absurd rfl hbadN
            · subst h0T; fbranch _hokT hbadT
              · wp_unfold
                have h1 := sep_mono (P' := CaFullSlot (cR + BitVec.ofNat 64 (144 * n)))
                  (fun _ h => caFullAt_to_caFullSlot h)
                  (by framecalc using hmT :
                    (CaFullAt st (cR + BitVec.ofNat 64 (144 * n)) (.rat 1) ⋆ _) mT)
                have h2 := sep_mono (P' := CaMatFullAt stT matPtr n n es)
                  (fun _ h => CaMatFullAt.mono hStepT.2.1 h)
                  (by framecalc using h1 : (CaMatFullAt st matPtr n n es ⋆ _) mT)
                refine hMkCpSlot stT arT csT
                  (CaFullSlot tr ⋆ CaMatFullAt stT mCur n n es ⋆ CaMatFullSlot mNxt n n) mT
                  (CaStep.trans (CaStep.of_arena hst harO (ArenaState.Extends.trans hExt06
                    (ArenaState.Extends.trans hExtS hExtO))) hStepT) ?_
                rw [show allocR = (n - 1) + (1 + (1 + (allocR - (n + 1)))) by omega,
                  caFullSlotsAt_add_eq (a := n - 1), caFullSlotsAt_add_eq (a := 1),
                  caFullSlotsAt_add_eq (a := 1), show 144 * 1 = 144 by decide,
                  bv64_mul_144_succ, show n - 1 + 1 = n by omega, bv64_mul_144_succ]
                simp only [CaFullSlotsAt]; framecalc using h2
              · exact absurd rfl hbadT
          · subst h0S; fbranch _hokS hbadS
            · wp_unfold
              exact hMkCpSlot st arS cs _ mS
                (CaStep.of_arena hst harS (ArenaState.Extends.trans hExt06 hExtS))
                (by framecalc using hmS)
            · exact absurd rfl hbadS
      · subst h0F; fbranch _hokF hbadF
        · wp_unfold
          have hS := sep_mono (P' := CaPolySlot cpPtr) (fun _ h => caPolyFullAt_to_caPolySlot h)
            (by framecalc using hm1 : (CaPolyFullAt st cpPtr csOld ⋆ _) m1)
          exact (hQ 0#64 st arF cs [] m1 (Or.inl rfl) (CaStep.of_arena hst harF hExtF)).2 rfl
            (by framecalc using hS)
        · exact absurd rfl hbadF

#assert_std3 ca_mat_charpoly_wp

end

end LeanQbe.T.Examples.Flint.Proofs
