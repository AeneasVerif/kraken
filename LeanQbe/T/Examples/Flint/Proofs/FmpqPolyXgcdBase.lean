/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Base-Case & Helper Proofs for FLINT `fmpq_poly_xgcd`

Verifies `fmpq_poly_xgcd` (`21` in `Flint/Src/FmpqPoly.lean`) against `fmpqPolyXgcdCapSpec`
(optional outputs `g, s, t`, exact zero-realloc bounds via `FmpqPolyMath.qPolyXgcd_step`, and
exact Bézout + monic GCD postcondition via `qPolyXgcd_finish`).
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
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable `xgcd` Math, Alloc-Chain, & Heap Helpers -/

theorem qp_xgcd_atCap_to_slot {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ R) m) :
    (WithDom (FmpqPolySlotCap p alloc) dP ⋆ R) m :=
  withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h) hm

theorem qp_xgcd_atCap_mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ R) m) :
    (WithDom (FmpqPolyAtCap st' p P alloc) dP ⋆ R) m :=
  withDom_mono_pred (fun _ h => FmpqPolyAtCap.mono hExt h) hm

theorem qp_xgcd_optAt_mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (FmpqPolyOptAtCap st p P alloc dP ⋆ R) m) :
    (FmpqPolyOptAtCap st' p P alloc dP ⋆ R) m := by
  by_cases hp : p = 0#64
  · subst hp; unfold FmpqPolyOptAtCap at hm ⊢; simpa using hm
  · unfold FmpqPolyOptAtCap at hm ⊢; simp only [hp, ↓reduceIte] at hm ⊢
    exact qp_xgcd_atCap_mono hExt hm

theorem qp_xgcd_optAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpqPolyOptAtCap st p P alloc dP ⋆ R) m) :
    (FmpqPolyOptSlotCap p alloc dP ⋆ R) m := by
  by_cases hp : p = 0#64
  · subst hp; unfold FmpqPolyOptAtCap at hm; unfold FmpqPolyOptSlotCap; simpa using hm
  · unfold FmpqPolyOptAtCap at hm; unfold FmpqPolyOptSlotCap; simp only [hp, ↓reduceIte] at hm ⊢
    exact qp_xgcd_atCap_to_slot hm

theorem qp_xgcd_optSlot_some {p : BitVec 64} {al : Nat} {d : BitVec 64 → Prop} (hp : p ≠ 0#64) :
    FmpqPolyOptSlotCap p al d = WithDom (FmpqPolySlotCap p al) d := by
  unfold FmpqPolyOptSlotCap; simp only [hp, ↓reduceIte]

theorem qp_xgcd_optAt_some {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {al : Nat}
    {d : BitVec 64 → Prop} (hp : p ≠ 0#64) :
    FmpqPolyOptAtCap st p P al d = WithDom (FmpqPolyAtCap st p P al) d := by
  unfold FmpqPolyOptAtCap; simp only [hp, ↓reduceIte]

theorem qp_xgcd_opt_null {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {al : Nat}
    {d : BitVec 64 → Prop} (hp : p = 0#64) :
    FmpqPolyOptSlotCap p al d = FmpqPolyOptAtCap st p P al d := by
  subst hp; unfold FmpqPolyOptSlotCap FmpqPolyOptAtCap; simp only [↓reduceIte]

theorem qp_xgcd_conserves_1 {ar ar1 : ArenaState} {g s t : BitVec 64}
    {dG dG1 dS dT : BitVec 64 → Prop} (hg : g ≠ 0#64)
    (hCons : ar.Conserves ar1 dG dG1) :
    ar.Conserves ar1 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
      (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT k) :=
  ArenaState.Conserves.congr (fun k => by dsimp [optDom]; grind)
    (fun k => by dsimp [optDom]; grind)
    (ArenaState.Conserves.or_right (dE := fun k => optDom s dS k ∨ optDom t dT k) hCons)

theorem qp_xgcd_conserves_2 {ar ar1 ar2 : ArenaState} {g s t : BitVec 64}
    {dG dG1 dS dS2 dT : BitVec 64 → Prop} (hs : s ≠ 0#64)
    (hExt1 : ar.Extends ar1) (hExt12 : ar1.Extends ar2) (har2 : ar2.Wf)
    (hC1 : ar.Conserves ar1 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
      (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT k))
    (hC12 : ar1.Conserves ar2 dS dS2) :
    ar.Conserves ar2 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
      (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT k) :=
  ArenaState.Conserves.trans hExt1 hExt12 har2 hC1
    (ArenaState.Conserves.congr (fun k => by dsimp [optDom]; grind)
      (fun k => by dsimp [optDom]; grind)
      (ArenaState.Conserves.or_left (dE := fun k => optDom g dG1 k ∨ optDom t dT k) hC12))

theorem qp_xgcd_conserves_3 {ar ar2 ar3 : ArenaState} {g s t : BitVec 64}
    {dG dG1 dS dS2 dT dT3 : BitVec 64 → Prop} (ht : t ≠ 0#64)
    (hExt2 : ar.Extends ar2) (hExt23 : ar2.Extends ar3) (har3 : ar3.Wf)
    (hC2 : ar.Conserves ar2 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
      (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT k))
    (hC23 : ar2.Conserves ar3 dT dT3) :
    ar.Conserves ar3 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
      (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT3 k) :=
  ArenaState.Conserves.trans hExt2 hExt23 har3 hC2
    (ArenaState.Conserves.congr (fun k => by dsimp [optDom]; grind)
      (fun k => by dsimp [optDom]; grind)
      (ArenaState.Conserves.or_left (dE := fun k => optDom g dG1 k ∨ optDom s dS2 k) hC23))

theorem qp_xgcd_scale_len {c : Rat} {P : FmpqPoly} (hP : qPolyIsNormal P) (hc : c ≠ 0) :
    (qPolyScale c P).length = P.length := by
  by_cases h0 : P = []
  · subst h0; rfl
  · have hlast : (P.map (c * ·)).getD ((P.map (c * ·)).length - 1) 0 ≠ 0 := by
      have hpos : 1 ≤ P.length := by cases P with | nil => exact absurd rfl h0 | cons _ _ => simp
      rw [List.length_map, list_getD_lt (by simp; omega), List.getElem_map]
      have hl := qPolyIsNormal_last_ne_zero hP h0
      rw [list_getD_lt (by omega)] at hl
      intro hz; exact hl (by grind)
    have hnorm : qPolyNormalise (P.map (c * ·)) = P.map (c * ·) :=
      qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _)
        (qPolyIsNormal_of_last_ne_zero (fun _ => hlast))
        (fun i => qPolyNormalise_getD _ i)
    unfold qPolyScale; rw [hnorm, List.length_map]

theorem qp_xgcd_sep_ne {st1 st2 : PoolState} {p q : BitVec 64} {P Q : FmpqPoly}
    {a1 a2 : Nat} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st1 p P a1) d1 ⋆ WithDom (FmpqPolyAtCap st2 q Q a2) d2 ⋆ R) m) :
    p ≠ q := by
  obtain ⟨_, _, c1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf1⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st1 p P a1) d1 ⋆ _) m)
  obtain ⟨_, _, c2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf2⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hf1 : (WithDom (FmpqPolyAtCap st2 q Q a2) d2 ⋆ _) m)
  exact cell64_sep_ne (by framecalc using hf2 : (cell64 p c1 ⋆ cell64 q c2 ⋆ _) m)

theorem qp_xgcd_slot_at_ne {st : PoolState} {p q : BitVec 64} {Q : FmpqPoly}
    {a1 a2 : Nat} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p a1) d1 ⋆ WithDom (FmpqPolyAtCap st q Q a2) d2 ⋆ R) m) :
    p ≠ q := by
  obtain ⟨c1, _, _, _, _, _, _, _, hf1⟩ :=
    fmpqPolySlotCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolySlotCap p a1) d1 ⋆ _) m)
  obtain ⟨_, _, c2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf2⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hf1 : (WithDom (FmpqPolyAtCap st q Q a2) d2 ⋆ _) m)
  exact cell64_sep_ne (by framecalc using hf2 : (cell64 p c1 ⋆ cell64 q c2 ⋆ _) m)

theorem qp_xgcd_write_const_raw {st : PoolState} {p lcDenH lcNumH : BitVec 64}
    {lcDen lcNum : Int} {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hal : 1 ≤ alloc) (hnumNz : lcNum ≠ 0)
    (hdenD : BigInt.Denotes st lcDenH lcDen) (hnumD : BigInt.Denotes st lcNumH lcNum)
    (hm : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ R) m) :
    ∃ cPtr : BitVec 64,
      loadVal m i64 p = some cPtr ∧
      storeOk m i64 cPtr ∧
      storeOk (storeMem m i64 cPtr lcDenH) i64 (p + 8#64) ∧
      storeOk (storeMem (storeMem m i64 cPtr lcDenH) i64 (p + 8#64) lcNumH) i64 (p + 16#64) ∧
      (WithDom (FmpqPolyRawAtCap st p [lcDen] lcNum alloc) dP ⋆ R)
        (storeMem (storeMem (storeMem m i64 cPtr lcDenH) i64 (p + 8#64) lcNumH)
          i64 (p + 16#64) 1#64) := by
  obtain ⟨cPtr, hd0, _, ws0, _, hws0L, hlt0, hdP, hflat⟩ := fmpqPolySlotCap_withDom_unpack hm
  have h0lt : 0 < ws0.length := by omega
  have hldC : loadVal m i64 p = some cPtr := loadVal_cell64 (by framecalc using hflat)
  obtain ⟨hst0, hm1⟩ := store_array64 (i := 0) (v := lcDenH) h0lt
    (by framecalc using hflat : (array64 cPtr ws0 ⋆ _) m)
  have hadd0 : cPtr + BitVec.ofNat 64 (8 * 0) = cPtr := by simp
  rw [hadd0] at hst0 hm1
  obtain ⟨hstD, hm2⟩ := store_cell64 lcNumH
    (by framecalc using hm1 : (cell64 (p + 8#64) hd0 ⋆ _) (storeMem m i64 cPtr lcDenH))
  obtain ⟨hstL, hm3⟩ := store_cell64 1#64
    (by framecalc using hm2 : (cell64 (p + 16#64) _ ⋆ _)
      (storeMem (storeMem m i64 cPtr lcDenH) i64 (p + 8#64) lcNumH))
  have hwsSet : ws0.set 0 lcDenH = [lcDenH] ++ (ws0.set 0 lcDenH).drop 1 := by
    cases ws0 with | nil => simp at h0lt | cons _ _ => simp
  have hraw := fmpqPolyRawAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := lcNumH)
    (cs := [lcDen]) (den := lcNum) (hs := [lcDenH]) (tail := (ws0.set 0 lcDenH).drop 1)
    (alloc := alloc) (D := dP) (R := R)
    (m := storeMem (storeMem (storeMem m i64 cPtr lcDenH) i64 (p + 8#64) lcNumH)
      i64 (p + 16#64) 1#64)
    hnumNz rfl (by simp [hws0L]; omega) hlt0 ⟨hdenD, trivial⟩ hnumD hdP
    (by rw [← hwsSet]; framecalc using hm3)
  exact ⟨cPtr, hldC, hst0, hstD, hstL, hraw⟩


end

/-! ## 3. Base-Case & Main `fmpq_poly_xgcd` WP Theorems (`21`) -/

public theorem qp_xgcd_base_zz : qPolyXgcdSpec [] [] [] [] [] :=
  ⟨⟨qPolyIsNormal_nil, Or.inl ⟨rfl, rfl, rfl⟩, qPolyDivides_zero _, qPolyDivides_zero _,
    fun d _ _ => qPolyDivides_zero d⟩, qPolyIsNormal_nil, qPolyIsNormal_nil, rfl⟩

private theorem qp_xgcd_base_pack {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P1 P2 P3 P4 P5 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
      (P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ R)) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ R) m := by
  have h := qp_ctxPtrs_pack hm
  framecalc using h

private theorem qp_xgcd_base_b0' {A : FmpqPoly} {csA : FmpzPoly} {da : Nat}
    (hda : 0 < da) (hnA : zPolyIsNormal csA) (hAne : csA ≠ []) (hPA : A = qPolyOfZPoly csA da) :
    let lcNum := csA.getD (csA.length - 1) 0
    lcNum ≠ 0 ∧
    qPolyXgcdSpec (qPolyMakeMonic A)
      (qPolyNormalise [((da : Int) : Rat) / (lcNum : Rat)]) [] A [] := by
  intro lcNum
  have hlcNz : lcNum ≠ 0 := zPolyIsNormal_last_ne_zero hnA hAne
  have hAnorm : qPolyIsNormal A := by rw [hPA]; exact qPolyOfZPoly_isNormal _ _
  have hAneQ : A ≠ [] := fun h => hAne ((qPolyOfZPoly_eq_nil_iff hnA hda).mp (hPA ▸ h))
  refine ⟨hlcNz, qPolyIsGcd_of_common_div_zero hAnorm hAneQ
    (fun d => ⟨fun h => h.1, fun h => ⟨h, qPolyDivides_zero d⟩⟩),
    qPolyIsNormal_normalise _, qPolyIsNormal_nil, ?_⟩
  have hleadA : qPolyLead A = (lcNum : Rat) / ((da : Nat) : Rat) := by
    have hlast : qPolyLead A = A.getD (A.length - 1) 0 := by
      unfold qPolyLead; rw [← hAnorm]; exact polyLastD_eq_getD A 0 hAneQ
    rw [hlast, hPA, qPolyOfZPoly_length hnA hda, qPolyOfZPoly_getD]
  have hdaR : ((da : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have hlcR : (lcNum : Rat) ≠ 0 := rat_intCast_ne_zero hlcNz
  have hinvEq : ((da : Int) : Rat) / (lcNum : Rat) = (1 : Rat) / qPolyLead A := by
    rw [hleadA, rat_intCast_natCast]; grind
  have hm : qPolyMakeMonic A = qPolyScale ((1 : Rat) / qPolyLead A) A := by
    unfold qPolyMakeMonic; rw [← hAnorm]
    cases A with | nil => exact absurd rfl hAneQ | cons _ _ => rfl
  rw [hm]
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) (qPolyIsNormal_scale _ _)
  intro z
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_normalise, evalQPolyComplex_singleton, evalQPolyComplex_nil,
      evalQPolyComplex_scale, hinvEq]
  simp only [cMul_eq, cAdd_eq]; grind

private theorem qp_xgcd_base_a0' {B : FmpqPoly} {csB : FmpzPoly} {db : Nat}
    (hdb : 0 < db) (hnB : zPolyIsNormal csB) (hBne : csB ≠ []) (hPB : B = qPolyOfZPoly csB db) :
    let lcNum := csB.getD (csB.length - 1) 0
    lcNum ≠ 0 ∧
    qPolyXgcdSpec (qPolyMakeMonic B)
      [] (qPolyNormalise [((db : Int) : Rat) / (lcNum : Rat)]) [] B := by
  intro lcNum
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hBneQ : B ≠ [] := fun h => hBne ((qPolyOfZPoly_eq_nil_iff hnB hdb).mp (hPB ▸ h))
  obtain ⟨hlcNz, _, hSnorm, _, hbez⟩ := qp_xgcd_base_b0' hdb hnB hBne hPB
  refine ⟨hlcNz, qPolyIsGcd_of_common_div_zero hBnorm hBneQ
    (fun d => ⟨fun h => h.2, fun h => ⟨qPolyDivides_zero d, h⟩⟩),
    qPolyIsNormal_nil, hSnorm, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) (qPolyMakeMonic_isMonic hBnorm hBneQ).1
  intro z
  have hz := congrArg (fun p => evalQPolyComplex p z) hbez
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_nil] at hz
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_nil]
  simp only [cMul_eq, cAdd_eq] at hz ⊢; grind

public theorem qp_xgcd_init_inv {A B : FmpqPoly}
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) :
    qPolyAdd (qPolyMul qPolyOne A) (qPolyMul [] B) = A ∧
    qPolyAdd (qPolyMul [] A) (qPolyMul qPolyOne B) = B ∧
    (qPolyOne = [] ∨ qPolyOne.length + B.length ≤ B.length + 1) ∧
    (qPolyOne = [] ∨ qPolyOne.length + A.length ≤ A.length + 1) := by
  refine ⟨?_, ?_, Or.inr (by simp [qPolyOne]; omega), Or.inr (by simp [qPolyOne]; omega)⟩
  · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hA
    intro z; rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_one, evalQPolyComplex_nil]; simp only [cMul_eq, cAdd_eq]; grind
  · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hB
    intro z; rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_one, evalQPolyComplex_nil]; simp only [cMul_eq, cAdd_eq]; grind

public abbrev xgcdBaseB0Expr (ctx pool arena g s t a : Val i64) (la : Val i64) :
    Expr Val Cont [i64] :=
  Expr.load i64 (Arg.var a) fun cA =>
  Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var la, Arg.imm 1, ())) fun pm1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pm1.fst, Arg.imm 8, ())) fun po =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cA, Arg.var po.fst, ())) fun pa =>
  Expr.load i64 (Arg.var pa.fst) fun lcNum =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm 8, ())) fun pd =>
  Expr.load i64 (Arg.var pd.fst) fun lcDen =>
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 1, ())) Blocks.nil)
            fun Jt =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var t, Arg.imm 0, ()))
              fun pt =>
            Expr.jnz (Arg.var pt.fst)
              (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var t, ()) fun _ =>
                Expr.jump Jt.fst ())
              (Expr.jump Jt.fst ())) Blocks.nil)
        fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var s, Arg.imm 0, ())) fun ps =>
        Expr.jnz (Arg.var ps.fst)
          (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_fit_length"
            (Arg.var arena, Arg.var s, Arg.imm 1, ()) fun pf =>
           Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
               (Arg.var pf.fst, Arg.imm 0, ())) fun pzf =>
           Expr.jnz (Arg.var pzf.fst) (Expr.ret (Arg.imm 0, ()))
             (Expr.load i64 (Arg.var s) fun cS =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p0 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cS, Arg.var p0.fst, ())) fun pa0 =>
              Expr.store (Arg.var lcDen) (Arg.var pa0.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var s, Arg.imm 8, ())) fun p8 =>
                 Expr.store (Arg.var lcNum) (Arg.var p8.fst)
                   (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var s, Arg.imm 16, ())) fun p16 =>
                    Expr.store (t := i64) (Arg.imm 1) (Arg.var p16.fst)
                      (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_canonicalise"
                        (Arg.var pool, Arg.var s, ()) fun pc =>
                       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                           (Arg.var pc.fst, Arg.imm 0, ())) fun pzc =>
                       Expr.jnz (Arg.var pzc.fst) (Expr.ret (Arg.imm 0, ()))
                         (Expr.jump Js.fst ()))))))
          (Expr.jump Js.fst ())) Blocks.nil)
    fun Jg =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var g, Arg.imm 0, ())) fun pg =>
    Expr.jnz (Arg.var pg.fst)
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_make_monic"
        (Arg.var ctx, Arg.var g, Arg.var a, ()) fun pm =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
           (Arg.var pm.fst, Arg.imm 0, ())) fun pzm =>
       Expr.jnz (Arg.var pzm.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump Jg.fst ()))
      (Expr.jump Jg.fst ())

public theorem xgcd_base_b0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hMonic : Γ.Has "fmpq_poly_make_monic" fmpqPolyMakeMonicSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    {ctx pool arena g s t a b : Val i64} {st : PoolState} {ar : ArenaState}
    {A : FmpqPoly} {allocG allocS allocT allocA allocB : Nat}
    {dG dS dT dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (harWf : ar.Wf) (hAne : A ≠ [])
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap g allocG dG ⋆
      FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b [] allocB) dB ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocG' allocS' allocT' : Nat)
      (dG' dS' dT' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                       (fun k => optDom g dG' k ∨ optDom s dS' k ∨ optDom t dT' k) →
      ((g = 0#64 ∨ A.length ≤ allocG) → (s = 0#64 ∨ 1 ≤ allocS) → (t = 0#64 ∨ 0 ≤ allocT) →
        ar' = ar ∧ dG' = dG ∧ dS' = dS ∧ dT' = dT ∧
        allocG' = allocG ∧ allocS' = allocS ∧ allocT' = allocT) →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A [] →
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyOptAtCap st' g G allocG' dG' ⋆
         FmpqPolyOptAtCap st' s S allocS' dS' ⋆ FmpqPolyOptAtCap st' t T allocT' dT' ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b [] allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyOptSlotCap g allocG' dG' ⋆
         FmpqPolyOptSlotCap s allocS' dS' ⋆ FmpqPolyOptSlotCap t allocT' dT' ⋆
         WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b [] allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdBaseB0Expr ctx pool arena g s t a (BitVec.ofNat 64 A.length)) m := by
  obtain ⟨csA, da, cA, hdA, hsA, tailA, hda, hnA, _, _, hPA, hPlA, hlenA, halA, hltA,
    hdenA, hddA, _, hflatA⟩ := fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  have hcsANe : csA ≠ [] := fun h => hAne (by rw [hPA, h]; rfl)
  have hcsAPos : 1 ≤ csA.length := by
    cases csA with | nil => exact absurd rfl hcsANe | cons _ _ => simp
  have hlaNat : (BitVec.ofNat 64 A.length).toNat = csA.length := by
    rw [hPlA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm1Nat : (BitVec.ofNat 64 A.length - 1).toNat = csA.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlaNat]; change 1 ≤ csA.length; omega),
      hlaNat]; rfl
  have hm1Lt : (BitVec.ofNat 64 A.length - 1).toNat < (hsA ++ tailA).length := by
    rw [hm1Nat, List.length_append, hlenA]; omega
  let lcNumH := (hsA ++ tailA)[(BitVec.ofNat 64 A.length - 1).toNat]'hm1Lt
  have hlcDen : BigInt.Denotes st lcNumH (csA.getD (csA.length - 1) 0) := by
    dsimp only [lcNumH]; rw [List.getElem_append_left (by omega), list_getD_lt (by omega)]
    have h1 := BigIntListDenotes.getElem hdenA (csA.length - 1) (by omega) (by omega)
    have h2 : hsA[(BitVec.ofNat 64 A.length - 1).toNat]'(by omega) =
        hsA[csA.length - 1]'(by omega) := by
      congr 1
    rw [h2]; exact h1
  obtain ⟨hlcNz, hxgcdB0⟩ := qp_xgcd_base_b0' hda hnA hcsANe hPA
  let G := qPolyMakeMonic A
  let S := qPolyNormalise [((da : Int) : Rat) / (csA.getD (csA.length - 1) 0 : Rat)]
  dsimp only [xgcdBaseB0Expr]
  wp_unfold; refine ⟨cA, loadVal_cell64 (by framecalc using hflatA),
    lcNumH, qp_array64_load_idx hm1Lt (by framecalc using hflatA),
    hdA, loadVal_cell64 (by framecalc using hflatA), ?_⟩
  -- 1. Optional make_monic(g, a)
  refine wp_join_state0 (α := Unit) (fun _ m1 =>
    ∃ (st1 : PoolState) (ar1 : ArenaState) (allocG1 : Nat) (dG1 : BitVec 64 → Prop),
      st1.Wf ∧ st.Extends st1 ∧ ar1.Wf ∧ ar.Extends ar1 ∧
      ar.Conserves ar1 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                       (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT k) ∧
      ((g = 0#64 ∨ A.length ≤ allocG) → ar1 = ar ∧ dG1 = dG ∧ allocG1 = allocG) ∧
      (FlintPolyCtxPtrs ctx pool arena st1 ar1 ⋆ FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆
       FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
       WithDom (FmpqPolyAtCap st1 a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st1 b [] allocB) dB ⋆ R) m1)
    (fun _ _ m1 ⟨st1, ar1, allocG1, dG1, hwf1, hExt01, har1, hAExt1, hCons1, hNoR1, hm1⟩ => ?_)
    (fun Jg hJg => ?_)
  · -- 2. Optional s = lc_den / lc_num
    wp_unfold
    refine wp_join_state0 (α := Unit) (fun _ m2 =>
      ∃ (st2 : PoolState) (ar2 : ArenaState) (allocS2 : Nat) (dS2 : BitVec 64 → Prop),
        st2.Wf ∧ st.Extends st2 ∧ ar2.Wf ∧ ar.Extends ar2 ∧
        ar.Conserves ar2 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                         (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT k) ∧
        ((g = 0#64 ∨ A.length ≤ allocG) → (s = 0#64 ∨ 1 ≤ allocS) →
          ar2 = ar ∧ dG1 = dG ∧ dS2 = dS ∧ allocG1 = allocG ∧ allocS2 = allocS) ∧
        (FlintPolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpqPolyOptAtCap st2 g G allocG1 dG1 ⋆
         FmpqPolyOptAtCap st2 s S allocS2 dS2 ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
         WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st2 b [] allocB) dB ⋆ R) m2)
      (fun _ _ m2 ⟨st2, ar2, allocS2, dS2, hwf2, hExt02, har2, hAExt2, hCons2, hNoR2, hm2⟩ => ?_)
      (fun Js hJs => ?_)
    · -- 3. Optional zero(t), return 1
      wp_unfold
      refine wp_join_state0 (α := Unit) (fun _ m3 =>
        (FlintPolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpqPolyOptAtCap st2 g G allocG1 dG1 ⋆
         FmpqPolyOptAtCap st2 s S allocS2 dS2 ⋆ FmpqPolyOptAtCap st2 t [] allocT dT ⋆
         WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st2 b [] allocB) dB ⋆ R) m3)
        (fun _ _ m3 hm3 => by
          wp_unfold
          exact (hQ 1#64 st2 ar2 allocG1 allocS2 allocT dG1 dS2 dT m3 (Or.inr rfl) hwf2 hExt02 har2
            hAExt2 hCons2 (fun hg hs _ =>
              let ⟨h1, h2, h3, h4, h5⟩ := hNoR2 hg hs; ⟨h1, h2, h3, rfl, h4, h5, rfl⟩)).1
            rfl G S [] hxgcdB0 hm3)
        (fun Jt hJt => ?_)
      fbranch htNz ht0
      · have htNe : t ≠ 0#64 := htNz
        rw [qp_xgcd_optSlot_some htNe] at hm2
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, allocT, dT, _, hwf2, by framecalc using hm2, ?_⟩
        dsimp only; intro m3 hm3
        change (WithDom (FmpqPolyAtCap st2 t [] allocT) dT ⋆ _) m3 at hm3
        refine hJt () m3 ?_
        rw [qp_xgcd_optAt_some htNe]; framecalc using hm3
      · subst ht0; exact hJt () m2 (by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm2)
    · fbranch hsNz hs0
      · have hsNe : s ≠ 0#64 := hsNz
        rw [qp_xgcd_optSlot_some hsNe] at hm1
        have hm1U := qp_ctxPtrs_unpack
          (by framecalc using hm1 : (FlintPolyCtxPtrs ctx pool arena st1 ar1 ⋆ _) m1)
        obtain ⟨cS0, hdS0, nS0, wsS0, hnS0, hwsS0L, hltS0, hdS0', hflatS⟩ :=
          fmpqPolySlotCap_withDom_unpack
            (by framecalc using hm1U : (WithDom (FmpqPolySlotCap s allocS) dS ⋆ _) m1)
        have hbufS := fmpqPolyBufAt_withDom_pack (p := s) (cPtr := cS0) (hd := hdS0) (n := nS0)
          (ws := wsS0) (D := dS) (by omega) (by omega) (by simpa [hwsS0L] using hdS0')
          (by simpa [hwsS0L] using hflatS)
        refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, nS0, hdS0, wsS0, dS,
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
           FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
           WithDom (FmpqPolyAtCap st1 a A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st1 b [] allocB) dB ⋆ R),
          har1, by framecalc using hbufS, ?_⟩
        dsimp only; intro rcF ar2 wsS2 dS2 mF hrcF har2 hExt12 hCons12 hNoR12
        have hAExt2 := ArenaState.Extends.trans hAExt1 hExt12
        have hC2 : ar.Conserves ar2 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
            (fun k => optDom g dG1 k ∨ optDom s dS2 k ∨ optDom t dT k) :=
          ArenaState.Conserves.trans hAExt1 hExt12 har2 hCons1
            (ArenaState.Conserves.congr (fun k => by dsimp [optDom]; grind)
              (fun k => by dsimp [optDom]; grind)
              (ArenaState.Conserves.or_left
                (dE := fun k => optDom g dG1 k ∨ optDom t dT k) hCons12))
        have hNoR2 : (g = 0#64 ∨ A.length ≤ allocG) → (s = 0#64 ∨ 1 ≤ allocS) →
            ar2 = ar ∧ dG1 = dG ∧ dS2 = dS ∧ allocG1 = allocG ∧ wsS2.length = allocS := by
          intro hg hs
          obtain ⟨h1, h2, h3⟩ := hNoR1 hg
          obtain ⟨h4, h5, h6⟩ := hNoR12 (by have := hs.resolve_left hsNe; rw [hwsS0L]; exact this)
          exact ⟨h4.trans h1, h2, h5, h3, h6 ▸ hwsS0L⟩
        constructor
        · intro _ _ hge1 _ hmF; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hslotS := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
            (by framecalc using hmF : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS2) dS2 ⋆ _) mF)
          obtain ⟨cS2, hldCS, hst0, hstD, hstL, hrawS⟩ := qp_xgcd_write_const_raw (m := mF)
            (by change 1 ≤ wsS2.length; exact hge1) hlcNz
            (BigInt.Denotes.mono hExt01 hddA) (BigInt.Denotes.mono hExt01 hlcDen)
            (by framecalc using hslotS)
          refine ⟨cS2, hldCS, by simpa using hst0, by simpa using hstD, by simpa using hstL, ?_⟩
          have hrawS' : (WithDom (FmpqPolyRawAtCap st1 s [(da : Int)]
                (csA.getD (csA.length - 1) 0) wsS2.length) dS2 ⋆
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
               FlintArenaAt arena ar2 ⋆ FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆
               FmpqPolyOptSlotCap t allocT dT ⋆ WithDom (FmpqPolyAtCap st1 a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st1 b [] allocB) dB ⋆ R))
              (storeMem (storeMem (storeMem mF i64 (cS2 + 0 * 8) hdA) i64 (s + 8) lcNumH)
                i64 (s + 16) 1) := by
            simpa using (by framecalc using hrawS : (WithDom (FmpqPolyRawAtCap st1 s [(da : Int)]
                (csA.getD (csA.length - 1) 0) wsS2.length) dS2 ⋆
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
               FlintArenaAt arena ar2 ⋆ FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆
               FmpqPolyOptSlotCap t allocT dT ⋆ WithDom (FmpqPolyAtCap st1 a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st1 b [] allocB) dB ⋆ R))
              (storeMem (storeMem (storeMem mF i64 cS2 hdA) i64 (s + 8#64) lcNumH)
                i64 (s + 16#64) 1#64))
          refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, [(da : Int)], csA.getD (csA.length - 1) 0, wsS2.length, dS2, _, hwf1,
            by framecalc using hrawS', ?_⟩
          dsimp only; intro rcC st2 m2 hrcC hwf2 hExt12p
          have hExt02 := PoolState.Extends.trans hExt01 hExt12p
          constructor
          · intro _ hm2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hSeq : qPolyNormalise (List.map
                (fun c : Int => (c : Rat) / (csA.getD (csA.length - 1) 0 : Rat)) [(da : Int)]) =
                S := rfl
            rw [hSeq] at hm2
            have hm2G := qp_xgcd_optAt_mono hExt12p
              (by framecalc using hm2 : (FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆ _) m2)
            have hm2A := qp_xgcd_atCap_mono hExt12p
              (by framecalc using hm2G : (WithDom (FmpqPolyAtCap st1 a A allocA) dA ⋆ _) m2)
            have hm2B := qp_xgcd_atCap_mono hExt12p
              (by framecalc using hm2A : (WithDom (FmpqPolyAtCap st1 b [] allocB) dB ⋆ _) m2)
            refine hJs () m2
              ⟨st2, ar2, wsS2.length, dS2, hwf2, hExt02, har2, hAExt2, hC2, hNoR2, ?_⟩
            rw [qp_xgcd_optAt_some hsNe]; exact qp_xgcd_base_pack (by framecalc using hm2B)
          · intro _ hm2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hm2G := qp_xgcd_optAt_to_slot
              (by framecalc using hm2 : (FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆ _) m2)
            have hm2A := qp_xgcd_atCap_mono hExt12p
              (by framecalc using hm2G : (WithDom (FmpqPolyAtCap st1 a A allocA) dA ⋆ _) m2)
            have hm2B := qp_xgcd_atCap_mono hExt12p
              (by framecalc using hm2A : (WithDom (FmpqPolyAtCap st1 b [] allocB) dB ⋆ _) m2)
            refine (hQ 0#64 st2 ar2 allocG1 wsS2.length allocT dG1 dS2 dT m2 (Or.inl rfl) hwf2
              hExt02 har2 hAExt2 hC2 (fun hg hs _ =>
                let ⟨h1, h2, h3, h4, h5⟩ := hNoR2 hg hs; ⟨h1, h2, h3, rfl, h4, h5, rfl⟩)).2
              rfl ?_
            rw [qp_xgcd_optSlot_some hsNe]; exact qp_xgcd_base_pack (by framecalc using hm2B)
        · intro _ _ _ hmF; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hslotS := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
            (by framecalc using hmF : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS0) dS ⋆ _) mF)
          have hG := qp_xgcd_optAt_to_slot
            (by framecalc using hslotS : (FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆ _) mF)
          refine (hQ 0#64 st1 ar1 allocG1 allocS allocT dG1 dS dT mF (Or.inl rfl) hwf1 hExt01
            har1 hAExt1 hCons1 (fun hg _ _ =>
              let ⟨h1, h2, h3⟩ := hNoR1 hg; ⟨h1, h2, rfl, rfl, h3, rfl, rfl⟩)).2 rfl ?_
          rw [qp_xgcd_optSlot_some hsNe, ← hwsS0L]; exact qp_xgcd_base_pack (by framecalc using hG)
      · subst hs0
        refine hJs () m1 ⟨st1, ar1, allocS, dS, hwf1, hExt01, har1, hAExt1, hCons1,
          fun hg _ => let ⟨h1, h2, h3⟩ := hNoR1 hg; ⟨h1, h2, rfl, h3, rfl⟩,
          by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm1⟩
  · fbranch hgNz hg0
    · have hgNe : g ≠ 0#64 := hgNz
      rw [qp_xgcd_optSlot_some hgNe] at hm
      have hneGA : g ≠ a := qp_xgcd_slot_at_ne (m := m) (by framecalc using hm)
      refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar, A, allocG, allocA, dG, dA,
        (FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
         WithDom (FmpqPolyAtCap st b [] allocB) dB ⋆ R), hwf, harWf, ?_, ?_⟩
      · unfold FmpqPolyUnaryCapPre; simp only [hneGA, ↓reduceIte]; framecalc using hm
      dsimp only; intro rcM st1 ar1 allocG1 dG1 m1 hrcM hwf1 hExt01 har1 hAExt1 hCons1 hNoR1
      have hC1 : ar.Conserves ar1 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
          (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT k) :=
        ArenaState.Conserves.congr (fun k => by dsimp [optDom]; grind)
          (fun k => by dsimp [optDom]; grind)
          (ArenaState.Conserves.or_right (dE := fun k => optDom s dS k ∨ optDom t dT k) hCons1)
      constructor
      · intro _ hm1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1
        simp only [hneGA, ↓reduceIte] at hm1
        have hm1B := qp_xgcd_atCap_mono hExt01
          (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st b [] allocB) dB ⋆ _) m1)
        refine hJg () m1 ⟨st1, ar1, allocG1, dG1, hwf1, hExt01, har1, hAExt1, hC1,
          fun hg => hNoR1 (hg.resolve_left hgNe), ?_⟩
        rw [qp_xgcd_optAt_some hgNe]; framecalc using hm1B
      · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1
        simp only [hneGA, ↓reduceIte] at hm1
        have hm1B := qp_xgcd_atCap_mono hExt01
          (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st b [] allocB) dB ⋆ _) m1)
        refine (hQ 0#64 st1 ar1 allocG1 allocS allocT dG1 dS dT m1 (Or.inl rfl) hwf1 hExt01 har1
          hAExt1 hC1 (fun hg _ _ =>
            let ⟨h1, h2, h3⟩ := hNoR1 (hg.resolve_left hgNe); ⟨h1, h2, rfl, rfl, h3, rfl, rfl⟩)).2
          rfl ?_
        rw [qp_xgcd_optSlot_some hgNe]; framecalc using hm1B
    · subst hg0
      refine hJg () m ⟨st, ar, allocG, dG, hwf, PoolState.Extends.refl st, harWf,
        ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar _, fun _ => ⟨rfl, rfl, rfl⟩,
        by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm⟩

public abbrev xgcdBaseA0Expr (ctx pool arena g s t b : Val i64) (lb : Val i64) :
    Expr Val Cont [i64] :=
  Expr.load i64 (Arg.var b) fun cB =>
  Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var lb, Arg.imm 1, ())) fun pm1 =>
  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var pm1.fst, Arg.imm 8, ())) fun po =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cB, Arg.var po.fst, ())) fun pa =>
  Expr.load i64 (Arg.var pa.fst) fun lcNum =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var b, Arg.imm 8, ())) fun pd =>
  Expr.load i64 (Arg.var pd.fst) fun lcDen =>
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.group (sig := [[]])
            (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 1, ())) Blocks.nil)
            fun Jt =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var t, Arg.imm 0, ()))
              fun pt =>
            Expr.jnz (Arg.var pt.fst)
              (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_fit_length"
                (Arg.var arena, Arg.var t, Arg.imm 1, ()) fun pf =>
               Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                   (Arg.var pf.fst, Arg.imm 0, ())) fun pzf =>
               Expr.jnz (Arg.var pzf.fst) (Expr.ret (Arg.imm 0, ()))
                 (Expr.load i64 (Arg.var t) fun cT =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p0 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var cT, Arg.var p0.fst, ())) fun pa0 =>
                  Expr.store (Arg.var lcDen) (Arg.var pa0.fst)
                    (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var t, Arg.imm 8, ())) fun p8 =>
                     Expr.store (Arg.var lcNum) (Arg.var p8.fst)
                       (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var t, Arg.imm 16, ())) fun p16 =>
                        Expr.store (t := i64) (Arg.imm 1) (Arg.var p16.fst)
                          (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_canonicalise"
                            (Arg.var pool, Arg.var t, ()) fun pc =>
                           Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                               (Arg.var pc.fst, Arg.imm 0, ())) fun pzc =>
                           Expr.jnz (Arg.var pzc.fst) (Expr.ret (Arg.imm 0, ()))
                             (Expr.jump Jt.fst ()))))))
              (Expr.jump Jt.fst ())) Blocks.nil)
        fun Js =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var s, Arg.imm 0, ())) fun ps =>
        Expr.jnz (Arg.var ps.fst)
          (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var s, ()) fun _ =>
            Expr.jump Js.fst ())
          (Expr.jump Js.fst ())) Blocks.nil)
    fun Jg =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var g, Arg.imm 0, ())) fun pg =>
    Expr.jnz (Arg.var pg.fst)
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_make_monic"
        (Arg.var ctx, Arg.var g, Arg.var b, ()) fun pm =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
           (Arg.var pm.fst, Arg.imm 0, ())) fun pzm =>
       Expr.jnz (Arg.var pzm.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump Jg.fst ()))
      (Expr.jump Jg.fst ())

public theorem xgcd_base_a0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hMonic : Γ.Has "fmpq_poly_make_monic" fmpqPolyMakeMonicSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    {ctx pool arena g s t a b : Val i64} {st : PoolState} {ar : ArenaState}
    {B : FmpqPoly} {allocG allocS allocT allocA allocB : Nat}
    {dG dS dT dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (harWf : ar.Wf) (hBne : B ≠ [])
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap g allocG dG ⋆
      FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
      WithDom (FmpqPolyAtCap st a [] allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocG' allocS' allocT' : Nat)
      (dG' dS' dT' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                       (fun k => optDom g dG' k ∨ optDom s dS' k ∨ optDom t dT' k) →
      ((g = 0#64 ∨ B.length ≤ allocG) → (s = 0#64 ∨ 0 ≤ allocS) → (t = 0#64 ∨ 1 ≤ allocT) →
        ar' = ar ∧ dG' = dG ∧ dS' = dS ∧ dT' = dT ∧
        allocG' = allocG ∧ allocS' = allocS ∧ allocT' = allocT) →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T [] B →
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyOptAtCap st' g G allocG' dG' ⋆
         FmpqPolyOptAtCap st' s S allocS' dS' ⋆ FmpqPolyOptAtCap st' t T allocT' dT' ⋆
         WithDom (FmpqPolyAtCap st' a [] allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyOptSlotCap g allocG' dG' ⋆
         FmpqPolyOptSlotCap s allocS' dS' ⋆ FmpqPolyOptSlotCap t allocT' dT' ⋆
         WithDom (FmpqPolyAtCap st' a [] allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X (xgcdBaseA0Expr ctx pool arena g s t b (BitVec.ofNat 64 B.length)) m := by
  obtain ⟨csB, db, cB, hdB, hsB, tailB, hdb, hnB, _, _, hPB, hPlB, hlenB, halB, hltB,
    hdenB, hddB, _, hflatB⟩ := fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hcsBNe : csB ≠ [] := fun h => hBne (by rw [hPB, h]; rfl)
  have hcsBPos : 1 ≤ csB.length := by
    cases csB with | nil => exact absurd rfl hcsBNe | cons _ _ => simp
  have hlbNat : (BitVec.ofNat 64 B.length).toNat = csB.length := by
    rw [hPlB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm1Nat : (BitVec.ofNat 64 B.length - 1).toNat = csB.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlbNat]; change 1 ≤ csB.length; omega),
      hlbNat]; rfl
  have hm1Lt : (BitVec.ofNat 64 B.length - 1).toNat < (hsB ++ tailB).length := by
    rw [hm1Nat, List.length_append, hlenB]; omega
  let lcNumH := (hsB ++ tailB)[(BitVec.ofNat 64 B.length - 1).toNat]'hm1Lt
  have hlcDen : BigInt.Denotes st lcNumH (csB.getD (csB.length - 1) 0) := by
    dsimp only [lcNumH]; rw [List.getElem_append_left (by omega), list_getD_lt (by omega)]
    have h1 := BigIntListDenotes.getElem hdenB (csB.length - 1) (by omega) (by omega)
    have h2 : hsB[(BitVec.ofNat 64 B.length - 1).toNat]'(by omega) =
        hsB[csB.length - 1]'(by omega) := by
      congr 1
    rw [h2]; exact h1
  obtain ⟨hlcNz, hxgcdA0⟩ := qp_xgcd_base_a0' hdb hnB hcsBNe hPB
  let G := qPolyMakeMonic B
  let T := qPolyNormalise [((db : Int) : Rat) / (csB.getD (csB.length - 1) 0 : Rat)]
  dsimp only [xgcdBaseA0Expr]
  wp_unfold; refine ⟨cB, loadVal_cell64 (by framecalc using hflatB),
    lcNumH, qp_array64_load_idx hm1Lt (by framecalc using hflatB),
    hdB, loadVal_cell64 (by framecalc using hflatB), ?_⟩
  refine wp_join_state0 (α := Unit) (fun _ m1 =>
    ∃ (st1 : PoolState) (ar1 : ArenaState) (allocG1 : Nat) (dG1 : BitVec 64 → Prop),
      st1.Wf ∧ st.Extends st1 ∧ ar1.Wf ∧ ar.Extends ar1 ∧
      ar.Conserves ar1 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                       (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT k) ∧
      ((g = 0#64 ∨ B.length ≤ allocG) → ar1 = ar ∧ dG1 = dG ∧ allocG1 = allocG) ∧
      (FlintPolyCtxPtrs ctx pool arena st1 ar1 ⋆ FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆
       FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
       WithDom (FmpqPolyAtCap st1 a [] allocA) dA ⋆
       WithDom (FmpqPolyAtCap st1 b B allocB) dB ⋆ R) m1)
    (fun _ _ m1 ⟨st1, ar1, allocG1, dG1, hwf1, hExt01, har1, hAExt1, hCons1, hNoR1, hm1⟩ => ?_)
    (fun Jg hJg => ?_)
  · wp_unfold
    refine wp_join_state0 (α := Unit) (fun _ m2 =>
      (FlintPolyCtxPtrs ctx pool arena st1 ar1 ⋆ FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆
       FmpqPolyOptAtCap st1 s [] allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
       WithDom (FmpqPolyAtCap st1 a [] allocA) dA ⋆
       WithDom (FmpqPolyAtCap st1 b B allocB) dB ⋆ R) m2)
      (fun _ _ m2 hm2 => ?_) (fun Js hJs => ?_)
    · wp_unfold
      refine wp_join_state0 (α := Unit) (fun _ m3 =>
        ∃ (st3 : PoolState) (ar3 : ArenaState) (allocT3 : Nat) (dT3 : BitVec 64 → Prop),
          st3.Wf ∧ st.Extends st3 ∧ ar3.Wf ∧ ar.Extends ar3 ∧
          ar.Conserves ar3 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
                           (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT3 k) ∧
          ((g = 0#64 ∨ B.length ≤ allocG) → (t = 0#64 ∨ 1 ≤ allocT) →
            ar3 = ar ∧ dG1 = dG ∧ dT3 = dT ∧ allocG1 = allocG ∧ allocT3 = allocT) ∧
          (FlintPolyCtxPtrs ctx pool arena st3 ar3 ⋆ FmpqPolyOptAtCap st3 g G allocG1 dG1 ⋆
           FmpqPolyOptAtCap st3 s [] allocS dS ⋆ FmpqPolyOptAtCap st3 t T allocT3 dT3 ⋆
           WithDom (FmpqPolyAtCap st3 a [] allocA) dA ⋆
           WithDom (FmpqPolyAtCap st3 b B allocB) dB ⋆ R) m3)
        (fun _ _ m3 ⟨st3, ar3, allocT3, dT3, hwf3, hExt03, har3, hAExt3, hCons3, hNoR3, hm3⟩ => by
          wp_unfold
          exact (hQ 1#64 st3 ar3 allocG1 allocS allocT3 dG1 dS dT3 m3 (Or.inr rfl) hwf3 hExt03 har3
            hAExt3 hCons3 (fun hg _ ht =>
              let ⟨h1, h2, h3, h4, h5⟩ := hNoR3 hg ht; ⟨h1, h2, rfl, h3, h4, rfl, h5⟩)).1
            rfl G [] T hxgcdA0 hm3)
        (fun Jt hJt => ?_)
      fbranch htNz ht0
      · have htNe : t ≠ 0#64 := htNz
        rw [qp_xgcd_optSlot_some htNe] at hm2
        have hm2U := qp_ctxPtrs_unpack
          (by framecalc using hm2 : (FlintPolyCtxPtrs ctx pool arena st1 ar1 ⋆ _) m2)
        obtain ⟨cT0, hdT0, nT0, wsT0, hnT0, hwsT0L, hltT0, hdT0', hflatT⟩ :=
          fmpqPolySlotCap_withDom_unpack
            (by framecalc using hm2U : (WithDom (FmpqPolySlotCap t allocT) dT ⋆ _) m2)
        have hbufT := fmpqPolyBufAt_withDom_pack (p := t) (cPtr := cT0) (hd := hdT0) (n := nT0)
          (ws := wsT0) (D := dT) (by omega) (by omega) (by simpa [hwsT0L] using hdT0')
          (by simpa [hwsT0L] using hflatT)
        refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar1, nT0, hdT0, wsT0, dT,
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
           FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆ FmpqPolyOptAtCap st1 s [] allocS dS ⋆
           WithDom (FmpqPolyAtCap st1 a [] allocA) dA ⋆
           WithDom (FmpqPolyAtCap st1 b B allocB) dB ⋆ R),
          har1, by framecalc using hbufT, ?_⟩
        dsimp only; intro rcF ar3 wsT3 dT3 mF hrcF har3 hExt13 hCons13 hNoR13
        have hAExt3 := ArenaState.Extends.trans hAExt1 hExt13
        have hC3 : ar.Conserves ar3 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
            (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT3 k) :=
          ArenaState.Conserves.trans hAExt1 hExt13 har3 hCons1
            (ArenaState.Conserves.congr (fun k => by dsimp [optDom]; grind)
              (fun k => by dsimp [optDom]; grind)
              (ArenaState.Conserves.or_left
                (dE := fun k => optDom g dG1 k ∨ optDom s dS k) hCons13))
        have hNoR3 : (g = 0#64 ∨ B.length ≤ allocG) → (t = 0#64 ∨ 1 ≤ allocT) →
            ar3 = ar ∧ dG1 = dG ∧ dT3 = dT ∧ allocG1 = allocG ∧ wsT3.length = allocT := by
          intro hg ht
          obtain ⟨h1, h2, h3⟩ := hNoR1 hg
          obtain ⟨h4, h5, h6⟩ := hNoR13 (by have := ht.resolve_left htNe; rw [hwsT0L]; exact this)
          exact ⟨h4.trans h1, h2, h5, h3, h6 ▸ hwsT0L⟩
        constructor
        · intro _ _ hge1 _ hmF; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          have hslotT := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
            (by framecalc using hmF : (WithDom (FmpqPolyBufAt t nT0 hdT0 wsT3) dT3 ⋆ _) mF)
          obtain ⟨cT3, hldCT, hst0, hstD, hstL, hrawT⟩ := qp_xgcd_write_const_raw (m := mF)
            (by change 1 ≤ wsT3.length; exact hge1) hlcNz
            (BigInt.Denotes.mono hExt01 hddB) (BigInt.Denotes.mono hExt01 hlcDen)
            (by framecalc using hslotT)
          refine ⟨cT3, hldCT, by simpa using hst0, by simpa using hstD, by simpa using hstL, ?_⟩
          have hrawT' : (WithDom (FmpqPolyRawAtCap st1 t [(db : Int)]
                (csB.getD (csB.length - 1) 0) wsT3.length) dT3 ⋆
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
               FlintArenaAt arena ar3 ⋆ FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆
               FmpqPolyOptAtCap st1 s [] allocS dS ⋆ WithDom (FmpqPolyAtCap st1 a [] allocA) dA ⋆
               WithDom (FmpqPolyAtCap st1 b B allocB) dB ⋆ R))
              (storeMem (storeMem (storeMem mF i64 (cT3 + 0 * 8) hdB) i64 (t + 8) lcNumH)
                i64 (t + 16) 1) := by
            simpa using (by framecalc using hrawT : (WithDom (FmpqPolyRawAtCap st1 t [(db : Int)]
                (csB.getD (csB.length - 1) 0) wsT3.length) dT3 ⋆
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st1 ⋆
               FlintArenaAt arena ar3 ⋆ FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆
               FmpqPolyOptAtCap st1 s [] allocS dS ⋆ WithDom (FmpqPolyAtCap st1 a [] allocA) dA ⋆
               WithDom (FmpqPolyAtCap st1 b B allocB) dB ⋆ R))
              (storeMem (storeMem (storeMem mF i64 cT3 hdB) i64 (t + 8#64) lcNumH)
                i64 (t + 16#64) 1#64))
          refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, [(db : Int)], csB.getD (csB.length - 1) 0, wsT3.length, dT3, _, hwf1,
            by framecalc using hrawT', ?_⟩
          dsimp only; intro rcC st3 m3 hrcC hwf3 hExt13p
          have hExt03 := PoolState.Extends.trans hExt01 hExt13p
          constructor
          · intro _ hm3; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hTeq : qPolyNormalise (List.map
                (fun c : Int => (c : Rat) / (csB.getD (csB.length - 1) 0 : Rat)) [(db : Int)]) =
                T := rfl
            rw [hTeq] at hm3
            have hm3G := qp_xgcd_optAt_mono hExt13p
              (by framecalc using hm3 : (FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆ _) m3)
            have hm3S := qp_xgcd_optAt_mono hExt13p
              (by framecalc using hm3G : (FmpqPolyOptAtCap st1 s [] allocS dS ⋆ _) m3)
            have hm3A := qp_xgcd_atCap_mono hExt13p
              (by framecalc using hm3S : (WithDom (FmpqPolyAtCap st1 a [] allocA) dA ⋆ _) m3)
            have hm3B := qp_xgcd_atCap_mono hExt13p
              (by framecalc using hm3A : (WithDom (FmpqPolyAtCap st1 b B allocB) dB ⋆ _) m3)
            refine hJt () m3
              ⟨st3, ar3, wsT3.length, dT3, hwf3, hExt03, har3, hAExt3, hC3, hNoR3, ?_⟩
            rw [qp_xgcd_optAt_some htNe]; exact qp_xgcd_base_pack (by framecalc using hm3B)
          · intro _ hm3; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have hm3G := qp_xgcd_optAt_to_slot
              (by framecalc using hm3 : (FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆ _) m3)
            have hm3S := qp_xgcd_optAt_to_slot
              (by framecalc using hm3G : (FmpqPolyOptAtCap st1 s [] allocS dS ⋆ _) m3)
            have hm3A := qp_xgcd_atCap_mono hExt13p
              (by framecalc using hm3S : (WithDom (FmpqPolyAtCap st1 a [] allocA) dA ⋆ _) m3)
            have hm3B := qp_xgcd_atCap_mono hExt13p
              (by framecalc using hm3A : (WithDom (FmpqPolyAtCap st1 b B allocB) dB ⋆ _) m3)
            refine (hQ 0#64 st3 ar3 allocG1 allocS wsT3.length dG1 dS dT3 m3 (Or.inl rfl) hwf3
              hExt03 har3 hAExt3 hC3 (fun hg _ ht =>
                let ⟨h1, h2, h3, h4, h5⟩ := hNoR3 hg ht; ⟨h1, h2, rfl, h3, h4, rfl, h5⟩)).2
              rfl ?_
            rw [qp_xgcd_optSlot_some htNe]; exact qp_xgcd_base_pack (by framecalc using hm3B)
        · intro _ _ _ hmF; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hslotT := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
            (by framecalc using hmF : (WithDom (FmpqPolyBufAt t nT0 hdT0 wsT0) dT ⋆ _) mF)
          have hG := qp_xgcd_optAt_to_slot
            (by framecalc using hslotT : (FmpqPolyOptAtCap st1 g G allocG1 dG1 ⋆ _) mF)
          have hS := qp_xgcd_optAt_to_slot
            (by framecalc using hG : (FmpqPolyOptAtCap st1 s [] allocS dS ⋆ _) mF)
          refine (hQ 0#64 st1 ar1 allocG1 allocS allocT dG1 dS dT mF (Or.inl rfl) hwf1 hExt01
            har1 hAExt1 hCons1 (fun hg _ _ =>
              let ⟨h1, h2, h3⟩ := hNoR1 hg; ⟨h1, h2, rfl, rfl, h3, rfl, rfl⟩)).2 rfl ?_
          rw [qp_xgcd_optSlot_some htNe, ← hwsT0L]; exact qp_xgcd_base_pack (by framecalc using hS)
      · subst ht0
        refine hJt () m2 ⟨st1, ar1, allocT, dT, hwf1, hExt01, har1, hAExt1, hCons1,
          fun hg _ => let ⟨h1, h2, h3⟩ := hNoR1 hg; ⟨h1, h2, rfl, h3, rfl⟩,
          by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm2⟩
    · fbranch hsNz hs0
      · have hsNe : s ≠ 0#64 := hsNz
        rw [qp_xgcd_optSlot_some hsNe] at hm1
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, allocS, dS, _, hwf1, by framecalc using hm1, ?_⟩
        dsimp only; intro m2 hm2
        change (WithDom (FmpqPolyAtCap st1 s [] allocS) dS ⋆ _) m2 at hm2
        refine hJs () m2 ?_
        rw [qp_xgcd_optAt_some hsNe]; framecalc using hm2
      · subst hs0; exact hJs () m1 (by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm1)
  · fbranch hgNz hg0
    · have hgNe : g ≠ 0#64 := hgNz
      rw [qp_xgcd_optSlot_some hgNe] at hm
      have hneGB : g ≠ b := qp_xgcd_slot_at_ne (m := m) (by framecalc using hm)
      refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar, B, allocG, allocB, dG, dB,
        (FmpqPolyOptSlotCap s allocS dS ⋆ FmpqPolyOptSlotCap t allocT dT ⋆
         WithDom (FmpqPolyAtCap st a [] allocA) dA ⋆ R), hwf, harWf, ?_, ?_⟩
      · unfold FmpqPolyUnaryCapPre; simp only [hneGB, ↓reduceIte]; framecalc using hm
      dsimp only; intro rcM st1 ar1 allocG1 dG1 m1 hrcM hwf1 hExt01 har1 hAExt1 hCons1 hNoR1
      have hC1 : ar.Conserves ar1 (fun k => optDom g dG k ∨ optDom s dS k ∨ optDom t dT k)
          (fun k => optDom g dG1 k ∨ optDom s dS k ∨ optDom t dT k) :=
        ArenaState.Conserves.congr (fun k => by dsimp [optDom]; grind)
          (fun k => by dsimp [optDom]; grind)
          (ArenaState.Conserves.or_right (dE := fun k => optDom s dS k ∨ optDom t dT k) hCons1)
      constructor
      · intro _ hm1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1
        simp only [hneGB, ↓reduceIte] at hm1
        have hm1A := qp_xgcd_atCap_mono hExt01
          (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st a [] allocA) dA ⋆ _) m1)
        refine hJg () m1 ⟨st1, ar1, allocG1, dG1, hwf1, hExt01, har1, hAExt1, hC1,
          fun hg => hNoR1 (hg.resolve_left hgNe), ?_⟩
        rw [qp_xgcd_optAt_some hgNe]; framecalc using hm1A
      · intro _ hm1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1
        simp only [hneGB, ↓reduceIte] at hm1
        have hm1A := qp_xgcd_atCap_mono hExt01
          (by framecalc using hm1 : (WithDom (FmpqPolyAtCap st a [] allocA) dA ⋆ _) m1)
        refine (hQ 0#64 st1 ar1 allocG1 allocS allocT dG1 dS dT m1 (Or.inl rfl) hwf1 hExt01 har1
          hAExt1 hC1 (fun hg _ _ =>
            let ⟨h1, h2, h3⟩ := hNoR1 (hg.resolve_left hgNe); ⟨h1, h2, rfl, rfl, h3, rfl, rfl⟩)).2
          rfl ?_
        rw [qp_xgcd_optSlot_some hgNe]; framecalc using hm1A
    · subst hg0
      refine hJg () m ⟨st, ar, allocG, dG, hwf, PoolState.Extends.refl st, harWf,
        ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar _, fun _ => ⟨rfl, rfl, rfl⟩,
        by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm⟩


end LeanQbe.T.Examples.Flint.Proofs
