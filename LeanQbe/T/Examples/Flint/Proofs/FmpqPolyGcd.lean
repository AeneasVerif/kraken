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
# FrameCalc WP Proofs for FLINT `fmpq_poly` GCD, XGCD, & Modular Inverse

Verifies `fmpq_poly_gcd`, `fmpq_poly_xgcd`, and `fmpq_poly_invmod` (`19`, `21`, `22` in
`Flint/Src/FmpqPoly.lean`) using `<= std3` FrameCalc WP proofs (`0` `sorry`).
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

/-! ## 1. Pure GCD / XGCD / Invmod Math & Reusable Temp-Allocation Helpers -/

private theorem qp_gcd_zero_zero : qPolyIsGcd qPolyZero [] [] :=
  ⟨qPolyIsNormal_nil, Or.inl ⟨rfl, rfl, rfl⟩, qPolyDivides_zero _, qPolyDivides_zero _,
   fun d _ _ => qPolyDivides_zero d⟩

private theorem qp_gcd_zero_left {B : FmpqPoly} (hB : qPolyIsNormal B) (hBne : B ≠ []) :
    qPolyIsGcd (qPolyMakeMonic B) [] B :=
  qPolyIsGcd_of_common_div_zero hB hBne (fun d => ⟨fun h => h.2, fun h => ⟨qPolyDivides_zero d, h⟩⟩)

private theorem qp_gcd_zero_right {A : FmpqPoly} (hA : qPolyIsNormal A) (hAne : A ≠ []) :
    qPolyIsGcd (qPolyMakeMonic A) A [] :=
  qPolyIsGcd_of_common_div_zero hA hAne (fun d => ⟨fun h => h.1, fun h => ⟨h, qPolyDivides_zero d⟩⟩)

private theorem qp_gcd_rem_min_bound {Q R0 R1 R2 : FmpqPoly} {minl : Nat}
    (hR0 : qPolyIsNormal R0) (hR1 : qPolyIsNormal R1) (hR0ne : R0 ≠ []) (hR1ne : R1 ≠ [])
    (hmin : min R0.length R1.length ≤ minl) (hdiv : qPolyDivremSpec Q R2 R0 R1) :
    (R2 = [] → R1.length ≤ minl) ∧ min R1.length R2.length ≤ minl ∧ R2.length < R1.length := by
  have ⟨hqLt, _⟩ := qPolyDivrem_q_length hR0 hR1 hdiv
  rcases hdiv with ⟨_, _, _, hR2Deg, hEq⟩
  rw [← hR1] at hR2Deg hEq
  rw [← hR0] at hEq
  have hR1Pos : 1 ≤ R1.length := by cases R1 with | nil => exact absurd rfl hR1ne | cons _ _ => simp
  have hlt : R2.length < R1.length := by
    rcases hR2Deg with rfl | h
    · simp; omega
    · exact h
  refine ⟨fun hR20 => ?_, ?_, hlt⟩
  · subst hR20
    have hdiv10 : qPolyDivides R1 R0 := by
      refine ⟨Q, ?_⟩
      rw [← hR0, hEq]
      apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) (qPolyIsNormal_mul _ _)
      intro z; rw [evalQPolyComplex_add, evalQPolyComplex_nil]; simp only [cAdd_eq]; grind
    have hle := qPolyDivides_length_le hR1 hR0 hR0ne hdiv10
    omega
  · by_cases hlt01 : R0.length < R1.length
    · rw [(hqLt hlt01).2]; omega
    · omega

private theorem qp_gcd_scale_len {c : Rat} {P : FmpqPoly} (hP : qPolyIsNormal P) (hc : c ≠ 0) :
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

private theorem qp_gcd_makeMonic_len {P : FmpqPoly} (hP : qPolyIsNormal P) :
    (qPolyMakeMonic P).length = P.length := by
  by_cases h0 : P = []
  · subst h0; rfl
  · have hlc : qPolyLead P ≠ 0 := qPolyLead_ne_zero hP h0
    have hinv : (1 : Rat) / qPolyLead P ≠ 0 := by grind
    have hm : qPolyMakeMonic P = qPolyScale ((1 : Rat) / qPolyLead P) P := by
      unfold qPolyMakeMonic; rw [← hP]; cases P with | nil => exact absurd rfl h0 | cons _ _ => rfl
    rw [hm]; exact qp_gcd_scale_len hP hinv

private theorem qp_xgcd_base_zero_zero : qPolyXgcdSpec [] [] [] [] [] :=
  ⟨qp_gcd_zero_zero, qPolyIsNormal_nil, qPolyIsNormal_nil, rfl⟩

private theorem qp_xgcd_base_b0 {A : FmpqPoly} {csA : FmpzPoly} {da : Nat}
    (hda : 0 < da) (hnA : zPolyIsNormal csA) (hAne : csA ≠ []) (hPA : A = qPolyOfZPoly csA da) :
    let lcNum := csA.getD (csA.length - 1) 0
    lcNum ≠ 0 ∧
    qPolyXgcdSpec (qPolyMakeMonic A)
      (qPolyNormalise [((da : Int) : Rat) / (lcNum : Rat)]) [] A [] := by
  intro lcNum
  have hlcNz : lcNum ≠ 0 := zPolyIsNormal_last_ne_zero hnA hAne
  have hAnorm : qPolyIsNormal A := by rw [hPA]; exact qPolyOfZPoly_isNormal _ _
  have hAneQ : A ≠ [] := fun h => hAne ((qPolyOfZPoly_eq_nil_iff hnA hda).mp (hPA ▸ h))
  refine ⟨hlcNz, qp_gcd_zero_right hAnorm hAneQ, qPolyIsNormal_normalise _, qPolyIsNormal_nil, ?_⟩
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

private theorem qp_xgcd_base_a0 {B : FmpqPoly} {csB : FmpzPoly} {db : Nat}
    (hdb : 0 < db) (hnB : zPolyIsNormal csB) (hBne : csB ≠ []) (hPB : B = qPolyOfZPoly csB db) :
    let lcNum := csB.getD (csB.length - 1) 0
    lcNum ≠ 0 ∧
    qPolyXgcdSpec (qPolyMakeMonic B)
      [] (qPolyNormalise [((db : Int) : Rat) / (lcNum : Rat)]) [] B := by
  intro lcNum
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hBneQ : B ≠ [] := fun h => hBne ((qPolyOfZPoly_eq_nil_iff hnB hdb).mp (hPB ▸ h))
  obtain ⟨hlcNz, _, hSnorm, _, hbez⟩ := qp_xgcd_base_b0 hdb hnB hBne hPB
  refine ⟨hlcNz, qp_gcd_zero_left hBnorm hBneQ, qPolyIsNormal_nil, hSnorm, ?_⟩
  apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) (qPolyMakeMonic_isMonic hBnorm hBneQ).1
  intro z
  have hz := congrArg (fun p => evalQPolyComplex p z) hbez
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul,
      evalQPolyComplex_nil] at hz
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_nil]
  simp only [cMul_eq, cAdd_eq] at hz ⊢; grind

private theorem qp_invmod_deg0 {A B : FmpqPoly} (hB : qPolyIsNormal B) (hB1 : B.length = 1) :
    qPolyInvmodSpec [] A B := by
  have hBne : B ≠ [] := by intro h; rw [h] at hB1; simp at hB1
  refine ⟨by rw [← hB]; exact hBne, qPolyIsNormal_nil, Or.inl rfl,
    Or.inl ⟨by rw [← hB]; exact hB1, rfl⟩⟩

private theorem qp_alloc_temp_step {arena p : BitVec 64} {ar0 arK arN : ArenaState}
    {cap : Nat} {dAcc : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (_har0Wf : ar0.Wf) (_harKWf : arK.Wf) (harNWf : arN.Wf)
    (hExt0K : ar0.clearRetired.Extends arK) (hExtKN : arK.Extends arN)
    (hcov : ∀ k, (dAcc k ∨ arK.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k)
    (hRes : (p = 0#64 ∧ arK.Conserves arN (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arena arN ⋆ MemDom dAcc ⋆ R) m) ∨
      (p = arK.bufPtr + BitVec.ofNat 64 arK.top ∧ p ≠ 0#64 ∧
        arN = arK.bump (32 + 8 * cap) ∧
        (FlintArenaAt arena arN ⋆
         WithDom (FmpqPolySlotCap p cap) (inRange p (32 + 8 * cap)) ⋆ MemDom dAcc ⋆ R) m)) :
    ∃ dP : BitVec 64 → Prop,
      ar0.clearRetired.Extends arN ∧
      (∀ k, ((dAcc k ∨ dP k) ∨ arN.retired k) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k) ∧
      (p = 0#64 → (FlintArenaAt arena arN ⋆ MemDom (fun k => dAcc k ∨ dP k) ⋆ R) m) ∧
      (p ≠ 0#64 → dP = inRange p (32 + 8 * cap) ∧
        (FlintArenaAt arena arN ⋆ WithDom (FmpqPolySlotCap p cap) dP ⋆ MemDom dAcc ⋆ R) m) := by
  have hExt0N := ArenaState.Extends.trans hExt0K hExtKN
  rcases hRes with ⟨rfl, hConsN, hmN⟩ | ⟨hpEq, hpNe, hEqN, hmN⟩
  · refine ⟨fun _ => False, hExt0N, fun k => ?_, fun _ => ?_, fun h => absurd rfl h⟩
    · have h1 := hcov k
      have h2 : arN.retired k ↔ arK.retired k ∨ arK.Delta arN k := by
        simpa [ArenaState.Conserves] using hConsN k
      have hd := ArenaState.Delta.trans hExt0K hExtKN harNWf k
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k ∨ arK.Delta arN k at hd
      grind
    · rw [memDom_congr (fun k => Iff.of_eq (or_false (dAcc k)))]; exact hmN
  · refine ⟨inRange p (32 + 8 * cap), hExt0N, fun k => ?_, fun h => absurd h hpNe,
      fun _ => ⟨rfl, hmN⟩⟩
    have h1 := hcov k
    have hd := ArenaState.Delta.trans hExt0K hExtKN harNWf k
    change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k ∨ arK.Delta arN k at hd
    have hret : arN.retired k ↔ arK.retired k := by rw [hEqN]; rfl
    have hdk : arK.Delta arN k ↔ inRange p (32 + 8 * cap) k := by
      rw [hEqN, hpEq]; simp [ArenaState.Delta, ArenaState.bump]
    grind

private theorem qp_set_one_inplace {st : PoolState} {p : BitVec 64} {P : FmpqPoly} {alloc : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hal : 1 ≤ alloc) (hm : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ R) m) :
    ∃ cPtr : BitVec 64,
      loadVal m i64 p = some cPtr ∧
      storeOk m i64 cPtr ∧
      storeOk (storeMem m i64 cPtr 3#64) i64 (p + 8#64) ∧
      storeOk (storeMem (storeMem m i64 cPtr 3#64) i64 (p + 8#64) 3#64) i64 (p + 16#64) ∧
      (WithDom (FmpqPolyAtCap st p qPolyOne alloc) dP ⋆ R)
        (storeMem (storeMem (storeMem m i64 cPtr 3#64) i64 (p + 8#64) 3#64)
          i64 (p + 16#64) 1#64) := by
  obtain ⟨_, _, cPtr, hd, hs, tail, _, _, _, _, _, _, hlen, halEq, hlt, _, _, hdP, hflat⟩ :=
    fmpqPolyAtCap_withDom_unpack hm
  let ws := hs ++ tail
  have hwsLen : ws.length = alloc := by simp [ws, halEq]
  have h0lt : 0 < ws.length := by omega
  have hldC : loadVal m i64 p = some cPtr := loadVal_cell64 (by framecalc using hflat)
  obtain ⟨hst0, hm1⟩ := store_array64 (i := 0) (v := 3#64) h0lt
    (by framecalc using hflat : (array64 cPtr ws ⋆ _) m)
  have hadd0 : cPtr + BitVec.ofNat 64 (8 * 0) = cPtr := by simp
  rw [hadd0] at hst0 hm1
  obtain ⟨hstD, hm2⟩ := store_cell64 3#64
    (by framecalc using hm1 : (cell64 (p + 8#64) hd ⋆ _) (storeMem m i64 cPtr 3#64))
  obtain ⟨hstL, hm3⟩ := store_cell64 1#64
    (by framecalc using hm2 : (cell64 (p + 16#64) _ ⋆ _)
      (storeMem (storeMem m i64 cPtr 3#64) i64 (p + 8#64) 3#64))
  have hwsSet : ws.set 0 3#64 = [3#64] ++ (ws.set 0 3#64).drop 1 := by
    cases hws : ws with
    | nil => rw [hws] at h0lt; simp at h0lt
    | cons _ _ => rfl
  have hraw := fmpqPolyRawAtCap_withDom_pack (st := st) (p := p) (cPtr := cPtr) (hd := 3#64)
    (cs := [1]) (den := 1) (hs := [3#64]) (tail := (ws.set 0 3#64).drop 1)
    (alloc := alloc) (D := dP) (R := R)
    (m := storeMem (storeMem (storeMem m i64 cPtr 3#64) i64 (p + 8#64) 3#64)
      i64 (p + 16#64) 1#64)
    (by decide) rfl
    (by rw [List.length_singleton, List.length_drop, List.length_set, hwsLen]; omega)
    hlt ⟨BigInt.Denotes.one st, trivial⟩ (BigInt.Denotes.one st) hdP
    (by rw [← hwsSet]; exact (by framecalc using hm3))
  refine ⟨cPtr, hldC, hst0, hstD, hstL, withDom_mono_pred (fun _ hr => ?_) hraw⟩
  refine ⟨[1], 1, Nat.zero_lt_one, rfl, fun h => absurd h (by decide),
    fun _ => by decide, ?_, hr⟩
  unfold qPolyOne qPolyOfZPoly; simp only [List.map_cons, List.map_nil, qPolyNormalise]
  have h1 : ((1 : Int) : Rat) / ((1 : Nat) : Rat) = 1 := by grind
  rw [h1]; simp

private theorem qp_atCap_to_memDom_frame {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ R) m) : (MemDom dP ⋆ R) m :=
  withDom_toMemDom hm

private theorem qp_slotCap_to_memDom_frame {p : BitVec 64} {alloc : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) dP ⋆ R) m) : (MemDom dP ⋆ R) m :=
  withDom_toMemDom hm

private theorem qp_atCap_sep_ne {st1 st2 : PoolState} {p q : BitVec 64} {P Q : FmpqPoly}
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

private theorem qp_slot_atCap_sep_ne {st : PoolState} {p q : BitVec 64} {Q : FmpqPoly}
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

/-! ## 2. `fmpq_poly_gcd` WP Proof (`19`) -/

private def GcdDoneInv (ctx pool arena g a b r0 r1 r2 : BitVec 64)
    (st0 : PoolState) (arT : ArenaState) (ar1 : ArenaState) (A B : FmpqPoly)
    (allocG1 allocA allocB maxl minl : Nat)
    (dG1 dA dB d0 d1 d2 : BitVec 64 → Prop) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (stD : PoolState) (R0 : FmpqPoly),
    stD.Wf ∧ st0.Extends stD ∧ qPolyIsNormal R0 ∧ R0 ≠ [] ∧ R0.length ≤ minl ∧
    qPolyIsGcd (qPolyMakeMonic R0) A B ∧
    (FlintPolyCtxPtrs ctx pool arena stD arT ⋆ MemDom ar1.retired ⋆
     WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
     WithDom (FmpqPolyAtCap stD r0 R0 maxl) d0 ⋆
     WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆
     WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
     WithDom (FmpqPolyAtCap st0 a A allocA) dA ⋆
     WithDom (FmpqPolyAtCap st0 b B allocB) dB ⋆ R) m

private abbrev gcdLoopAndFinishExpr (ctx arena savedTop loopTop g r0 r1 r2 : Val i64) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_make_monic"
        (Arg.var ctx, Arg.var g, Arg.var r0, ()) fun p =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
      Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.var p.fst, ()))) Blocks.nil)
    fun Jdone =>
    Expr.group (sig := [[]])
      (fun Jw => Blocks.cons (fun _ =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r1, Arg.imm 16, ())) fun p1 =>
        Expr.load i64 (Arg.var p1.fst) fun l1 =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl) (Arg.var l1, Arg.imm 0, ()))
          fun pg =>
        Expr.jnz (Arg.var pg.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r1, Arg.imm 16, ())) fun p2 =>
           Expr.load i64 (Arg.var p2.fst) fun l2 =>
           Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var l2, Arg.imm 1, ()))
             fun pe =>
           Expr.jnz (Arg.var pe.fst)
             (Expr.load i64 (Arg.var r0) fun c0 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun pm0 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var c0, Arg.var pm0.fst, ())) fun pa0 =>
              Expr.store (t := i64) (Arg.imm 3) (Arg.var pa0.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r0, Arg.imm 8, ())) fun pd0 =>
                 Expr.store (t := i64) (Arg.imm 3) (Arg.var pd0.fst)
                   (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r0, Arg.imm 16, ())) fun pl0 =>
                    Expr.store (t := i64) (Arg.imm 1) (Arg.var pl0.fst) (Expr.jump Jdone.fst ()))))
             (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpq_poly_rem"
                (Arg.var ctx, Arg.var r2, Arg.var r0, Arg.var r1, ()) fun pr =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                  (Arg.var pr.fst, Arg.imm 0, ())) fun pzr =>
              Expr.jnz (Arg.var pzr.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
                 Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ())))
                (Expr.group (sig := [[]])
                   (fun _ => Blocks.cons (fun _ =>
                     Expr.group (sig := [[]])
                       (fun _ => Blocks.cons (fun _ =>
                         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ()))
                           fun pt =>
                         Expr.store (Arg.var savedTop) (Arg.var pt.fst)
                           (Expr.ret (Arg.imm 0, ()))) Blocks.nil)
                       fun Jsf =>
                       Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                         (Arg.var arena, Arg.var r0, Arg.var r1, ()) fun ps1 =>
                       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                           (Arg.var ps1.fst, Arg.imm 0, ())) fun pzs1 =>
                       Expr.jnz (Arg.var pzs1.fst) (Expr.jump Jsf.fst ())
                         (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
                            (Arg.var arena, Arg.var r1, Arg.var r2, ()) fun ps2 =>
                          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                              (Arg.var ps2.fst, Arg.imm 0, ())) fun pzs2 =>
                          Expr.jnz (Arg.var pzs2.fst) (Expr.jump Jsf.fst ())
                            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ()))
                               fun pt =>
                             Expr.store (Arg.var loopTop) (Arg.var pt.fst)
                               (Expr.jump Jw.fst ())))) Blocks.nil)
                   fun Jm =>
                   Expr.let_ (Op.mk (OpCode.add i64) (Arg.var r2, Arg.imm 16, ())) fun p2l =>
                   Expr.load i64 (Arg.var p2l.fst) fun l2r =>
                   Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
                       (Arg.var l2r, Arg.imm 0, ())) fun pg2 =>
                   Expr.jnz (Arg.var pg2.fst)
                     (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_make_monic"
                        (Arg.var ctx, Arg.var r2, Arg.var r2, ()) fun pm =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                          (Arg.var pm.fst, Arg.imm 0, ())) fun pzm =>
                      Expr.jnz (Arg.var pzm.fst)
                        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun pt =>
                         Expr.store (Arg.var savedTop) (Arg.var pt.fst) (Expr.ret (Arg.imm 0, ())))
                        (Expr.jump Jm.fst ()))
                     (Expr.jump Jm.fst ()))))
          (Expr.jump Jdone.fst ())) Blocks.nil)
      fun Jw => Expr.jump Jw.fst ()

private theorem gcd_loop_and_finish_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMonic : Γ.Has "fmpq_poly_make_monic" fmpqPolyMakeMonicSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {ctx pool arena g a b r0 r1 r2 : Val i64} {st st2 : PoolState} {ar1 arT3 : ArenaState}
    {A B : FmpqPoly} {allocG1 allocA allocB maxl minl : Nat}
    {dG1 dA dB d0 d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m8 : Mem 64}
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2) (harT3 : arT3.Wf)
    (hExt0T3 : ar1.clearRetired.Extends arT3)
    (hAnorm : qPolyIsNormal A) (hBnorm : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hmaxA : A.length ≤ maxl) (hmaxB : B.length ≤ maxl)
    (hminAB : min A.length B.length ≤ minl) (hminG : minl ≤ allocG1)
    (hminPos : 1 ≤ minl) (hmaxPos : 1 ≤ maxl) (hr2_ne : r2 ≠ 0#64)
    (hcovAll : ∀ k, ((d0 k ∨ d1 k ∨ d2 k) ∨ arT3.retired k) ↔
      inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k)
    (hm8 : (FlintPolyCtxPtrs ctx pool arena st2 arT3 ⋆ MemDom ar1.retired ⋆
      WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
      WithDom (FmpqPolyAtCap st2 r0 (qPolyMakeMonic A) maxl) d0 ⋆
      WithDom (FmpqPolyAtCap st2 r1 (qPolyMakeMonic B) maxl) d1 ⋆
      WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
      WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R) m8)
    (hSuccess : ∀ {stF : PoolState} {G : FmpqPoly} {mF : Mem 64},
      stF.Wf → st.Extends stF → qPolyIsGcd G A B →
      (FlintPolyCtxAt ctx stF ar1 ⋆ WithDom (FmpqPolyAt stF g G) dG1 ⋆
       FmpqPolyAt stF a A ⋆ FmpqPolyAt stF b B ⋆ R) mF → Q (1#64, ()) mF)
    (hFail3 : ∀ {stF stA stB : PoolState} {mF : Mem 64},
      stF.Wf → st.Extends stF → stA.Extends stF → stB.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arT3 ⋆ MemDom ar1.retired ⋆
       WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
       WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆
       WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
       WithDom (FmpqPolyAtCap stA a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap stB b B allocB) dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))) :
    wp Γ Q X (gcdLoopAndFinishExpr ctx arena (BitVec.ofNat 64 ar1.top)
      (BitVec.ofNat 64 arT3.top) g r0 r1 r2) m8 := by
  dsimp only [gcdLoopAndFinishExpr]
  refine wp_join_state0 (α := Unit) (fun _ md =>
    GcdDoneInv ctx pool arena g a b r0 r1 r2 st2 arT3 ar1 A B allocG1 allocA allocB
      maxl minl dG1 dA dB d0 d1 d2 R md)
    (fun _ _ md ⟨stD, R0, hwfD, hExt2D, hR0norm, hR0ne, hR0le, hGcdR0, hmd⟩ => ?_)
    (fun Jdone hJdone => ?_)
  · have hExt0D := PoolState.Extends.trans hExt02 hExt2D
    have hneGR0 : g ≠ r0 := qp_slot_atCap_sep_ne (m := md) (by framecalc using hmd)
    wp_unfold; refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, stD, arT3, R0, allocG1, maxl, dG1, d0,
      (MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆
       WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆ WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R), hwfD, harT3, ?_, ?_⟩
    · unfold FmpqPolyUnaryCapPre; simp only [hneGR0, ↓reduceIte]; framecalc using hmd
    dsimp only; intro rcF stF arF alGF dGF mF hrcF hwfF hExtDF harF _ _ hNoRF
    have hExt2F := PoolState.Extends.trans hExt2D hExtDF
    have hExt0F := PoolState.Extends.trans hExt0D hExtDF
    obtain ⟨hArF, hAlF, hDF⟩ := hNoRF (by omega)
    rw [hArF, hAlF, hDF]
    constructor
    · intro _ hmF
      unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmF; simp only [hneGR0, ↓reduceIte] at hmF
      have hmF0 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
        (by framecalc using hmF : (WithDom (FmpqPolyAtCap stF r0 R0 maxl) d0 ⋆ _) mF)
      have hU := qp_ctxPtrs_unpack
        (by framecalc using hmF0 : (FlintPolyCtxPtrs ctx pool arena stF arT3 ⋆ _) mF)
      have h0m := qp_slotCap_to_memDom_frame
        (by framecalc using hU : (WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ _) mF)
      have h1m := qp_slotCap_to_memDom_frame
        (by framecalc using h0m : (WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆ _) mF)
      have h2m := qp_slotCap_to_memDom_frame
        (by framecalc using h1m : (WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆ _) mF)
      have h12m := memDom_merge (by framecalc using h2m : (MemDom d1 ⋆ MemDom d2 ⋆ _) mF)
      have h012m := memDom_merge
        (by framecalc using h12m : (MemDom d0 ⋆ MemDom (fun k => d1 k ∨ d2 k) ⋆ _) mF)
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT3)
        (dDead := fun k => d0 k ∨ d1 k ∨ d2 k) (m := mF) harT3 hExt0T3.1 hExt0T3.2.1
        hExt0T3.2.2.1 hcovAll (by framecalc using h012m)
      have h1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hmRel :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
         FlintArenaAt arena ar1 ⋆ _) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      have h2 := qp_withDom_atCap_to_withDom_at
        (by framecalc using h1 : (WithDom (FmpqPolyAtCap stF g (qPolyMakeMonic R0) allocG1) dG1 ⋆ _)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
      have h3 := qp_withDom_atCap_to_at (sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
        (fun _ h => ⟨FmpqPolyAtCap.mono hExt2F h.1, h.2⟩)
        (by framecalc using h2 : (WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆ _)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      have h4 := qp_withDom_atCap_to_at (sep_mono (P' := WithDom (FmpqPolyAtCap stF b B allocB) dB)
        (fun _ h => ⟨FmpqPolyAtCap.mono hExt2F h.1, h.2⟩)
        (by framecalc using h3 : (WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ _)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      wp_unfold; exact ⟨hstT, hSuccess hwfF hExt0F hGcdR0 (by framecalc using h4)⟩
    · intro _ hmF
      unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmF; simp only [hneGR0, ↓reduceIte] at hmF
      have hmF0 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
        (by framecalc using hmF : (WithDom (FmpqPolyAtCap stF r0 R0 maxl) d0 ⋆ _) mF)
      obtain ⟨hstT, hret⟩ := hFail3 (mF := mF) hwfF hExt0F hExt2F hExt2F (by framecalc using hmF0)
      wp_unfold; exact ⟨hstT, hret⟩
  · refine wp_loop_group (ts := []) (Inv := fun mu _ ml =>
      ∃ (stL : PoolState) (R0 R1 : FmpqPoly),
        stL.Wf ∧ st2.Extends stL ∧ R1.length = mu ∧
        qPolyIsNormal R0 ∧ qPolyIsNormal R1 ∧ R0 ≠ [] ∧
        R0.length ≤ maxl ∧ R1.length ≤ maxl ∧ min R0.length R1.length ≤ minl ∧
        (R1 = [] → R0.length ≤ minl) ∧
        (∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ (qPolyDivides d R0 ∧ qPolyDivides d R1)) ∧
        (FlintPolyCtxPtrs ctx pool arena stL arT3 ⋆ MemDom ar1.retired ⋆
         WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
         WithDom (FmpqPolyAtCap stL r0 R0 maxl) d0 ⋆
         WithDom (FmpqPolyAtCap stL r1 R1 maxl) d1 ⋆
         WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
         WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R) ml) ?_ ?_
    · intro _J mu _ ml ih ⟨stL, R0, R1, hwfL, hExt2L, hmu, hR0n, hR1n, hR0ne, hR0le, hR1le,
        hminL, hR1Nil, hcdL, hml⟩
      have hExt0L := PoolState.Extends.trans hExt02 hExt2L
      obtain ⟨cs1, _, _, _, _, _, _, _, _, _, _, hPl1, _, _, hlt1, _, _, _, hflat1⟩ :=
        fmpqPolyAtCap_withDom_unpack
          (by framecalc using hml : (WithDom (FmpqPolyAtCap stL r1 R1 maxl) d1 ⋆ _) ml)
      have hldL1 : loadVal ml i64 (r1 + 16#64) = some (BitVec.ofNat 64 cs1.length) :=
        loadVal_cell64 (by framecalc using hflat1)
      have hl1Nat : (BitVec.ofNat 64 cs1.length).toNat = R1.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hPl1]
      wp_unfold; refine ⟨BitVec.ofNat 64 cs1.length, hldL1, ?_⟩
      fbranch hr1Pos hr1Zero
      · have hR1pos : 0 < R1.length := by rw [← hl1Nat]; exact hr1Pos
        have hR1ne : R1 ≠ [] := fun h => by rw [h] at hR1pos; simp at hR1pos
        refine ⟨BitVec.ofNat 64 cs1.length, hldL1, ?_⟩
        fbranch hr1One hr1Gt1
        · have hR1len1 : R1.length = 1 := by
            have := congrArg BitVec.toNat hr1One; rw [hl1Nat] at this; exact this
          obtain ⟨cR0, hldC0, hst0, hstD, hstL, hmOne⟩ := qp_set_one_inplace hmaxPos
            (by framecalc using hml : (WithDom (FmpqPolyAtCap stL r0 R0 maxl) d0 ⋆ _) ml)
          have hmOne1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
            (by framecalc using hmOne : (WithDom (FmpqPolyAtCap stL r1 R1 maxl) d1 ⋆ _)
              (storeMem (storeMem (storeMem ml i64 cR0 3#64) i64 (r0 + 8#64) 3#64)
                i64 (r0 + 16#64) 1#64))
          have h1m : qPolyMakeMonic qPolyOne = qPolyOne := by
            have h1d : (1 : Rat) / 1 = 1 := by grind
            simp [qPolyMakeMonic, qPolyOne, qPolyLead, qPolyScale, qPolyNormalise, polyLastD, h1d]
          refine ⟨cR0, hldC0, by simpa using hst0, by simpa using hstD, by simpa using hstL,
            hJdone () _ ⟨stL, qPolyOne, hwfL, hExt2L, rfl, by decide, by simp [qPolyOne]; omega,
              by rw [h1m]
                 exact qPolyIsGcd_of_const_r1 hR1n hR1len1 (fun d hd => ((hcdL d).mp hd).2),
              by simpa using (by framecalc using hmOne1 :
                (FlintPolyCtxPtrs ctx pool arena stL arT3 ⋆ MemDom ar1.retired ⋆
                 WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
                 WithDom (FmpqPolyAtCap stL r0 qPolyOne maxl) d0 ⋆
                 WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆ WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
                 WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
                 WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R)
                (storeMem (storeMem (storeMem ml i64 cR0 3#64) i64 (r0 + 8#64) 3#64)
                  i64 (r0 + 16#64) 1#64))⟩⟩
        · refine wp_call_spec hRem ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, stL, arT3, R0, R1, maxl, maxl, maxl, d2, d0, d1, _,
            hwfL, harT3, hr2_ne, by framecalc using hml, ?_⟩
          dsimp only; intro rcR stR arR alR d2' mR hrcR hwfR hExtLR harR _ _ hNoRR
          have hExt2R := PoolState.Extends.trans hExt2L hExtLR
          have hExt0R := PoolState.Extends.trans hExt0L hExtLR
          obtain ⟨hArR, hAlR, hDR⟩ := hNoRR (by split <;> omega)
          rw [hArR, hAlR, hDR]
          constructor
          · intro _ R2 ⟨Qp, hdiv⟩ hmR; wp_unfold
            refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            obtain ⟨hR2NilB, hminN, hR2lt⟩ :=
              qp_gcd_rem_min_bound hR0n hR1n hR0ne hR1ne hminL hdiv
            have hR2n : qPolyIsNormal R2 := hdiv.2.2.1
            refine wp_join_state0 (α := Unit) (fun _ mM =>
              ∃ (stM : PoolState) (R2' : FmpqPoly),
                stM.Wf ∧ stR.Extends stM ∧ qPolyIsNormal R2' ∧ R2'.length = R2.length ∧
                (∀ d, qPolyDivides d R2' ↔ qPolyDivides d R2) ∧
                (FlintPolyCtxPtrs ctx pool arena stM arT3 ⋆ MemDom ar1.retired ⋆
                 WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
                 WithDom (FmpqPolyAtCap stM r0 R0 maxl) d0 ⋆
                 WithDom (FmpqPolyAtCap stM r1 R1 maxl) d1 ⋆
                 WithDom (FmpqPolyAtCap stM r2 R2' maxl) d2 ⋆
                 WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
                 WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R) mM)
              (fun _ _ mM ⟨stM, R2', hwfM, hExtRM, hR2'n, hR2'L, hR2'div, hmM⟩ => ?_)
              (fun Jm hJm => ?_)
            · have hExt2M := PoolState.Extends.trans hExt2R hExtRM
              have hExt0M := PoolState.Extends.trans hExt0R hExtRM
              have hne01 : r0 ≠ r1 := qp_atCap_sep_ne (m := mM) (by framecalc using hmM)
              have hne12 : r1 ≠ r2 := qp_atCap_sep_ne (m := mM) (by framecalc using hmM)
              have hmM0 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                (by framecalc using hmM : (WithDom (FmpqPolyAtCap stM r0 R0 maxl) d0 ⋆ _) mM)
              have hmMU := qp_ctxPtrs_unpack
                (by framecalc using hmM0 : (FlintPolyCtxPtrs ctx pool arena stM arT3 ⋆ _) mM)
              wp_unfold
              refine wp_join_state0 (α := Unit) (fun _ mf =>
                (FlintPolyCtxPtrs ctx pool arena stM arT3 ⋆ MemDom ar1.retired ⋆
                 WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
                 WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆
                 WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
                 WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
                 WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R) mf)
                (fun _ _ mf hmf => by
                  obtain ⟨hstT, hret⟩ := hFail3 hwfM hExt0M hExt2M hExt2M hmf
                  wp_unfold; exact ⟨hstT, hret⟩)
                (fun Jsf hJsf => ?_)
              refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
              refine ⟨stM, arT3, R1, maxl, maxl, d0, d1,
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stM ⋆
                 MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
                 WithDom (FmpqPolyAtCap stM r2 R2' maxl) d2 ⋆
                 WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
                 WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R), hwfM, harT3, ?_, ?_⟩
              · unfold FmpqPolyUnaryCapPre; simp only [hne01, ↓reduceIte]; framecalc using hmMU
              dsimp only; intro rcS1 arS1 alS1 d0' mS1 hrcS1 harS1 _ _ hNoRS1
              obtain ⟨hArS1, hAlS1, hDS1⟩ := hNoRS1 hR1le
              rw [hArS1, hAlS1, hDS1]
              constructor
              · intro _ hmS1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmS1
                simp only [hne01, ↓reduceIte] at hmS1
                have hmS1s := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                  (by framecalc using hmS1 : (WithDom (FmpqPolyAtCap stM r1 R1 maxl) d1 ⋆ _) mS1)
                refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                refine ⟨stM, arT3, R2', maxl, maxl, d1, d2,
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stM ⋆
                   MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
                   WithDom (FmpqPolyAtCap stM r0 R1 maxl) d0 ⋆
                   WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
                   WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R), hwfM, harT3, ?_, ?_⟩
                · unfold FmpqPolyUnaryCapPre; simp only [hne12, ↓reduceIte]; framecalc using hmS1s
                dsimp only; intro rcS2 arS2 alS2 d1' mS2 hrcS2 harS2 _ _ hNoRS2
                obtain ⟨hArS2, hAlS2, hDS2⟩ := hNoRS2 (by omega)
                rw [hArS2, hAlS2, hDS2]
                constructor
                · intro _ hmS2; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                  unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmS2
                  simp only [hne12, ↓reduceIte] at hmS2
                  obtain ⟨hstL, hmS3⟩ := store_cell64 (BitVec.ofNat 64 arT3.top)
                    (by unfold FlintArenaAt at hmS2; framecalc using hmS2 :
                      (cell64 (arena + 8#64) (BitVec.ofNat 64 arT3.top) ⋆ _) mS2)
                  have hmS3Ar : (FlintArenaAt arena arT3 ⋆
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stM ⋆
                       MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
                       WithDom (FmpqPolyAtCap stM r0 R1 maxl) d0 ⋆
                       WithDom (FmpqPolyAtCap stM r1 R2' maxl) d1 ⋆
                       WithDom (FmpqPolyAtCap stM r2 R2' maxl) d2 ⋆
                       WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
                       WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R))
                      (storeMem mS2 i64 (arena + 8#64) (BitVec.ofNat 64 arT3.top)) := by
                    unfold FlintArenaAt; framecalc using hmS3
                  have hmS3C := qp_ctxPtrs_pack (by framecalc using hmS3Ar :
                    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stM ⋆
                     FlintArenaAt arena arT3 ⋆ _)
                      (storeMem mS2 i64 (arena + 8#64) (BitVec.ofNat 64 arT3.top)))
                  have hmS3f := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                    (by framecalc using hmS3C : (WithDom (FmpqPolyAtCap stM r2 R2' maxl) d2 ⋆ _)
                      (storeMem mS2 i64 (arena + 8#64) (BitVec.ofNat 64 arT3.top)))
                  refine ⟨hstL, ih R2'.length () _ (by omega) ⟨stM, R1, R2',
                    hwfM, hExt2M, rfl, hR1n, hR2'n, hR1ne, hR1le, by omega, by omega,
                    fun h => hR2NilB
                      (List.eq_nil_of_length_eq_zero (by rw [h] at hR2'L; simpa using hR2'L.symm)),
                    fun d => (hcdL d).trans ((qPolyDivides_divrem_iff hdiv).trans
                      ⟨fun ⟨a1, a2⟩ => ⟨a1, (hR2'div d).mpr a2⟩,
                       fun ⟨a1, a2⟩ => ⟨a1, (hR2'div d).mp a2⟩⟩),
                    by framecalc using hmS3f⟩⟩
                · intro _ hmS2; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                  unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmS2
                  simp only [hne12, ↓reduceIte] at hmS2
                  have h1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                    (by framecalc using hmS2 : (WithDom (FmpqPolyAtCap stM r0 R1 maxl) d0 ⋆ _) mS2)
                  have h2 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                    (by framecalc using h1 : (WithDom (FmpqPolyAtCap stM r2 R2' maxl) d2 ⋆ _) mS2)
                  have hP := qp_ctxPtrs_pack (by framecalc using h2 :
                    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stM ⋆
                     FlintArenaAt arena arT3 ⋆ _) mS2)
                  exact hJsf () mS2 (by framecalc using hP)
              · intro _ hmS1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmS1
                simp only [hne01, ↓reduceIte] at hmS1
                have h1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                  (by framecalc using hmS1 : (WithDom (FmpqPolyAtCap stM r1 R1 maxl) d1 ⋆ _) mS1)
                have h2 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                  (by framecalc using h1 : (WithDom (FmpqPolyAtCap stM r2 R2' maxl) d2 ⋆ _) mS1)
                have hP := qp_ctxPtrs_pack (by framecalc using h2 :
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stM ⋆
                   FlintArenaAt arena arT3 ⋆ _) mS1)
                exact hJsf () mS1 (by framecalc using hP)
            · obtain ⟨cs2, _, _, _, _, _, _, _, _, _, _, hPl2, _, _, hlt2, _, _, _, hflat2⟩ :=
                fmpqPolyAtCap_withDom_unpack
                  (by framecalc using hmR : (WithDom (FmpqPolyAtCap stR r2 R2 maxl) d2 ⋆ _) mR)
              wp_unfold
              refine ⟨BitVec.ofNat 64 cs2.length, loadVal_cell64 (by framecalc using hflat2), ?_⟩
              fbranch hr2Pos hr2Zero
              · have hR2ne : R2 ≠ [] := fun h => by
                  have h0 : (BitVec.ofNat 64 cs2.length).toNat = 0 := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← hPl2, h]; rfl
                  omega
                refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, arena, stR, arT3, R2, maxl, maxl, d2, d2,
                  (MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap g allocG1) dG1 ⋆
                   WithDom (FmpqPolyAtCap stR r0 R0 maxl) d0 ⋆
                   WithDom (FmpqPolyAtCap stR r1 R1 maxl) d1 ⋆
                   WithDom (FmpqPolyAtCap st2 a A allocA) dA ⋆
                   WithDom (FmpqPolyAtCap st2 b B allocB) dB ⋆ R), hwfR, harT3, ?_, ?_⟩
                · unfold FmpqPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hmR
                dsimp only; intro rcM stM arM alM d2'' mM hrcM hwfM hExtRM harM _ _ hNoRM
                obtain ⟨hArM, hAlM, hDM⟩ := hNoRM (by omega)
                rw [hArM, hAlM, hDM]
                constructor
                · intro _ hmM; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                  unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hmM
                  simp only [↓reduceIte] at hmM
                  have hm0 := sep_mono (P' := WithDom (FmpqPolyAtCap stM r0 R0 maxl) d0)
                    (fun _ h => ⟨FmpqPolyAtCap.mono hExtRM h.1, h.2⟩)
                    (by framecalc using hmM : (WithDom (FmpqPolyAtCap stR r0 R0 maxl) d0 ⋆ _) mM)
                  have hm1 := sep_mono (P' := WithDom (FmpqPolyAtCap stM r1 R1 maxl) d1)
                    (fun _ h => ⟨FmpqPolyAtCap.mono hExtRM h.1, h.2⟩)
                    (by framecalc using hm0 : (WithDom (FmpqPolyAtCap stR r1 R1 maxl) d1 ⋆ _) mM)
                  exact hJm () mM ⟨stM, qPolyMakeMonic R2, hwfM, hExtRM,
                    (qPolyMakeMonic_isMonic hR2n hR2ne).1, qp_gcd_makeMonic_len hR2n,
                    fun d => qPolyDivides_makeMonic_right hR2n, by framecalc using hm1⟩
                · intro _ hmM; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                  unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hmM
                  simp only [↓reduceIte] at hmM
                  have h0 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                    (by framecalc using hmM : (WithDom (FmpqPolyAtCap stR r0 R0 maxl) d0 ⋆ _) mM)
                  have h1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                    (by framecalc using h0 : (WithDom (FmpqPolyAtCap stR r1 R1 maxl) d1 ⋆ _) mM)
                  have hExt2M := PoolState.Extends.trans hExt2R hExtRM
                  obtain ⟨hstT, hret⟩ :=
                    hFail3 (mF := mM) hwfM (PoolState.Extends.trans hExt0R hExtRM)
                    hExt2M hExt2M (by framecalc using h1)
                  exact ⟨hstT, hret⟩
              · exact hJm () mR ⟨stR, R2, hwfR, PoolState.Extends.refl stR, hR2n, rfl,
                  fun _ => Iff.rfl, by framecalc using hmR⟩
          · intro _ hmR; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            have h0 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
              (by framecalc using hmR : (WithDom (FmpqPolyAtCap stR r0 R0 maxl) d0 ⋆ _) mR)
            have h1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
              (by framecalc using h0 : (WithDom (FmpqPolyAtCap stR r1 R1 maxl) d1 ⋆ _) mR)
            obtain ⟨hstT, hret⟩ :=
              hFail3 (mF := mR) hwfR hExt0R hExt2R hExt2R (by framecalc using h1)
            exact ⟨hstT, hret⟩
      · have hR10 : R1 = [] :=
          List.eq_nil_of_length_eq_zero (by rw [← hl1Nat]; exact Nat.le_zero.mp hr1Zero)
        have hmL1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
          (by framecalc using hml : (WithDom (FmpqPolyAtCap stL r1 R1 maxl) d1 ⋆ _) ml)
        exact hJdone () ml ⟨stL, R0, hwfL, hExt2L, hR0n, hR0ne, hR1Nil hR10,
          qPolyIsGcd_of_common_div_zero hR0n hR0ne (fun d => (hcdL d).trans
            (by rw [hR10]; exact ⟨fun h => h.1, fun h => ⟨h, qPolyDivides_zero d⟩⟩)),
          by framecalc using hmL1⟩
    · intro Jw hJw; wp_unfold
      exact hJw (qPolyMakeMonic B).length () m8 ⟨st2, qPolyMakeMonic A, qPolyMakeMonic B,
        hwf2, PoolState.Extends.refl st2, rfl,
        (qPolyMakeMonic_isMonic hAnorm hAne).1, (qPolyMakeMonic_isMonic hBnorm hBne).1,
        fun h =>
          hAne (List.eq_nil_of_length_eq_zero (by rw [← qp_gcd_makeMonic_len hAnorm, h]; rfl)),
        by rw [qp_gcd_makeMonic_len hAnorm]; omega, by rw [qp_gcd_makeMonic_len hBnorm]; omega,
        by rw [qp_gcd_makeMonic_len hAnorm, qp_gcd_makeMonic_len hBnorm]; omega,
        fun h =>
          absurd (List.eq_nil_of_length_eq_zero (by rw [← qp_gcd_makeMonic_len hBnorm, h]; rfl))
            hBne,
        fun d => ⟨fun ⟨ha, hb⟩ => ⟨(qPolyDivides_makeMonic_right hAnorm).mpr ha,
          (qPolyDivides_makeMonic_right hBnorm).mpr hb⟩,
          fun ⟨ha, hb⟩ => ⟨(qPolyDivides_makeMonic_right hAnorm).mp ha,
          (qPolyDivides_makeMonic_right hBnorm).mp hb⟩⟩, by framecalc using hm8⟩

private theorem qp_gcd_3temps_fail {arena r0 r1 r2 : BitVec 64}
    {ar1 arT1 arT2 arT3 : ArenaState} {maxl capN : Nat} {d0 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m6 : Mem 64}
    (harT2 : arT2.Wf) (harT3 : arT3.Wf)
    (hExt0T1 : ar1.clearRetired.Extends arT1) (hExt12 : arT1.Extends arT2)
    (hExt23 : arT2.Extends arT3)
    (hcov1 : ∀ k, (d0 k ∨ arT1.retired k) ↔
      inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT1.top - ar1.top) k)
    (hr1Res : (r1 = 0#64 ∧ arT1.Conserves arT2 (fun _ => False) (fun _ => False) ∧ True) ∨
      (r1 = arT1.bufPtr + BitVec.ofNat 64 arT1.top ∧ r1 ≠ 0#64 ∧
       arT2 = arT1.bump (32 + 8 * capN) ∧ True))
    (hr2Res : (r2 = 0#64 ∧ arT2.Conserves arT3 (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arena arT3 ⋆
         ((if r1 = 0#64 then emp
           else WithDom (FmpqPolySlotCap r1 capN) (inRange r1 (32 + 8 * capN))) ⋆
          (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
           else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆ R)) m6) ∨
      (r2 = arT2.bufPtr + BitVec.ofNat 64 arT2.top ∧ r2 ≠ 0#64 ∧
        arT3 = arT2.bump (32 + 8 * capN) ∧
        (FlintArenaAt arena arT3 ⋆
         WithDom (FmpqPolySlotCap r2 capN) (inRange r2 (32 + 8 * capN)) ⋆
         ((if r1 = 0#64 then emp
           else WithDom (FmpqPolySlotCap r1 capN) (inRange r1 (32 + 8 * capN))) ⋆
          (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
           else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆ R)) m6)) :
    ∃ dDead : BitVec 64 → Prop,
      (∀ k, (dDead k ∨ arT3.retired k) ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k) ∧
      (FlintArenaAt arena arT3 ⋆ MemDom dDead ⋆ R) m6 := by
  have hExt0T2 := ArenaState.Extends.trans hExt0T1 hExt12
  have h0M : ∀ P (m' : Mem 64),
      ((if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
        else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆ P) m' →
      (MemDom d0 ⋆ P) m' := by
    intro P m' h; by_cases h0 : r0 = 0#64
    · simp only [h0, ↓reduceIte] at h
      rw [memDom_congr (fun k => Iff.of_eq (false_or (d0 k)))] at h; exact h
    · simp only [h0, ↓reduceIte] at h; rw [memDom_empty] at h
      exact qp_slotCap_to_memDom_frame (by framecalc using h)
  have hStep2 : ∃ d1 : BitVec 64 → Prop,
      (∀ k, ((d0 k ∨ d1 k) ∨ arT2.retired k) ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k) ∧
      ∀ m' P,
        ((if r1 = 0#64 then emp
          else WithDom (FmpqPolySlotCap r1 capN) (inRange r1 (32 + 8 * capN))) ⋆
         (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
          else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆ P) m' →
        (MemDom (fun k => d0 k ∨ d1 k) ⋆ P) m' := by
    rcases hr1Res with ⟨rfl, hCons12, _⟩ | ⟨hr1Eq, hr1Ne, hr1B, _⟩
    · refine ⟨fun _ => False, fun k => ?_, fun m' P hm' => ?_⟩
      · have hc1 := hcov1 k
        have hc2 : arT2.retired k ↔ arT1.retired k ∨ arT1.Delta arT2 k := by
          simpa [ArenaState.Conserves] using hCons12 k
        have hd := ArenaState.Delta.trans hExt0T1 hExt12 harT2 k
        change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ↔
          inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT1.top - ar1.top) k ∨
          arT1.Delta arT2 k at hd
        grind
      · simp only [↓reduceIte] at hm'
        have := h0M P m' (by framecalc using hm')
        rw [memDom_congr (fun k => Iff.of_eq (or_false (d0 k)))]; exact this
    · refine ⟨inRange r1 (32 + 8 * capN), fun k => ?_, fun m' P hm' => ?_⟩
      · have hc1 := hcov1 k
        have hd := ArenaState.Delta.trans hExt0T1 hExt12 harT2 k
        change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ↔
          inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT1.top - ar1.top) k ∨
          arT1.Delta arT2 k at hd
        have hret : arT2.retired k ↔ arT1.retired k := by rw [hr1B]; rfl
        have hdk : arT1.Delta arT2 k ↔ inRange r1 (32 + 8 * capN) k := by
          rw [hr1B, hr1Eq]; simp [ArenaState.Delta, ArenaState.bump]
        grind
      · simp only [hr1Ne, ↓reduceIte] at hm'
        have h1 := qp_slotCap_to_memDom_frame (m := m') (by framecalc using hm')
        have h2 := h0M _ m' (by framecalc using h1)
        exact memDom_merge (by framecalc using h2)
  rcases hStep2 with ⟨d1, hcov2, hM12⟩
  rcases hr2Res with ⟨rfl, hCons23, hm6⟩ | ⟨hr2Eq, hr2Ne, hr2B, hm6⟩
  · refine ⟨fun k => d0 k ∨ d1 k, fun k => ?_, ?_⟩
    · have hc2 := hcov2 k
      have hc3 : arT3.retired k ↔ arT2.retired k ∨ arT2.Delta arT3 k := by
        simpa [ArenaState.Conserves] using hCons23 k
      have hd := ArenaState.Delta.trans hExt0T2 hExt23 harT3 k
      change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ∨
        arT2.Delta arT3 k at hd
      grind
    · have hsub : ((if r1 = 0#64 then emp
          else WithDom (FmpqPolySlotCap r1 capN) (inRange r1 (32 + 8 * capN))) ⋆
          (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
           else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆
          (FlintArenaAt arena arT3 ⋆ R)) m6 := by framecalc using hm6
      have hm' := hM12 m6 _ hsub; framecalc using hm'
  · refine ⟨fun k => (d0 k ∨ d1 k) ∨ inRange r2 (32 + 8 * capN) k, fun k => ?_, ?_⟩
    · have hc2 := hcov2 k
      have hd := ArenaState.Delta.trans hExt0T2 hExt23 harT3 k
      change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ∨
        arT2.Delta arT3 k at hd
      have hret : arT3.retired k ↔ arT2.retired k := by rw [hr2B]; rfl
      have hdk : arT2.Delta arT3 k ↔ inRange r2 (32 + 8 * capN) k := by
        rw [hr2B, hr2Eq]; simp [ArenaState.Delta, ArenaState.bump]
      grind
    · have h2m := qp_slotCap_to_memDom_frame (m := m6) (by framecalc using hm6)
      have hsub : ((if r1 = 0#64 then emp
          else WithDom (FmpqPolySlotCap r1 capN) (inRange r1 (32 + 8 * capN))) ⋆
          (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
           else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆
          (FlintArenaAt arena arT3 ⋆ MemDom (inRange r2 (32 + 8 * capN)) ⋆ R)) m6 := by
        framecalc using h2m
      have hm' := hM12 m6 _ hsub
      have hm'' := memDom_merge (by framecalc using hm' :
        (MemDom (fun k => d0 k ∨ d1 k) ⋆ MemDom (inRange r2 (32 + 8 * capN)) ⋆ _) m6)
      framecalc using hm''

private theorem qp_gcd_unary_post (ctx pool arena g a b : BitVec 64)
    (allocA allocB allocG' : Nat) (st st' : PoolState) (ar' : ArenaState)
    (G X Y : FmpqPoly) (dG' dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop) (m' : Mem 64)
    (hne : g ≠ a) (hExt : st.Extends st')
    (hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
      FmpqPolyUnaryCapPost st' g a X G allocG' allocA dG' dA ⋆
      WithDom (FmpqPolyAtCap st b Y allocB) dB ⋆ R) m') :
    (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpqPolyAt st' g G) dG' ⋆
      FmpqPolyAt st' a X ⋆ FmpqPolyAt st' b Y ⋆ R) m' := by
  unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
  have h1 := qp_ctxPtrs_to_at
    (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
  have h2 := qp_withDom_atCap_to_withDom_at
    (by framecalc using h1 : (WithDom (FmpqPolyAtCap st' g G allocG') dG' ⋆ _) m')
  have h3 := qp_withDom_atCap_to_at
    (by framecalc using h2 : (WithDom (FmpqPolyAtCap st' a X allocA) dA ⋆ _) m')
  have h4 := qp_withDom_atCap_to_at (sep_mono (P' := WithDom (FmpqPolyAtCap st' b Y allocB) dB)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt h.1, h.2⟩)
    (by framecalc using h3 : (WithDom (FmpqPolyAtCap st b Y allocB) dB ⋆ _) m'))
  framecalc using h4

private theorem qp_gcd_unary_fail (ctx pool arena g a b : BitVec 64)
    (allocA allocB allocG' : Nat) (st st' : PoolState) (ar' : ArenaState)
    (X Y : FmpqPoly) (dG' dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop) (m' : Mem 64)
    (hne : g ≠ a) (hExt : st.Extends st')
    (hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
      FmpqPolyUnaryCapFail st' g a X allocG' allocA dG' dA ⋆
      WithDom (FmpqPolyAtCap st b Y allocB) dB ⋆ R) m') :
    (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpqPolySlot g) dG' ⋆
      FmpqPolyAt st' a X ⋆ FmpqPolyAt st' b Y ⋆ R) m' := by
  unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm'; simp only [hne, ↓reduceIte] at hm'
  have h1 := qp_ctxPtrs_to_at
    (by framecalc using hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
  have h2 := qp_withDom_slotCap_to_withDom_slot
    (by framecalc using h1 : (WithDom (FmpqPolySlotCap g allocG') dG' ⋆ _) m')
  have h3 := qp_withDom_atCap_to_at
    (by framecalc using h2 : (WithDom (FmpqPolyAtCap st' a X allocA) dA ⋆ _) m')
  have h4 := qp_withDom_atCap_to_at (sep_mono (P' := WithDom (FmpqPolyAtCap st' b Y allocB) dB)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt h.1, h.2⟩)
    (by framecalc using h3 : (WithDom (FmpqPolyAtCap st b Y allocB) dB ⋆ _) m'))
  framecalc using h4

private theorem qp_gcd_3temps_fail_wrap (arena r0 r1 r2 : BitVec 64)
    {ar1 arT1 arT2 arT3 : ArenaState} (maxl capN : Nat) (d0 : BitVec 64 → Prop)
    (R : Mem 64 → Prop) {P1 P2 : Prop} (m6 : Mem 64)
    (harT2 : arT2.Wf) (harT3 : arT3.Wf)
    (hExt0T1 : ar1.clearRetired.Extends arT1) (hExt12 : arT1.Extends arT2)
    (hExt23 : arT2.Extends arT3)
    (hcov1 : ∀ k, (False ∨ d0 k) ∨ arT1.retired k ↔
      inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT1.top - ar1.top) k)
    (hr1Res : (r1 = 0#64 ∧ arT1.Conserves arT2 (fun _ => False) (fun _ => False) ∧ P1) ∨
      (r1 = arT1.bufPtr + BitVec.ofNat 64 arT1.top ∧ r1 ≠ 0#64 ∧
       arT2 = arT1.bump (32 + 8 * capN) ∧ P2))
    (hr2Res : (r2 = 0#64 ∧ arT2.Conserves arT3 (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arena arT3 ⋆
         ((if r1 = 0#64 then emp
           else WithDom (FmpqPolySlotCap r1 capN) (inRange r1 (32 + 8 * capN))) ⋆
          (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
           else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆ R)) m6) ∨
      (r2 = arT2.bufPtr + BitVec.ofNat 64 arT2.top ∧ r2 ≠ 0#64 ∧
        arT3 = arT2.bump (32 + 8 * capN) ∧
        (FlintArenaAt arena arT3 ⋆
         WithDom (FmpqPolySlotCap r2 capN) (inRange r2 (32 + 8 * capN)) ⋆
         ((if r1 = 0#64 then emp
           else WithDom (FmpqPolySlotCap r1 capN) (inRange r1 (32 + 8 * capN))) ⋆
          (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
           else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆ R)) m6)) :
    ∃ dDead : BitVec 64 → Prop,
      (∀ k, (dDead k ∨ arT3.retired k) ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k) ∧
      (FlintArenaAt arena arT3 ⋆ MemDom dDead ⋆ R) m6 :=
  qp_gcd_3temps_fail harT2 harT3 hExt0T1 hExt12 hExt23 (fun k => by simpa using hcov1 k)
    (hr1Res.imp (fun ⟨a, b, _⟩ => ⟨a, b, trivial⟩) (fun ⟨a, b, c, _⟩ => ⟨a, b, c, trivial⟩))
    (hr2Res.imp (fun ⟨a, b, h⟩ => ⟨a, b, by framecalc using h⟩)
      (fun ⟨a, b, c, h⟩ => ⟨a, b, c, by framecalc using h⟩))

public section

/-- `fmpq_poly_gcd(ctx, g, a, b) -> {0, 1}` (`Spec/Poly.lean`). -/
theorem fmpq_poly_gcd_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hMonic : Γ.Has "fmpq_poly_make_monic" fmpqPolyMakeMonicSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec) :
    ∀ xs m Q X, fmpqPolyGcdSpec xs m Q X → Func.wp Γ fmpq_poly_gcd.body xs m Q X := by
  rintro ⟨ctx, g, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dG, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ :=
    qp_ctxAt_to_ptrs (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocG, hm1⟩ :=
    qp_slot_withDom_to_cap (by framecalc using hctx : (WithDom (FmpqPolySlot g) dG ⋆ _) m)
  obtain ⟨allocA, dA, hm2⟩ :=
    qp_at_to_withDom_atCap (by framecalc using hm1 : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨allocB, dB, hm3⟩ :=
    qp_at_to_withDom_atCap (by framecalc using hm2 : (FmpqPolyAt st b B ⋆ _) m)
  obtain ⟨csA, da, _, _, _, _, hda, hnA, _, _, hPA, hPlA, _, _, hltA, _, _, _, hflatA⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm3 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  obtain ⟨csB, db, _, _, _, _, hdb, hnB, _, _, hPB, hPlB, _, _, hltB, _, _, _, hflatB⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm3 : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hAnorm : qPolyIsNormal A := by rw [hPA]; exact qPolyOfZPoly_isNormal _ _
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hldLa : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (by framecalc using hflatA)
  have hldLb : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 csB.length) :=
    loadVal_cell64 (by framecalc using hflatB)
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hneGA : g ≠ a := qp_slot_atCap_sep_ne (m := m) (by framecalc using hm3)
  have hneGB : g ≠ b := qp_slot_atCap_sep_ne (m := m) (by framecalc using hm3)
  dsimp only [Func.wp, fmpq_poly_gcd, fmpq_poly_gcd_body]
  refine wp_join_state0 (α := Unit) (fun _ m0 => m0 = m ∧ (A ≠ [] ∨ B ≠ []))
    (fun _ _ m0 ⟨hm0, hneAB⟩ => ?_) (fun J0 hJ0 => ?_)
  · subst hm0
    wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLa, ?_⟩
    fbranch hla0 hlaNz
    · have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat hla0; rw [hlaNat] at this; omega)
      have hBne : B ≠ [] := hneAB.resolve_left (fun h => h hA0)
      refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar, B, allocG, allocB, dG, dB,
        WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R, hwf, harWf, ?_, ?_⟩
      · unfold FmpqPolyUnaryCapPre; simp only [hneGB, ↓reduceIte]; framecalc using hm3
      · dsimp only; intro rc st' ar' allocG' dG' m' hrc hwf' hExt har' hAExt hCons _
        constructor
        · intro _ hm'
          have h4 := qp_gcd_unary_post ctx pool arena g b a allocB allocA allocG' st st' ar'
            (qPolyMakeMonic B) B A dG' dB dA R m' hneGB hExt (by framecalc using hm')
          exact (hQ 1#64 st' ar' dG' m' (Or.inr rfl) hwf' hExt har' hAExt hCons).1 rfl
            (qPolyMakeMonic B) (by rw [hA0]; exact qp_gcd_zero_left hBnorm hBne)
            (by framecalc using h4)
        · intro _ hm'
          have h4 := qp_gcd_unary_fail ctx pool arena g b a allocB allocA allocG' st st' ar'
            B A dG' dB dA R m' hneGB hExt (by framecalc using hm')
          exact (hQ 0#64 st' ar' dG' m' (Or.inl rfl) hwf' hExt har' hAExt hCons).2 rfl
            (by framecalc using h4)
    have hAne : A ≠ [] := fun h => hlaNz (by rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl)
    refine ⟨BitVec.ofNat 64 csB.length, hldLb, ?_⟩
    fbranch hlb0 hlbNz
    · have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
        have := bv64_eq_zero_toNat hlb0; rw [hlbNat] at this; omega)
      refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st, ar, A, allocG, allocA, dG, dA,
        WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R, hwf, harWf, ?_, ?_⟩
      · unfold FmpqPolyUnaryCapPre; simp only [hneGA, ↓reduceIte]; framecalc using hm3
      · dsimp only; intro rc st' ar' allocG' dG' m' hrc hwf' hExt har' hAExt hCons _
        constructor
        · intro _ hm'
          have h4 := qp_gcd_unary_post ctx pool arena g a b allocA allocB allocG' st st' ar'
            (qPolyMakeMonic A) A B dG' dA dB R m' hneGA hExt (by framecalc using hm')
          exact (hQ 1#64 st' ar' dG' m' (Or.inr rfl) hwf' hExt har' hAExt hCons).1 rfl
            (qPolyMakeMonic A) (by rw [hB0]; exact qp_gcd_zero_right hAnorm hAne)
            (by framecalc using h4)
        · intro _ hm'
          have h4 := qp_gcd_unary_fail ctx pool arena g a b allocA allocB allocG' st st' ar'
            A B dG' dA dB R m' hneGA hExt (by framecalc using hm')
          exact (hQ 0#64 st' ar' dG' m' (Or.inl rfl) hwf' hExt har' hAExt hCons).2 rfl
            (by framecalc using h4)
    have hBne : B ≠ [] := fun h => hlbNz (by rw [h] at hPlB; simp at hPlB; rw [← hPlB]; rfl)
    have hcsANe : csA ≠ [] := fun h => hAne (by rw [hPA, h]; rfl)
    have hcsBNe : csB ≠ [] := fun h => hBne (by rw [hPB, h]; rfl)
    have hlaPos : 1 ≤ csA.length := by
      cases csA with | nil => exact absurd rfl hcsANe | cons _ _ => simp
    have hlbPos : 1 ≤ csB.length := by
      cases csB with | nil => exact absurd rfl hcsBNe | cons _ _ => simp
    have hctxFlat :=
      qp_ctxPtrs_unpack (by framecalc using hm3 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m0)
    refine ⟨arena, loadVal_cell64 (by framecalc using hctxFlat), ?_⟩
    -- Compute maxl and minl
    obtain ⟨maxl, hmaxDef⟩ : ∃ x : Nat, x = max csA.length csB.length := ⟨_, rfl⟩
    obtain ⟨minl, hminDef⟩ : ∃ x : Nat, x = min csA.length csB.length := ⟨_, rfl⟩
    refine wp_join_state1 (α := BitVec 64) (fun x => x)
      (fun maxBv m1 => m1 = m0 ∧ maxBv.toNat = maxl)
      (fun _ maxBv m1 ⟨hm1, hmaxEq⟩ => ?_) (fun Jmx hJmx => ?_)
    · subst hm1; wp_unfold
      refine wp_join_state1 (α := BitVec 64) (fun x => x)
        (fun minBv m2 => m2 = m1 ∧ minBv.toNat = minl)
        (fun _ minBv m2 ⟨hm2, hminEq⟩ => ?_) (fun Jmn hJmn => ?_)
      · subst hm2; wp_unfold
        -- Fit g to minl
        obtain ⟨cG0, hdG0, nG0, wsG0, hnG0, hwsG0L, hltG0, hdG0', hflatG⟩ :=
          fmpqPolySlotCap_withDom_unpack
            (by framecalc using hctxFlat : (WithDom (FmpqPolySlotCap g allocG) dG ⋆ _) m2)
        have hbufG := fmpqPolyBufAt_withDom_pack (p := g) (cPtr := cG0) (hd := hdG0) (n := nG0)
          (ws := wsG0) (D := dG) (by omega) (by omega) (by simpa [hwsG0L] using hdG0')
          (by simpa [hwsG0L] using hflatG)
        refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
        refine ⟨ar, nG0, hdG0, wsG0, dG, _, harWf, by framecalc using hbufG, ?_⟩
        dsimp only; intro rcFit ar1 wsG1 dG1 m3 hrcFit har1 hExt1 hCons1 _
        constructor
        · intro _ _ hgeMin _ hm3'; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [hminEq] at hgeMin
          have hslot1 := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
            (by framecalc using hm3' : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG1) dG1 ⋆ _) m3)
          have hldTop : loadVal m3 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
            loadVal_cell64 (by unfold FlintArenaAt at hslot1; framecalc using hslot1)
          refine ⟨BitVec.ofNat 64 ar1.top, hldTop, ?_⟩
          have hEnter :=
            arena_enter_frame (by framecalc using hslot1 : (FlintArenaAt arena ar1 ⋆ _) m3)
          have hmaxPos : 1 ≤ maxBv.toNat := by omega
          have hmaxLt : maxBv.toNat < 2 ^ 60 := by omega
          have hEnter0 : (FlintArenaAt arena ar1.clearRetired ⋆ MemDom (fun _ => False) ⋆
              MemDom ar1.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
              BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
              WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
              WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m3 := by
            rw [memDom_empty]; framecalc using hEnter
          -- Allocate 3 scratch temps r0, r1, r2 of capacity maxl
          refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
          refine ⟨ar1.clearRetired, _, ArenaState.Wf.clearRetired har1, hmaxPos, hmaxLt,
            by framecalc using hEnter0, ?_⟩
          dsimp only; intro r0 arT1 m4 harT1 hExt01 hr0Res
          obtain ⟨d0, hExt0T1, hcov1, hr0Nil, hr0Ok⟩ := qp_alloc_temp_step (arena := arena)
            (dAcc := fun _ => False) (R := MemDom ar1.retired ⋆ cell64 ctx pool ⋆
              cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
              WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
              WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
              WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) (m := m4) har1
            (ArenaState.Wf.clearRetired har1) harT1 (ArenaState.Extends.refl _) hExt01
            (fun k => by simp [ArenaState.clearRetired, inRange])
            (by
              rcases hr0Res with ⟨h0, hc, hm⟩ | ⟨he, hn, hb, hm⟩
              · exact Or.inl ⟨h0, hc, by framecalc using hm⟩
              · exact Or.inr ⟨he, hn, hb, by framecalc using hm⟩)
          -- Unify r0 slot / empty into MemDom d0M for uniform second & third allocs
          have hm4U : (FlintArenaAt arena arT1 ⋆
              (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
               else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆
              MemDom ar1.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
              BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
              WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
              WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m4 := by
            by_cases h0 : r0 = 0#64
            · simp only [h0, ↓reduceIte]; have h := hr0Nil h0; framecalc using h
            · simp only [h0, ↓reduceIte]; rw [← hmaxEq]; have h := (hr0Ok h0).2; framecalc using h
          refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
          refine ⟨arT1, _, harT1, hmaxPos, hmaxLt, by framecalc using hm4U, ?_⟩
          dsimp only; intro r1 arT2 m5 harT2 hExt12 hr1Res
          have hExt0T2 := ArenaState.Extends.trans hExt0T1 hExt12
          refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
          refine ⟨arT2,
            ((if r1 = 0#64 then emp
              else WithDom (FmpqPolySlotCap r1 maxBv.toNat) (inRange r1 (32 + 8 * maxBv.toNat))) ⋆
             (if r0 = 0#64 then MemDom (fun k => False ∨ d0 k)
              else WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ MemDom (fun _ => False)) ⋆
             MemDom ar1.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
             WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
             WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R),
            harT2, hmaxPos, hmaxLt, ?_, ?_⟩
          · rcases hr1Res with ⟨rfl, _, hm⟩ | ⟨_, hne1, _, hm⟩
            · simp only [↓reduceIte]; framecalc using hm
            · simp only [hne1, ↓reduceIte]; framecalc using hm
          dsimp only; intro r2 arT3 m6 harT3 hExt23 hr2Res
          have hExt0T3 := ArenaState.Extends.trans hExt0T2 hExt23
          have hFailRel : ∀ {stF stA stB : PoolState} {arF : ArenaState}
              {dDead : BitVec 64 → Prop} {mF : Mem 64},
              stF.Wf → st.Extends stF → stA.Extends stF → stB.Extends stF →
              arF.Wf → ar1.clearRetired.Extends arF →
              (∀ k, (dDead k ∨ arF.retired k) ↔
                inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arF.top - ar1.top) k) →
              (FlintArenaAt arena arF ⋆ MemDom dDead ⋆ MemDom ar1.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
               WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
               WithDom (FmpqPolyAtCap stA a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap stB b B allocB) dB ⋆ R) mF →
              storeOk mF i64 (arena + 8#64) ∧
              Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
            intro stF stA stB arF dDead mF hwfF hExtF hExtA hExtB harFWf hExt1F hcovF hmF
            obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arF) (dDead := dDead)
              (m := mF) harFWf hExt1F.1 hExt1F.2.1 hExt1F.2.2.1 hcovF (by framecalc using hmF)
            have h1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hmRel :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
               FlintArenaAt arena ar1 ⋆ _)
              (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
            have h2 := qp_withDom_slotCap_to_withDom_slot
              (by framecalc using h1 : (WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆ _)
                (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
            have h3 := qp_withDom_atCap_to_at
              (sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
              (fun _ h => ⟨FmpqPolyAtCap.mono hExtA h.1, h.2⟩)
              (by framecalc using h2 : (WithDom (FmpqPolyAtCap stA a A allocA) dA ⋆ _)
                (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
            have h4 := qp_withDom_atCap_to_at
              (sep_mono (P' := WithDom (FmpqPolyAtCap stF b B allocB) dB)
              (fun _ h => ⟨FmpqPolyAtCap.mono hExtB h.1, h.2⟩)
              (by framecalc using h3 : (WithDom (FmpqPolyAtCap stB b B allocB) dB ⋆ _)
                (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
            exact ⟨hstT, (hQ 0#64 stF ar1 dG1 _ (Or.inl rfl) hwfF hExtF har1 hExt1 hCons1).2 rfl
              (by framecalc using h4)⟩
          -- Handle r0 == 0 || r1 == 0 || r2 == 0
          refine wp_join_state0 (α := Unit) (fun _ mf =>
            ∃ dDead : BitVec 64 → Prop,
              (∀ k, (dDead k ∨ arT3.retired k) ↔
                inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k) ∧
              (FlintArenaAt arena arT3 ⋆ MemDom dDead ⋆ MemDom ar1.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
               WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf)
            (fun _ _ mf ⟨dDead, hcovD, hmf⟩ => by
              obtain ⟨hstT, hret⟩ := hFailRel hwf (PoolState.Extends.refl st)
                (PoolState.Extends.refl st) (PoolState.Extends.refl st) harT3 hExt0T3 hcovD hmf
              wp_unfold; exact ⟨hstT, hret⟩)
            (fun Jaf hJaf => ?_)
          have hAllFail : ∃ dDead : BitVec 64 → Prop,
              (∀ k, (dDead k ∨ arT3.retired k) ↔
                inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k) ∧
              (FlintArenaAt arena arT3 ⋆ MemDom dDead ⋆ MemDom ar1.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
               WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m6 := by
            obtain ⟨dDead, hcovD, hmD⟩ := qp_gcd_3temps_fail_wrap arena r0 r1 r2 maxl
              maxBv.toNat d0 (MemDom ar1.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
                WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)
              m6 harT2 harT3 hExt0T1 hExt12 hExt23 hcov1 hr1Res
              (hr2Res.imp (fun ⟨a, b, h⟩ => ⟨a, b, by framecalc using h⟩)
                (fun ⟨a, b, c, h⟩ => ⟨a, b, c, by framecalc using h⟩))
            exact ⟨dDead, hcovD, by framecalc using hmD⟩
          wp_unfold; fbranch hr0_0 hr0_ne
          · exact hJaf () m6 hAllFail
          fbranch hr1_0 hr1_ne
          · exact hJaf () m6 hAllFail
          fbranch hr2_0 hr2_ne
          · exact hJaf () m6 hAllFail
          -- All 3 temps allocated!
          rcases hr1Res with ⟨h, _⟩ | ⟨hr1Eq, _, hr1B, _⟩
          · exact absurd h hr1_ne
          rcases hr2Res with ⟨h, _⟩ | ⟨hr2Eq, _, hr2B, hm6⟩
          · exact absurd h hr2_ne
          have hr0_ne' : r0 ≠ 0#64 := hr0_ne
          have hr1_ne' : r1 ≠ 0#64 := hr1_ne
          simp only [hr0_ne', hr1_ne', ↓reduceIte] at hm6
          rw [memDom_empty, hmaxEq] at hm6
          let d1 := inRange r1 (32 + 8 * maxl)
          let d2 := inRange r2 (32 + 8 * maxl)
          have hcovAll : ∀ k, ((d0 k ∨ d1 k ∨ d2 k) ∨ arT3.retired k) ↔
              inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k := by
            intro k; have hc1 := hcov1 k
            have hd12 := ArenaState.Delta.trans hExt0T1 hExt12 harT2 k
            have hd23 := ArenaState.Delta.trans hExt0T2 hExt23 harT3 k
            change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ↔
              inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT1.top - ar1.top) k ∨
              arT1.Delta arT2 k at hd12
            change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT3.top - ar1.top) k ↔
              inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ∨
              arT2.Delta arT3 k at hd23
            have hret2 : arT2.retired k ↔ arT1.retired k := by rw [hr1B]; rfl
            have hret3 : arT3.retired k ↔ arT2.retired k := by rw [hr2B]; rfl
            have hdk1 : arT1.Delta arT2 k ↔ d1 k := by
              rw [hr1B, hmaxEq]
              simp only [d1, ArenaState.Delta, ArenaState.bump, Nat.add_sub_cancel_left, ← hr1Eq]
            have hdk2 : arT2.Delta arT3 k ↔ d2 k := by
              rw [hr2B, hmaxEq]
              simp only [d2, ArenaState.Delta, ArenaState.bump, Nat.add_sub_cancel_left, ← hr2Eq]
            grind
          have hFail3 : ∀ {stF stA stB : PoolState} {mF : Mem 64},
              stF.Wf → st.Extends stF → stA.Extends stF → stB.Extends stF →
              (FlintPolyCtxPtrs ctx pool arena stF arT3 ⋆ MemDom ar1.retired ⋆
               WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
               WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆
               WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
               WithDom (FmpqPolyAtCap stA a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap stB b B allocB) dB ⋆ R) mF →
              storeOk mF i64 (arena + 8#64) ∧
              Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
            intro stF stA stB mF hwfF hExtF hExtA hExtB hmF
            have hU := qp_ctxPtrs_unpack
              (by framecalc using hmF : (FlintPolyCtxPtrs ctx pool arena stF arT3 ⋆ _) mF)
            have h0m := qp_slotCap_to_memDom_frame
              (by framecalc using hU : (WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ _) mF)
            have h1m := qp_slotCap_to_memDom_frame
              (by framecalc using h0m : (WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆ _) mF)
            have h2m := qp_slotCap_to_memDom_frame
              (by framecalc using h1m : (WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆ _) mF)
            have h12m := memDom_merge (by framecalc using h2m : (MemDom d1 ⋆ MemDom d2 ⋆ _) mF)
            have h012m := memDom_merge
              (by framecalc using h12m : (MemDom d0 ⋆ MemDom (fun k => d1 k ∨ d2 k) ⋆ _) mF)
            exact hFailRel hwfF hExtF hExtA hExtB harT3 hExt0T3 hcovAll (by framecalc using h012m)
          have hm6C := qp_ctxPtrs_pack (by framecalc using hm6 :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena arT3 ⋆ _) m6)
          have hneR0A : r0 ≠ a := qp_slot_atCap_sep_ne (m := m6) (by framecalc using hm6C)
          have hneR1B : r1 ≠ b := qp_slot_atCap_sep_ne (m := m6) (by framecalc using hm6C)
          -- make_monic(r0, a) || make_monic(r1, b)
          refine wp_join_state0 (α := Unit) (fun _ mf =>
            ∃ stF stA stB : PoolState, stF.Wf ∧ st.Extends stF ∧ stA.Extends stF ∧ stB.Extends stF ∧
              (FlintPolyCtxPtrs ctx pool arena stF arT3 ⋆ MemDom ar1.retired ⋆
               WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
               WithDom (FmpqPolySlotCap r0 maxl) d0 ⋆ WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆
               WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
               WithDom (FmpqPolyAtCap stA a A allocA) dA ⋆
               WithDom (FmpqPolyAtCap stB b B allocB) dB ⋆ R) mf)
            (fun _ _ mf ⟨stF, stA, stB, hwfF, hExtF, hExtA, hExtB, hmf⟩ => by
              obtain ⟨hstT, hret⟩ := hFail3 hwfF hExtF hExtA hExtB hmf
              wp_unfold; exact ⟨hstT, hret⟩)
            (fun Jmf hJmf => ?_)
          refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st, arT3, A, maxl, allocA, d0, dA,
            (MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
             WithDom (FmpqPolySlotCap r1 maxl) d1 ⋆ WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
             WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R), hwf, harT3, ?_, ?_⟩
          · unfold FmpqPolyUnaryCapPre; simp only [hneR0A, ↓reduceIte]; framecalc using hm6C
          dsimp only; intro rcM1 st1 arM1 alM1 d0' m7 hrcM1 hwf1 hExt01 harM1 _ _ hNoR1
          obtain ⟨hAr1, hAl1, hD1⟩ := hNoR1 (by omega)
          rw [hAr1, hAl1, hD1]
          constructor
          · intro _ hm7; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm7
            simp only [hneR0A, ↓reduceIte] at hm7
            refine wp_call_spec hMonic ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st1, arT3, B, maxl, allocB, d1, dB,
              (MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap g wsG1.length) dG1 ⋆
               WithDom (FmpqPolyAtCap st1 r0 (qPolyMakeMonic A) maxl) d0 ⋆
               WithDom (FmpqPolySlotCap r2 maxl) d2 ⋆
               WithDom (FmpqPolyAtCap st1 a A allocA) dA ⋆ R), hwf1, harT3, ?_, ?_⟩
            · unfold FmpqPolyUnaryCapPre; simp only [hneR1B, ↓reduceIte]
              have hmb := sep_mono (P' := WithDom (FmpqPolyAtCap st1 b B allocB) dB)
                (fun _ h => ⟨FmpqPolyAtCap.mono hExt01 h.1, h.2⟩)
                (by framecalc using hm7 : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m7)
              framecalc using hmb
            dsimp only; intro rcM2 st2 arM2 alM2 d1' m8 hrcM2 hwf2 hExt12 harM2 _ _ hNoR2
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            obtain ⟨hAr2, hAl2, hD2⟩ := hNoR2 (by omega)
            rw [hAr2, hAl2, hD2]
            constructor
            · intro _ hm8; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm8
              simp only [hneR1B, ↓reduceIte] at hm8
              have hm8a := sep_mono (P' := WithDom (FmpqPolyAtCap st2 a A allocA) dA)
                (fun _ h => ⟨FmpqPolyAtCap.mono hExt12 h.1, h.2⟩)
                (by framecalc using hm8 : (WithDom (FmpqPolyAtCap st1 a A allocA) dA ⋆ _) m8)
              have hm8U := qp_ctxPtrs_unpack
                (by framecalc using hm8a : (FlintPolyCtxPtrs ctx pool arena st2 arT3 ⋆ _) m8)
              have hldLtop : loadVal m8 i64 (arena + 8#64) = some (BitVec.ofNat 64 arT3.top) :=
                loadVal_cell64 (by unfold FlintArenaAt at hm8U; framecalc using hm8U)
              refine ⟨BitVec.ofNat 64 arT3.top, hldLtop, ?_⟩
              have hm8r0 := sep_mono
                (P' := WithDom (FmpqPolyAtCap st2 r0 (qPolyMakeMonic A) maxl) d0)
                (fun _ h => ⟨FmpqPolyAtCap.mono hExt12 h.1, h.2⟩)
                (by framecalc using hm8a :
                  (WithDom (FmpqPolyAtCap st1 r0 (qPolyMakeMonic A) maxl) d0 ⋆ _) m8)
              exact gcd_loop_and_finish_wp (maxl := maxl) (minl := minl) (m8 := m8)
                hMonic hRem hSet hwf2 hExt02 harT3 hExt0T3
                hAnorm hBnorm hAne hBne (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) hr2_ne hcovAll (by framecalc using hm8r0)
                (fun hwfF hExt0F hGcd hmF =>
                  (hQ 1#64 _ ar1 dG1 _ (Or.inr rfl) hwfF hExt0F har1 hExt1 hCons1).1
                    rfl _ hGcd hmF)
                hFail3
            · intro _ hm8; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm8
              simp only [hneR1B, ↓reduceIte] at hm8
              have hm8s := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
                (by framecalc using hm8 :
                  (WithDom (FmpqPolyAtCap st1 r0 (qPolyMakeMonic A) maxl) d0 ⋆ _) m8)
              exact hJmf () m8 ⟨st2, st1, st2, hwf2, hExt02, hExt12,
                PoolState.Extends.refl st2, by framecalc using hm8s⟩
          · intro _ hm7; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm7
            simp only [hneR0A, ↓reduceIte] at hm7
            exact hJmf () m7 ⟨st1, st1, st, hwf1, hExt01,
              PoolState.Extends.refl st1, hExt01, by framecalc using hm7⟩
        · intro _ _ _ hm3'; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hslot1 := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
            (by framecalc using hm3' : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG0) dG ⋆ _) m3)
          have h1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hslot1 :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena ar ⋆ _) m3))
          have h2 := qp_withDom_slotCap_to_withDom_slot
            (by framecalc using h1 : (WithDom (FmpqPolySlotCap g wsG0.length) dG ⋆ _) m3)
          have h3 := qp_withDom_atCap_to_at
            (by framecalc using h2 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m3)
          have h4 := qp_withDom_atCap_to_at
            (by framecalc using h3 : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m3)
          exact (hQ 0#64 st ar dG m3 (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dG)).2 rfl
            (by framecalc using h4)
      · wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLa, BitVec.ofNat 64 csB.length, hldLb, ?_⟩
        fbranch hlt hge
        · rw [hlaNat, hlbNat] at hlt
          refine ⟨BitVec.ofNat 64 csA.length, hldLa, hJmn _ m1 ⟨rfl, by rw [hlaNat]; omega⟩⟩
        · rw [hlaNat, hlbNat] at hge
          refine ⟨BitVec.ofNat 64 csB.length, hldLb, hJmn _ m1 ⟨rfl, by rw [hlbNat]; omega⟩⟩
    · wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLa, BitVec.ofNat 64 csB.length, hldLb, ?_⟩
      fbranch hgt hle
      · rw [hlaNat, hlbNat] at hgt
        refine ⟨BitVec.ofNat 64 csA.length, hldLa, hJmx _ m0 ⟨rfl, by rw [hlaNat]; omega⟩⟩
      · rw [hlaNat, hlbNat] at hle
        refine ⟨BitVec.ofNat 64 csB.length, hldLb, hJmx _ m0 ⟨rfl, by rw [hlbNat]; omega⟩⟩
  · wp_unfold; refine ⟨BitVec.ofNat 64 csA.length, hldLa, ?_⟩
    fbranch hla0 hlaNz
    · refine ⟨BitVec.ofNat 64 csB.length, hldLb, ?_⟩
      fbranch hlb0 hlbNz
      · have hA0 : A = [] := List.eq_nil_of_length_eq_zero (by
          have := bv64_eq_zero_toNat hla0; rw [hlaNat] at this; omega)
        have hB0 : B = [] := List.eq_nil_of_length_eq_zero (by
          have := bv64_eq_zero_toNat hlb0; rw [hlbNat] at this; omega)
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨st, allocG, dG, _, hwf, by framecalc using hm3, ?_⟩
        dsimp only; intro m1 hm1; wp_unfold
        have h1 :=
          qp_ctxPtrs_to_at (by framecalc using hm1 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m1)
        have h2 := qp_withDom_atCap_to_withDom_at
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap st g qPolyZero allocG) dG ⋆ _) m1)
        have h3 := qp_withDom_atCap_to_at
          (by framecalc using h2 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m1)
        have h4 := qp_withDom_atCap_to_at
          (by framecalc using h3 : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m1)
        exact (hQ 1#64 st ar dG m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dG)).1 rfl qPolyZero
          (by rw [hA0, hB0]; exact qp_gcd_zero_zero) (by framecalc using h4)
      · exact hJ0 () m
          ⟨rfl, Or.inr (fun h => hlbNz (by rw [h] at hPlB; simp at hPlB; rw [← hPlB]; rfl))⟩
    · exact hJ0 () m
        ⟨rfl, Or.inl (fun h => hlaNz (by rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl))⟩

/-! ## 3. `fmpq_poly_invmod` WP Proof (`22`) -/

private theorem qp_invmod_g_is_one {csG : FmpzPoly} {denG : Nat} {G : FmpqPoly}
    (_hdenG : 0 < denG) (hlen : csG.length = 1) (hc0 : csG.getD 0 0 = 1) (hd1 : (denG : Int) = 1)
    (hG : G = qPolyOfZPoly csG denG) : G = qPolyOne := by
  cases csG with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.getD_cons_zero] at hc0
      have hdN : denG = 1 := by omega
      rw [hG, hc0, hdN]
      unfold qPolyOne qPolyOfZPoly; simp only [List.map_cons, List.map_nil, qPolyNormalise]
      have h1 : ((1 : Int) : Rat) / ((1 : Nat) : Rat) = 1 := by grind
      rw [h1]; simp

/-- `fmpq_poly_invmod(ctx, res, a, b) -> {0, 1}` (`fmpqPolyInvmodCapSpec`, `res ≠ 0#64`). -/
theorem fmpq_poly_invmod_cap_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hXgcd : Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdCapSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapSpec) :
    ∀ xs m Q X, fmpqPolyInvmodCapSpec xs m Q X → Func.wp Γ fmpq_poly_invmod.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨hresNe, st, ar, A, B, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ :=
    qp_ctxAt_to_ptrs (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocR, hm1⟩ :=
    qp_slot_withDom_to_cap (by framecalc using hctx : (WithDom (FmpqPolySlot res) dRes ⋆ _) m)
  obtain ⟨allocA, dA, hm2⟩ :=
    qp_at_to_withDom_atCap (by framecalc using hm1 : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨allocB, dB, hm3⟩ :=
    qp_at_to_withDom_atCap (by framecalc using hm2 : (FmpqPolyAt st b B ⋆ _) m)
  obtain ⟨csA, da, _, _, _, _, hda, hnA, _, _, hPA, hPlA, _, _, hltA, _, _, _, hflatA⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm3 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  obtain ⟨csB, db, _, _, _, _, hdb, hnB, _, _, hPB, hPlB, _, _, hltB, _, _, _, hflatB⟩ :=
    fmpqPolyAtCap_withDom_unpack
      (by framecalc using hm3 : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hldLa : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 csA.length) :=
    loadVal_cell64 (by framecalc using hflatA)
  have hldLb : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 csB.length) :=
    loadVal_cell64 (by framecalc using hflatB)
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_poly_invmod, fmpq_poly_invmod_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 csB.length, hldLb, ?_⟩
  fbranch hlb0 hlbNz
  · exact (hQ 0#64 st ar dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl hm
  refine ⟨BitVec.ofNat 64 csB.length, hldLb, ?_⟩
  fbranch hlb1 hlbGt1
  · have hB1 : B.length = 1 := by
      have := congrArg BitVec.toNat hlb1; rw [hlbNat] at this; rw [hPlB]; exact this
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, allocR, dRes, _, hwf, by framecalc using hm3, ?_⟩
    dsimp only; intro m1 hm1; wp_unfold
    have h1 :=
      qp_ctxPtrs_to_at (by framecalc using hm1 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m1)
    have h2 := qp_withDom_atCap_to_withDom_at
      (by framecalc using h1 : (WithDom (FmpqPolyAtCap st res qPolyZero allocR) dRes ⋆ _) m1)
    have h3 := qp_withDom_atCap_to_at
      (by framecalc using h2 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m1)
    have h4 := qp_withDom_atCap_to_at
      (by framecalc using h3 : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m1)
    exact (hQ 1#64 st ar dRes m1 (Or.inr rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).1 rfl qPolyZero
      (qp_invmod_deg0 hBnorm hB1) (by framecalc using h4)
  refine ⟨BitVec.ofNat 64 csA.length, hldLa, ?_⟩
  fbranch hla0 hlaNz
  · exact (hQ 0#64 st ar dRes m (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl hm
  have hBgt1 : 1 < B.length := by
    have h0 : csB.length ≠ 0 := fun h => hlbNz (by rw [h]; rfl)
    have h1 : csB.length ≠ 1 := fun h => hlbGt1 (by rw [h]; rfl)
    omega
  have hAne : A ≠ [] := fun h => hlaNz (by rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl)
  have hBne : B ≠ [] := fun h => by rw [h] at hBgt1; simp at hBgt1
  have hctxFlat :=
    qp_ctxPtrs_unpack (by framecalc using hm3 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨cR0, hdR0, nR0, wsR0, hnR0, hwsR0L, hltR0, hdR0', hflatR⟩ :=
    fmpqPolySlotCap_withDom_unpack
      (by framecalc using hctxFlat : (WithDom (FmpqPolySlotCap res allocR) dRes ⋆ _) m)
  have hbufR := fmpqPolyBufAt_withDom_pack (p := res) (cPtr := cR0) (hd := hdR0) (n := nR0)
    (ws := wsR0) (D := dRes) (by omega) (by omega) (by simpa [hwsR0L] using hdR0')
    (by simpa [hwsR0L] using hflatR)
  refine ⟨arena, loadVal_cell64 (by framecalc using hctxFlat), BitVec.ofNat 64 csB.length, hldLb,
    ?_⟩
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, nR0, hdR0, wsR0, dRes, _, harWf, by framecalc using hbufR, ?_⟩
  dsimp only; intro rcFit ar1 wsR1 dR1 mFit hrcFit har1 hExt1 hCons1 _
  constructor
  · intro _ _ hgeLb _ hm1'; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [hlbNat] at hgeLb
    have hslot1 := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
      (by framecalc using hm1' : (WithDom (FmpqPolyBufAt res nR0 hdR0 wsR1) dR1 ⋆ _) mFit)
    have hldTop : loadVal mFit i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
      loadVal_cell64 (by unfold FlintArenaAt at hslot1; framecalc using hslot1)
    refine ⟨BitVec.ofNat 64 ar1.top, hldTop, ?_⟩
    have hEnter := arena_enter_frame (by framecalc using hslot1 : (FlintArenaAt arena ar1 ⋆ _) mFit)
    have hEnter0 : (FlintArenaAt arena ar1.clearRetired ⋆ MemDom (fun _ => False) ⋆
        MemDom ar1.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mFit := by
      rw [memDom_empty]; framecalc using hEnter
    have hlb1N : (BitVec.ofNat 64 csB.length + 1).toNat = csB.length + 1 := by
      rw [BitVec.toNat_add, hlbNat, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    -- Allocate g (cap = lb) and s (cap = lb + 1)
    refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
    refine ⟨ar1.clearRetired, _, ArenaState.Wf.clearRetired har1, by omega, by omega,
      by framecalc using hEnter0, ?_⟩
    dsimp only; intro gP arT1 m2 harT1 hExt01 hgRes
    obtain ⟨dG, hExt0T1, hcov1, hgNil, hgOk⟩ := qp_alloc_temp_step (arena := arena)
      (dAcc := fun _ => False) (R := MemDom ar1.retired ⋆ cell64 ctx pool ⋆
        cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) (m := m2) har1
      (ArenaState.Wf.clearRetired har1) harT1 (ArenaState.Extends.refl _) hExt01
      (fun k => by simp [ArenaState.clearRetired, inRange])
      (by rcases hgRes with ⟨h0, hc, hm⟩ | ⟨he, hn, hb, hm⟩
          · exact Or.inl ⟨h0, hc, by framecalc using hm⟩
          · exact Or.inr ⟨he, hn, hb, by framecalc using hm⟩)
    have hm2U : (FlintArenaAt arena arT1 ⋆
        (if gP = 0#64 then MemDom (fun k => False ∨ dG k)
         else WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ MemDom (fun _ => False)) ⋆
        MemDom ar1.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
        WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m2 := by
      by_cases h0 : gP = 0#64
      · simp only [h0, ↓reduceIte]; have h := hgNil h0; framecalc using h
      · simp only [h0, ↓reduceIte]; rw [← hlbNat]; have h := (hgOk h0).2; framecalc using h
    wp_unfold; refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
    refine ⟨arT1, _, harT1, by rw [hlb1N]; omega, by rw [hlb1N]; omega, by framecalc using hm2U, ?_⟩
    dsimp only; intro sP arT2 m3 harT2 hExt12 hsRes
    have hExt0T2 := ArenaState.Extends.trans hExt0T1 hExt12
    have hFailRel : ∀ {stF : PoolState} {arF : ArenaState} {dDead : BitVec 64 → Prop} {mF : Mem 64},
        stF.Wf → st.Extends stF → arF.Wf → ar1.clearRetired.Extends arF →
        (∀ k, (dDead k ∨ arF.retired k) ↔
          inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arF.top - ar1.top) k) →
        (FlintArenaAt arena arF ⋆ MemDom dDead ⋆ MemDom ar1.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
         WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆
         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF →
        storeOk mF i64 (arena + 8#64) ∧
        Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
      intro stF arF dDead mF hwfF hExtF harFWf hExt1F hcovF hmF
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arF) (dDead := dDead)
        (m := mF) harFWf hExt1F.1 hExt1F.2.1 hExt1F.2.2.1 hcovF (by framecalc using hmF)
      have h1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hmRel :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
         FlintArenaAt arena ar1 ⋆ _) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      have h2 := qp_withDom_slotCap_to_withDom_slot
        (by framecalc using h1 : (WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ _)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
      have h3 := qp_withDom_atCap_to_at (sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
        (fun _ h => ⟨FmpqPolyAtCap.mono hExtF h.1, h.2⟩)
        (by framecalc using h2 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      have h4 := qp_withDom_atCap_to_at (sep_mono (P' := WithDom (FmpqPolyAtCap stF b B allocB) dB)
        (fun _ h => ⟨FmpqPolyAtCap.mono hExtF h.1, h.2⟩)
        (by framecalc using h3 : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      exact ⟨hstT, (hQ 0#64 stF ar1 dR1 _ (Or.inl rfl) hwfF hExtF har1 hExt1 hCons1).2 rfl
        (by framecalc using h4)⟩
    refine wp_join_state0 (α := Unit) (fun _ mf =>
      ∃ dDead : BitVec 64 → Prop,
        (∀ k, (dDead k ∨ arT2.retired k) ↔
          inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k) ∧
        (FlintArenaAt arena arT2 ⋆ MemDom dDead ⋆ MemDom ar1.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆
         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mf)
      (fun _ _ mf ⟨dDead, hcovD, hmf⟩ => by
        obtain ⟨hstT, hret⟩ := hFailRel hwf (PoolState.Extends.refl st) harT2 hExt0T2 hcovD hmf
        wp_unfold; exact ⟨hstT, hret⟩)
      (fun Jaf hJaf => ?_)
    have hAllocFail : ∃ dDead : BitVec 64 → Prop,
        (∀ k, (dDead k ∨ arT2.retired k) ↔
          inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k) ∧
        (FlintArenaAt arena arT2 ⋆ MemDom dDead ⋆ MemDom ar1.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆
         WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m3 := by
      have h0M : ∀ P (m' : Mem 64),
          ((if gP = 0#64 then MemDom (fun k => False ∨ dG k)
            else WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ MemDom (fun _ => False)) ⋆ P) m' →
          (MemDom dG ⋆ P) m' := by
        intro P m' h; by_cases h0 : gP = 0#64
        · simp only [h0, ↓reduceIte] at h
          rw [memDom_congr (fun k => Iff.of_eq (false_or (dG k)))] at h; exact h
        · simp only [h0, ↓reduceIte] at h; rw [memDom_empty] at h
          exact qp_slotCap_to_memDom_frame (by framecalc using h)
      rcases hsRes with ⟨rfl, hCons12, hm3⟩ | ⟨hsEq, hsNe, hsB, hm3⟩
      · refine ⟨dG, fun k => ?_, by have := h0M _ m3 (by framecalc using hm3); framecalc using this⟩
        have hc1 := hcov1 k
        have hc2 : arT2.retired k ↔ arT1.retired k ∨ arT1.Delta arT2 k := by
          simpa [ArenaState.Conserves] using hCons12 k
        have hd := ArenaState.Delta.trans hExt0T1 hExt12 harT2 k
        change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ↔
          inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT1.top - ar1.top) k ∨
            arT1.Delta arT2 k at hd
        grind
      · refine ⟨fun k => dG k ∨ inRange sP (32 + 8 * (BitVec.ofNat 64 csB.length + 1).toNat) k,
          fun k => ?_, ?_⟩
        · have hc1 := hcov1 k; have hd := ArenaState.Delta.trans hExt0T1 hExt12 harT2 k
          change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ↔
            inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT1.top - ar1.top) k ∨
              arT1.Delta arT2 k at hd
          have hret : arT2.retired k ↔ arT1.retired k := by rw [hsB]; rfl
          have hdk : arT1.Delta arT2 k ↔
              inRange sP (32 + 8 * (BitVec.ofNat 64 csB.length + 1).toNat) k := by
            rw [hsB, hsEq]; simp [ArenaState.Delta, ArenaState.bump]
          grind
        · have hsm := qp_slotCap_to_memDom_frame (m := m3) (by framecalc using hm3)
          have hgm := h0M _ m3 (by framecalc using hsm)
          have hmer := memDom_merge (by framecalc using hgm :
            (MemDom dG ⋆
              MemDom (inRange sP (32 + 8 * (BitVec.ofNat 64 csB.length + 1).toNat)) ⋆ _) m3)
          framecalc using hmer
    wp_unfold; fbranch hg0 hgNe
    · exact hJaf () m3 hAllocFail
    fbranch hs0 hsNe
    · exact hJaf () m3 hAllocFail
    rcases hsRes with ⟨h, _⟩ | ⟨hsEq, _, hsB, hm3⟩
    · exact absurd h hsNe
    have hgNe' : gP ≠ 0#64 := hgNe
    simp only [hgNe', ↓reduceIte] at hm3; rw [memDom_empty, hlb1N] at hm3
    let dS := inRange sP (32 + 8 * (csB.length + 1))
    have hcov2 : ∀ k, ((dG k ∨ dS k) ∨ arT2.retired k) ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k := by
      intro k; have hc1 := hcov1 k
      have hd := ArenaState.Delta.trans hExt0T1 hExt12 harT2 k
      change inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k ↔
        inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT1.top - ar1.top) k ∨
          arT1.Delta arT2 k at hd
      have hret : arT2.retired k ↔ arT1.retired k := by rw [hsB]; rfl
      have hdk : arT1.Delta arT2 k ↔ dS k := by
        rw [hsB, hlb1N]
        simp only [dS, ArenaState.Delta, ArenaState.bump, Nat.add_sub_cancel_left, ← hsEq]
      grind
    have hm3C := qp_ctxPtrs_pack (by framecalc using hm3 :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FlintArenaAt arena arT2 ⋆ _) m3)
    have hsNe' : sP ≠ 0#64 := hsNe
    -- Call xgcd(ctx, gP, sP, 0, a, b)
    refine wp_call_spec hXgcd ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st, arT2, A, B, csB.length, csB.length + 1, 0, allocA, allocB,
      dG, dS, fun _ => False, dA, dB,
      (MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ R), hwf, harT2, ?_, ?_⟩
    · unfold FmpqPolyOptSlotCap
      simp only [show (0 : BitVec 64) = 0#64 from rfl, hgNe', hsNe', ↓reduceIte]
      framecalc using hm3C
    dsimp only; intro rcX stX arX alGX alSX alTX dGX dSX dTX mX hrcX hwfX hExt0X harX _ _ hNoRX
    obtain ⟨hArX, hdGX, hdSX, _, hAlGX, hAlSX, _⟩ := hNoRX
      (Or.inr (by simp only [hAne, hBne, ↓reduceIte]; omega))
      (Or.inr (by simp only [hAne, hBne, ↓reduceIte]; omega)) (Or.inl rfl)
    rw [hArX, hdGX, hdSX, hAlGX, hAlSX]
    constructor
    · intro _ G S T hxgcd hmX; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      unfold FmpqPolyOptAtCap at hmX
      simp only [show (0 : BitVec 64) = 0#64 from rfl, hgNe', hsNe', ↓reduceIte] at hmX
      -- Check g == 1 (length == 1 && coeffs[0] == 1 && den == 1)
      refine wp_join_state0 (α := Unit) (fun _ mf => mf = mX)
        (fun _ _ mf hmf => by
          subst hmf
          have h1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
            (by framecalc using hmX : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mf)
          have h2 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
            (by framecalc using h1 : (WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ _) mf)
          have hU := qp_ctxPtrs_unpack
            (by framecalc using h2 : (FlintPolyCtxPtrs ctx pool arena stX arT2 ⋆ _) mf)
          have hgm := qp_slotCap_to_memDom_frame
            (by framecalc using hU : (WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ _) mf)
          have hsm := qp_slotCap_to_memDom_frame
            (by framecalc using hgm : (WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ _) mf)
          have hmer := memDom_merge (by framecalc using hsm : (MemDom dG ⋆ MemDom dS ⋆ _) mf)
          obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2)
            (dDead := fun k => dG k ∨ dS k) (m := mf) harT2 hExt0T2.1 hExt0T2.2.1 hExt0T2.2.2.1
            hcov2 (by framecalc using hmer)
          have hc1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hmRel :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stX ⋆
             FlintArenaAt arena ar1 ⋆ _)
              (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
          have hc2 := qp_withDom_slotCap_to_withDom_slot
            (by framecalc using hc1 : (WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ _)
              (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
          have hc3 := qp_withDom_atCap_to_at
            (by framecalc using hc2 : (WithDom (FmpqPolyAtCap stX a A allocA) dA ⋆ _)
              (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
          have hc4 := qp_withDom_atCap_to_at
            (by framecalc using hc3 : (WithDom (FmpqPolyAtCap stX b B allocB) dB ⋆ _)
              (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
          wp_unfold; exact ⟨hstT,
            (hQ 0#64 stX ar1 dR1 _ (Or.inl rfl) hwfX hExt0X har1 hExt1 hCons1).2 rfl
              (by framecalc using hc4)⟩)
        (fun Jng hJng => ?_)
      obtain ⟨csG, denG, cG, hdG, hsG, tailG, hdenG, _, _, _, hPG, hPlG, hlenG, halG, hltG,
        hdenGL, hddG, _, hflatG⟩ := fmpqPolyAtCap_withDom_unpack
          (by framecalc using hmX : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mX)
      have hmXU := qp_ctxPtrs_unpack
        (by framecalc using hmX : (FlintPolyCtxPtrs ctx pool arena stX arT2 ⋆ _) mX)
      wp_unfold; refine ⟨BitVec.ofNat 64 csG.length, loadVal_cell64 (by framecalc using hflatG), ?_⟩
      fbranch hglNe1 hglEq1
      · exact hJng () mX rfl
      have hcsGL1 : csG.length = 1 := by
        have := congrArg BitVec.toNat hglEq1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
      have h0lt : 0 < (hsG ++ tailG).length := by rw [List.length_append, hlenG, hcsGL1]; omega
      let hG0 := (hsG ++ tailG)[0]'h0lt
      have hG0Den : BigInt.Denotes stX hG0 (csG.getD 0 0) := by
        dsimp only [hG0]; rw [List.getElem_append_left (by omega), list_getD_lt (by omega)]
        exact BigIntListDenotes.getElem hdenGL 0 (by omega) (by omega)
      refine ⟨pool, loadVal_cell64 (by framecalc using hmXU),
        cG, loadVal_cell64 (by framecalc using hflatG),
        hG0, qp_array64_load_idx (i := 0#64) h0lt (by framecalc using hflatG), ?_⟩
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stX, csG.getD 0 0, 1, _, hwfX, hG0Den, BigInt.Denotes.one stX,
        by framecalc using hmXU, ?_⟩
      dsimp only; fbranch hc0Ne hc0Eq
      · exact hJng () mX rfl
      have hc0Val : csG.getD 0 0 = 1 := by
        unfold cmpInt64 at hc0Eq; split at hc0Eq
        · exact absurd hc0Eq (by decide)
        · split at hc0Eq
          · exact absurd hc0Eq (by decide)
          · omega
      wp_unfold; refine ⟨pool, loadVal_cell64 (by framecalc using hmXU),
        hdG, loadVal_cell64 (by framecalc using hflatG), ?_⟩
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stX, (denG : Int), 1, _, hwfX, hddG, BigInt.Denotes.one stX,
        by framecalc using hmXU, ?_⟩
      dsimp only; fbranch hdNe hdEq
      · exact hJng () mX rfl
      have hdVal : (denG : Int) = 1 := by
        unfold cmpInt64 at hdEq; split at hdEq
        · exact absurd hdEq (by decide)
        · split at hdEq
          · exact absurd hdEq (by decide)
          · omega
      have hG1 : G = qPolyOne := qp_invmod_g_is_one hdenG hcsGL1 hc0Val hdVal hPG
      -- Call rem(ctx, res, sP, b) and release gP, sP
      refine wp_call_spec hRem ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, stX, arT2, S, B, wsR1.length, csB.length + 1, allocB, dR1, dS, dB, _,
        hwfX, harT2, hresNe, by framecalc using hmX, ?_⟩
      dsimp only; intro rcR stF arF alRF dRF mF hrcR hwfF hExtXF harF _ _ hNoRR
      have hExt0F := PoolState.Extends.trans hExt0X hExtXF
      obtain ⟨hArR, hAlR, hDR⟩ := hNoRR (by split <;> omega)
      rw [hArR, hAlR, hDR]
      constructor
      · intro _ Inv ⟨Qp, hdiv⟩ hmF
        have h1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
          (by framecalc using hmF : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mF)
        have h2 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap stF sP S (csB.length + 1)) dS ⋆ _) mF)
        have hU := qp_ctxPtrs_unpack
          (by framecalc using h2 : (FlintPolyCtxPtrs ctx pool arena stF arT2 ⋆ _) mF)
        have hgm := qp_slotCap_to_memDom_frame
          (by framecalc using hU : (WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ _) mF)
        have hsm := qp_slotCap_to_memDom_frame
          (by framecalc using hgm : (WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ _) mF)
        have hmer := memDom_merge (by framecalc using hsm : (MemDom dG ⋆ MemDom dS ⋆ _) mF)
        obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2)
          (dDead := fun k => dG k ∨ dS k) (m := mF) harT2 hExt0T2.1 hExt0T2.2.1 hExt0T2.2.2.1
          hcov2 (by framecalc using hmer)
        have hc1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hmRel :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
           FlintArenaAt arena ar1 ⋆ _) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
        have hc2 := qp_withDom_atCap_to_withDom_at
          (by framecalc using hc1 : (WithDom (FmpqPolyAtCap stF res Inv wsR1.length) dR1 ⋆ _)
            (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
        have hc3 := qp_withDom_atCap_to_at
          (sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
            (fun _ h => ⟨FmpqPolyAtCap.mono hExtXF h.1, h.2⟩)
            (by framecalc using hc2 : (WithDom (FmpqPolyAtCap stX a A allocA) dA ⋆ _)
              (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
        have hc4 := qp_withDom_atCap_to_at
          (by framecalc using hc3 : (WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ _)
            (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
        wp_unfold; exact ⟨hstT, (hQ 1#64 stF ar1 dR1 _ (Or.inr rfl) hwfF hExt0F har1 hExt1 hCons1).1
          rfl Inv (qPolyInvmod_of_xgcd hBnorm hBgt1 (hG1 ▸ hxgcd) hdiv) (by framecalc using hc4)⟩
      · intro _ hmF
        have h1 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
          (by framecalc using hmF : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mF)
        have h2 := withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h)
          (by framecalc using h1 : (WithDom (FmpqPolyAtCap stF sP S (csB.length + 1)) dS ⋆ _) mF)
        have hU := qp_ctxPtrs_unpack
          (by framecalc using h2 : (FlintPolyCtxPtrs ctx pool arena stF arT2 ⋆ _) mF)
        have hgm := qp_slotCap_to_memDom_frame
          (by framecalc using hU : (WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ _) mF)
        have hsm := qp_slotCap_to_memDom_frame
          (by framecalc using hgm : (WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ _) mF)
        have hmer := memDom_merge (by framecalc using hsm : (MemDom dG ⋆ MemDom dS ⋆ _) mF)
        obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2)
          (dDead := fun k => dG k ∨ dS k) (m := mF) harT2 hExt0T2.1 hExt0T2.2.1 hExt0T2.2.2.1
          hcov2 (by framecalc using hmer)
        have hc1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hmRel :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
           FlintArenaAt arena ar1 ⋆ _) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
        have hc2 := qp_withDom_slotCap_to_withDom_slot
          (by framecalc using hc1 : (WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ _)
            (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
        have hc3 := qp_withDom_atCap_to_at
          (sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
            (fun _ h => ⟨FmpqPolyAtCap.mono hExtXF h.1, h.2⟩)
            (by framecalc using hc2 : (WithDom (FmpqPolyAtCap stX a A allocA) dA ⋆ _)
              (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
        have hc4 := qp_withDom_atCap_to_at
          (by framecalc using hc3 : (WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ _)
            (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
        wp_unfold; exact ⟨hstT, (hQ 0#64 stF ar1 dR1 _ (Or.inl rfl) hwfF hExt0F har1 hExt1 hCons1).2
          rfl (by framecalc using hc4)⟩
    · intro _ hmX; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      unfold FmpqPolyOptSlotCap at hmX
      simp only [show (0 : BitVec 64) = 0#64 from rfl, hgNe', hsNe', ↓reduceIte] at hmX
      have hU := qp_ctxPtrs_unpack
        (by framecalc using hmX : (FlintPolyCtxPtrs ctx pool arena stX arT2 ⋆ _) mX)
      have hgm := qp_slotCap_to_memDom_frame
        (by framecalc using hU : (WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ _) mX)
      have hsm := qp_slotCap_to_memDom_frame
        (by framecalc using hgm : (WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ _) mX)
      have hmer := memDom_merge (by framecalc using hsm : (MemDom dG ⋆ MemDom dS ⋆ _) mX)
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2)
        (dDead := fun k => dG k ∨ dS k) (m := mX) harT2 hExt0T2.1 hExt0T2.2.1 hExt0T2.2.2.1
        hcov2 (by framecalc using hmer)
      have hc1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hmRel :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stX ⋆
         FlintArenaAt arena ar1 ⋆ _) (storeMem mX i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      have hc2 := qp_withDom_slotCap_to_withDom_slot
        (by framecalc using hc1 : (WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ _)
          (storeMem mX i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
      have hc3 := qp_withDom_atCap_to_at
        (by framecalc using hc2 : (WithDom (FmpqPolyAtCap stX a A allocA) dA ⋆ _)
          (storeMem mX i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
      have hc4 := qp_withDom_atCap_to_at
        (by framecalc using hc3 : (WithDom (FmpqPolyAtCap stX b B allocB) dB ⋆ _)
          (storeMem mX i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
      exact ⟨hstT, (hQ 0#64 stX ar1 dR1 _ (Or.inl rfl) hwfX hExt0X har1 hExt1 hCons1).2 rfl
        (by framecalc using hc4)⟩
  · intro _ _ _ hm1'; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hslot1 := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
      (by framecalc using hm1' : (WithDom (FmpqPolyBufAt res nR0 hdR0 wsR0) dRes ⋆ _) mFit)
    have h1 := qp_ctxPtrs_to_at (qp_ctxPtrs_pack (by framecalc using hslot1 :
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FlintArenaAt arena ar ⋆ _) mFit))
    have h2 := qp_withDom_slotCap_to_withDom_slot
      (by framecalc using h1 : (WithDom (FmpqPolySlotCap res wsR0.length) dRes ⋆ _) mFit)
    have h3 := qp_withDom_atCap_to_at
      (by framecalc using h2 : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mFit)
    have h4 := qp_withDom_atCap_to_at
      (by framecalc using h3 : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) mFit)
    exact (hQ 0#64 st ar dRes mFit (Or.inl rfl) hwf (PoolState.Extends.refl st) harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl
      (by framecalc using h4)

end

end LeanQbe.T.Examples.Flint.Proofs
