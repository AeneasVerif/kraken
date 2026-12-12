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
# FrameCalc WP Soundness Proofs for Calcium `CaMat` Ops (`Flint/Proofs/CaMatOps.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_mat_mul` (Fn 100), `ca_mat_det` (Fn 105), `ca_mat_charpoly` (Fn 106), and
`ca_mat_eigenvalues` (Fn 107) of `Flint/Src/CaMat.lean`.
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

/-! ## 1. Shared Arithmetic, Well-Formedness, & Matrix Helpers -/

private theorem nat_mul_lt_pow32 {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    a * b < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)

private theorem bv64_mul_nat {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  have hab := nat_mul_lt_pow32 ha hb
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a * b < 2 ^ 64)]

private theorem bv64_mul_add_nat {a b c : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
  (hc : c < 2 ^ 16) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 (a * b + c) := by
  have hab := nat_mul_lt_pow32 ha hb
  rw [bv64_mul_nat ha hb]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a * b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a * b + c < 2 ^ 64)]

private theorem caElemWf_to_isFmpq_bound {L : CaCtxLayout} {cs : CaCtxState}
    (hwf : cs.Wf L) (e : CaElemRef) (he : CaElemWf cs e) :
    match e with
    | .rat _ => True
    | .nf fi _ => 0 < fi ∧ fi < 2 ^ 64
    | .mpolyQ fi _ _ => 0 < fi ∧ fi < 2 ^ 64
    | .special tag => 0 < tag ∧ tag < 2 ^ 64 := by
  have hfl : cs.fields.length < 2 ^ 64 := by
    rcases hwf.1 with ⟨_, _, _, _, _, _, hfc, _⟩
    have := hwf.2.2.1; omega
  have hf0 := hwf.2.2.2.2.1
  revert he; cases e with
  | rat _ => intro _; trivial
  | nf fi p =>
    intro he; rcases he with ⟨hlt, ⟨e0, m0, hget⟩, _⟩
    have hpos : 0 < fi := by
      cases fi with
      | zero => rw [hf0] at hget; cases hget
      | succ _ => exact Nat.zero_lt_succ _
    exact ⟨hpos, by omega⟩
  | mpolyQ fi num den =>
    intro he; rcases he with ⟨es0, id0, iv0, sc0, vp0, hget, _⟩
    have hlt : fi < cs.fields.length := (List.getElem?_eq_some_iff.mp hget).1
    have hpos : 0 < fi := by
      cases fi with
      | zero => rw [hf0] at hget; cases hget
      | succ _ => exact Nat.zero_lt_succ _
    exact ⟨hpos, by omega⟩
  | special tag => intro he; exact he

private theorem caMatFullSlot_zero_to_full {st : PoolState} {p : BitVec 64} {r c : Nat}
    {m : Mem 64} (hrc : r * c = 0) (hm : CaMatFullSlot p r c m) :
    CaMatFullAt st p r c [] m := by
  obtain ⟨ePtr, hr, hc, h⟩ := hm
  rw [hrc] at h; simp only [CaFullSlotsAt] at h
  exact ⟨ePtr, hrc.symm, hr, hc, by simp only [CaFullArrayAt]; framecalc using h⟩

private theorem qMatDet_zero (es : List CaElemRef) : qMatDet (caMatAsFmpq 0 0 es) = 1 := rfl

private theorem qMatDet_one_rat (q : Rat) : qMatDet (caMatAsFmpq 1 1 [.rat q]) = q := by
  simp only [qMatDet, caMatAsFmpq, qMatDetFn, polyRatSum, FmpqMat.get, List.map_cons, List.map_nil]
  simp [List.getD, Rat.zero_add]

/-! ## 2. `ca_mat_mul_wp` (Fn 100) -/

private def caMatMulRest (resPtr aPtr bPtr : BitVec 64) (r k c : Nat) (esA esB : List CaElemRef)
    (st : PoolState) : Mem 64 → Prop :=
  if resPtr = aPtr then if resPtr = bPtr then emp else CaMatFullAt st bPtr k c esB
  else if resPtr = bPtr then CaMatFullAt st aPtr r k esA
  else if aPtr = bPtr then CaMatFullAt st aPtr r k esA
  else CaMatFullAt st aPtr r k esA ⋆ CaMatFullAt st bPtr k c esB

/-- Unify all 5 aliasing cases of `caMatMulFullSpec` with fixed `(eR, eA, eB)` pointers. -/
private theorem caMatMul_unpack_raw {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {r k c : Nat} {esA esB : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if resPtr = aPtr then
        if resPtr = bPtr then
          fun m0 => r = k ∧ k = c ∧ esA = esB ∧ CaMatFullAt st resPtr r c esA m0
        else fun m0 => k = c ∧ (CaMatFullAt st resPtr r k esA ⋆ CaMatFullAt st bPtr k c esB) m0
      else if resPtr = bPtr then
        fun m0 => r = k ∧ (CaMatFullAt st resPtr k c esB ⋆ CaMatFullAt st aPtr r k esA) m0
      else if aPtr = bPtr then
        fun m0 => r = k ∧ k = c ∧ esA = esB ∧
          (CaMatFullSlot resPtr r c ⋆ CaMatFullAt st aPtr r k esA) m0
      else CaMatFullSlot resPtr r c ⋆ CaMatFullAt st aPtr r k esA ⋆
           CaMatFullAt st bPtr k c esB) ⋆ R) m) :
    ∃ (eR eA eB : BitVec 64) (Pack : PoolState → Mem 64 → Prop),
      r < 2 ^ 16 ∧ k < 2 ^ 16 ∧ c < 2 ^ 16 ∧ esA.length = r * k ∧ esB.length = k * c ∧
      (Pack st ⋆ R) m ∧
      (∀ s0 s1, s0.Extends s1 → ∀ mx, Pack s0 mx → Pack s1 mx) ∧
      (∀ s' F mx, (Pack s' ⋆ F) mx →
        (CaMatFullSlot resPtr r c ⋆ caMatMulRest resPtr aPtr bPtr r k c esA esB s' ⋆ F) mx) ∧
      (∀ s' F mx, (Pack s' ⋆ F) mx →
        loadVal mx i64 resPtr = some eR ∧
        loadVal mx i64 (resPtr + 8#64) = some (BitVec.ofNat 64 r) ∧
        loadVal mx i64 (resPtr + 16#64) = some (BitVec.ofNat 64 c) ∧
        loadVal mx i64 aPtr = some eA ∧
        loadVal mx i64 (aPtr + 8#64) = some (BitVec.ofNat 64 r) ∧
        loadVal mx i64 (aPtr + 16#64) = some (BitVec.ofNat 64 k) ∧
        loadVal mx i64 bPtr = some eB ∧
        loadVal mx i64 (bPtr + 8#64) = some (BitVec.ofNat 64 k) ∧
        loadVal mx i64 (bPtr + 16#64) = some (BitVec.ofNat 64 c) ∧
        (∀ i (hi : i < esA.length), CaReads s' mx (eA + BitVec.ofNat 64 (144 * i)) (esA[i]'hi)) ∧
        (∀ j (hj : j < esB.length), CaReads s' mx (eB + BitVec.ofNat 64 (144 * j)) (esB[j]'hj))) :=
          by
  by_cases h1 : resPtr = aPtr
  · by_cases h2 : resPtr = bPtr
    · subst h1; subst h2; simp only [↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨hrk, hkc, hAB, hM⟩, hR⟩ := sep_iff.mp hm
      subst hrk; subst hkc; subst hAB
      obtain ⟨eA, hlen, hr, _, hRaw⟩ := caMatFullAt_to_raw (sep_iff.mpr ⟨m1, m2, hu, hd, hM, hR⟩)
      refine ⟨eA, eA, eA, fun s => CaMatRaw s resPtr eA r r esA, hr, hr, hr, hlen, hlen, hRaw,
        fun _ _ hE _ hx => CaMatRaw.mono hE hx,
        fun s' F mx hmx => by
          dsimp only at hmx; unfold caMatMulRest; simp only [↓reduceIte]
          have hF := caMatRaw_to_full (m := mx) hlen hr hr hmx
          have hS := sep_mono (P' := CaMatFullSlot resPtr r r)
            (fun _ h => caMatFullAt_to_slot h) hF
          framecalc using hS,
        fun s' F mx hmx => by
          dsimp only at hmx
          exact ⟨caMatRaw_load_entries _ _ _ _ _ _ hmx, caMatRaw_load_r _ _ _ _ _ _ hmx,
            caMatRaw_load_c _ _ _ _ _ _ hmx, caMatRaw_load_entries _ _ _ _ _ _ hmx,
            caMatRaw_load_r _ _ _ _ _ _ hmx, caMatRaw_load_c _ _ _ _ _ _ hmx,
            caMatRaw_load_entries _ _ _ _ _ _ hmx, caMatRaw_load_r _ _ _ _ _ _ hmx,
            caMatRaw_load_c _ _ _ _ _ _ hmx,
            fun i hi => caMatRaw_getElem_reads _ _ _ _ _ _ hi hmx,
            fun j hj => caMatRaw_getElem_reads _ _ _ _ _ _ hj hmx⟩⟩
    · subst h1; simp only [↓reduceIte, h2] at hm
      obtain ⟨m1, m2, hu, hd, ⟨hkc, hM⟩, hR⟩ := sep_iff.mp hm; subst hkc
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hM, hR⟩
      obtain ⟨eA, hlenA, hr, hk, hRawA⟩ := caMatFullAt_to_raw
        (by framecalc using h0 :
          (CaMatFullAt st resPtr r k esA ⋆ (CaMatFullAt st bPtr k k esB ⋆ R)) m)
      obtain ⟨eB, hlenB, _, _, hRawB⟩ := caMatFullAt_to_raw
        (by framecalc using hRawA : (CaMatFullAt st bPtr k k esB ⋆
          (CaMatRaw st resPtr eA r k esA ⋆ R)) m)
      refine ⟨eA, eA, eB, fun s => CaMatRaw s resPtr eA r k esA ⋆ CaMatRaw s bPtr eB k k esB,
        hr, hk, hk, hlenA, hlenB, by dsimp only; framecalc using hRawB,
        fun _ _ hE _ hx => by
          obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hx
          exact sep_iff.mpr ⟨mA, mB, rfl, hd, CaMatRaw.mono hE hA, CaMatRaw.mono hE hB⟩,
        fun s' F mx hmx => by
          dsimp only at hmx; unfold caMatMulRest; simp only [↓reduceIte, h2]
          have h1' := caMatRaw_to_full (m := mx) hlenA hr hk
            (by framecalc using hmx : (CaMatRaw s' resPtr eA r k esA ⋆
              (CaMatRaw s' bPtr eB k k esB ⋆ F)) mx)
          have hS := sep_mono (P' := CaMatFullSlot resPtr r k)
            (fun _ h => caMatFullAt_to_slot h) h1'
          have h2' := caMatRaw_to_full (m := mx) hlenB hk hk
            (by framecalc using hS : (CaMatRaw s' bPtr eB k k esB ⋆
              (CaMatFullSlot resPtr r k ⋆ F)) mx)
          framecalc using h2',
        fun s' F mx hmx => by
          dsimp only at hmx
          have hA : (CaMatRaw s' resPtr eA r k esA ⋆ (CaMatRaw s' bPtr eB k k esB ⋆ F)) mx := by
            framecalc using hmx
          have hB : (CaMatRaw s' bPtr eB k k esB ⋆ (CaMatRaw s' resPtr eA r k esA ⋆ F)) mx := by
            framecalc using hmx
          exact ⟨caMatRaw_load_entries _ _ _ _ _ _ hA, caMatRaw_load_r _ _ _ _ _ _ hA,
            caMatRaw_load_c _ _ _ _ _ _ hA, caMatRaw_load_entries _ _ _ _ _ _ hA,
            caMatRaw_load_r _ _ _ _ _ _ hA, caMatRaw_load_c _ _ _ _ _ _ hA,
            caMatRaw_load_entries _ _ _ _ _ _ hB, caMatRaw_load_r _ _ _ _ _ _ hB,
            caMatRaw_load_c _ _ _ _ _ _ hB,
            fun i hi => caMatRaw_getElem_reads _ _ _ _ _ _ hi hA,
            fun j hj => caMatRaw_getElem_reads _ _ _ _ _ _ hj hB⟩⟩
  · by_cases h2 : resPtr = bPtr
    · subst h2; simp only [h1, ↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨hrk, hM⟩, hR⟩ := sep_iff.mp hm; subst hrk
      have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hM, hR⟩
      obtain ⟨eB, hlenB, hr, hc, hRawB⟩ := caMatFullAt_to_raw
        (by framecalc using h0 :
          (CaMatFullAt st resPtr r c esB ⋆ (CaMatFullAt st aPtr r r esA ⋆ R)) m)
      obtain ⟨eA, hlenA, _, _, hRawA⟩ := caMatFullAt_to_raw
        (by framecalc using hRawB : (CaMatFullAt st aPtr r r esA ⋆
          (CaMatRaw st resPtr eB r c esB ⋆ R)) m)
      refine ⟨eB, eA, eB, fun s => CaMatRaw s resPtr eB r c esB ⋆ CaMatRaw s aPtr eA r r esA,
        hr, hr, hc, hlenA, hlenB, by dsimp only; framecalc using hRawA,
        fun _ _ hE _ hx => by
          obtain ⟨mB, mA, rfl, hd, hB, hA⟩ := sep_iff.mp hx
          exact sep_iff.mpr ⟨mB, mA, rfl, hd, CaMatRaw.mono hE hB, CaMatRaw.mono hE hA⟩,
        fun s' F mx hmx => by
          dsimp only at hmx; unfold caMatMulRest; simp only [h1, ↓reduceIte]
          have h1' := caMatRaw_to_full (m := mx) hlenB hr hc
            (by framecalc using hmx : (CaMatRaw s' resPtr eB r c esB ⋆
              (CaMatRaw s' aPtr eA r r esA ⋆ F)) mx)
          have hS := sep_mono (P' := CaMatFullSlot resPtr r c)
            (fun _ h => caMatFullAt_to_slot h) h1'
          have h2' := caMatRaw_to_full (m := mx) hlenA hr hr
            (by framecalc using hS : (CaMatRaw s' aPtr eA r r esA ⋆
              (CaMatFullSlot resPtr r c ⋆ F)) mx)
          framecalc using h2',
        fun s' F mx hmx => by
          dsimp only at hmx
          have hB : (CaMatRaw s' resPtr eB r c esB ⋆ (CaMatRaw s' aPtr eA r r esA ⋆ F)) mx := by
            framecalc using hmx
          have hA : (CaMatRaw s' aPtr eA r r esA ⋆ (CaMatRaw s' resPtr eB r c esB ⋆ F)) mx := by
            framecalc using hmx
          exact ⟨caMatRaw_load_entries _ _ _ _ _ _ hB, caMatRaw_load_r _ _ _ _ _ _ hB,
            caMatRaw_load_c _ _ _ _ _ _ hB, caMatRaw_load_entries _ _ _ _ _ _ hA,
            caMatRaw_load_r _ _ _ _ _ _ hA, caMatRaw_load_c _ _ _ _ _ _ hA,
            caMatRaw_load_entries _ _ _ _ _ _ hB, caMatRaw_load_r _ _ _ _ _ _ hB,
            caMatRaw_load_c _ _ _ _ _ _ hB,
            fun i hi => caMatRaw_getElem_reads _ _ _ _ _ _ hi hA,
            fun j hj => caMatRaw_getElem_reads _ _ _ _ _ _ hj hB⟩⟩
    · by_cases h3 : aPtr = bPtr
      · subst h3; simp only [h1, ↓reduceIte] at hm
        obtain ⟨m1, m2, hu, hd, ⟨hrk, hkc, hAB, hM⟩, hR⟩ := sep_iff.mp hm
        subst hrk; subst hkc; subst hAB
        have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hM, hR⟩
        obtain ⟨eR, hr, _, hSlR⟩ := caMatFullSlot_to_raw
          (by framecalc using h0 : (CaMatFullSlot resPtr r r ⋆ (CaMatFullAt st aPtr r r esA ⋆ R)) m)
        obtain ⟨eA, hlenA, _, _, hRawA⟩ := caMatFullAt_to_raw
          (by framecalc using hSlR : (CaMatFullAt st aPtr r r esA ⋆ _) m)
        refine
          ⟨eR, eA, eA, fun s => (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
            cell64 (resPtr + 16#64) (BitVec.ofNat 64 r) ⋆ CaFullSlotsAt eR (r * r)) ⋆
            CaMatRaw s aPtr eA r r esA,
          hr, hr, hr, hlenA, hlenA, by dsimp only; framecalc using hRawA,
          fun _ _ hE _ hx => by
            obtain ⟨mR, mA, rfl, hd, hR, hA⟩ := sep_iff.mp hx
            exact sep_iff.mpr ⟨mR, mA, rfl, hd, hR, CaMatRaw.mono hE hA⟩,
          fun s' F mx hmx => by
            dsimp only at hmx; unfold caMatMulRest; simp only [h1, ↓reduceIte]
            obtain ⟨mR, mO, hu, hd, hR, hO⟩ := sep_iff.mp
              (by framecalc using hmx : ((cell64 resPtr eR ⋆
                cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                cell64 (resPtr + 16#64) (BitVec.ofNat 64 r) ⋆ CaFullSlotsAt eR (r * r)) ⋆
                (CaMatRaw s' aPtr eA r r esA ⋆ F)) mx)
            have hSlM : CaMatFullSlot resPtr r r mR := ⟨eR, hr, hr, hR⟩
            have hTot := sep_iff.mpr ⟨mR, mO, hu, hd, hSlM, hO⟩
            have h2' := caMatRaw_to_full (m := mx) hlenA hr hr
              (by framecalc using hTot : (CaMatRaw s' aPtr eA r r esA ⋆
                (CaMatFullSlot resPtr r r ⋆ F)) mx)
            framecalc using h2',
          fun s' F mx hmx => by
            dsimp only at hmx
            have hA : (CaMatRaw s' aPtr eA r r esA ⋆
                ((cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                  cell64 (resPtr + 16#64) (BitVec.ofNat 64 r) ⋆ CaFullSlotsAt eR (r * r)) ⋆
                    F)) mx := by
              framecalc using hmx
            exact ⟨loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
              loadVal_cell64 (by framecalc using hmx), caMatRaw_load_entries _ _ _ _ _ _ hA,
              caMatRaw_load_r _ _ _ _ _ _ hA, caMatRaw_load_c _ _ _ _ _ _ hA,
              caMatRaw_load_entries _ _ _ _ _ _ hA, caMatRaw_load_r _ _ _ _ _ _ hA,
              caMatRaw_load_c _ _ _ _ _ _ hA,
              fun i hi => caMatRaw_getElem_reads _ _ _ _ _ _ hi hA,
              fun j hj => caMatRaw_getElem_reads _ _ _ _ _ _ hj hA⟩⟩
      · simp only [h1, h2, h3, ↓reduceIte] at hm
        obtain ⟨eR, hr, hc, hSlR⟩ := caMatFullSlot_to_raw
          (by framecalc using hm : (CaMatFullSlot resPtr r c ⋆
            (CaMatFullAt st aPtr r k esA ⋆ CaMatFullAt st bPtr k c esB ⋆ R)) m)
        obtain ⟨eA, hlenA, _, hk, hRawA⟩ := caMatFullAt_to_raw
          (by framecalc using hSlR : (CaMatFullAt st aPtr r k esA ⋆ _) m)
        obtain ⟨eB, hlenB, _, _, hRawB⟩ := caMatFullAt_to_raw
          (by framecalc using hRawA : (CaMatFullAt st bPtr k c esB ⋆ _) m)
        refine
          ⟨eR, eA, eB, fun s => (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
            cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR (r * c)) ⋆
            CaMatRaw s aPtr eA r k esA ⋆ CaMatRaw s bPtr eB k c esB,
          hr, hk, hc, hlenA, hlenB, by dsimp only; framecalc using hRawB,
          fun s0 s1 hE mx hx => by
            dsimp only at hx ⊢
            obtain ⟨mR, mAB, hu1, hd1, hR, hAB⟩ := sep_iff.mp
              (by framecalc using hx : ((cell64 resPtr eR ⋆
                cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR (r * c)) ⋆
                (CaMatRaw s0 aPtr eA r k esA ⋆ CaMatRaw s0 bPtr eB k c esB)) mx)
            obtain ⟨mA, mB, rfl, hd2, hA, hB⟩ := sep_iff.mp hAB
            have h0 := sep_iff.mpr ⟨mR, mA.union mB, hu1, hd1, hR,
              sep_iff.mpr ⟨mA, mB, rfl, hd2, CaMatRaw.mono hE hA, CaMatRaw.mono hE hB⟩⟩
            framecalc using h0,
          fun s' F mx hmx => by
            dsimp only at hmx; unfold caMatMulRest; simp only [h1, h2, h3, ↓reduceIte]
            obtain ⟨mR, mO, hu, hd, hR, hO⟩ := sep_iff.mp
              (by framecalc using hmx : ((cell64 resPtr eR ⋆
                cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR (r * c)) ⋆
                (CaMatRaw s' aPtr eA r k esA ⋆ CaMatRaw s' bPtr eB k c esB ⋆ F)) mx)
            have hSlM : CaMatFullSlot resPtr r c mR := ⟨eR, hr, hc, hR⟩
            have hTot := sep_iff.mpr ⟨mR, mO, hu, hd, hSlM, hO⟩
            have h2' := caMatRaw_to_full (m := mx) hlenA hr hk
              (by framecalc using hTot : (CaMatRaw s' aPtr eA r k esA ⋆
                (CaMatFullSlot resPtr r c ⋆ CaMatRaw s' bPtr eB k c esB ⋆ F)) mx)
            have h3' := caMatRaw_to_full (m := mx) hlenB hk hc
              (by framecalc using h2' : (CaMatRaw s' bPtr eB k c esB ⋆
                (CaMatFullSlot resPtr r c ⋆ CaMatFullAt s' aPtr r k esA ⋆ F)) mx)
            framecalc using h3',
          fun s' F mx hmx => by
            dsimp only at hmx
            have hA : (CaMatRaw s' aPtr eA r k esA ⋆
                ((cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                  cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR (r * c)) ⋆
                 CaMatRaw s' bPtr eB k c esB ⋆ F)) mx := by framecalc using hmx
            have hB : (CaMatRaw s' bPtr eB k c esB ⋆
                ((cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                  cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR (r * c)) ⋆
                 CaMatRaw s' aPtr eA r k esA ⋆ F)) mx := by framecalc using hmx
            exact ⟨loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
              loadVal_cell64 (by framecalc using hmx), caMatRaw_load_entries _ _ _ _ _ _ hA,
              caMatRaw_load_r _ _ _ _ _ _ hA, caMatRaw_load_c _ _ _ _ _ _ hA,
              caMatRaw_load_entries _ _ _ _ _ _ hB, caMatRaw_load_r _ _ _ _ _ _ hB,
              caMatRaw_load_c _ _ _ _ _ _ hB,
              fun i hi => caMatRaw_getElem_reads _ _ _ _ _ _ hi hA,
              fun j hj => caMatRaw_getElem_reads _ _ _ _ _ _ hj hB⟩⟩

private theorem caMatMul_copy_tail (Γ : Env) (hSet : Γ.Has "ca_set" caSetFullSpec)
    {L : CaCtxLayout} {ctx resPtr aPtr bPtr tmp acc prod : BitVec 64}
    {st0 st : PoolState} {ar0 ar : ArenaState} {cs0 cs : CaCtxState}
    {r k c : Nat} {esA esB tmpEs : List CaElemRef} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {m : Mem 64}
    (hr : r < 2 ^ 16) (hc : c < 2 ^ 16) (htLen : tmpEs.length = r * c)
    (hStep0 : CaStep st0 st ar0 ar cs0 cs)
    (hwfT : ∀ e ∈ tmpEs, CaElemWf cs e ∧ caFieldScale cs (caElemFieldIdx e) = 1)
    (hDenT : (∀ e ∈ esA, ∃ v, caDen cs0.toRef e = some v) →
      (∀ e ∈ esB, ∃ v, caDen cs0.toRef e = some v) →
      ∀ i j, i < r → j < c →
        caDen cs.toRef (tmpEs.getD (i * c + j) (.rat 0)) =
          some (caCSum (fun t =>
            CComplex.cMul ((caDen cs0.toRef (esA.getD (i * k + t) (.rat 0))).getD (0, 0))
                          ((caDen cs0.toRef (esB.getD (t * c + j) (.rat 0))).getD (0, 0))) k))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullArrayAt st tmp tmpEs ⋆
      CaFullSlot acc ⋆ CaFullSlot prod ⋆ CaMatFullSlot resPtr r c ⋆
      caMatMulRest resPtr aPtr bPtr r k c esA esB st ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (esOut : List CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaStep st0 st' ar0 ar' cs0 cs' →
      (rc = 1#64 → esOut.length = r * c →
        (∀ e ∈ esOut, CaElemWf cs' e ∧ caFieldScale cs' (caElemFieldIdx e) = 1) →
        ((∀ e ∈ esA, ∃ v, caDen cs0.toRef e = some v) →
         (∀ e ∈ esB, ∃ v, caDen cs0.toRef e = some v) →
         ∀ i j, i < r → j < c →
           caDen cs'.toRef (esOut.getD (i * c + j) (.rat 0)) =
             some (caCSum (fun t =>
               CComplex.cMul ((caDen cs0.toRef (esA.getD (i * k + t) (.rat 0))).getD (0, 0))
                             ((caDen cs0.toRef (esB.getD (t * c + j) (.rat 0))).getD (0, 0))) k)) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaMatFullAt st' resPtr r c esOut ⋆
         caMatMulRest resPtr aPtr bPtr r k c esA esB st' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaMatFullSlot resPtr r c ⋆
         caMatMulRest resPtr aPtr bPtr r k c esA esB st' ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (.group (sig := [[i64]]) (fun Jc => Blocks.cons (fun pi =>
      .let_ { code := .cmp .ult i64 .bool rfl
              args := (Arg.var pi.1, Arg.var (BitVec.ofNat 64 (r * c)), ()) } fun ci =>
      .jnz (Arg.var ci.1)
        (.load i64 (Arg.var resPtr) fun eR =>
         .let_ { code := .mul i64, args := (Arg.var pi.1, Arg.imm 144, ()) } fun o1 =>
         .let_ { code := .add i64, args := (Arg.var eR, Arg.var o1.1, ()) } fun dst =>
         .let_ { code := .mul i64, args := (Arg.var pi.1, Arg.imm 144, ()) } fun o2 =>
         .let_ { code := .add i64, args := (Arg.var tmp, Arg.var o2.1, ()) } fun src =>
         .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
           (Arg.var ctx, Arg.var dst.1, Arg.var src.1, ()) fun rS =>
         .let_ { code := .cmp .eq i64 .bool rfl
                 args := (Arg.var rS.1, Arg.imm 0, ()) } fun cS =>
         .jnz (Arg.var cS.1) (.ret (Arg.imm 0, ()))
           (.let_ { code := .add i64, args := (Arg.var pi.1, Arg.imm 1, ()) } fun pi1 =>
            .jump Jc.1 (Arg.var pi1.1, ())))
        (.ret (Arg.imm 1, ()))) Blocks.nil) fun Jc => .jump Jc.1 (Arg.imm 0, ())) m := by
  have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
  have hrcNat : (BitVec.ofNat 64 (r * c)).toNat = r * c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨eR, _, _, hmRaw⟩ := caMatFullSlot_to_raw
    (by framecalc using hm : (CaMatFullSlot resPtr r c ⋆ _) m)
  let Inv : Nat × ArenaState → Prop := fun ⟨i, ari⟩ => i ≤ r * c ∧ ari.Wf ∧ ar.Extends ari
  let MemI : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
    CaCtxFullAt L ctx st ari cs ⋆ cell64 resPtr eR ⋆
    cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆
    CaFullArrayAt st eR (tmpEs.take i) ⋆
    CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * i)) (r * c - i) ⋆
    CaFullArrayAt st tmp tmpEs ⋆ CaFullSlot acc ⋆ CaFullSlot prod ⋆
    caMatMulRest resPtr aPtr bPtr r k c esA esB st ⋆ R
  refine wp_while_record (α := Nat × ArenaState)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => r * c - s.1) Inv MemI emp
    (fun Jc hJc => by
      wp_unfold; refine hJc (0, ar) m ⟨Nat.zero_le _, hStep0.2.2.1, ArenaState.Extends.refl ar⟩ ?_
      dsimp only [MemI]; simp only [List.take_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero,
        BitVec.add_zero]; framecalc using hmRaw)
    (fun Jc ⟨i, ari⟩ ml ⟨hiLe, hari, hExtI⟩ hml ih => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtN : i < r * c := by rw [hiNat, hrcNat] at hiLt; exact hiLt
    dsimp only [MemI] at hml
    refine ⟨eR, loadVal_cell64 (by framecalc using hml), ?_⟩
    rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
    rw [show r * c - i = 1 + (r * c - (i + 1)) by omega, caFullSlotsAt_add_eq,
      show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hml
    simp only [CaFullSlotsAt] at hml
    have hUp : (CaCtxFullAt L ctx st ari cs ⋆
        CaUnaryPre L st cs (eR + BitVec.ofNat 64 (144 * i)) (tmp + BitVec.ofNat 64 (144 * i))
          (tmpEs[i]'(by omega))
          (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
           cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st eR (tmpEs.take i) ⋆
           CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (i + 1))) (r * c - (i + 1)) ⋆
           CaFullArrayAt st tmp tmpEs ⋆ CaFullSlot acc ⋆ CaFullSlot prod ⋆
           caMatMulRest resPtr aPtr bPtr r k c esA esB st ⋆ R)) ml := by
      obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
        (by framecalc using hml : (CaCtxFullAt L ctx st ari cs ⋆
          (CaFullSlot (eR + BitVec.ofNat 64 (144 * i)) ⋆ _)) ml)
      exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
        caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
          (fun mR hR => caFullArrayAt_getElem_reads (by omega : i < tmpEs.length)
            (R := cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
              cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st eR (tmpEs.take i) ⋆
              CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (i + 1))) (r * c - (i + 1)) ⋆
              CaFullSlot acc ⋆ CaFullSlot prod ⋆
              caMatMulRest resPtr aPtr bPtr r k c esA esB st ⋆ R)
            (by framecalc using hR))⟩
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ari, cs, tmpEs[i]'(by omega), _, hStep0.1, hari,
      (hwfT _ (List.getElem_mem (l := tmpEs) (n := i) (by omega))).1, hUp,
      fun rc1 ari1 m1 hrc1 hari1 hExt1 => ?_⟩
    dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _hok; · exact absurd hbad (by decide)
      wp_unfold; rw [bv64_ofNat_add_one (by omega)]
      refine ih (i + 1, ari1) m1 (by omega)
        ⟨by omega, hari1, ArenaState.Extends.trans hExtI hExt1⟩ ?_
      dsimp only [MemI]
      rw [List.take_succ_eq_append_getElem (by omega : i < tmpEs.length),
        caFullArrayAt_append_eq, List.length_take_of_le (by omega)]
      simp only [CaFullArrayAt]; framecalc using hm1
    · subst h0; fbranch _hok hbad
      · wp_unfold
        have hS := sep_mono (P' := CaFullSlotsAt eR (tmpEs.take i).length)
          (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
          (by framecalc using hm1 : (CaFullArrayAt st eR (tmpEs.take i) ⋆ _) m1)
        rw [List.length_take_of_le (by omega)] at hS
        obtain ⟨mM, mO, hu, hd, hM, hO⟩ := sep_iff.mp
          (by framecalc using hS :
            ((cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
              cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR i ⋆
              CaFullSlot (eR + BitVec.ofNat 64 (144 * i)) ⋆
              CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (i + 1))) (r * c - (i + 1))) ⋆
             (CaCtxFullAt L ctx st ari1 cs ⋆ CaFullArrayAt st tmp tmpEs ⋆
              CaFullSlot acc ⋆ CaFullSlot prod ⋆
              caMatMulRest resPtr aPtr bPtr r k c esA esB st ⋆ R)) m1)
        have hSl : CaMatFullSlot resPtr r c mM := by
          refine ⟨eR, hr, hc, ?_⟩
          rw [show r * c = i + (1 + (r * c - (i + 1))) by omega,
            caFullSlotsAt_add_eq, caFullSlotsAt_add_eq, show 144 * 1 = 144 by decide,
            bv64_mul_144_succ]
          simp only [CaFullSlotsAt]; framecalc using hM
        have hTot := sep_iff.mpr ⟨mM, mO, hu, hd, hSl, hO⟩
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m1)
          (P := CaFullArrayAt st tmp tmpEs ⋆ CaFullSlot acc ⋆ CaFullSlot prod) hari1
          (by framecalc using hTot)
        exact (hQ 0#64 st arF cs [] m1 (Or.inl rfl)
          (CaStep.trans hStep0 (CaStep.of_arena hStep0.1 harF
            (ArenaState.Extends.trans hExtI (ArenaState.Extends.trans hExt1 hExtF))))).2 rfl
          (by framecalc using hmF)
      · exact absurd rfl hbad
  · have hiEq : i = r * c := by rw [hiNat, hrcNat] at hiGe; omega
    subst i; dsimp only [MemI] at hml
    simp only [Nat.sub_self, CaFullSlotsAt] at hml
    rw [show tmpEs.take (r * c) = tmpEs by rw [← htLen, List.take_length]] at hml
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := ml)
      (P := CaFullArrayAt st tmp tmpEs ⋆ CaFullSlot acc ⋆ CaFullSlot prod) hari
      (by framecalc using hml)
    have hMatF : (CaCtxFullAt L ctx st arF cs ⋆ CaMatFullAt st resPtr r c tmpEs ⋆
        caMatMulRest resPtr aPtr bPtr r k c esA esB st ⋆ R) ml := by
      have hR : (CaMatRaw st resPtr eR r c tmpEs ⋆
          (CaCtxFullAt L ctx st arF cs ⋆ caMatMulRest resPtr aPtr bPtr r k c esA esB st ⋆ R)) ml :=
            by
        unfold CaMatRaw; framecalc using hmF
      have hF := caMatRaw_to_full (m := ml) htLen hr hc hR; framecalc using hF
    exact (hQ 1#64 st arF cs tmpEs ml (Or.inr rfl)
      (CaStep.trans hStep0
        (CaStep.of_arena hStep0.1 harF (ArenaState.Extends.trans hExtI hExtF)))).1
      rfl htLen hwfT hDenT hMatF

private theorem caMatMul_binPre_self {L : CaCtxLayout} {ctx acc prod : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {accE pe : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st acc accE ⋆ CaFullAt st prod pe ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaBinPre L st cs acc acc prod accE pe (CaFullAt st prod pe ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st acc accE ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun mR hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caMatMul_unaryPre_set {L : CaCtxLayout} {ctx dst acc : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {accE : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st acc accE ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆
      CaUnaryPre L st cs dst acc accE (CaFullAt st acc accE ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot dst ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun mR hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caMatMul_skip_zero_eq {L : CaCtxLayout} {cs cst : CaCtxState}
    {esA esB : List CaElemRef} {i j k c t : Nat}
    (hcsWf : cs.Wf L) (hExt : cs.Extends cst)
    (haLt : i * k + t < esA.length) (hbLt : t * c + j < esB.length)
    (hDA : ∀ e ∈ esA, ∃ v, caDen cs.toRef e = some v)
    (hDB : ∀ e ∈ esB, ∃ v, caDen cs.toRef e = some v)
    (hZ : (caDen cst.toRef (esA[i * k + t]'haLt)).getD (0, 0) = (0, 0) ∨
      (caDen cst.toRef (esB[t * c + j]'hbLt)).getD (0, 0) = (0, 0)) :
    let f := fun s =>
      CComplex.cMul ((caDen cs.toRef (esA.getD (i * k + s) (.rat 0))).getD (0, 0))
                    ((caDen cs.toRef (esB.getD (s * c + j) (.rat 0))).getD (0, 0))
    caCSum f t = caCSum f (t + 1) := by
  dsimp only; simp only [caCSum]
  obtain ⟨va, hva⟩ := hDA _ (List.getElem_mem (l := esA) (n := i * k + t) haLt)
  obtain ⟨vb, hvb⟩ := hDB _ (List.getElem_mem (l := esB) (n := t * c + j) hbLt)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haLt, Option.getD_some, hva,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbLt,
    Option.getD_some, hvb, Option.getD_some]
  rcases hZ with hza | hzb
  · rw [caDen_mono_ctx hcsWf hExt hva, Option.getD_some] at hza
    rw [hza, zero_cMul_pair, cAdd_zero_pair]
  · rw [caDen_mono_ctx hcsWf hExt hvb, Option.getD_some] at hzb
    rw [hzb]; change _ = _ + va * (0 : CComplex); grind

private theorem caMatMul_append_den {L : CaCtxLayout} {csj cst : CaCtxState}
    {tsj : List CaElemRef} {accE : CaElemRef} {want : Nat → Nat → CComplex}
    {i j c ii jj : Nat}
    (hcsjWf : csj.Wf L) (hcsjT : csj.Extends cst) (htsjLen : tsj.length = i * c + j)
    (hDenAcc : caDen cst.toRef accE = some (want i j))
    (hDenTsj : ∀ ii jj, (ii < i ∧ jj < c ∨ ii = i ∧ jj < j) →
      caDen csj.toRef (tsj.getD (ii * c + jj) (.rat 0)) = some (want ii jj))
    (hij : ii < i ∧ jj < c ∨ ii = i ∧ jj < j + 1) :
    caDen cst.toRef ((tsj ++ [accE]).getD (ii * c + jj) (.rat 0)) = some (want ii jj) := by
  have hposLt : ii * c + jj < i * c + j + 1 := by
    rcases hij with ⟨h1, h2⟩ | ⟨rfl, h2⟩
    · have : (ii + 1) * c ≤ i * c := Nat.mul_le_mul_right c (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · omega
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [htsjLen]; exact hposLt), Option.getD_some]
  by_cases heq : ii * c + jj = i * c + j
  · have hiiEq : ii = i := by
      rcases hij with ⟨h1, h2⟩ | ⟨rfl, _⟩
      · exfalso; have : (ii + 1) * c ≤ i * c := Nat.mul_le_mul_right c (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · rfl
    subst hiiEq; have hjjEq : jj = j := by omega
    subst hjjEq; rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_singleton]; exact hDenAcc
  · rw [List.getElem_append_left (by omega)]
    have hPrev : ii < i ∧ jj < c ∨ ii = i ∧ jj < j := by
      rcases hij with h1 | ⟨rfl, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, by omega⟩
    have h0 := hDenTsj ii jj hPrev
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
    exact caDen_mono_ctx hcsjWf hcsjT h0

private theorem caMatMul_mono_mul {st st' : PoolState} {tmp acc : BitVec 64}
    {tsj : List CaElemRef} {accE : CaElemRef} {Pack : PoolState → Mem 64 → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hPackMono : ∀ s1 s2, s1.Extends s2 → ∀ m0, Pack s1 m0 → Pack s2 m0)
    (hm : (CaFullArrayAt st tmp tsj ⋆ CaFullAt st acc accE ⋆ Pack st ⋆ F) m) :
    (CaFullArrayAt st' tmp tsj ⋆ CaFullAt st' acc accE ⋆ Pack st' ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullArrayAt st' tmp tsj)
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt st tmp tsj ⋆ _) m)
  have h2 := sep_mono (P' := CaFullAt st' acc accE)
    (fun _ h => CaFullAt.mono hExt h)
    (by framecalc using h1 : (CaFullAt st acc accE ⋆ _) m)
  have h3 := sep_mono (P' := Pack st') (fun _ h => hPackMono st st' hExt _ h)
    (by framecalc using h2 : (Pack st ⋆ _) m)
  framecalc using h3

private theorem caMatMul_mono_add {st st' : PoolState} {tmp prod : BitVec 64}
    {tsj : List CaElemRef} {pe : CaElemRef} {Pack : PoolState → Mem 64 → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hPackMono : ∀ s1 s2, s1.Extends s2 → ∀ m0, Pack s1 m0 → Pack s2 m0)
    (hm : (CaFullAt st prod pe ⋆ CaFullArrayAt st tmp tsj ⋆ Pack st ⋆ F) m) :
    (CaFullSlot prod ⋆ CaFullArrayAt st' tmp tsj ⋆ Pack st' ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullSlot prod) (fun _ h => caFullAt_to_caFullSlot h)
    (by framecalc using hm : (CaFullAt st prod pe ⋆ _) m)
  have h2 := sep_mono (P' := CaFullArrayAt st' tmp tsj)
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h1 : (CaFullArrayAt st tmp tsj ⋆ _) m)
  have h3 := sep_mono (P' := Pack st') (fun _ h => hPackMono st st' hExt _ h)
    (by framecalc using h2 : (Pack st ⋆ _) m)
  framecalc using h3

theorem ca_mat_mul_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec) :
    ∀ xs m Q X, caMatMulFullSpec xs m Q X → Func.wp Γ ca_mat_mul.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, r, k, c, esA, esB, R, hst, har, hwfA, hwfB, hscA, hscB, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨eR, eA, eB, Pack, hr, hk, hc, hlenA, hlenB, hmPack, hPackMono, hPackToSlot, hPackReads⟩ :=
    caMatMul_unpack_raw (by framecalc using hm : (_ ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  obtain ⟨_, hldRr, hldRc, _, hldAr, hldAk, _, hldBk, hldBc, _, _⟩ :=
    hPackReads st (CaCtxFullAt L ctx st ar cs ⋆ R) m hmPack
  have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
  have hrNat : (BitVec.ofNat 64 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hkNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcNat : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_mat_mul, ca_mat_mul_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 r, hldAr, BitVec.ofNat 64 k, hldAk, BitVec.ofNat 64 c, hldBc,
    BitVec.ofNat 64 k, hldBk, ?_⟩
  fbranch hbad1 _h1; · exact absurd rfl hbad1
  refine ⟨BitVec.ofNat 64 r, hldRr, ?_⟩
  fbranch hbad2 _h2; · exact absurd rfl hbad2
  refine ⟨BitVec.ofNat 64 c, hldRc, ?_⟩
  fbranch hbad3 _h3; · exact absurd rfl hbad3
  have hZeroRC : r = 0 ∨ c = 0 → Q (1#64, ()) m := fun hZ => by
    have hrc0 : r * c = 0 := by rcases hZ with rfl | rfl <;> simp
    have hSl := hPackToSlot st (CaCtxFullAt L ctx st ar cs ⋆ R) m hmPack
    have hF := sep_mono (P' := CaMatFullAt st resPtr r c [])
      (fun _ h => caMatFullSlot_zero_to_full hrc0 h)
      (by framecalc using hSl : (CaMatFullSlot resPtr r c ⋆ _) m)
    exact (hQ 1#64 st ar cs [] m (Or.inr rfl) (CaStep.refl cs hst har)).1 rfl hrc0.symm
      (fun _ h => nomatch h) (fun _ _ i j hi hj => by rcases hZ with rfl | rfl <;> omega)
      (by unfold caMatMulRest at hF; framecalc using hF)
  fbranch hr0 hrNz
  · exact hZeroRC (Or.inl (by have := congrArg BitVec.toNat hr0; rwa [hrNat] at this))
  fbranch hc0 hcNz
  · exact hZeroRC (Or.inr (by have := congrArg BitVec.toNat hc0; rwa [hcNat] at this))
  have hrPos : 0 < r := Nat.pos_of_ne_zero (fun h => hrNz (by subst h; rfl))
  have hcPos : 0 < c := Nat.pos_of_ne_zero (fun h => hcNz (by subst h; rfl))
  have hrcPos : 0 < r * c := Nat.mul_pos hrPos hcPos
  have hCtx0 : (CaCtxFullAt L ctx st ar cs ⋆ (Pack st ⋆ R)) m := by framecalc using hmPack
  refine ⟨L.polyPtr, caCtxFullAt_load_poly hCtx0, L.arenaPtr, caCtxFullAt_load_arena hCtx0, ?_⟩
  rw [bv64_mul_nat hr hc, show BitVec.ofNat 64 (r * c) * 144 =
    BitVec.ofNat 64 (144 * (r * c)) from bv64_mul_144_eq _]
  have halTmp : ((if (BitVec.ofNat 64 (144 * (r * c))).toNat = 0 then 8
      else (BitVec.ofNat 64 (144 * (r * c))).toNat) + 7) / 8 * 8 = 144 * (r * c) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have hFailP : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ Pack st' ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
        (by framecalc using hm')
      have hSl := hPackToSlot st' (CaCtxFullAt L ctx st' arF cs' ⋆ R) m' (by framecalc using hmF)
      exact (hQ 0#64 st' arF cs' [] m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl
        (by unfold caMatMulRest at hSl; framecalc using hSl)
  refine wp_ca_arena_alloc_opt (al := 144 * (r * c)) hAlloc har rfl
    (BitVec.ofNat 64 (144 * (r * c))) rfl halTmp hCtx0 (fun tmp ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun acc ar2 m2 har2 hExt2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun prod ar3 m3 har3 hExt3 hm3 => ?_)
  have hExt03 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3)
  fbranch htmp0 htmpNz
  · exact hFailP st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (by framecalc using hm3)
  fbranch hacc0 haccNz
  · exact hFailP st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (by framecalc using hm3)
  fbranch hprod0 hprodNz
  · exact hFailP st ar3 cs _ m3 (CaStep.of_arena hst har3 hExt03) (by framecalc using hm3)
  simp only [show tmp ≠ 0#64 from htmpNz, show acc ≠ 0#64 from haccNz,
    show prod ≠ 0#64 from hprodNz, ↓reduceIte] at hm3
  have hm3Sl : (CaCtxFullAt L ctx st ar3 cs ⋆ region tmp (144 * (r * c)) ⋆
      CaFullSlot acc ⋆ CaFullSlot prod ⋆ Pack st ⋆ R) m3 := by
    have h1 := sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm3 : (region acc 144 ⋆ _) m3)
    have h2 := sep_mono (P' := CaFullSlot prod) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using h1 : (region prod 144 ⋆ _) m3)
    framecalc using h2
  -- Outer loop `i = 0 .. r`, middle loop `j = 0 .. c`, inner loop `t = 0 .. k`
  let dotWant : Nat → Nat → Nat → CComplex := fun i j t =>
    caCSum (fun s =>
      CComplex.cMul ((caDen cs.toRef (esA.getD (i * k + s) (.rat 0))).getD (0, 0))
                    ((caDen cs.toRef (esB.getD (s * c + j) (.rat 0))).getD (0, 0))) t
  let InvO : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
    fun ⟨i, sti, ari, csi, ts⟩ =>
      i ≤ r ∧ ts.length = i * c ∧ CaStep st sti ar ari cs csi ∧
      (∀ e ∈ ts, CaElemWf csi e ∧ caFieldScale csi (caElemFieldIdx e) = 1) ∧
      ((∀ e ∈ esA, ∃ v, caDen cs.toRef e = some v) →
       (∀ e ∈ esB, ∃ v, caDen cs.toRef e = some v) →
       ∀ ii jj, ii < i → jj < c →
         caDen csi.toRef (ts.getD (ii * c + jj) (.rat 0)) = some (dotWant ii jj k))
  let MemO : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
    fun ⟨i, sti, ari, csi, ts⟩ =>
      CaCtxFullAt L ctx sti ari csi ⋆ CaFullArrayAt sti tmp ts ⋆
      region (tmp + BitVec.ofNat 64 (144 * (i * c))) (144 * (r * c - i * c)) ⋆
      CaFullSlot acc ⋆ CaFullSlot prod ⋆ Pack sti ⋆ R
  refine wp_while_record
    (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => r - s.1) InvO MemO emp
    (fun Ji hJi => by
      wp_unfold
      refine hJi (0, st, ar3, cs, []) m3
        ⟨Nat.zero_le _, by simp, CaStep.of_arena hst har3 hExt03,
         (fun _ h => nomatch h), fun _ _ _ _ hii => nomatch hii⟩ ?_
      dsimp only [MemO]; simp only [CaFullArrayAt, Nat.zero_mul, Nat.mul_zero, Nat.sub_zero,
        BitVec.add_zero]; framecalc using hm3Sl)
    (fun Ji ⟨i, sti, ari, csi, ts⟩ mlI ⟨hiLe, htsLen, hStepI, hwfTs, hDenTs⟩ hmlI ihI => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtR : i < r := by rw [hiNat, hrNat] at hiLt; exact hiLt
    let InvJ : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
      fun ⟨j, stj, arj, csj, tsj⟩ =>
        j ≤ c ∧ tsj.length = i * c + j ∧ CaStep st stj ar arj cs csj ∧
        (∀ e ∈ tsj, CaElemWf csj e ∧ caFieldScale csj (caElemFieldIdx e) = 1) ∧
        ((∀ e ∈ esA, ∃ v, caDen cs.toRef e = some v) →
         (∀ e ∈ esB, ∃ v, caDen cs.toRef e = some v) →
         ∀ ii jj, (ii < i ∧ jj < c ∨ ii = i ∧ jj < j) →
           caDen csj.toRef (tsj.getD (ii * c + jj) (.rat 0)) = some (dotWant ii jj k))
    let MemJ : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
      fun ⟨j, stj, arj, csj, tsj⟩ =>
        CaCtxFullAt L ctx stj arj csj ⋆ CaFullArrayAt stj tmp tsj ⋆
        region (tmp + BitVec.ofNat 64 (144 * (i * c + j))) (144 * (r * c - (i * c + j))) ⋆
        CaFullSlot acc ⋆ CaFullSlot prod ⋆ Pack stj ⋆ R
    refine wp_while_record
      (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => c - s.1) InvJ MemJ emp
      (fun Jj hJj => by
        wp_unfold
        refine hJj (0, sti, ari, csi, ts) mlI
          ⟨Nat.zero_le _, by omega, hStepI, hwfTs, fun hDA hDB ii jj h => by
            rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩
            · exact hDenTs hDA hDB ii jj h1 h2
            · omega⟩ ?_
        dsimp only [MemJ]; dsimp only [MemO] at hmlI
        simp only [Nat.add_zero]; framecalc using hmlI)
      (fun Jj ⟨j, stj, arj, csj, tsj⟩ mlJ ⟨hjLe, htsjLen, hStepJ, hwfTsj, hDenTsj⟩ hmlJ ihJ => ?_)
    have hjNat : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcsjWf : csj.Wf L := (caCtxFullAt_unpack
      (by dsimp only [MemJ] at hmlJ; framecalc using hmlJ :
        (CaCtxFullAt L ctx stj arj csj ⋆ _) mlJ)).1
    simp only [Blocks.get]; wp_unfold; fbranch hjLt hjGe
    · have hjLtC : j < c := by rw [hjNat, hcNat] at hjLt; exact hjLt
      have hijLt : i * c + j < r * c := by
        calc i * c + j < i * c + c := by omega
          _ = (i + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ r * c := Nat.mul_le_mul_right c (by omega)
      -- `ca_zero(ctx, acc)`
      dsimp only [MemJ] at hmlJ
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stj, arj, csj, _, hStepJ.1, hStepJ.2.2.1, by framecalc using hmlJ,
        fun arZ mZ harZ hExtZ hmZ => ?_⟩
      dsimp only
      -- Inner loop `t = 0 .. k`
      let InvT : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
        fun ⟨t, stt, art, cst, accE⟩ =>
          t ≤ k ∧ CaStep st stt ar art cs cst ∧ csj.Extends cst ∧ stj.Extends stt ∧
          CaElemWf cst accE ∧ caFieldScale cst (caElemFieldIdx accE) = 1 ∧
          ((∀ e ∈ esA, ∃ v, caDen cs.toRef e = some v) →
           (∀ e ∈ esB, ∃ v, caDen cs.toRef e = some v) →
           caDen cst.toRef accE = some (dotWant i j t))
      let MemT : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Mem 64 → Prop :=
        fun ⟨_, stt, art, cst, accE⟩ =>
          CaCtxFullAt L ctx stt art cst ⋆ CaFullArrayAt stt tmp tsj ⋆
          region (tmp + BitVec.ofNat 64 (144 * (i * c + j))) (144 * (r * c - (i * c + j))) ⋆
          CaFullAt stt acc accE ⋆ CaFullSlot prod ⋆ Pack stt ⋆ R
      refine wp_while_record
        (α := Nat × PoolState × ArenaState × CaCtxState × CaElemRef)
        (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => k - s.1) InvT MemT emp
        (fun Jt hJt => by
          wp_unfold
          exact hJt (0, stj, arZ, csj, .rat 0) mZ
            ⟨Nat.zero_le _, CaStep.trans hStepJ (CaStep.of_arena hStepJ.1 harZ hExtZ),
             CaCtxState.Extends.refl csj, PoolState.Extends.refl stj,
             trivial, caFieldScale_zero hcsjWf,
             fun _ _ => by simp [caDen, CReal.ofRat_zero, dotWant, caCSum]⟩
            (by dsimp only [MemT]; framecalc using hmZ))
        (fun Jt ⟨t, stt, art, cst, accE⟩ mlT
          ⟨htLe, hStepT, hcsjT, hstjT, hwfAcc, hscAcc, hDenAcc⟩ hmlT ihT => ?_)
      have htNat : (BitVec.ofNat 64 t).toNat = t := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hcstWf : cst.Wf L := (caCtxFullAt_unpack
        (by dsimp only [MemT] at hmlT; framecalc using hmlT :
          (CaCtxFullAt L ctx stt art cst ⋆ _) mlT)).1
      simp only [Blocks.get]; wp_unfold; fbranch htLt htGe
      · have htLtK : t < k := by rw [htNat, hkNat] at htLt; exact htLt
        have haIdx : i * k + t < r * k := by
          calc i * k + t < i * k + k := by omega
            _ = (i + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ r * k := Nat.mul_le_mul_right k (by omega)
        have hbIdx : t * c + j < k * c := by
          calc t * c + j < t * c + c := by omega
            _ = (t + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ k * c := Nat.mul_le_mul_right c (by omega)
        dsimp only [MemT] at hmlT
        obtain ⟨_, _, _, hldA, _, _, hldB, _, _, hRdA, hRdB⟩ := hPackReads stt
          (CaCtxFullAt L ctx stt art cst ⋆ CaFullArrayAt stt tmp tsj ⋆
           region (tmp + BitVec.ofNat 64 (144 * (i * c + j))) (144 * (r * c - (i * c + j))) ⋆
           CaFullAt stt acc accE ⋆ CaFullSlot prod ⋆ R) mlT (by framecalc using hmlT)
        have hwfAe := caElemWf_mono_ctx hStepT.2.2.2.2.1
          (hwfA _ (List.getElem_mem (l := esA) (n := i * k + t) (by omega)))
        have hwfBe := caElemWf_mono_ctx hStepT.2.2.2.2.1
          (hwfB _ (List.getElem_mem (l := esB) (n := t * c + j) (by omega)))
        have hscAe : caFieldScale cst (caElemFieldIdx (esA[i * k + t]'(by omega))) = 1 := by
          rw [caFieldScale_elem_mono hcsWf hStepT.2.2.2.2.1
            (hwfA _ (List.getElem_mem (l := esA) (n := i * k + t) (by omega)))]
          exact hscA _ (List.getElem_mem (l := esA) (n := i * k + t) (by omega))
        have hscBe : caFieldScale cst (caElemFieldIdx (esB[t * c + j]'(by omega))) = 1 := by
          rw [caFieldScale_elem_mono hcsWf hStepT.2.2.2.2.1
            (hwfB _ (List.getElem_mem (l := esB) (n := t * c + j) (by omega)))]
          exact hscB _ (List.getElem_mem (l := esB) (n := t * c + j) (by omega))
        obtain ⟨spA, fiA, qnA, hldSpA, hldFiA, hldQnA, hZeroA⟩ :=
          caReads_zero_check hcstWf hwfAe (hRdA (i * k + t) (by omega))
        obtain ⟨spB, fiB, qnB, hldSpB, hldFiB, hldQnB, hZeroB⟩ :=
          caReads_zero_check hcstWf hwfBe (hRdB (t * c + j) (by omega))
        refine ⟨eA, hldA, eB, hldB, ?_⟩
        rw [bv64_mul_add_nat (by omega) hk (by omega),
          bv64_mul_add_nat (by omega) hc (by omega),
          show BitVec.ofNat 64 (i * k + t) * 144 =
            BitVec.ofNat 64 (144 * (i * k + t)) from bv64_mul_144_eq _,
          show BitVec.ofNat 64 (t * c + j) * 144 =
            BitVec.ofNat 64 (144 * (t * c + j)) from bv64_mul_144_eq _]
        -- Join 1: `a_zero`
        refine wp_join_state1 (α := BitVec 64) (proj := id)
          (fun az m' => m' = mlT ∧ (az = 0#64 ∨ az = 1#64) ∧
            (az = 1#64 → (caDen cst.toRef (esA[i * k + t]'(by omega))).getD (0, 0) = (0, 0)))
          (fun _ az m' ⟨hm', _, haz0⟩ => ?_)
          (fun Jaz hJaz => by
            wp_unfold; refine ⟨spA, hldSpA, ?_⟩
            fbranch hsp0 hspNz
            · refine ⟨fiA, hldFiA, ?_⟩
              fbranch hfi0 hfiNz
              · refine ⟨qnA, hldQnA, ?_⟩
                fbranch hqn1 hqnNe
                · exact hJaz 1#64 mlT ⟨rfl, Or.inr rfl, fun _ => hZeroA hsp0 hfi0 hqn1⟩
                · exact hJaz 0#64 mlT ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
              · exact hJaz 0#64 mlT ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
            · exact hJaz 0#64 mlT ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩)
        subst m'; simp only [Blocks.get]
        -- Join 2: `b_zero`
        refine wp_join_state1 (α := BitVec 64) (proj := id)
          (fun bz m' => m' = mlT ∧ (bz = 0#64 ∨ bz = 1#64) ∧
            (bz = 1#64 → (caDen cst.toRef (esB[t * c + j]'(by omega))).getD (0, 0) = (0, 0)))
          (fun _ bz m' ⟨hm', _, hbz0⟩ => ?_)
          (fun Jbz hJbz => by
            wp_unfold; refine ⟨spB, hldSpB, ?_⟩
            fbranch hsp0 hspNz
            · refine ⟨fiB, hldFiB, ?_⟩
              fbranch hfi0 hfiNz
              · refine ⟨qnB, hldQnB, ?_⟩
                fbranch hqn1 hqnNe
                · exact hJbz 1#64 mlT ⟨rfl, Or.inr rfl, fun _ => hZeroB hsp0 hfi0 hqn1⟩
                · exact hJbz 0#64 mlT ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
              · exact hJbz 0#64 mlT ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩
            · exact hJbz 0#64 mlT ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩)
        subst m'; simp only [Blocks.get]
        -- Join 3: `if (a_zero == 0 && b_zero == 0)`
        refine wp_join0 (fun m1 => ∃ st1 ar1 cs1 acc1,
            InvT (t + 1, st1, ar1, cs1, acc1) ∧ (MemT (t + 1, st1, ar1, cs1, acc1) ⋆ emp) m1)
          (fun _ m1 ⟨st1, ar1, cs1, acc1, hInv1, hMem1⟩ => by
            simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
            exact ihT (t + 1, st1, ar1, cs1, acc1) m1 (by omega) hInv1 hMem1)
          (fun Jskip hJskip => ?_)
        have hSkipZero : (az = 1#64 ∨ bz = 1#64) → Jskip () mlT := fun h0 => by
          refine hJskip mlT ⟨stt, art, cst, accE,
            ⟨by omega, hStepT, hcsjT, hstjT, hwfAcc, hscAcc, fun hDA hDB => ?_⟩,
            by dsimp only [MemT]; framecalc using hmlT⟩
          rw [hDenAcc hDA hDB]; congr 1
          exact caMatMul_skip_zero_eq hcsWf hStepT.2.2.2.2.1 (by omega) (by omega) hDA hDB
            (h0.imp haz0 hbz0)
        wp_unfold; fbranch hazEq0 hazNe0
        · fbranch hbzEq0 hbzNe0
          · -- `ca_mul(ctx, prod, ae, be)` then `ca_add(ctx, acc, acc, prod)`
            have hMulPre : (CaCtxFullAt L ctx stt art cst ⋆
                CaBinPre L stt cst prod (eA + BitVec.ofNat 64 (144 * (i * k + t)))
                  (eB + BitVec.ofNat 64 (144 * (t * c + j)))
                  (esA[i * k + t]'(by omega)) (esB[t * c + j]'(by omega))
                  (CaFullArrayAt stt tmp tsj ⋆
                   region (tmp + BitVec.ofNat 64 (144 * (i * c + j)))
                     (144 * (r * c - (i * c + j))) ⋆
                   CaFullAt stt acc accE ⋆ Pack stt ⋆ R)) mlT := by
              obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
                (by framecalc using hmlT :
                  (CaCtxFullAt L ctx stt art cst ⋆ (CaFullSlot prod ⋆ _)) mlT)
              exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
                caFullSlot_caReads_to_binPre_disj (L := L) (st := stt) (cs := cst)
                  (by framecalc using hB)
                  (fun mR hR => (hPackReads stt (CaFullArrayAt stt tmp tsj ⋆
                    region (tmp + BitVec.ofNat 64 (144 * (i * c + j)))
                      (144 * (r * c - (i * c + j))) ⋆
                    CaFullAt stt acc accE ⋆ R) mR (by framecalc using hR)).2.2.2.2.2.2.2.2.2.1
                    (i * k + t) (by omega))
                  (fun mR hR => (hPackReads stt (CaFullArrayAt stt tmp tsj ⋆
                    region (tmp + BitVec.ofNat 64 (144 * (i * c + j)))
                      (144 * (r * c - (i * c + j))) ⋆
                    CaFullAt stt acc accE ⋆ R) mR (by framecalc using hR)).2.2.2.2.2.2.2.2.2.2
                    (t * c + j) (by omega))⟩
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stt, art, cst, esA[i * k + t]'(by omega), esB[t * c + j]'(by omega), _,
              hStepT.1, hStepT.2.2.1, hwfAe, hwfBe, hMulPre,
                fun rcM stM arM csM pe mM hrcM hStepM => ?_⟩
            dsimp only; refine ⟨fun h1M hwfPe hscPe hDenPe _ hmM => ?_, fun h0M hmM => ?_⟩
            · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
              have hscPe' := hscPe hscAe hscBe
              have hmM' := caMatMul_mono_mul (Pack := Pack) (m := mM) hStepM.2.1 hPackMono
                (by framecalc using hmM)
              have hAddPre := caMatMul_binPre_self (m := mM)
                (F := CaFullArrayAt stM tmp tsj ⋆
                  region (tmp + BitVec.ofNat 64 (144 * (i * c + j)))
                    (144 * (r * c - (i * c + j))) ⋆ Pack stM ⋆ R)
                (by framecalc using hmM')
              have hwfAccM := caElemWf_mono_ctx hStepM.2.2.2.2.1 hwfAcc
              have hscAccM : caFieldScale csM (caElemFieldIdx accE) = 1 := by
                rw [caFieldScale_elem_mono hcstWf hStepM.2.2.2.2.1 hwfAcc]; exact hscAcc
              refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stM, arM, csM, accE, pe, _, hStepM.1, hStepM.2.2.1, hwfAccM, hwfPe,
                hAddPre, fun rcA stA arA csA acc1 mA hrcA hStepA => ?_⟩
              dsimp only; refine ⟨fun h1A hwfA1 hscA1 hDenA1 _ hmA => ?_, fun h0A hmA => ?_⟩
              · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
                have hStepMA := CaStep.trans hStepM hStepA
                have hmA' : (MemT (t + 1, stA, arA, csA, acc1) ⋆ emp) mA := by
                  have h3 := caMatMul_mono_add (Pack := Pack) (m := mA) hStepA.2.1 hPackMono
                    (by framecalc using hmA)
                  dsimp only [MemT]; framecalc using h3
                refine hJskip mA ⟨stA, arA, csA, acc1,
                  ⟨by omega, CaStep.trans hStepT hStepMA,
                   CaCtxState.Extends.trans hcsjT hStepMA.2.2.2.2.1,
                   PoolState.Extends.trans hstjT hStepMA.2.1, hwfA1, hscA1 hscAccM hscPe',
                   fun hDA hDB => ?_⟩, hmA'⟩
                obtain ⟨va, hva⟩ := hDA _ (List.getElem_mem (l := esA) (n := i * k + t) (by omega))
                obtain ⟨vb, hvb⟩ := hDB _ (List.getElem_mem (l := esB) (n := t * c + j) (by omega))
                have hpe := (hDenPe (caFieldCompatible_of_scale_one hscAe hscBe)).1 _ _
                  (caDen_mono_ctx hcsWf hStepT.2.2.2.2.1 hva)
                  (caDen_mono_ctx hcsWf hStepT.2.2.2.2.1 hvb)
                rw [hDenA1 (caFieldCompatible_of_scale_one hscAccM hscPe') _ _
                  (caDen_mono_ctx hcstWf hStepM.2.2.2.2.1 (hDenAcc hDA hDB)) hpe trivial]
                simp only [dotWant, caCSum, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : i * k + t < esA.length),
                  List.getElem?_eq_getElem (by omega : t * c + j < esB.length),
                  Option.getD_some, hva, hvb]
              · subst h0A; fbranch _hokA hbadA
                · wp_unfold
                  have h1 := sep_mono (P' := Pack stA) (fun _ h => hPackMono stM stA hStepA.2.1 _ h)
                    (by framecalc using hmA : (Pack stM ⋆ _) mA)
                  exact hFailP stA arA csA _ mA (CaStep.trans hStepT (CaStep.trans hStepM hStepA))
                    (by framecalc using h1)
                · exact absurd rfl hbadA
            · subst h0M; fbranch _hokM hbadM
              · wp_unfold
                have h1 := sep_mono (P' := Pack stM) (fun _ h => hPackMono stt stM hStepM.2.1 _ h)
                  (by framecalc using hmM : (Pack stt ⋆ _) mM)
                exact hFailP stM arM csM _ mM (CaStep.trans hStepT hStepM) (by framecalc using h1)
              · exact absurd rfl hbadM
          · exact hSkipZero
              (Or.inr
                (by rcases ‹bz = 0#64 ∨ bz = 1#64› with rfl | rfl; exact absurd rfl hbzNe0; rfl))
        · exact hSkipZero
            (Or.inl
              (by rcases ‹az = 0#64 ∨ az = 1#64› with rfl | rfl; exact absurd rfl hazNe0; rfl))
      · -- Inner loop done (`t = k`): `ca_init(&tmp[i*c+j]); ca_set(ctx, &tmp[i*c+j], acc)`
        have htEq : t = k := by rw [htNat, hkNat] at htGe; omega
        subst t; dsimp only [MemT] at hmlT
        rw [bv64_mul_add_nat (by omega) hc (by omega),
          show BitVec.ofNat 64 (i * c + j) * 144 =
            BitVec.ofNat 64 (144 * (i * c + j)) from bv64_mul_144_eq _]
        rw [show 144 * (r * c - (i * c + j)) = 144 + 144 * (r * c - (i * c + j + 1)) by omega,
          region_split (by omega), bv64_mul_144_succ] at hmlT
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨stt, _, hStepT.1, by unfold CaHdrSlot; framecalc using hmlT, fun mI hmI => ?_⟩
        dsimp only; wp_unfold
        rw [bv64_mul_add_nat (by omega) hc (by omega),
          show BitVec.ofNat 64 (i * c + j) * 144 =
            BitVec.ofNat 64 (144 * (i * c + j)) from bv64_mul_144_eq _]
        have hmISl := sep_mono (P' := CaFullSlot (tmp + BitVec.ofNat 64 (144 * (i * c + j))))
          (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
          (by framecalc using hmI :
            (CaInitAt stt (tmp + BitVec.ofNat 64 (144 * (i * c + j))) ⋆ _) mI)
        have hSetPre := caMatMul_unaryPre_set (m := mI)
          (F := CaFullArrayAt stt tmp tsj ⋆
            region (tmp + BitVec.ofNat 64 (144 * (i * c + j + 1)))
              (144 * (r * c - (i * c + j + 1))) ⋆ CaFullSlot prod ⋆ Pack stt ⋆ R)
          (by framecalc using hmISl)
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stt, art, cst, accE, _, hStepT.1, hStepT.2.2.1, hwfAcc, hSetPre,
          fun rcS arS mS hrcS harS hExtS => ?_⟩
        dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
        · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
          wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          have hmS' : (MemJ (j + 1, stt, arS, cst, tsj ++ [accE]) ⋆ emp) mS := by
            have h1 := sep_mono (P' := CaFullSlot acc) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hmS : (CaFullAt stt acc accE ⋆ _) mS)
            dsimp only [MemJ]
            rw [show i * c + (j + 1) = (i * c + j) + 1 by omega, caFullArrayAt_append_eq, htsjLen]
            simp only [CaFullArrayAt]; framecalc using h1
          refine ihJ (j + 1, stt, arS, cst, tsj ++ [accE]) mS (by omega)
            ⟨by omega, by simp [htsjLen]; omega,
             CaStep.trans hStepT (CaStep.of_arena hStepT.1 harS hExtS),
             fun e he => ?_, fun hDA hDB ii jj hij => ?_⟩ hmS'
          · rcases List.mem_append.mp he with he0 | he1
            · have h0 := hwfTsj e he0
              exact ⟨caElemWf_mono_ctx hcsjT h0.1, by
                rw [caFieldScale_elem_mono hcsjWf hcsjT h0.1]; exact h0.2⟩
            · simp at he1; subst he1; exact ⟨hwfAcc, hscAcc⟩
          · exact caMatMul_append_den (want := fun ii jj => dotWant ii jj k)
              hcsjWf hcsjT htsjLen (hDenAcc hDA hDB) (hDenTsj hDA hDB) hij
        · subst h0S; fbranch _hokS hbadS
          · wp_unfold
            exact hFailP stt arS cst _ mS
              (CaStep.trans hStepT (CaStep.of_arena hStepT.1 harS hExtS))
              (by framecalc using hmS)
          · exact absurd rfl hbadS
    · have hjEq : j = c := by rw [hjNat, hcNat] at hjGe; omega
      subst j; rw [bv64_ofNat_add_one (by omega)]
      refine ihI (i + 1, stj, arj, csj, tsj) mlJ (by omega)
        ⟨by omega, by rw [htsjLen, Nat.add_mul, Nat.one_mul], hStepJ, hwfTsj,
         fun hDA hDB ii jj hii hjj => hDenTsj hDA hDB ii jj (by
           by_cases hlt : ii < i
           · exact Or.inl ⟨hlt, hjj⟩
           · exact Or.inr ⟨by omega, hjj⟩)⟩ ?_
      dsimp only [MemO]; dsimp only [MemJ] at hmlJ
      rw [show (i + 1) * c = i * c + c by rw [Nat.add_mul, Nat.one_mul]]; framecalc using hmlJ
  · have hiEq : i = r := by rw [hiNat, hrNat] at hiGe; omega
    subst i; dsimp only [MemO] at hmlI
    simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hmlI
    have hSl := hPackToSlot sti (CaCtxFullAt L ctx sti ari csi ⋆ CaFullArrayAt sti tmp ts ⋆
      CaFullSlot acc ⋆ CaFullSlot prod ⋆ R) mlI (by framecalc using hmlI)
    refine caMatMul_copy_tail (m := mlI) Γ hSet hr hc htsLen hStepI hwfTs hDenTs
      (by framecalc using hSl)
      (fun rc st' ar' cs' esOut m' hrc hSt' => by
        have hq := hQ rc st' ar' cs' esOut m' hrc hSt'
        exact
          ⟨fun h1 hl hw hd hm' =>
            hq.1 h1 hl hw hd (by unfold caMatMulRest at hm'; framecalc using hm'),
          fun h0 hm' => hq.2 h0 (by unfold caMatMulRest at hm'; framecalc using hm')⟩)

#assert_std3 ca_mat_mul_wp

end

end LeanQbe.T.Examples.Flint.Proofs
