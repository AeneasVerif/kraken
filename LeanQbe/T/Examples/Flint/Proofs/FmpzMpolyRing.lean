/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly`: Addition & Subtraction WP Proofs (`23`, `24`, `25`)

Weakest-precondition proofs (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `23` `fmpz_mpoly_addsub` — aliasing-safe 2-pointer lex-descending merge `A ± B`.
* `24` `fmpz_mpoly_add` — dual-mode (disjoint ∨ aliasing-safe `BinCap`) `A + B`.
* `25` `fmpz_mpoly_sub` — dual-mode (disjoint ∨ aliasing-safe `BinCap`) `A - B`.
Also exports reusable `BinCap` read-only & frame-release helpers for `mul` and `divexact`.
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
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable `BinCap` Read-Only, Copy, Compare & Arena-Release Helpers -/

theorem arena_release_withDom_single {arena : BitVec 64} {ar arF : ArenaState}
    {P : Mem 64 → Prop} {dTmp dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) (fun k => dTmp k ∨ dDead k))
    (hm : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆ WithDom P dTmp ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 : (WithDom P dTmp ⋆ (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆ R)) m :=
    by
    framecalc using hm
  have h2 : (MemDom dTmp ⋆ (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆ R)) m :=
    sep_mono (fun _ hw => hw.2) h1
  have hM := memDom_merge (by framecalc using h2 :
    (MemDom dTmp ⋆ MemDom dDead ⋆ (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ R)) m)
  have hcov : ∀ k, ((dTmp k ∨ dDead k) ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
    intro k; have hc := hConsF k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc; simp only [false_or] at hc;
    exact hc
  exact arena_release_frame (ar0 := ar) (arF := arF) hwfF hExtF.1 hExtF.2.1 hExtF.2.2.1 hcov
    (by framecalc using hM)

theorem arena_release_empty_frame {arena : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena ar.clearRetired ⋆ MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hm0 : (FlintArenaAt arena ar ⋆ R) m := by
    unfold FlintArenaAt at hm ⊢; dsimp only [ArenaState.clearRetired] at hm
    rw [memDom_empty] at hm; framecalc using hm
  unfold FlintArenaAt at hm0 ⊢
  obtain ⟨hst, hm1⟩ := store_cell64 (m := m) (BitVec.ofNat 64 ar.top)
    (by framecalc using hm0 : (cell64 (arena + 8#64) (BitVec.ofNat 64 ar.top) ⋆ _) m)
  exact ⟨hst, by framecalc using hm1⟩

theorem fmpzMpolyBinCapPre_read_a {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    mpolyIsCanonical A ∧ mpolyExpsU32 A.terms ∧ A.nvars < 2 ^ 64 ∧ A.terms.length < 2 ^ 56 ∧
    loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) ∧
    loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) ∧
    ∃ (cA eA : BitVec 64) (hsA : List (BitVec 64)) (hlenA : hsA.length = A.terms.length),
      BigIntListDenotes st hsA (A.terms.map (·.coeff)) ∧
      loadVal m i64 aPtr = some cA ∧ loadVal m i64 (aPtr + 8#64) = some eA ∧
      ∀ (i : BitVec 64) (hi : i.toNat < A.terms.length),
        loadVal m i64 (cA + i * 8#64) = some (hsA[i.toNat]'(by omega)) := by
  have hAtA : ∃ allocA' dA' F, (WithDom (FmpzMpolyAtCap st aPtr A allocA') dA' ⋆ F) m := by
    rcases fmpzMpolyBinCapPre_view_ab hm with ⟨_, _, al, d, F, h, _⟩ | ⟨_, al, _, d, _, F, h, _⟩
    · exact ⟨al, d, F ⋆ R, by framecalc using h⟩
    · exact ⟨al, d, WithDom (FmpzMpolyAtCap st bPtr B _) _ ⋆ F ⋆ R, by framecalc using h⟩
  obtain ⟨allocA', dA', F, hA⟩ := hAtA
  have hcanA : mpolyIsCanonical A := by
    rcases sep_iff.mp hA with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cA, eA, hsA, cTailA, eTailA, _, hu32A, hnvALt, hlenA, halA, hltA, _, _, hdenA, _,
        hflat⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hA)
  refine ⟨hcanA, hu32A, hnvALt, by omega,
    loadVal_cell64 (by framecalc using hflat), loadVal_cell64 (by framecalc using hflat),
    cA, eA, hsA, hlenA, hdenA,
    loadVal_cell64 (by framecalc using hflat), loadVal_cell64 (by framecalc using hflat),
    fun i hi => ?_⟩
  have h := array64_load_idx_mp (m := m) (a := cA) (xs := hsA ++ cTailA) (i := i)
    (by rw [List.length_append, hlenA]; omega) (by framecalc using hflat)
  rwa [List.getElem_append_left (by omega)] at h

theorem fmpzMpolyBinCapPre_read_b {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    mpolyIsCanonical B ∧ mpolyExpsU32 B.terms ∧ B.nvars < 2 ^ 64 ∧ B.terms.length < 2 ^ 56 ∧
    loadVal m i64 (bPtr + 16#64) = some (BitVec.ofNat 64 B.terms.length) ∧
    loadVal m i64 (bPtr + 32#64) = some (BitVec.ofNat 64 B.nvars) ∧
    ∃ (cB eB : BitVec 64) (hsB : List (BitVec 64)) (hlenB : hsB.length = B.terms.length),
      BigIntListDenotes st hsB (B.terms.map (·.coeff)) ∧
      loadVal m i64 bPtr = some cB ∧ loadVal m i64 (bPtr + 8#64) = some eB ∧
      ∀ (j : BitVec 64) (hj : j.toNat < B.terms.length),
        loadVal m i64 (cB + j * 8#64) = some (hsB[j.toNat]'(by omega)) := by
  have hAtB : ∃ allocB' dB' F, (WithDom (FmpzMpolyAtCap st bPtr B allocB') dB' ⋆ F) m := by
    rcases fmpzMpolyBinCapPre_view_ab hm with ⟨hab, hAB, al, d, F, h, _⟩ | ⟨_, _, al, _, d, F, h, _⟩
    · rw [hab, hAB] at h; exact ⟨al, d, F ⋆ R, by framecalc using h⟩
    · exact ⟨al, d, WithDom (FmpzMpolyAtCap st aPtr A _) _ ⋆ F ⋆ R, by framecalc using h⟩
  obtain ⟨allocB', dB', F, hB⟩ := hAtB
  have hcanB : mpolyIsCanonical B := by
    rcases sep_iff.mp hB with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
  obtain ⟨cB, eB, hsB, cTailB, eTailB, _, hu32B, hnvBLt, hlenB, halB, hltB, _, _, hdenB, _,
        hflat⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2) hB)
  refine ⟨hcanB, hu32B, hnvBLt, by omega,
    loadVal_cell64 (by framecalc using hflat), loadVal_cell64 (by framecalc using hflat),
    cB, eB, hsB, hlenB, hdenB,
    loadVal_cell64 (by framecalc using hflat), loadVal_cell64 (by framecalc using hflat),
    fun j hj => ?_⟩
  have h := array64_load_idx_mp (m := m) (a := cB) (xs := hsB ++ cTailB) (i := j)
    (by rw [List.length_append, hlenB]; omega) (by framecalc using hflat)
  rwa [List.getElem_append_left (by omega)] at h

theorem fmpzMpolyBinCapPre_focus_expCmp {st : PoolState} {resPtr aPtr bPtr eA eB : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {ia ib : BitVec 64} {Q : Post [i64]} {X : XPost}
    (hnvEq : A.nvars = B.nvars) (hnvPos : 0 < A.nvars)
    (hia : ia.toNat < A.terms.length) (hib : ib.toNat < B.terms.length)
    (heALd : loadVal m i64 (aPtr + 8#64) = some eA)
    (heBLd : loadVal m i64 (bPtr + 8#64) = some eB)
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m)
    (hQ : Q (ordToBv64 (mpolyExpCmp (A.terms[ia.toNat]'hia).exp (B.terms[ib.toNat]'hib).exp),
          ()) m) :
    mpolyExpCmpFullSpec
      (eA + ia * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       eB + ib * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       BitVec.ofNat 64 A.nvars, ()) m Q X := by
  rcases fmpzMpolyBinCapPre_view_ab hm with ⟨hab, hAB, alA, dA', F, hA, _⟩ |
      ⟨_, alA, alB, dA', dB', F, hABm, _⟩
  · subst hab; subst hAB
    have hA' : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ (F ⋆ R)) m := by framecalc using hA
    have hcanA : mpolyIsCanonical A := by
      rcases sep_iff.mp hA' with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨cA', eA', hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, _, hetA,
        hesBytesLt, _, _, hflat⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hA')
    have heAEq : eA = eA' :=
      Option.some.inj (heALd.symm.trans (loadVal_cell64 (by framecalc using hflat)))
    have heBEq : eB = eA' :=
      Option.some.inj (heBLd.symm.trans (loadVal_cell64 (by framecalc using hflat)))
    rw [heAEq, heBEq]
    have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
    have heLen : (mpolyEncodeExps A.terms ++ eTailA).length = alA * A.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA, ← hlenA, ← Nat.add_mul, halA]
    have hsumA : ia.toNat * A.nvars + A.nvars = (ia.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hsumB : ib.toNat * A.nvars + A.nvars = (ib.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hbA : (ia.toNat + 1) * A.nvars ≤ alA * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
    have hbB : (ib.toNat + 1) * A.nvars ≤ alA * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
    have hptrA : eA' + ia * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eA' + BitVec.ofNat 64 (4 * (ia.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ia.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
    have hptrB : eA' + ib * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eA' + BitVec.ofNat 64 (4 * (ib.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ib.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
    have hdecA : (((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars).map
        BitVec.toNat = (A.terms[ia.toNat]'hia).exp := by
      rw [mpolyEncodeExps_row hlenEA ia.toNat hia];
      exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hia))
    have hdecB : (((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars).map
        BitVec.toNat = (A.terms[ib.toNat]'hib).exp := by
      rw [mpolyEncodeExps_row hlenEA ib.toNat hib];
      exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hib))
    by_cases hEq : ia.toNat = ib.toNat
    · right
      have hFoc := array32_slice_focus (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
        (off := ia.toNat * A.nvars) (len := A.nvars) (by rw [heLen]; omega)
      have hmF := hflat; rw [hFoc] at hmF
      rw [hptrA, hptrB, hEq]
      refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _,
        rfl, by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
        by framecalc using hmF, ?_⟩
      have hEqE : (A.terms[ia.toNat]'hia).exp = (A.terms[ib.toNat]'hib).exp := by congr 2
      rw [hEqE, mpolyExpCmp_refl] at hQ; exact hQ
    · left
      rw [hptrA, hptrB]
      by_cases hlt : ia.toNat < ib.toNat
      · have hoffLe : ia.toNat * A.nvars + A.nvars ≤ ib.toNat * A.nvars := by
          rw [hsumA]; exact Nat.mul_le_mul_right A.nvars hlt
        have hFoc2 := array32_slice_focus2 (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
          (off1 := ia.toNat * A.nvars) (off2 := ib.toNat * A.nvars) (len := A.nvars)
          hoffLe (by rw [heLen]; omega)
        have hmF := hflat; rw [hFoc2] at hmF
        refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars,
          ((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _,
          by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
          by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
          by framecalc using hmF, by rw [hdecA, hdecB]; exact hQ⟩
      · have hgt : ib.toNat < ia.toNat := by omega
        have hoffLe : ib.toNat * A.nvars + A.nvars ≤ ia.toNat * A.nvars := by
          rw [hsumB]; exact Nat.mul_le_mul_right A.nvars hgt
        have hFoc2 := array32_slice_focus2 (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
          (off1 := ib.toNat * A.nvars) (off2 := ia.toNat * A.nvars) (len := A.nvars)
          hoffLe (by rw [heLen]; omega)
        have hmF := hflat; rw [hFoc2] at hmF
        refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars,
          ((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _,
          by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
          by rw [List.length_take_of_le (by rw [List.length_drop, heLen]; omega), hnvNat],
          by framecalc using hmF, by rw [hdecA, hdecB]; exact hQ⟩
  · left
    have hA' : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆
        (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ F ⋆ R)) m := by framecalc using hABm
    obtain ⟨cA', eA', hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, _, hetA,
        hesABytesLt, _, _, hflatA⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hA')
    have hB' : (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆
        (cell64 aPtr cA' ⋆ cell64 (aPtr + 8#64) eA' ⋆
         cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 alA) ⋆
         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         array64 cA' (hsA ++ cTailA) ⋆ array (t := i32) eA' (mpolyEncodeExps A.terms ++ eTailA) ⋆
         F ⋆ R)) m := by framecalc using hflatA
    obtain ⟨cB', eB', hsB, cTailB, eTailB, hlenEB, hu32B, hnvBLt, hlenB, halB, _, hetB,
        hesBBytesLt, _, _, hflatAll⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2) hB')
    have heAEq : eA = eA' :=
      Option.some.inj (heALd.symm.trans (loadVal_cell64 (by framecalc using hflatAll)))
    have heBEq : eB = eB' :=
      Option.some.inj (heBLd.symm.trans (loadVal_cell64 (by framecalc using hflatAll)))
    subst heAEq; subst heBEq
    have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
    have heALen : (mpolyEncodeExps A.terms ++ eTailA).length = alA * A.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA, ← hlenA, ← Nat.add_mul, halA]
    have heBLen : (mpolyEncodeExps B.terms ++ eTailB).length = alB * A.nvars := by
      rw [hnvEq, List.length_append, mpolyEncodeExps_length hlenEB, hetB, ← hlenB, ← Nat.add_mul,
          halB]
    have hsumA : ia.toNat * A.nvars + A.nvars = (ia.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hsumB : ib.toNat * A.nvars + A.nvars = (ib.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hbA : (ia.toNat + 1) * A.nvars ≤ alA * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
    have hbB : (ib.toNat + 1) * A.nvars ≤ alB * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
    have hptrA : eA + ia * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eA + BitVec.ofNat 64 (4 * (ia.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ia.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
    have hptrB : eB + ib * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
        eB + BitVec.ofNat 64 (4 * (ib.toNat * A.nvars)) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
        BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by rw [← hnvEq] at hesBBytesLt; omega : ib.toNat * A.nvars < 2 ^ 64),
        Nat.mul_comm]
    have hFocA := array32_slice_focus (a := eA) (xs := mpolyEncodeExps A.terms ++ eTailA)
      (off := ia.toNat * A.nvars) (len := A.nvars) (by rw [heALen]; omega)
    have hFocB := array32_slice_focus (a := eB) (xs := mpolyEncodeExps B.terms ++ eTailB)
      (off := ib.toNat * A.nvars) (len := A.nvars) (by rw [heBLen]; omega)
    have hmF := hflatAll; rw [hFocA, hFocB] at hmF
    have hdecA : (((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars).map
        BitVec.toNat = (A.terms[ia.toNat]'hia).exp := by
      rw [mpolyEncodeExps_row hlenEA ia.toNat hia];
      exact bv32_map_ofNat_toNat (hu32A _ (List.getElem_mem hia))
    have hdecB : (((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars).map
        BitVec.toNat = (B.terms[ib.toNat]'hib).exp := by
      rw [hnvEq, mpolyEncodeExps_row hlenEB ib.toNat hib];
      exact bv32_map_ofNat_toNat (hu32B _ (List.getElem_mem hib))
    rw [hptrA, hptrB]
    refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars,
      ((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars, _,
      by rw [List.length_take_of_le (by rw [List.length_drop, heALen]; omega), hnvNat],
      by rw [List.length_take_of_le (by rw [List.length_drop, heBLen]; omega), hnvNat],
      by framecalc using hmF, by rw [hdecA, hdecB]; exact hQ⟩

theorem fmpzMpolyBinCapPre_focus_expCopy_a {st : PoolState} {resPtr aPtr bPtr eA eT : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB capT : Nat} {dRes dA dB : BitVec 64 → Prop}
    {esT : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {out ia : BitVec 64}
    {Q : Post []} {X : XPost}
    (hnvPos : 0 < A.nvars) (hout : out.toNat < capT) (hia : ia.toNat < A.terms.length)
    (hesTLen : esT.length = capT * A.nvars) (hesTBytesLt : 4 * esT.length < 2 ^ 64)
    (heALd : loadVal m i64 (aPtr + 8#64) = some eA)
    (hm : (array (t := i32) eT esT ⋆
      FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m)
    (hCont : ∀ m',
      let row := (A.terms[ia.toNat]'hia).exp.map (BitVec.ofNat 32)
      let esT' := esT.take (out.toNat * A.nvars) ++ row ++ esT.drop (out.toNat * A.nvars + A.nvars)
      (array (t := i32) eT esT' ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' →
      Q () m') :
    mpolyExpCopyDisjSpec
      (eT + out * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       eA + ia * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       BitVec.ofNat 64 A.nvars, ()) m Q X := by
  have hView : ∃ alA dA' F,
      (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ array (t := i32) eT esT ⋆ F) m ∧
      ∀ m' esT', (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ array (t := i32) eT esT' ⋆ F) m' →
        (array (t := i32) eT esT' ⋆
         FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' := by
    have hm1 : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
        (array (t := i32) eT esT ⋆ R)) m := by framecalc using hm
    rcases fmpzMpolyBinCapPre_view_ab hm1 with ⟨_, _, alA, dA', F, hA, hRep⟩ |
        ⟨_, alA, alB, dA', dB', F, hAB, hRep⟩
    · refine ⟨alA, dA', F ⋆ R, by framecalc using hA, fun m' esT' hm' => ?_⟩
      have h := hRep m' (array (t := i32) eT esT' ⋆ R) (by framecalc using hm')
      framecalc using h
    · refine ⟨alA, dA', WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ F ⋆ R,
        by framecalc using hAB, fun m' esT' hm' => ?_⟩
      have h := hRep m' (array (t := i32) eT esT' ⋆ R) (by framecalc using hm')
      framecalc using h
  obtain ⟨alA, dA', F, hmA, hRepBin⟩ := hView
  have hmA' : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ (array (t := i32) eT esT ⋆ F)) m := by
    framecalc using hmA
  have hcanA : mpolyIsCanonical A := by
    rcases sep_iff.mp hmA' with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cA', eA', hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, hltA, hetA,
      hesABytesLt, hdenA, hDA', hflat⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hmA')
  have heAEq : eA = eA' :=
    Option.some.inj (heALd.symm.trans (loadVal_cell64 (by framecalc using hflat)))
  subst heAEq
  have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have heALen : (mpolyEncodeExps A.terms ++ eTailA).length = alA * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA, ← hlenA, ← Nat.add_mul, halA]
  have hsumO : out.toNat * A.nvars + A.nvars = (out.toNat + 1) * A.nvars := by
    rw [Nat.add_mul, Nat.one_mul]
  have hsumI : ia.toNat * A.nvars + A.nvars = (ia.toNat + 1) * A.nvars := by
    rw [Nat.add_mul, Nat.one_mul]
  have hbO : (out.toNat + 1) * A.nvars ≤ capT * A.nvars := Nat.mul_le_mul_right A.nvars hout
  have hbI : (ia.toNat + 1) * A.nvars ≤ alA * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
  have hptrO : eT + out * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
      eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : out.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
  have hptrI : eA + ia * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
      eA + BitVec.ofNat 64 (4 * (ia.toNat * A.nvars)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ia.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
  have hFocT := array32_slice_focus (a := eT) (xs := esT) (off := out.toNat * A.nvars)
    (len := A.nvars) (by rw [hesTLen]; omega)
  have hFocA := array32_slice_focus (a := eA) (xs := mpolyEncodeExps A.terms ++ eTailA)
    (off := ia.toNat * A.nvars) (len := A.nvars) (by rw [heALen]; omega)
  have hrowA : ((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars =
      (A.terms[ia.toNat]'hia).exp.map (BitVec.ofNat 32) :=
    mpolyEncodeExps_row hlenEA ia.toNat hia
  have hmF := hflat; rw [hFocT, hFocA] at hmF
  rw [hptrO, hptrI]
  refine ⟨(esT.drop (out.toNat * A.nvars)).take A.nvars,
    ((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars, _,
    by rw [List.length_take_of_le (by rw [List.length_drop, hesTLen]; omega), hnvNat],
    by rw [List.length_take_of_le (by rw [List.length_drop, heALen]; omega), hnvNat],
    by framecalc using hmF, ?_⟩
  intro m' hm'
  let row := (A.terms[ia.toNat]'hia).exp.map (BitVec.ofNat 32)
  have hRepT := array32_slice_repack (a := eT) (xs := esT) (ys := row)
    (off := out.toNat * A.nvars) (len := A.nvars) (by rw [hesTLen]; omega)
    (by simp [row, hlenEA _ (List.getElem_mem hia)])
  have hm1 : ((array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars))) row ⋆
      (array (t := i32) eT (esT.take (out.toNat * A.nvars)) ⋆
       array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars + A.nvars)))
         (esT.drop (out.toNat * A.nvars + A.nvars)))) ⋆
      ((array (t := i32) (eA + BitVec.ofNat 64 (4 * (ia.toNat * A.nvars)))
          (((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars) ⋆
        (array (t := i32) eA ((mpolyEncodeExps A.terms ++ eTailA).take (ia.toNat * A.nvars)) ⋆
         array (t := i32) (eA + BitVec.ofNat 64 (4 * (ia.toNat * A.nvars + A.nvars)))
           ((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars + A.nvars)))) ⋆
       (cell64 aPtr cA' ⋆ cell64 (aPtr + 8#64) eA ⋆
        cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
        cell64 (aPtr + 24#64) (BitVec.ofNat 64 alA) ⋆
        cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
        array64 cA' (hsA ++ cTailA) ⋆ F))) m' := by
          dsimp only [row]; rw [← hrowA]; framecalc using hm'
  rw [hRepT, ← hFocA] at hm1
  have hpackA : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆
      (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ row ++
        esT.drop (out.toNat * A.nvars + A.nvars)) ⋆ F)) m' :=
    fmpzMpolyAtCap_withDom_pack (p := aPtr) (cPtr := cA') (ePtr := eA)
      (hs := hsA) (cTail := cTailA) (eTail := eTailA)
      hcanA hu32A hnvALt hlenA halA hltA hetA hdenA hDA' (by framecalc using hm1)
  exact hCont m' (hRepBin m' _ (by framecalc using hpackA))

theorem fmpzMpolyBinCapPre_focus_expCopy_b {st : PoolState} {resPtr aPtr bPtr eB eT : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB capT : Nat} {dRes dA dB : BitVec 64 → Prop}
    {esT : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} {out ib : BitVec 64}
    {Q : Post []} {X : XPost}
    (hnvEq : A.nvars = B.nvars) (hnvPos : 0 < A.nvars) (hout : out.toNat < capT)
    (hib : ib.toNat < B.terms.length)
    (hesTLen : esT.length = capT * A.nvars) (hesTBytesLt : 4 * esT.length < 2 ^ 64)
    (heBLd : loadVal m i64 (bPtr + 8#64) = some eB)
    (hm : (array (t := i32) eT esT ⋆
      FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m)
    (hCont : ∀ m',
      let row := (B.terms[ib.toNat]'hib).exp.map (BitVec.ofNat 32)
      let esT' := esT.take (out.toNat * A.nvars) ++ row ++ esT.drop (out.toNat * A.nvars + A.nvars)
      (array (t := i32) eT esT' ⋆
       FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' →
      Q () m') :
    mpolyExpCopyDisjSpec
      (eT + out * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       eB + ib * BitVec.ofNat 64 A.nvars * (4 : BitVec 64),
       BitVec.ofNat 64 A.nvars, ()) m Q X := by
  have hView : ∃ alB dB' F,
      (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ array (t := i32) eT esT ⋆ F) m ∧
      ∀ m' esT', (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ array (t := i32) eT esT' ⋆ F) m' →
        (array (t := i32) eT esT' ⋆
         FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' := by
    have hm1 : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
        (array (t := i32) eT esT ⋆ R)) m := by framecalc using hm
    rcases fmpzMpolyBinCapPre_view_ab hm1 with ⟨hab, hAB, alA, dA', F, hA, hRep⟩ |
        ⟨_, alA, alB, dA', dB', F, hAB, hRep⟩
    · rw [hab, hAB] at hA
      refine ⟨alA, dA', F ⋆ R, by framecalc using hA, fun m' esT' hm' => ?_⟩
      rw [← hab, ← hAB] at hm'
      have h := hRep m' (array (t := i32) eT esT' ⋆ R) (by framecalc using hm')
      framecalc using h
    · refine ⟨alB, dB', WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ F ⋆ R,
        by framecalc using hAB, fun m' esT' hm' => ?_⟩
      have h := hRep m' (array (t := i32) eT esT' ⋆ R) (by framecalc using hm')
      framecalc using h
  obtain ⟨alB, dB', F, hmB, hRepBin⟩ := hView
  have hmB' : (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ (array (t := i32) eT esT ⋆ F)) m := by
    framecalc using hmB
  have hcanB : mpolyIsCanonical B := by
    rcases sep_iff.mp hmB' with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
  obtain ⟨cB', eB', hsB, cTailB, eTailB, hlenEB, hu32B, hnvBLt, hlenB, halB, hltB, hetB,
      hesBBytesLt, hdenB, hDB', hflat⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2) hmB')
  have heBEq : eB = eB' :=
    Option.some.inj (heBLd.symm.trans (loadVal_cell64 (by framecalc using hflat)))
  subst heBEq
  have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hnvEq ▸ hnvBLt)]
  have heBLen : (mpolyEncodeExps B.terms ++ eTailB).length = alB * A.nvars := by
    rw [hnvEq, List.length_append, mpolyEncodeExps_length hlenEB, hetB, ← hlenB, ← Nat.add_mul,
        halB]
  have hsumO : out.toNat * A.nvars + A.nvars = (out.toNat + 1) * A.nvars := by
    rw [Nat.add_mul, Nat.one_mul]
  have hsumI : ib.toNat * A.nvars + A.nvars = (ib.toNat + 1) * A.nvars := by
    rw [Nat.add_mul, Nat.one_mul]
  have hbO : (out.toNat + 1) * A.nvars ≤ capT * A.nvars := Nat.mul_le_mul_right A.nvars hout
  have hbI : (ib.toNat + 1) * A.nvars ≤ alB * A.nvars := Nat.mul_le_mul_right A.nvars (by omega)
  have hptrO : eT + out * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
      eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : out.toNat * A.nvars < 2 ^ 64), Nat.mul_comm]
  have hptrI : eB + ib * BitVec.ofNat 64 A.nvars * (4 : BitVec 64) =
      eB + BitVec.ofNat 64 (4 * (ib.toNat * A.nvars)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat, show (4 : BitVec 64).toNat = 4 from rfl,
      BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [← hnvEq] at hesBBytesLt; omega : ib.toNat * A.nvars < 2 ^ 64),
      Nat.mul_comm]
  have hFocT := array32_slice_focus (a := eT) (xs := esT) (off := out.toNat * A.nvars)
    (len := A.nvars) (by rw [hesTLen]; omega)
  have hFocB := array32_slice_focus (a := eB) (xs := mpolyEncodeExps B.terms ++ eTailB)
    (off := ib.toNat * A.nvars) (len := A.nvars) (by rw [heBLen]; omega)
  have hrowB : ((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars =
      (B.terms[ib.toNat]'hib).exp.map (BitVec.ofNat 32) := by
    rw [hnvEq]; exact mpolyEncodeExps_row hlenEB ib.toNat hib
  have hmF := hflat; rw [hFocT, hFocB] at hmF
  rw [hptrO, hptrI]
  refine ⟨(esT.drop (out.toNat * A.nvars)).take A.nvars,
    ((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars, _,
    by rw [List.length_take_of_le (by rw [List.length_drop, hesTLen]; omega), hnvNat],
    by rw [List.length_take_of_le (by rw [List.length_drop, heBLen]; omega), hnvNat],
    by framecalc using hmF, ?_⟩
  intro m' hm'
  let row := (B.terms[ib.toNat]'hib).exp.map (BitVec.ofNat 32)
  have hRepT := array32_slice_repack (a := eT) (xs := esT) (ys := row)
    (off := out.toNat * A.nvars) (len := A.nvars) (by rw [hesTLen]; omega)
    (by simp [row, hlenEB _ (List.getElem_mem hib), hnvEq])
  have hm1 : ((array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars))) row ⋆
      (array (t := i32) eT (esT.take (out.toNat * A.nvars)) ⋆
       array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * A.nvars + A.nvars)))
         (esT.drop (out.toNat * A.nvars + A.nvars)))) ⋆
      ((array (t := i32) (eB + BitVec.ofNat 64 (4 * (ib.toNat * A.nvars)))
          (((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars) ⋆
        (array (t := i32) eB ((mpolyEncodeExps B.terms ++ eTailB).take (ib.toNat * A.nvars)) ⋆
         array (t := i32) (eB + BitVec.ofNat 64 (4 * (ib.toNat * A.nvars + A.nvars)))
           ((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars + A.nvars)))) ⋆
       (cell64 bPtr cB' ⋆ cell64 (bPtr + 8#64) eB ⋆
        cell64 (bPtr + 16#64) (BitVec.ofNat 64 B.terms.length) ⋆
        cell64 (bPtr + 24#64) (BitVec.ofNat 64 alB) ⋆
        cell64 (bPtr + 32#64) (BitVec.ofNat 64 B.nvars) ⋆
        array64 cB' (hsB ++ cTailB) ⋆ F))) m' := by
          dsimp only [row]; rw [← hrowB]; framecalc using hm'
  rw [hRepT, ← hFocB] at hm1
  have hpackB : (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆
      (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ row ++
        esT.drop (out.toNat * A.nvars + A.nvars)) ⋆ F)) m' :=
    fmpzMpolyAtCap_withDom_pack (p := bPtr) (cPtr := cB') (ePtr := eB)
      (hs := hsB) (cTail := cTailB) (eTail := eTailB)
      hcanB hu32B hnvBLt hlenB halB hltB hetB hdenB hDB' (by framecalc using hm1)
  exact hCont m' (hRepBin m' _ (by framecalc using hpackB))

/-! ## 2. Pure 2-Pointer Merge Invariant for `addsub` -/

private def addsubSgn (isSub : BitVec 64) : Int := if isSub = 0#64 then 1 else -1

private theorem addsub_coeff_eq (isSub : BitVec 64) (A B : FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (if isSub = 0#64 then mpolyAdd A B else mpolySub A B) e =
      mpolyTermsCoeffAt A.terms e + addsubSgn isSub * mpolyTermsCoeffAt B.terms e := by
  by_cases hs : isSub = 0#64
  · simp only [hs, ↓reduceIte, addsubSgn, Int.one_mul]; exact mpolyCoeffAt_add A B e
  · simp only [hs, ↓reduceIte, addsubSgn]
    rw [mpolyCoeffAt_sub A B e]; unfold mpolyCoeffAt; omega

private def MpolyAddSubInv (st : PoolState) (A B : FmpzMpoly) (isSub : BitVec 64)
    (cap : Nat) (ia ib out : Nat) (outTs : List MpolyTerm)
    (cs : List (BitVec 64)) (es : List (BitVec 32)) : Prop :=
  ia ≤ A.terms.length ∧ ib ≤ B.terms.length ∧ out ≤ ia + ib ∧
  ∃ houtLen : outTs.length = out,
  cs.length = cap ∧ es.length = cap * A.nvars ∧
  mpolyIsCanonical ⟨A.nvars, outTs⟩ ∧ mpolyExpsU32 outTs ∧
  BigIntListDenotes st (cs.take out) (outTs.map (·.coeff)) ∧
  es.take (out * A.nvars) = mpolyEncodeExps outTs ∧
  (∀ ho : 0 < out,
    (∀ hia : ia < A.terms.length,
      mpolyExpCmp (outTs[out - 1]'(by omega)).exp (A.terms[ia]'hia).exp = .gt) ∧
    (∀ hib : ib < B.terms.length,
      mpolyExpCmp (outTs[out - 1]'(by omega)).exp (B.terms[ib]'hib).exp = .gt)) ∧
  (∀ e, mpolyTermsCoeffAt outTs e + mpolyTermsCoeffAt (A.terms.drop ia) e +
        addsubSgn isSub * mpolyTermsCoeffAt (B.terms.drop ib) e =
        mpolyTermsCoeffAt A.terms e + addsubSgn isSub * mpolyTermsCoeffAt B.terms e)

private theorem mpolyAddSub_inv_init {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap : Nat} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hcs : cs.length = cap) (hes : es.length = cap * A.nvars) :
    MpolyAddSubInv st A B isSub cap 0 0 0 [] cs es :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl 0, rfl, hcs, hes,
   ⟨(fun _ h => by cases h), trivial⟩, (fun _ h => by cases h),
   trivial, by simp [mpolyEncodeExps], fun ho => by omega,
   fun e => by simp [mpolyTermsCoeffAt_nil]⟩

private theorem mpolyAddSub_inv_mono {st st' : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {outTs : List MpolyTerm} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hExt : st.Extends st') (h : MpolyAddSubInv st A B isSub cap ia ib out outTs cs es) :
    MpolyAddSubInv st' A B isSub cap ia ib out outTs cs es := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, BigIntListDenotes.mono hExt h9, h10, h11, h12⟩

private theorem mpolyAddSub_step_take_a {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {ch : BitVec 64} {outTs : List MpolyTerm}
    {cs : List (BitVec 64)} {es es' : List (BitVec 32)}
    (hcanA : mpolyIsCanonical A) (hu32A : mpolyExpsU32 A.terms)
    (hcap : A.terms.length + B.terms.length ≤ cap)
    (hia : ia < A.terms.length) (hdch : BigInt.Denotes st ch (A.terms[ia]'hia).coeff)
    (hgtB : ∀ hib : ib < B.terms.length,
      mpolyExpCmp (A.terms[ia]'hia).exp (B.terms[ib]'hib).exp = .gt)
    (hes'Len : es'.length = cap * A.nvars)
    (hes'Pref : es'.take ((out + 1) * A.nvars) = mpolyEncodeExps (outTs ++ [A.terms[ia]'hia]))
    (hinv : MpolyAddSubInv st A B isSub cap ia ib out outTs cs es) :
    MpolyAddSubInv st A B isSub cap (ia + 1) ib (out + 1)
      (outTs ++ [A.terms[ia]'hia]) (cs.set out ch) es' := by
  rcases hinv with ⟨hiaLe, hibLe, houtLe, houtLen, hcsLen, _, hcanO, hu32O, hdenO, _, hgtO, hcf⟩
  let ta := A.terms[ia]'hia
  have htaMem : ta ∈ A.terms := List.getElem_mem hia
  have hdropA : A.terms.drop ia = ta :: A.terms.drop (ia + 1) := List.drop_eq_getElem_cons hia
  refine ⟨by omega, hibLe, by omega, by simp [houtLen], by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term hcanO (hcanA.1 ta htaMem).1 (hcanA.1 ta htaMem).2 (fun hne => by
      have ho : 0 < out := by rw [← houtLen]; exact list_length_pos_of_ne_nil hne
      simpa [houtLen] using (hgtO ho).1 hia),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32A ta htaMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen]; omega), List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · have h1 : ((outTs ++ [ta])[out]'(by simp [houtLen])).exp = ta.exp := by
        rw [List.getElem_append_right (by omega)]; simp [houtLen]
      simp only [Nat.add_sub_cancel]; rw [h1]
      exact mpolyTermsSorted_getElem_lt hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1
    · have h1 : ((outTs ++ [ta])[out]'(by simp [houtLen])).exp = ta.exp := by
        rw [List.getElem_append_right (by omega)]; simp [houtLen]
      simp only [Nat.add_sub_cancel]; rw [h1]; exact hgtB hib1
  · intro e; have hc := hcf e; rw [hdropA, mpolyTermsCoeffAt_cons] at hc
    rw [mpolyTermsCoeffAt_append_singleton]; dsimp only [ta] at hc ⊢; omega

private theorem mpolyAddSub_step_take_b {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {ch : BitVec 64} {outTs : List MpolyTerm}
    {cs : List (BitVec 64)} {es es' : List (BitVec 32)}
    (hnvEq : A.nvars = B.nvars) (hcanB : mpolyIsCanonical B) (hu32B : mpolyExpsU32 B.terms)
    (hcap : A.terms.length + B.terms.length ≤ cap)
    (hib : ib < B.terms.length)
    (hdch : BigInt.Denotes st ch (addsubSgn isSub * (B.terms[ib]'hib).coeff))
    (hgtA : ∀ hia : ia < A.terms.length,
      mpolyExpCmp (B.terms[ib]'hib).exp (A.terms[ia]'hia).exp = .gt)
    (hes'Len : es'.length = cap * A.nvars)
    (hes'Pref : es'.take ((out + 1) * A.nvars) =
      mpolyEncodeExps (outTs ++ [⟨addsubSgn isSub * (B.terms[ib]'hib).coeff,
            (B.terms[ib]'hib).exp⟩]))
    (hinv : MpolyAddSubInv st A B isSub cap ia ib out outTs cs es) :
    MpolyAddSubInv st A B isSub cap ia (ib + 1) (out + 1)
      (outTs ++ [⟨addsubSgn isSub * (B.terms[ib]'hib).coeff, (B.terms[ib]'hib).exp⟩])
      (cs.set out ch) es' := by
  rcases hinv with ⟨hiaLe, hibLe, houtLe, houtLen, hcsLen, _, hcanO, hu32O, hdenO, _, hgtO, hcf⟩
  let tb := B.terms[ib]'hib
  let tb' : MpolyTerm := ⟨addsubSgn isSub * tb.coeff, tb.exp⟩
  have htbMem : tb ∈ B.terms := List.getElem_mem hib
  have htb'Nz : tb'.coeff ≠ 0 := by
    have hbNz := (hcanB.1 tb htbMem).1
    dsimp only [tb', addsubSgn]; split <;> omega
  have hdropB : B.terms.drop ib = tb :: B.terms.drop (ib + 1) := List.drop_eq_getElem_cons hib
  refine ⟨hiaLe, by omega, by omega, by simp [houtLen], by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term hcanO htb'Nz ((hcanB.1 tb htbMem).2.trans hnvEq.symm) (fun hne =>
      by
      have ho : 0 < out := by rw [← houtLen]; exact list_length_pos_of_ne_nil hne
      simpa [houtLen, tb'] using (hgtO ho).2 hib),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32B tb htbMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen]; omega), List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · have h1 : ((outTs ++ [tb'])[out]'(by simp [houtLen])).exp = tb.exp := by
        rw [List.getElem_append_right (by omega)]; simp [houtLen, tb']
      simp only [Nat.add_sub_cancel]; rw [h1]; exact hgtA hia1
    · have h1 : ((outTs ++ [tb'])[out]'(by simp [houtLen])).exp = tb.exp := by
        rw [List.getElem_append_right (by omega)]; simp [houtLen, tb']
      simp only [Nat.add_sub_cancel]; rw [h1]
      exact mpolyTermsSorted_getElem_lt hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1
  · intro e; have hc := hcf e; rw [hdropB, mpolyTermsCoeffAt_cons, Int.mul_add] at hc
    rw [mpolyTermsCoeffAt_append_singleton]; dsimp only [tb', tb] at hc ⊢
    by_cases he : (B.terms[ib]'hib).exp = e
    · simp only [he, ↓reduceIte] at hc ⊢
      dsimp only [addsubSgn] at hc ⊢
      by_cases hs : isSub = 0#64 <;> simp only [hs, ↓reduceIte] at hc ⊢ <;> omega
    · simp only [he, ↓reduceIte, Int.mul_zero] at hc ⊢; omega

private theorem mpolyAddSub_step_eq_zero {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {outTs : List MpolyTerm} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hia : ia < A.terms.length) (hib : ib < B.terms.length)
    (hexp : (A.terms[ia]'hia).exp = (B.terms[ib]'hib).exp)
    (hsum0 : (A.terms[ia]'hia).coeff + addsubSgn isSub * (B.terms[ib]'hib).coeff = 0)
    (hinv : MpolyAddSubInv st A B isSub cap ia ib out outTs cs es) :
    MpolyAddSubInv st A B isSub cap (ia + 1) (ib + 1) out outTs cs es := by
  rcases hinv with ⟨hiaLe, hibLe, houtLe, houtLen, hcsLen, hesLen, hcanO, hu32O, hdenO, hpE, hgtO,
        hcf⟩
  have hdropA : A.terms.drop ia = (A.terms[ia]'hia) :: A.terms.drop (ia + 1) :=
    List.drop_eq_getElem_cons hia
  have hdropB : B.terms.drop ib = (B.terms[ib]'hib) :: B.terms.drop (ib + 1) :=
    List.drop_eq_getElem_cons hib
  refine ⟨by omega, by omega, by omega, houtLen, hcsLen, hesLen, hcanO, hu32O, hdenO, hpE, ?_, ?_⟩
  · intro ho; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · exact mpolyExpCmp_gt_trans ((hgtO ho).1 hia)
        (mpolyTermsSorted_getElem_lt hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1)
    · exact mpolyExpCmp_gt_trans ((hgtO ho).2 hib)
        (mpolyTermsSorted_getElem_lt hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1)
  · intro e; have hc := hcf e
    rw [hdropA, hdropB, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons, Int.mul_add, hexp] at hc
    by_cases he : (B.terms[ib]'hib).exp = e
    · simp only [he, ↓reduceIte] at hc; omega
    · simp only [he, ↓reduceIte, Int.mul_zero] at hc; omega

private theorem mpolyAddSub_step_eq_nz {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap ia ib out : Nat} {ch : BitVec 64} {outTs : List MpolyTerm}
    {cs : List (BitVec 64)} {es es' : List (BitVec 32)}
    (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B) (hu32A : mpolyExpsU32 A.terms)
    (hcap : A.terms.length + B.terms.length ≤ cap)
    (hia : ia < A.terms.length) (hib : ib < B.terms.length)
    (hexp : (A.terms[ia]'hia).exp = (B.terms[ib]'hib).exp)
    (hdch : BigInt.Denotes st ch ((A.terms[ia]'hia).coeff +
          addsubSgn isSub * (B.terms[ib]'hib).coeff))
    (hsumNz : (A.terms[ia]'hia).coeff + addsubSgn isSub * (B.terms[ib]'hib).coeff ≠ 0)
    (hes'Len : es'.length = cap * A.nvars)
    (hes'Pref : es'.take ((out + 1) * A.nvars) =
      mpolyEncodeExps (outTs ++
            [⟨(A.terms[ia]'hia).coeff + addsubSgn isSub * (B.terms[ib]'hib).coeff,
        (A.terms[ia]'hia).exp⟩]))
    (hinv : MpolyAddSubInv st A B isSub cap ia ib out outTs cs es) :
    MpolyAddSubInv st A B isSub cap (ia + 1) (ib + 1) (out + 1)
      (outTs ++ [⟨(A.terms[ia]'hia).coeff + addsubSgn isSub * (B.terms[ib]'hib).coeff,
        (A.terms[ia]'hia).exp⟩])
      (cs.set out ch) es' := by
  rcases hinv with ⟨hiaLe, hibLe, houtLe, houtLen, hcsLen, _, hcanO, hu32O, hdenO, _, hgtO, hcf⟩
  let ta := A.terms[ia]'hia; let tb := B.terms[ib]'hib
  let tNew : MpolyTerm := ⟨ta.coeff + addsubSgn isSub * tb.coeff, ta.exp⟩
  have htaMem : ta ∈ A.terms := List.getElem_mem hia
  have hdropA : A.terms.drop ia = ta :: A.terms.drop (ia + 1) := List.drop_eq_getElem_cons hia
  have hdropB : B.terms.drop ib = tb :: B.terms.drop (ib + 1) := List.drop_eq_getElem_cons hib
  refine ⟨by omega, by omega, by omega, by simp [houtLen], by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term hcanO hsumNz (hcanA.1 ta htaMem).2 (fun hne => by
      have ho : 0 < out := by rw [← houtLen]; exact list_length_pos_of_ne_nil hne
      simpa [houtLen, tNew] using (hgtO ho).1 hia),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32A ta htaMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen]; omega), List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · have h1 : ((outTs ++ [tNew])[out]'(by simp [houtLen])).exp = ta.exp := by
        rw [List.getElem_append_right (by omega)]; simp [houtLen, tNew]
      simp only [Nat.add_sub_cancel]; rw [h1]
      exact mpolyTermsSorted_getElem_lt hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1
    · have h1 : ((outTs ++ [tNew])[out]'(by simp [houtLen])).exp = tb.exp := by
        rw [List.getElem_append_right (by omega)]; simp [houtLen, tNew]; exact hexp
      simp only [Nat.add_sub_cancel]; rw [h1]
      exact mpolyTermsSorted_getElem_lt hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1
  · intro e; have hc := hcf e
    rw [hdropA, hdropB, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons, Int.mul_add, hexp] at hc
    rw [mpolyTermsCoeffAt_append_singleton]; dsimp only [tNew, ta, tb] at hc ⊢; rw [hexp]
    by_cases he : (B.terms[ib]'hib).exp = e
    · simp only [he, ↓reduceIte] at hc ⊢
      dsimp only [addsubSgn] at hc ⊢
      by_cases hs : isSub = 0#64 <;> simp only [hs, ↓reduceIte] at hc ⊢ <;> omega
    · simp only [he, ↓reduceIte, Int.mul_zero] at hc ⊢; omega

private theorem mpolyAddSub_inv_done {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap out : Nat} {outTs : List MpolyTerm} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hinv : MpolyAddSubInv st A B isSub cap A.terms.length B.terms.length out outTs cs es) :
    ⟨A.nvars, outTs⟩ = (if isSub = 0#64 then mpolyAdd A B else mpolySub A B) := by
  have hcanRes : mpolyIsCanonical (if isSub = 0#64 then mpolyAdd A B else mpolySub A B) := by
    by_cases hs : isSub = 0#64
    · simp only [hs, ↓reduceIte]; exact mpolyAdd_isCanonical (fun t ht => (hcanA.1 t ht).2)
        (fun t ht => (hcanB.1 t ht).2) hnvEq
    · simp only [hs, ↓reduceIte]; exact mpolySub_isCanonical (fun t ht => (hcanA.1 t ht).2)
        (fun t ht => (hcanB.1 t ht).2) hnvEq
  have hnvRes : (if isSub = 0#64 then mpolyAdd A B else mpolySub A B).nvars = A.nvars := by
    by_cases hs : isSub = 0#64 <;> simp [hs, mpolyAdd, mpolySub, mpolyCanon]
  apply mpolyIsCanonical_ext hinv.2.2.2.2.2.2.1 hcanRes hnvRes.symm
  intro e
  rw [addsub_coeff_eq]
  have hc := hinv.2.2.2.2.2.2.2.2.2.2.2 e
  simp only [List.drop_length, mpolyTermsCoeffAt_nil, Int.add_zero, Int.mul_zero] at hc
  exact hc

private theorem ordToBv64_sgt_zero_iff (o : Ordering) :
    (0#64 : BitVec 64).slt (ordToBv64 o) = true ↔ o = .gt := by cases o <;> decide

private theorem ordToBv64_slt_zero_iff (o : Ordering) :
    (ordToBv64 o).slt 0#64 = true ↔ o = .lt := by cases o <;> decide

private theorem mpoly_addsub_exps_append_ok {nv cap out : Nat} {outTs : List MpolyTerm}
    {t : MpolyTerm} {esL : List (BitVec 32)}
    (hout : out < cap) (hesLen : esL.length = cap * nv) (htLen : t.exp.length = nv)
    (hpref : esL.take (out * nv) = mpolyEncodeExps outTs) :
    let row := t.exp.map (BitVec.ofNat 32)
    let esL' := esL.take (out * nv) ++ row ++ esL.drop (out * nv + nv)
    esL'.length = cap * nv ∧ esL'.take ((out + 1) * nv) = mpolyEncodeExps (outTs ++ [t]) := by
  have hsum : out * nv + nv = (out + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hb : (out + 1) * nv ≤ cap * nv := Nat.mul_le_mul_right nv hout
  have hrowL : (t.exp.map (BitVec.ofNat 32)).length = nv := by simp [htLen]
  refine ⟨by rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
      List.length_drop, hesLen, hrowL]; omega, ?_⟩
  rw [← hsum,
      List.take_left' (by rw [List.length_append, List.length_take_of_le (by omega), hrowL]),
    hpref, mpolyEncodeExps_append]
  simp [mpolyEncodeExps]

private theorem mpoly_addsub_exps_nv0_ok {outTs : List MpolyTerm} {t : MpolyTerm}
    {esL : List (BitVec 32)}
    (hO : ∀ u ∈ outTs, u.exp.length = 0) (ht : t.exp.length = 0) :
    esL.take ((outTs.length + 1) * 0) = mpolyEncodeExps (outTs ++ [t]) := by
  simp only [Nat.mul_zero, List.take_zero]
  symm; apply List.eq_nil_of_length_eq_zero
  rw [mpolyEncodeExps_length (nv := 0), Nat.mul_zero]
  intro u hu
  rcases List.mem_append.mp hu with h1 | h2
  · exact hO u h1
  · simp only [List.mem_singleton] at h2; subst h2; exact ht

/-! ## 3. `fmpz_mpoly_addsub` (`23`), `fmpz_mpoly_add` (`24`), `fmpz_mpoly_sub` (`25`) -/

private abbrev ringELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | e => e

private abbrev ringELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | e => e

private abbrev ringECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | e => e

private abbrev ringEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | e => e

private abbrev ringEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | e => e

private abbrev ringEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | e => e

private abbrev ringEGrp0Entry (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ())
  | e => e

private abbrev ringEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ())
  | e => e

private abbrev ringEGrp3Body (J : Cont [i64, i64, i64]) (a b c : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) bodies _ =>
    (bodies (J, ())).get .here (a, b, c, ())
  | e => e

private abbrev ringEGrp3Entry (J : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) _ k => k (J, ())
  | e => e

private abbrev addsubLoopBody
    (ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp : Val i64)
    (Jmain : Cont [i64, i64, i64]) (ia ib out : Val i64) : Expr Val Cont [i64] :=
  fmpz_mpoly_addsub.body Val Cont (ctx, resPtr, aPtr, bPtr, isSub, ())
    |> ringELet0 |> ringELoad64 0#64 |> ringELet0 |> ringELoad64 0#64 |> ringELet0 |> ringEElse
    |> ringELet0 |> ringELoad64 nv |> ringELet0 |> ringELoad64 la |> ringELet0 |> ringELoad64 lb
    |> ringELet0 |> ringEElse |> ringELet0 |> ringEElse
    |> ringELet0 |> ringELet0 |> ringELoad64 arena |> ringELoad64 pool
    |> ringELet0 |> ringELoad64 savedTop
    |> ringECall64 tmp |> ringELet0 |> ringEElse
    |> ringEGrp3Body Jmain ia ib out

private abbrev addsubTailExpr
    (ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp ia ib out : Val i64) :
    Expr Val Cont [i64] :=
  addsubLoopBody ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp
    (fun _ _ => True) ia ib out
    |> ringEGrp0Body (fun _ _ => True)

private abbrev addsubCmpLeExpr
    (ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp ia ib out cmp : Val i64)
    (Jstep1 : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  addsubLoopBody ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp
    (fun _ _ => True) ia ib out
    |> ringEGrp0Entry (fun _ _ => True) |> ringELet0 |> ringEThen |> ringELet0 |> ringEThen
    |> ringEGrp1Body (fun _ _ => True) cmp
    |> ringEGrp3Entry (fun _ _ => True) |> ringELet0 |> ringELet0 |> ringEElse
    |> ringEGrp3Entry Jstep1

private def addsubLoopInv (ctx pool arena resPtr aPtr bPtr tmp cT eT isSub : BitVec 64)
    (st : PoolState) (ar arF : ArenaState) (A B : FmpzMpoly)
    (allocRes allocA allocB cap : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (ia ib out : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (stl : PoolState) (outTs : List MpolyTerm) (csL : List (BitVec 64)) (esL : List (BitVec 32)),
    stl.Wf ∧ st.Extends stl ∧
    MpolyAddSubInv stl A B isSub cap ia.toNat ib.toNat out.toNat outTs csL esL ∧
    (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
     FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
     FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
     cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
     cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
     cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml

private theorem addsub_fail_oom {ctx pool arena resPtr aPtr bPtr tmp cT eT : BitVec 64}
    {stl : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {csL : List (BitVec 64)} {esL : List (BitVec 32)} {R : Mem 64 → Prop} {ml : Mem 64}
    {Q : Post [i64]}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hnvALt : A.nvars < 2 ^ 64) (hcapLt : cap < 2 ^ 56)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hcsLL : csL.length = cap) (hesLL : esL.length = cap * A.nvars)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml)
    (hQ0 : (MpolyCtxPtrs ctx pool arena stl ar ⋆
      FmpzMpolyBinCapFail stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)
        (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk ml i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hbuf : (WithDom (FmpzMpolyBufAt tmp A.nvars 0 csL esL) dTmp ⋆
      (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ BiPool.At pool stl ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R)) ml :=
    fmpzMpolyBufAt_withDom_pack (p := tmp) (cPtr := cT) (ePtr := eT)
      (nv := A.nvars) (n := 0) (cs := csL) (es := esL) (D := dTmp)
      (Nat.zero_le _) (by omega) hnvALt (by rw [hcsLL, hesLL])
      (by intro k; rw [hDT k, hcsLL, hesLL])
      (by rw [hcsLL]; framecalc using hml)
  have hEmpty : (MemDom (fun _ => False) ⋆ WithDom (FmpzMpolyBufAt tmp A.nvars 0 csL esL) dTmp ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ BiPool.At pool stl ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) ml := by
    rw [memDom_empty]; framecalc using hbuf
  obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
    (dTmp := dTmp) (dDead := fun _ => False) (m := ml) hwfF hExtF
    (by intro k; simpa using hConsF k) (by framecalc using hEmpty)
  have hCtx' := mpolyCtxPtrs_pack (by framecalc using hmRel :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
     FlintArenaAt arena ar ⋆ _) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hFail' := fmpzMpolyBinCapPre_to_fail (by framecalc using hCtx' :
    (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _)
      (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hstTop, hQ0 (by framecalc using hFail')⟩

private theorem addsub_finish_tmp {ctx pool arena resPtr aPtr bPtr tmp cT eT isSub out : BitVec 64}
    {stl : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {outTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hnvALt : A.nvars < 2 ^ 64) (hcapLt : cap < 2 ^ 56)
    (hcapLe : A.terms.length + B.terms.length ≤ cap)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hInv : MpolyAddSubInv stl A B isSub cap A.terms.length B.terms.length out.toNat outTs csL esL)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml) :
    let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
    storeOk ml i64 (tmp + 16#64) ∧
    (WithDom (FmpzMpolyAtCap stl tmp Res cap) dTmp ⋆
     FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
     FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆ R)
      (storeMem ml i64 (tmp + 16#64) out) := by
  let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
  have hEqRes : ⟨A.nvars, outTs⟩ = Res := mpolyAddSub_inv_done hnvEq hcanA hcanB hInv
  rcases hInv with ⟨_, _, houtLe, houtLen, hcsLL, hesLL, hcanO, hu32O, hdenO, hpE, _, _⟩
  obtain ⟨hstL, hml1⟩ := store_cell64 (m := ml) out
    (by framecalc using hml : (cell64 (tmp + 16#64) 0#64 ⋆ _) ml)
  have houtBv : out = BitVec.ofNat 64 outTs.length := by
    apply BitVec.eq_of_toNat_eq; rw [houtLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcsSp : csL = csL.take out.toNat ++ csL.drop out.toNat := (List.take_append_drop _ _).symm
  have hesSp : esL = mpolyEncodeExps outTs ++ esL.drop (out.toNat * A.nvars) := by
    rw [← hpE, List.take_append_drop]
  have hpackT : (WithDom (FmpzMpolyAtCap stl tmp Res cap) dTmp ⋆
      (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
       FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆ R))
      (storeMem ml i64 (tmp + 16#64) out) := by
    rw [← hEqRes]
    refine fmpzMpolyAtCap_withDom_pack (p := tmp) (cPtr := cT) (ePtr := eT)
      (hs := csL.take out.toNat) (cTail := csL.drop out.toNat)
      (eTail := esL.drop (out.toNat * A.nvars)) hcanO hu32O hnvALt
      (by rw [List.length_take_of_le (by omega), houtLen])
      (by rw [List.length_take_of_le (by omega), List.length_drop, hcsLL]; omega)
      (by omega)
      (by rw [List.length_drop, List.length_drop, hesLL, hcsLL, Nat.sub_mul])
      hdenO hDT ?_
    rw [← houtBv, ← hcsSp, ← hesSp]; framecalc using hml1
  exact ⟨hstL, by framecalc using hpackT⟩

set_option maxHeartbeats 400000 in
private theorem addsub_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec)
    {ctx pool arena resPtr aPtr bPtr isSub tmp cT eT ia ib out : Val i64}
    {st stl : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {outTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hwfAr : ar.Wf) (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hu32A : mpolyExpsU32 A.terms)
    (hcanB : mpolyIsCanonical B) (hu32B : mpolyExpsU32 B.terms)
    (hnvALt : A.nvars < 2 ^ 64) (hlaLt : A.terms.length < 2 ^ 56)
    (hlbLt : B.terms.length < 2 ^ 56)
    (hcapLt : cap < 2 ^ 56) (hcapLe : A.terms.length + B.terms.length ≤ cap)
    (hesT0BytesLt : 4 * (cap * A.nvars) < 2 ^ 64)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hDone : ia.toNat = A.terms.length ∨ ib.toNat = B.terms.length)
    (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (hInv : MpolyAddSubInv stl A B isSub cap ia.toNat ib.toNat out.toNat outTs csL esL)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' dRes dRes' →
        (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar' ⋆
          FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B
            (if isSub = 0#64 then mpolyAdd A B else mpolySub A B) allocRes' allocA allocB
            dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 → (MpolyCtxPtrs ctx pool arena st' ar' ⋆
          FmpzMpolyBinCapFail st' resPtr aPtr bPtr A B allocRes' allocA allocB
            dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (addsubTailExpr ctx resPtr aPtr bPtr isSub (BitVec.ofNat 64 A.nvars)
      (BitVec.ofNat 64 A.terms.length) (BitVec.ofNat 64 B.terms.length)
      arena pool (BitVec.ofNat 64 ar.top) tmp ia ib out) ml := by
  let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
  let loopInv := addsubLoopInv ctx pool arena resPtr aPtr bPtr tmp cT eT isSub st ar arF A B
    allocRes allocA allocB cap dRes dA dB R
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hFailOom : ∀ (stl' : PoolState) (csL' : List (BitVec 64)) (esL' : List (BitVec 32))
      (ml' : Mem 64), stl'.Wf → st.Extends stl' → csL'.length = cap → esL'.length = cap * A.nvars →
      (BiPool.At pool stl' ⋆ array64 cT csL' ⋆ array (t := i32) eT esL' ⋆
       FmpzMpolyBinCapPre stl' resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
       FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
       cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml' →
      storeOk ml' i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
    fun stl' csL' esL' ml' hwf' hExt' hcs' hes' hml' =>
      addsub_fail_oom hwfF hExtF hConsF hnvALt hcapLt hDT hcs' hes' hml'
        ((hQ 0#64 stl' ar allocRes dRes _ (Or.inl rfl) hwf' hExt' hwfAr
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).2 rfl)
  dsimp only [addsubTailExpr, addsubLoopBody, ringEGrp0Body, ringEGrp3Body, ringECall64,
    ringELoad64, ringELet0, ringEThen, ringEElse, fmpz_mpoly_addsub, fmpz_mpoly_addsub_body,
    Blocks.get]
  fwhile_vars (μ := fun ia2 _ => A.terms.length - ia2.toNat)
    (inv := fun ia2 out2 ml2 =>
      (ia2.toNat = A.terms.length ∨ ib.toNat = B.terms.length) ∧ loopInv ia2 ib out2 ml2)
  · rintro ⟨hDone2, stl2, outTs2, csL2, esL2, hwf2, hExt2, hInv2, hml2⟩
    fbranch hia2Lt hia2Ge
    · rw [hlaNat] at hia2Lt
      have hibEq : ib.toNat = B.terms.length :=
        hDone2.elim (fun h => absurd h (by omega)) id
      have hia2' : (ia2 + 1#64).toNat = ia2.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hout2' : (out2 + 1#64).toNat = out2.toNat + 1 := by
        have := hInv2.2.2.1
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      obtain ⟨_, _, _, _, _, _, cA2, eA2, hsA2, hlenA2, hdenA2, hldCA2, hldEA2, hldAi2⟩ :=
        fmpzMpolyBinCapPre_read_a (by framecalc using hml2 :
          (FmpzMpolyBinCapPre stl2 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _) ml2)
      have hldCT : loadVal ml2 i64 tmp = some cT := loadVal_cell64 (by framecalc using hml2)
      have hdAi2 : BigInt.Denotes stl2 (hsA2[ia2.toNat]'(by omega))
          (A.terms[ia2.toNat]'hia2Lt).coeff := by
        have h := BigIntListDenotes.getElem hdenA2 ia2.toNat (by omega) (by simp [hia2Lt])
        simpa [List.getElem_map] using h
      obtain ⟨hstC, hml2a⟩ := array64_store_idx_mp (i := out2)
        (v := hsA2[ia2.toNat]'(by omega)) (by have := hInv2.2.2.1; have := hInv2.2.2.2.2.1; omega)
        (by framecalc using hml2 : (array64 cT csL2 ⋆ _) ml2)
      refine ⟨cT, hldCT, cA2, hldCA2, hsA2[ia2.toNat]'(by omega), hldAi2 ia2 hia2Lt, hstC, ?_⟩
      refine wp_join0 (fun ml2b =>
        ∃ esL2' : List (BitVec 32),
          esL2'.length = cap * A.nvars ∧
          esL2'.take ((out2.toNat + 1) * A.nvars) =
            mpolyEncodeExps (outTs2 ++ [A.terms[ia2.toNat]'hia2Lt]) ∧
          (BiPool.At pool stl2 ⋆ array64 cT (csL2.set out2.toNat (hsA2[ia2.toNat]'(by omega))) ⋆
           array (t := i32) eT esL2' ⋆
           FmpzMpolyBinCapPre stl2 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
           FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
           cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
           cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml2b)
        (fun _ ml2b ⟨esL2', hesL2'L, hpref2', hml2b⟩ => by
          simp only [Blocks.get]; wp_unfold
          have hStep := mpolyAddSub_step_take_a hcanA hu32A hcapLe hia2Lt hdAi2
            (fun h => absurd h (by omega)) hesL2'L hpref2' hInv2
          exact hBack (ia2 + 1#64) (out2 + 1#64) ml2b (by omega)
            ⟨Or.inr hibEq, stl2, _, _, esL2', hwf2, hExt2,
             by rw [hia2', hout2']; exact hStep, hml2b⟩)
        (fun J2 hJ2 => ?_)
      fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
        have hldET : loadVal (storeMem ml2 i64 (cT + out2 * 8#64) (hsA2[ia2.toNat]'(by omega)))
            i64 (tmp + 8#64) = some eT := loadVal_cell64 (by framecalc using hml2a)
        obtain ⟨_, _, _, _, _, _, _, eA2', _, _, _, _, hldEA2', _⟩ :=
          fmpzMpolyBinCapPre_read_a (m :=
                storeMem ml2 i64 (cT + out2 * 8#64) (hsA2[ia2.toNat]'(by omega)))
            (by framecalc using hml2a)
        refine ⟨eT, hldET, eA2', hldEA2', ?_⟩
        wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
        have hInvOut := hInv2.2.2.1; have hInvEs := hInv2.2.2.2.2.2.1
        refine fmpzMpolyBinCapPre_focus_expCopy_a (A := A) (B := B) (capT := cap)
          (m := storeMem ml2 i64 (cT + out2 * 8#64) (hsA2[ia2.toNat]'(by omega)))
          hnvGt0 (by omega) hia2Lt hInvEs (by rw [hInvEs]; exact hesT0BytesLt)
          hldEA2' (by framecalc using hml2a) (fun ml2b hml2b => ?_)
        obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok (by omega) hInvEs
          (hcanA.1 _ (List.getElem_mem hia2Lt)).2 hInv2.2.2.2.2.2.2.2.2.2.1
        exact hJ2 ml2b ⟨_, hl', hp', by framecalc using hml2b⟩
      · have hnv0 : A.nvars = 0 := by
          have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
          rw [hnvANat] at this; exact this
        have hp0 : esL2.take ((out2.toNat + 1) * A.nvars) =
            mpolyEncodeExps (outTs2 ++ [A.terms[ia2.toNat]'hia2Lt]) := by
          rw [hnv0, ← hInv2.2.2.2.1]
          exact mpoly_addsub_exps_nv0_ok
            (fun u hu => (hInv2.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
            ((hcanA.1 _ (List.getElem_mem hia2Lt)).2.trans hnv0)
        exact hJ2 (storeMem ml2 i64 (cT + out2 * 8#64) (hsA2[ia2.toNat]'(by omega)))
          ⟨esL2, hInv2.2.2.2.2.2.1, hp0, by framecalc using hml2a⟩
    · rw [hlaNat] at hia2Ge
      have hia2Eq : ia2.toNat = A.terms.length := by have := hInv2.1; omega
      fwhile_vars (μ := fun ib3 _ => B.terms.length - ib3.toNat)
        (inv := fun ib3 out3 ml3 => loopInv ia2 ib3 out3 ml3)
      · rintro ⟨stl3, outTs3, csL3, esL3, hwf3, hExt3, hInv3, hml3⟩
        fbranch hib3Lt hib3Ge
        · rw [hlbNat] at hib3Lt
          have hib3' : (ib3 + 1#64).toNat = ib3.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hout3' : (out3 + 1#64).toNat = out3.toNat + 1 := by
            have := hInv3.2.2.1
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨_, _, _, _, _, _, cB3, eB3, hsB3, hlenB3, hdenB3, hldCB3, hldEB3, hldBi3⟩ :=
            fmpzMpolyBinCapPre_read_b (by framecalc using hml3 :
              (FmpzMpolyBinCapPre stl3 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                _) ml3)
          have hdBi3 : BigInt.Denotes stl3 (hsB3[ib3.toNat]'(by omega))
              (B.terms[ib3.toNat]'hib3Lt).coeff := by
            have h := BigIntListDenotes.getElem hdenB3 ib3.toNat (by omega) (by simp [hib3Lt])
            simpa [List.getElem_map] using h
          fjoin_vars (inv := fun bc ml3a =>
            ∃ stl3a : PoolState, stl3a.Wf ∧ stl3.Extends stl3a ∧
              (bc = 0#64 ∨ BigInt.Denotes stl3a bc
                (addsubSgn isSub * (B.terms[ib3.toNat]'hib3Lt).coeff)) ∧
              (BiPool.At pool stl3a ⋆ array64 cT csL3 ⋆ array (t := i32) eT esL3 ⋆
               FmpzMpolyBinCapPre stl3a resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
               FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
               cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
               cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml3a)
          · rintro ⟨stl3a, hwf3a, hExt3a, hbcRes, hml3a⟩
            have hExt03a := PoolState.Extends.trans hExt3 hExt3a
            fbranch hbc0 hbcNz
            · exact hFailOom stl3a csL3 esL3 ml3a hwf3a hExt03a
                hInv3.2.2.2.2.1 hInv3.2.2.2.2.2.1 hml3a
            · have hdbc : BigInt.Denotes stl3a bc
                  (addsubSgn isSub * (B.terms[ib3.toNat]'hib3Lt).coeff) :=
                hbcRes.elim (fun h => absurd h hbcNz) id
              have hldCT : loadVal ml3a i64 tmp = some cT :=
                loadVal_cell64 (by framecalc using hml3a)
              obtain ⟨hstC, hml3b⟩ := array64_store_idx_mp (i := out3) (v := bc)
                (by have := hInv3.2.2.1; have := hInv3.2.2.2.2.1; omega)
                (by framecalc using hml3a : (array64 cT csL3 ⋆ _) ml3a)
              let tb3 : MpolyTerm :=
                ⟨addsubSgn isSub * (B.terms[ib3.toNat]'hib3Lt).coeff,
                 (B.terms[ib3.toNat]'hib3Lt).exp⟩
              refine ⟨cT, hldCT, hstC, ?_⟩
              refine wp_join0 (fun ml3c =>
                ∃ esL3' : List (BitVec 32),
                  esL3'.length = cap * A.nvars ∧
                  esL3'.take ((out3.toNat + 1) * A.nvars) =
                    mpolyEncodeExps (outTs3 ++ [tb3]) ∧
                  (BiPool.At pool stl3a ⋆ array64 cT (csL3.set out3.toNat bc) ⋆
                   array (t := i32) eT esL3' ⋆
                   FmpzMpolyBinCapPre stl3a resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                   FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                   cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                   cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                   cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml3c)
                (fun _ ml3c ⟨esL3', hesL3'L, hpref3', hml3c⟩ => by
                  simp only [Blocks.get]; wp_unfold
                  have hStep := mpolyAddSub_step_take_b hnvEq hcanB hu32B hcapLe hib3Lt hdbc
                    (fun h => absurd h (by omega)) hesL3'L hpref3'
                    (mpolyAddSub_inv_mono hExt3a hInv3)
                  exact hBack (ib3 + 1#64) (out3 + 1#64) ml3c (by omega)
                    ⟨stl3a, _, _, esL3', hwf3a, hExt03a,
                     by rw [hib3', hout3']; exact hStep, hml3c⟩)
                (fun J3 hJ3 => ?_)
              fbranch hnvPos hnvZero
              · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                have hldET : loadVal (storeMem ml3a i64 (cT + out3 * 8#64) bc)
                    i64 (tmp + 8#64) = some eT := loadVal_cell64 (by framecalc using hml3b)
                obtain ⟨_, _, _, _, _, _, _, eB3', _, _, _, _, hldEB3', _⟩ :=
                  fmpzMpolyBinCapPre_read_b (m := storeMem ml3a i64 (cT + out3 * 8#64) bc)
                    (by framecalc using hml3b)
                refine ⟨eT, hldET, eB3', hldEB3', ?_⟩
                wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
                have hInvOut := hInv3.2.2.1; have hInvEs := hInv3.2.2.2.2.2.1
                refine fmpzMpolyBinCapPre_focus_expCopy_b (A := A) (B := B) (capT := cap)
                  (m := storeMem ml3a i64 (cT + out3 * 8#64) bc)
                  hnvEq hnvGt0 (by omega) hib3Lt hInvEs
                  (by rw [hInvEs]; exact hesT0BytesLt)
                  hldEB3' (by framecalc using hml3b) (fun ml3c hml3c => ?_)
                obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok (t := tb3)
                  (by omega) hInvEs ((hcanB.1 _ (List.getElem_mem hib3Lt)).2.trans hnvEq.symm)
                  hInv3.2.2.2.2.2.2.2.2.2.1
                exact hJ3 ml3c ⟨_, hl', hp', by framecalc using hml3c⟩
              · have hnv0 : A.nvars = 0 := by
                  have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                  rw [hnvANat] at this; exact this
                have hp0 : esL3.take ((out3.toNat + 1) * A.nvars) =
                    mpolyEncodeExps (outTs3 ++ [tb3]) := by
                  rw [hnv0, ← hInv3.2.2.2.1]
                  exact mpoly_addsub_exps_nv0_ok
                    (fun u hu => (hInv3.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                    (((hcanB.1 _ (List.getElem_mem hib3Lt)).2.trans hnvEq.symm).trans hnv0)
                exact hJ3 (storeMem ml3a i64 (cT + out3 * 8#64) bc)
                  ⟨esL3, hInv3.2.2.2.2.2.1, hp0, by framecalc using hml3b⟩
          · fbranch hsubNz hsubZ
            · refine ⟨cB3, hldCB3, hsB3[ib3.toNat]'(by omega), hldBi3 ib3 hib3Lt, ?_⟩
              refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stl3, (B.terms[ib3.toNat]'hib3Lt).coeff, _, hwf3, hdBi3,
                by framecalc using hml3, ?_⟩
              dsimp only; intro res stl3a ml3a hwf3a hExt3a hres hml3a
              have hBin3a :
                (FmpzMpolyBinCapPre stl3a resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                  (BiPool.At pool stl3a ⋆ array64 cT csL3 ⋆ array (t := i32) eT esL3 ⋆
                   FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                   cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                   cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                   cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml3a := by
                have h0 :
                  (FmpzMpolyBinCapPre stl3 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                    (BiPool.At pool stl3a ⋆ array64 cT csL3 ⋆ array (t := i32) eT esL3 ⋆
                     FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                     cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                     cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                     cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml3a := by
                  framecalc using hml3a
                exact sep_mono (fun _ hb => FmpzMpolyBinCapPre.mono hExt3a hb) h0
              have hsgn : -(B.terms[ib3.toNat]'hib3Lt).coeff =
                  addsubSgn isSub * (B.terms[ib3.toNat]'hib3Lt).coeff := by
                have hsubNe : isSub ≠ 0#64 := hsubNz
                dsimp only [addsubSgn]; simp only [hsubNe, ↓reduceIte]; omega
              rw [hsgn] at hres
              exact hJ res ml3a ⟨stl3a, hwf3a, hExt3a, hres, by framecalc using hBin3a⟩
            · refine ⟨cB3, hldCB3, hsB3[ib3.toNat]'(by omega), hldBi3 ib3 hib3Lt, ?_⟩
              have hsgn : (B.terms[ib3.toNat]'hib3Lt).coeff =
                  addsubSgn isSub * (B.terms[ib3.toNat]'hib3Lt).coeff := by
                have hsubEq : isSub = 0#64 := hsubZ
                dsimp only [addsubSgn]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
              exact hJ (hsB3[ib3.toNat]'(by omega)) ml3 ⟨stl3, hwf3, PoolState.Extends.refl stl3,
                Or.inr (hsgn ▸ hdBi3), hml3⟩
        · rw [hlbNat] at hib3Ge
          have hib3Eq : ib3.toNat = B.terms.length := by have := hInv3.2.1; omega
          rw [hia2Eq, hib3Eq] at hInv3
          obtain ⟨hstL, hmlEnd⟩ :=
            addsub_finish_tmp hnvEq hcanA hcanB hnvALt hcapLt hcapLe hDT hInv3 hml3
          let mEnd := storeMem ml3 i64 (tmp + 16#64) out3
          have hmlEnd' : (WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
              FmpzMpolyBinCapPre stl3 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
              FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
              cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R) mEnd := hmlEnd
          obtain ⟨nvRes, hExtRes⟩ := fmpzMpolyBinCapPre_extract_res
            (by framecalc using hmlEnd' :
              (FmpzMpolyBinCapPre stl3 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                _) mEnd)
          have hBufR : ∃ nR csR esR, csR.length = allocRes ∧
              (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
               (FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R)) mEnd := by
            rcases sep_iff.mp (by framecalc using hExtRes :
                (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
                 (FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                  WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                  FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R)) mEnd)
              with ⟨mR, mO, huR, hdR, ⟨⟨nR, csR, esR, hlenR, hbufR⟩, hdomR⟩, hO⟩
            exact ⟨nR, csR, esR, hlenR, sep_iff.mpr ⟨mR, mO, huR, hdR, ⟨hbufR, hdomR⟩, hO⟩⟩
          obtain ⟨nR, csR, esR, hcsRLen, hmBufR⟩ := hBufR
          obtain ⟨cR, eR, _, hcsRLt, hnvRLt, _, _, _, hflatR⟩ :=
            fmpzMpolyBufAt_withDom_unpack hmBufR
          have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
          have hallocRNat : (BitVec.ofNat 64 allocRes).toNat = allocRes := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hldNvR : loadVal mEnd i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) :=
            loadVal_cell64 (by framecalc using hflatR)
          have hldAlR : loadVal mEnd i64 (resPtr + 24#64) = some (BitVec.ofNat 64 allocRes) := by
            rw [hcsRLen] at hflatR; exact loadVal_cell64 (by framecalc using hflatR)
          have hResLenEq : Res.terms.length = out3.toNat := by
            have h := mpolyAddSub_inv_done hnvEq hcanA hcanB hInv3
            dsimp only [Res]; rw [← h]; exact hInv3.2.2.2.1
          have hResNvEq : Res.nvars = A.nvars := by
            have h := mpolyAddSub_inv_done hnvEq hcanA hcanB hInv3
            dsimp only [Res]; rw [← h]
          refine ⟨hstL, ?_⟩
          refine wp_join0_same (nvRes ≠ A.nvars ∨ allocRes < Res.terms.length)
            (fun _ _ => ?_) (fun Jst hJst => ?_)
          · simp only [Blocks.get]; wp_unfold
            have hEmpty : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom (fun _ => False) ⋆
                WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
                FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R)) mEnd := by
              rw [memDom_empty]; framecalc using hExtRes
            obtain ⟨cT', eT', ar', dRes', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
              hwf', hExt', hCons', hmPost⟩ :=
              fmpzMpolyBinCap_steal_tmp hwfF hExtF (by intro k; simpa using hConsF k) hEmpty
            have hout3Eq : out3 = BitVec.ofNat 64 Res.terms.length := by
              apply BitVec.eq_of_toNat_eq
              rw [hResLenEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hInv3.2.2.1; omega)]
            rw [← hout3Eq] at h3 hs3 hs4 hmPost
            rw [hResNvEq] at hmPost
            have hCtx' := mpolyCtxPtrs_pack (m := storeMem (storeMem (storeMem (storeMem
                (storeMem mEnd i64 resPtr cT') i64 (resPtr + 8#64) eT') i64 (resPtr + 16#64) out3)
                i64 (resPtr + 24#64) (BitVec.ofNat 64 cap)) i64 (resPtr +
                      32#64) (BitVec.ofNat 64 A.nvars))
              (by framecalc using hmPost)
            exact ⟨cT', h0, hs0, eT', h1, hs1, hs2, BitVec.ofNat 64 cap, h3, hs3, hs4,
              (hQ 1#64 stl3 ar' cap dRes' _ (Or.inr rfl) hwf3 hExt3 hwf' hExt' hCons').1
                rfl (by dsimp only [mEnd] at hCtx'; framecalc using hCtx')⟩
          · wp_unfold; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
            fbranch hnvR_eq hnvR_ne
            · have hnvREqNat : nvRes = A.nvars := by
                have := congrArg BitVec.toNat hnvR_eq; rw [hnvRNat, hnvANat] at this; exact this
              refine ⟨BitVec.ofNat 64 allocRes, hldAlR, ?_⟩
              fbranch halGe halLt
              · have halGeNat : Res.terms.length ≤ allocRes := by
                  rw [hallocRNat] at halGe; omega
                have hNeTmp : resPtr ≠ tmp := by
                  have h1 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
                      (WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                       (FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                        FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆
                          R))) mEnd := by
                    framecalc using hExtRes
                  have h2 := sep_mono (P' := FmpzMpolySlot resPtr)
                    (fun _ hw => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1)) h1
                  have h3 := sep_mono (P' := FmpzMpolyAt stl3 tmp Res)
                    (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (by framecalc using h2 :
                      (WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                       (FmpzMpolySlot resPtr ⋆
                        (FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆
                           R))) mEnd)
                  exact fmpzMpolySlot_at_ne (m := mEnd) (by framecalc using h3)
                have hUnaryPre :
                  (FmpzMpolyUnaryCapPre stl3 resPtr tmp Res nvRes allocRes cap dRes dTmp ⋆
                    (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                     FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R)) mEnd :=
                       by
                  unfold FmpzMpolyUnaryCapPre; simp only [hNeTmp, ↓reduceIte];
                  framecalc using hExtRes
                refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                refine ⟨stl3, arF, Res, nvRes, allocRes, cap, dRes, dTmp,
                  MemDom ar.retired ⋆
                  FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R,
                  hwf3, hwfF, by dsimp only [mEnd] at hUnaryPre; framecalc using hUnaryPre, ?_⟩
                dsimp only; intro rcS arS allocS dResS mS hrcS hwfS hExtFS hConsFS hNoRealloc
                have ⟨hrc1, harEq, hdEq,
                      halEq⟩ := hNoRealloc (Or.inr ⟨by rw [hResNvEq, hnvREqNat], halGeNat⟩)
                refine ⟨fun _ hmS => ?_, fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
                subst arS; subst dResS; subst allocS
                unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hmS
                simp only [hNeTmp, ↓reduceIte] at hmS
                have hEmptyS : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom (fun _ =>
                  False) ⋆
                    WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                    (WithDom (FmpzMpolyAtCap stl3 resPtr Res allocRes) dRes ⋆
                     FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R)) mS :=
                       by
                  rw [memDom_empty]; framecalc using hmS
                obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
                  (dTmp := dTmp) (dDead := fun _ => False) (m := mS)
                  hwfF hExtF (by intro k; simpa using hConsF k) hEmptyS
                have hCtx' := mpolyCtxPtrs_pack (by framecalc using hmRel :
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆
                   FlintArenaAt arena ar ⋆ _)
                    (storeMem mS i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
                have hPost : (MpolyCtxPtrs ctx pool arena stl3 ar ⋆
                    FmpzMpolyBinCapPost stl3 resPtr aPtr bPtr A B Res allocRes allocA allocB dRes dA
                      dB ⋆ R)
                    (storeMem mS i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
                  unfold FmpzMpolyBinCapPost; framecalc using hCtx'
                exact ⟨hstTop, (hQ 1#64 stl3 ar allocRes dRes _ (Or.inr rfl) hwf3 hExt3 hwfAr
                  (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).1 rfl hPost⟩
              · exact hJst (Or.inr (by rw [hallocRNat] at halLt; omega))
            · exact hJst (Or.inl (fun h => hnvR_ne (by rw [h])))
      · wp_unfold; exact hJ ib out2 ml2 ⟨stl2, outTs2, csL2, esL2, hwf2, hExt2, hInv2, hml2⟩
  · wp_unfold; exact hJ ia out ml ⟨hDone, stl, outTs, csL, esL, hwfL, hExtL, hInv, hml⟩

set_option maxHeartbeats 400000 in
private theorem addsub_cmp_le_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec)
    {ctx pool arena resPtr aPtr bPtr isSub tmp cT eT ia ib out cmp : Val i64}
    {Jstep1 : Cont [i64, i64, i64]}
    {st stl : PoolState} {ar arF : ArenaState} {A B : FmpzMpoly}
    {allocRes allocA allocB cap : Nat} {dRes dA dB dTmp : BitVec 64 → Prop}
    {outTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    {cAL cBL : BitVec 64} {hsAL hsBL : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (_hwfAr : ar.Wf) (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) dTmp)
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hu32A : mpolyExpsU32 A.terms)
    (hcanB : mpolyIsCanonical B) (hu32B : mpolyExpsU32 B.terms)
    (hnvALt : A.nvars < 2 ^ 64) (_hlaLt : A.terms.length < 2 ^ 56)
    (_hlbLt : B.terms.length < 2 ^ 56)
    (hcapLt : cap < 2 ^ 56) (hcapLe : A.terms.length + B.terms.length ≤ cap)
    (hesT0BytesLt : 4 * (cap * A.nvars) < 2 ^ 64)
    (hDT : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
      inRange eT (4 * (cap * A.nvars)) k)
    (hiaLt : ia.toNat < A.terms.length) (hibLt : ib.toNat < B.terms.length)
    (hia' : (ia + 1#64).toNat = ia.toNat + 1) (hib' : (ib + 1#64).toNat = ib.toNat + 1)
    (hout' : (out + 1#64).toNat = out.toNat + 1)
    (hlenAL : hsAL.length = A.terms.length) (hlenBL : hsBL.length = B.terms.length)
    (hldCAL : loadVal ml i64 aPtr = some cAL) (hldCBL : loadVal ml i64 bPtr = some cBL)
    (hldAiL : ∀ i (hi : i.toNat < A.terms.length),
      loadVal ml i64 (cAL + i * 8#64) = some (hsAL[i.toNat]'(by omega)))
    (hldBiL : ∀ i (hi : i.toNat < B.terms.length),
      loadVal ml i64 (cBL + i * 8#64) = some (hsBL[i.toNat]'(by omega)))
    (hdAiL : BigInt.Denotes stl (hsAL[ia.toNat]'(by omega)) (A.terms[ia.toNat]'hiaLt).coeff)
    (hdBiL : BigInt.Denotes stl (hsBL[ib.toNat]'(by omega)) (B.terms[ib.toNat]'hibLt).coeff)
    (hcmpEq : cmp = ordToBv64 (mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
      (B.terms[ib.toNat]'hibLt).exp))
    (hle0 : cmp.toInt ≤ 0)
    (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (hInv : MpolyAddSubInv stl A B isSub cap ia.toNat ib.toNat out.toNat outTs csL esL)
    (hml : (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
      cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml)
    (hJStep1 : ∀ ia' ib' out' ml',
      (A.terms.length - ia'.toNat) + (B.terms.length - ib'.toNat) <
        (A.terms.length - ia.toNat) + (B.terms.length - ib.toNat) ∧
      addsubLoopInv ctx pool arena resPtr aPtr bPtr tmp cT eT isSub st ar arF A B
        allocRes allocA allocB cap dRes dA dB R ia' ib' out' ml' →
      Jstep1 (ia', ib', out', ()) ml')
    (hQ0 : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (MpolyCtxPtrs ctx pool arena st' ar ⋆
       FmpzMpolyBinCapFail st' resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (addsubCmpLeExpr ctx resPtr aPtr bPtr isSub (BitVec.ofNat 64 A.nvars)
      (BitVec.ofNat 64 A.terms.length) (BitVec.ofNat 64 B.terms.length)
      arena pool (BitVec.ofNat 64 ar.top) tmp ia ib out cmp Jstep1) ml := by
  let loopInv := addsubLoopInv ctx pool arena resPtr aPtr bPtr tmp cT eT isSub st ar arF A B
    allocRes allocA allocB cap dRes dA dB R
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hFailOom : ∀ (stl' : PoolState) (csL' : List (BitVec 64)) (esL' : List (BitVec 32))
      (ml' : Mem 64), stl'.Wf → st.Extends stl' → csL'.length = cap → esL'.length = cap * A.nvars →
      (BiPool.At pool stl' ⋆ array64 cT csL' ⋆ array (t := i32) eT esL' ⋆
       FmpzMpolyBinCapPre stl' resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
       FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
       cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
       cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml' →
      storeOk ml' i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
    fun stl' csL' esL' ml' hwf' hExt' hcs' hes' hml' =>
      addsub_fail_oom hwfF hExtF hConsF hnvALt hcapLt hDT hcs' hes' hml' (hQ0 stl' _ hwf' hExt')
  dsimp only [addsubCmpLeExpr, addsubLoopBody, ringEGrp0Entry, ringEGrp1Body, ringEGrp3Body,
    ringEGrp3Entry, ringECall64, ringELoad64, ringELet0, ringEThen, ringEElse, fmpz_mpoly_addsub,
    fmpz_mpoly_addsub_body, Blocks.get]
  fbranch hlt0 hge0
  · have hltOrd : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
        (B.terms[ib.toNat]'hibLt).exp = .lt := by
      rw [hcmpEq] at hlt0
      cases ho : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
          (B.terms[ib.toNat]'hibLt).exp with
      | lt => rfl
      | eq => rw [ho] at hlt0; simp [ordToBv64] at hlt0
      | gt => rw [ho] at hlt0; simp [ordToBv64] at hlt0
    have hgtBA : mpolyExpCmp (B.terms[ib.toNat]'hibLt).exp
        (A.terms[ia.toNat]'hiaLt).exp = .gt :=
      (mpolyExpCmp_gt_iff_lt _ _).mpr hltOrd
    fjoin_vars (inv := fun bc ml1 =>
      ∃ stl1 : PoolState, stl1.Wf ∧ stl.Extends stl1 ∧
        (bc = 0#64 ∨ BigInt.Denotes stl1 bc
          (addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff)) ∧
        (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
         FmpzMpolyBinCapPre stl1 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
         cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
         cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml1)
    · rintro ⟨stl1, hwf1, hExt1, hbcRes, hml1⟩
      have hExt01 := PoolState.Extends.trans hExtL hExt1
      fbranch hbc0 hbcNz
      · exact hFailOom stl1 csL esL ml1 hwf1 hExt01
          hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 hml1
      · have hdbc : BigInt.Denotes stl1 bc
            (addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff) :=
          hbcRes.elim (fun h => absurd h hbcNz) id
        have hldCT : loadVal ml1 i64 tmp = some cT :=
          loadVal_cell64 (by framecalc using hml1)
        obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := out) (v := bc)
          (by have := hInv.2.2.1; have := hInv.2.2.2.2.1; omega)
          (by framecalc using hml1 : (array64 cT csL ⋆ _) ml1)
        let tb' : MpolyTerm :=
          ⟨addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff,
           (B.terms[ib.toNat]'hibLt).exp⟩
        refine ⟨cT, hldCT, hstC, ?_⟩
        refine wp_join0 (fun ml1b =>
          ∃ esL' : List (BitVec 32),
            esL'.length = cap * A.nvars ∧
            esL'.take ((out.toNat + 1) * A.nvars) =
              mpolyEncodeExps (outTs ++ [tb']) ∧
            (BiPool.At pool stl1 ⋆ array64 cT (csL.set out.toNat bc) ⋆
             array (t := i32) eT esL' ⋆
             FmpzMpolyBinCapPre stl1 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
             FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
             cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
             cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml1b)
          (fun _ ml1b ⟨esL', hesL'L, hpref', hml1b⟩ => by
            simp only [Blocks.get]; wp_unfold
            have hStep := mpolyAddSub_step_take_b hnvEq hcanB hu32B hcapLe hibLt hdbc
              (fun _ => hgtBA) hesL'L hpref' (mpolyAddSub_inv_mono hExt1 hInv)
            exact hJStep1 ia (ib + 1#64) (out + 1#64) ml1b
              ⟨by omega, stl1, _, _, esL', hwf1, hExt01,
               by rw [hib', hout']; exact hStep, hml1b⟩)
          (fun J1 hJ1 => ?_)
        fbranch hnvPos hnvZero
        · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
          have hldET : loadVal (storeMem ml1 i64 (cT + out * 8#64) bc)
              i64 (tmp + 8#64) = some eT := loadVal_cell64 (by framecalc using hml1a)
          obtain ⟨_, _, _, _, _, _, _, eB', _, _, _, _, hldEB', _⟩ :=
            fmpzMpolyBinCapPre_read_b (m := storeMem ml1 i64 (cT + out * 8#64) bc)
              (by framecalc using hml1a)
          refine ⟨eT, hldET, eB', hldEB', ?_⟩
          wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
          have hInvOut := hInv.2.2.1; have hInvEs := hInv.2.2.2.2.2.1
          refine fmpzMpolyBinCapPre_focus_expCopy_b (A := A) (B := B) (capT := cap)
            (m := storeMem ml1 i64 (cT + out * 8#64) bc)
            hnvEq hnvGt0 (by omega) hibLt hInvEs
            (by rw [hInvEs]; exact hesT0BytesLt)
            hldEB' (by framecalc using hml1a) (fun ml1b hml1b => ?_)
          obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok (t := tb')
            (by omega) hInvEs ((hcanB.1 _ (List.getElem_mem hibLt)).2.trans hnvEq.symm)
            hInv.2.2.2.2.2.2.2.2.2.1
          exact hJ1 ml1b ⟨_, hl', hp', by framecalc using hml1b⟩
        · have hnv0 : A.nvars = 0 := by
            have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
            rw [hnvANat] at this; exact this
          have hp0 : esL.take ((out.toNat + 1) * A.nvars) =
              mpolyEncodeExps (outTs ++ [tb']) := by
            rw [hnv0, ← hInv.2.2.2.1]
            exact mpoly_addsub_exps_nv0_ok
              (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
              (((hcanB.1 _ (List.getElem_mem hibLt)).2.trans hnvEq.symm).trans hnv0)
          exact hJ1 (storeMem ml1 i64 (cT + out * 8#64) bc)
            ⟨esL, hInv.2.2.2.2.2.1, hp0, by framecalc using hml1a⟩
    · fbranch hsubNz hsubZ
      · refine ⟨cBL, hldCBL, hsBL[ib.toNat]'(by omega), hldBiL ib hibLt, ?_⟩
        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (B.terms[ib.toNat]'hibLt).coeff, _, hwfL, hdBiL,
          by framecalc using hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        have hBin1 :
          (FmpzMpolyBinCapPre stl1 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
            (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
             FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
             cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
             cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml1 := by
          have h0 : (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
              (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
               FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
               cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
               cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml1 := by
            framecalc using hml1
          exact sep_mono (fun _ hb => FmpzMpolyBinCapPre.mono hExt1 hb) h0
        have hsgn : -(B.terms[ib.toNat]'hibLt).coeff =
            addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubNe : isSub ≠ 0#64 := hsubNz
          dsimp only [addsubSgn]; simp only [hsubNe, ↓reduceIte]; omega
        rw [hsgn] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, by framecalc using hBin1⟩
      · refine ⟨cBL, hldCBL, hsBL[ib.toNat]'(by omega), hldBiL ib hibLt, ?_⟩
        have hsgn : (B.terms[ib.toNat]'hibLt).coeff =
            addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubEq : isSub = 0#64 := hsubZ
          dsimp only [addsubSgn]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
        exact hJ (hsBL[ib.toNat]'(by omega)) ml ⟨stl, hwfL, PoolState.Extends.refl stl,
          Or.inr (hsgn ▸ hdBiL), hml⟩
  · have heqOrd : (A.terms[ia.toNat]'hiaLt).exp = (B.terms[ib.toNat]'hibLt).exp := by
      apply (mpolyExpCmp_eq_iff _ _).mp
      cases ho : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp (B.terms[ib.toNat]'hibLt).exp with
      | eq => rfl
      | gt => rw [hcmpEq, ho] at hle0; simp [ordToBv64] at hle0
      | lt => rw [hcmpEq, ho] at hge0; simp [ordToBv64] at hge0
    fjoin_vars (inv := fun ch ml1 =>
      ∃ stl1 : PoolState, stl1.Wf ∧ stl.Extends stl1 ∧
        (ch = 0#64 ∨ BigInt.Denotes stl1 ch
          ((A.terms[ia.toNat]'hiaLt).coeff +
           addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff)) ∧
        (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
         FmpzMpolyBinCapPre stl1 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
         cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
         cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml1)
    · rintro ⟨stl1, hwf1, hExt1, hchRes, hml1⟩
      have hExt01 := PoolState.Extends.trans hExtL hExt1
      fbranch hch0 hchNz
      · exact hFailOom stl1 csL esL ml1 hwf1 hExt01
          hInv.2.2.2.2.1 hInv.2.2.2.2.2.1 hml1
      · have hdch : BigInt.Denotes stl1 ch
            ((A.terms[ia.toNat]'hiaLt).coeff +
             addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff) :=
          hchRes.elim (fun h => absurd h hchNz) id
        fjoin_vars (inv := fun out' ml2 =>
          loopInv (ia + 1#64) (ib + 1#64) out' ml2)
        · intro hInvOut'
          exact hJStep1 (ia + 1#64) (ib + 1#64) out' ml2 ⟨by omega, hInvOut'⟩
        · fbranch hchNe1 hchEq1
          · have hsumNz : (A.terms[ia.toNat]'hiaLt).coeff +
                addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff ≠ 0 :=
              fun h => hchNe1 ((BigInt.Denotes.eq_one_iff hdch).mpr h)
            have hldCT : loadVal ml1 i64 tmp = some cT :=
              loadVal_cell64 (by framecalc using hml1)
            obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := out) (v := ch)
              (by have := hInv.2.2.1; have := hInv.2.2.2.2.1; omega)
              (by framecalc using hml1 : (array64 cT csL ⋆ _) ml1)
            let tNew : MpolyTerm :=
              ⟨(A.terms[ia.toNat]'hiaLt).coeff +
               addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff,
               (A.terms[ia.toNat]'hiaLt).exp⟩
            refine ⟨cT, hldCT, hstC, ?_⟩
            refine wp_join0 (fun ml1b =>
              ∃ esL' : List (BitVec 32),
                esL'.length = cap * A.nvars ∧
                esL'.take ((out.toNat + 1) * A.nvars) =
                  mpolyEncodeExps (outTs ++ [tNew]) ∧
                (BiPool.At pool stl1 ⋆ array64 cT (csL.set out.toNat ch) ⋆
                 array (t := i32) eT esL' ⋆
                 FmpzMpolyBinCapPre stl1 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                 FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                 cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                 cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml1b)
              (fun _ ml1b ⟨esL', hesL'L, hpref', hml1b⟩ => by
                simp only [Blocks.get]; wp_unfold
                have hStep := mpolyAddSub_step_eq_nz hcanA hcanB hu32A hcapLe hiaLt hibLt
                  heqOrd hdch hsumNz hesL'L hpref' (mpolyAddSub_inv_mono hExt1 hInv)
                exact hJ (out + 1#64) ml1b ⟨stl1, _, _, esL', hwf1, hExt01,
                  by rw [hia', hib', hout']; exact hStep, hml1b⟩)
              (fun J1 hJ1 => ?_)
            fbranch hnvPos hnvZero
            · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
              have hldET : loadVal (storeMem ml1 i64 (cT + out * 8#64) ch)
                  i64 (tmp + 8#64) = some eT := loadVal_cell64 (by framecalc using hml1a)
              obtain ⟨_, _, _, _, _, _, _, eA', _, _, _, _, hldEA', _⟩ :=
                fmpzMpolyBinCapPre_read_a (m := storeMem ml1 i64 (cT + out * 8#64) ch)
                  (by framecalc using hml1a)
              refine ⟨eT, hldET, eA', hldEA', ?_⟩
              wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
              have hInvOut := hInv.2.2.1; have hInvEs := hInv.2.2.2.2.2.1
              refine fmpzMpolyBinCapPre_focus_expCopy_a (A := A) (B := B) (capT := cap)
                (m := storeMem ml1 i64 (cT + out * 8#64) ch)
                hnvGt0 (by omega) hiaLt hInvEs
                (by rw [hInvEs]; exact hesT0BytesLt)
                hldEA' (by framecalc using hml1a) (fun ml1b hml1b => ?_)
              obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok (t := tNew)
                (by omega) hInvEs (hcanA.1 _ (List.getElem_mem hiaLt)).2
                hInv.2.2.2.2.2.2.2.2.2.1
              exact hJ1 ml1b ⟨_, hl', hp', by framecalc using hml1b⟩
            · have hnv0 : A.nvars = 0 := by
                have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                rw [hnvANat] at this; exact this
              have hp0 : esL.take ((out.toNat + 1) * A.nvars) =
                  mpolyEncodeExps (outTs ++ [tNew]) := by
                rw [hnv0, ← hInv.2.2.2.1]
                exact mpoly_addsub_exps_nv0_ok
                  (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                  ((hcanA.1 _ (List.getElem_mem hiaLt)).2.trans hnv0)
              exact hJ1 (storeMem ml1 i64 (cT + out * 8#64) ch)
                ⟨esL, hInv.2.2.2.2.2.1, hp0, by framecalc using hml1a⟩
          · have hsum0 : (A.terms[ia.toNat]'hiaLt).coeff +
                addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff = 0 :=
              (BigInt.Denotes.eq_one_iff hdch).mp hchEq1
            have hStep := mpolyAddSub_step_eq_zero hcanA hcanB hiaLt hibLt
              heqOrd hsum0 (mpolyAddSub_inv_mono hExt1 hInv)
            exact hJ out ml1 ⟨stl1, outTs, csL, esL, hwf1, hExt01,
              by rw [hia', hib']; exact hStep, hml1⟩
    · fbranch hsubNz hsubZ
      · refine ⟨cAL, hldCAL, hsAL[ia.toNat]'(by omega), hldAiL ia hiaLt,
          cBL, hldCBL, hsBL[ib.toNat]'(by omega), hldBiL ib hibLt, ?_⟩
        refine wp_call_spec hSubOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (A.terms[ia.toNat]'hiaLt).coeff,
          (B.terms[ib.toNat]'hibLt).coeff, _, hwfL, hdAiL, hdBiL,
          by framecalc using hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        have hBin1 :
          (FmpzMpolyBinCapPre stl1 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
            (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
             FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
             cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
             cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml1 := by
          have h0 : (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
              (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
               FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
               cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
               cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml1 := by
            framecalc using hml1
          exact sep_mono (fun _ hb => FmpzMpolyBinCapPre.mono hExt1 hb) h0
        have hsgn : (A.terms[ia.toNat]'hiaLt).coeff - (B.terms[ib.toNat]'hibLt).coeff =
            (A.terms[ia.toNat]'hiaLt).coeff +
              addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubNe : isSub ≠ 0#64 := hsubNz
          dsimp only [addsubSgn]; simp only [hsubNe, ↓reduceIte]; omega
        rw [hsgn] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, by framecalc using hBin1⟩
      · refine ⟨cAL, hldCAL, hsAL[ia.toNat]'(by omega), hldAiL ia hiaLt,
          cBL, hldCBL, hsBL[ib.toNat]'(by omega), hldBiL ib hibLt, ?_⟩
        refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (A.terms[ia.toNat]'hiaLt).coeff,
          (B.terms[ib.toNat]'hibLt).coeff, _, hwfL, hdAiL, hdBiL,
          by framecalc using hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        have hBin1 :
          (FmpzMpolyBinCapPre stl1 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
            (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
             FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
             cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
             cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml1 := by
          have h0 : (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
              (BiPool.At pool stl1 ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
               FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
               cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
               cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R)) ml1 := by
            framecalc using hml1
          exact sep_mono (fun _ hb => FmpzMpolyBinCapPre.mono hExt1 hb) h0
        have hsgn : (A.terms[ia.toNat]'hiaLt).coeff + (B.terms[ib.toNat]'hibLt).coeff =
            (A.terms[ia.toNat]'hiaLt).coeff +
              addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubEq : isSub = 0#64 := hsubZ
          dsimp only [addsubSgn]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
        rw [hsgn] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, by framecalc using hBin1⟩

set_option maxHeartbeats 600000 in
/-- `fmpz_mpoly_addsub(ctx, res, a, b, is_sub) -> {0, 1}`: aliasing-safe `A ± B`. -/
theorem fmpz_mpoly_addsub_wp (Γ : Env)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpFullSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec) :
    ∀ xs m Q X, fmpzMpolyAddsubSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_addsub.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, isSub, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, hm, hQ⟩
  let Res := if isSub = 0#64 then mpolyAdd A B else mpolySub A B
  have hUnpCtx :=
    mpolyCtxPtrs_unpack (by framecalc using hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨hcanA, hu32A, hnvALt, hlaLt, hldLenA, hldNvA, cA, eA, hsA, hlenA, hdenA,
    hldCA, hldEA, hldAi⟩ := fmpzMpolyBinCapPre_read_a (by framecalc using hUnpCtx :
      (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _) m)
  obtain ⟨hcanB, hu32B, hnvBLt, hlbLt, hldLenB, hldNvB, cB, eB, hsB, hlenB, hdenB,
    hldCB, hldEB, hldBi⟩ := fmpzMpolyBinCapPre_read_b (by framecalc using hUnpCtx :
      (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _) m)
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hUnpCtx)
  dsimp only [Func.wp, fmpz_mpoly_addsub, fmpz_mpoly_addsub_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, BitVec.ofNat 64 B.nvars, hldNvB, ?_⟩
  fbranch hnvNe hnvEqBv
  · exact absurd (congrArg (BitVec.ofNat 64) hnvEq) hnvNe
  · refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, BitVec.ofNat 64 A.terms.length, hldLenA,
      BitVec.ofNat 64 B.terms.length, hldLenB, ?_⟩
    fbranch hlb0 hlbNz
    · have hBnil : B.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hlb0; rw [hlbNat] at this; exact this)
      have hBzero : B = mpolyZero A.nvars := by
        cases B; dsimp only at hnvEq hBnil; subst hnvEq; subst hBnil; rfl
      have hResA : Res = A := by
        dsimp only [Res]; rw [hBzero]
        by_cases hs : isSub = 0#64
        · simp only [hs, ↓reduceIte]; exact mpolyAdd_zero hcanA
        · simp only [hs, ↓reduceIte]; exact mpolySub_zero hcanA
      obtain ⟨nvRes, F, hmU, hToPost, hToFail⟩ := fmpzMpolyBinCapPre_to_unary_a
        (by framecalc using hUnpCtx :
          (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _) m)
      refine ⟨arena, hldAr, ?_⟩
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, nvRes, allocRes, allocA, dRes, dA,
        F st ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
        hwfSt, hwfAr, by framecalc using hmU, ?_⟩
      dsimp only; intro rc ar' allocRes' dRes' m' hrc hwfAr' hExtAr' hCons' _
      refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
      · subst h1
        have hCtx' := mpolyCtxPtrs_pack (by framecalc using hm' :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar' ⋆ _) m')
        have hPost := hToPost st A allocRes' dRes' m' (MpolyCtxPtrs ctx pool arena st ar' ⋆ R)
          (PoolState.Extends.refl st) (by framecalc using hCtx')
        change ∀ rc st' ar' allocRes' dRes' m', _ → _ → _ → _ → _ → _ →
          (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar' ⋆
            FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocRes' allocA allocB dRes' dA dB ⋆
            R) m' → Q (1#64, ()) m') ∧ _ at hQ
        rw [hResA] at hQ
        exact (hQ 1#64 st ar' allocRes' dRes' m' (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
          hwfAr' hExtAr' hCons').1 rfl (by framecalc using hPost)
      · subst h0
        have hCtx' := mpolyCtxPtrs_pack (by framecalc using hm' :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar' ⋆ _) m')
        have hFail := hToFail st allocRes' dRes' m' (MpolyCtxPtrs ctx pool arena st ar' ⋆ R)
          (PoolState.Extends.refl st) (by framecalc using hCtx')
        exact (hQ 0#64 st ar' allocRes' dRes' m' (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
          hwfAr' hExtAr' hCons').2 rfl (by framecalc using hFail)
    · fbranch hla0 hlaNz
      · have hAnil : A.terms = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg BitVec.toNat hla0; rw [hlaNat] at this; exact this)
        have hAzero : A = mpolyZero B.nvars := by
          cases A; dsimp only at hnvEq hAnil; rw [hnvEq]; subst hAnil; rfl
        obtain ⟨nvRes, allocB', dB', F, hmU, hToPost, hToFail⟩ := fmpzMpolyBinCapPre_to_unary_b
          (by framecalc using hUnpCtx :
            (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _) m)
        fjoin_vars (inv := fun rv m' => Q (rv, ()) m')
        · intro hInv; exact hInv
        · fbranch hsubNz hsubZ
          · have hResNeg : Res = mpolyNeg B := by
              have hsubNe : isSub ≠ 0#64 := hsubNz
              dsimp only [Res]; simp only [hsubNe, ↓reduceIte]; rw [hAzero]
              exact mpolyZero_sub (fun t ht => (hcanB.1 t ht).2)
            have hCtx0 := mpolyCtxPtrs_pack (by framecalc using hmU :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FlintArenaAt arena ar ⋆ _) m)
            refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st, ar, B, nvRes, allocRes, allocB', dRes, dB', F st ⋆ R,
              hwfSt, hwfAr, by framecalc using hCtx0, ?_⟩
            dsimp only;
            intro rc st' ar' allocRes' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons' _
            refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
            · subst h1
              change ∀ rc st' ar' allocRes' dRes' m', _ → _ → _ → _ → _ → _ →
                (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar' ⋆
                  FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocRes' allocA allocB dRes' dA
                    dB ⋆
                  R) m' → Q (1#64, ()) m') ∧ _ at hQ
              rw [hResNeg] at hQ
              have hPost := hToPost st' (mpolyNeg B) allocRes' dRes' m'
                (MpolyCtxPtrs ctx pool arena st' ar' ⋆ R) hExtSt' (by framecalc using hm')
              exact hJ 1#64 m' ((hQ 1#64 st' ar' allocRes' dRes' m' (Or.inr rfl) hwfSt' hExtSt'
                hwfAr' hExtAr' hCons').1 rfl (by framecalc using hPost))
            · subst h0
              have hFail := hToFail st' allocRes' dRes' m'
                (MpolyCtxPtrs ctx pool arena st' ar' ⋆ R) hExtSt' (by framecalc using hm')
              exact hJ 0#64 m' ((hQ 0#64 st' ar' allocRes' dRes' m' (Or.inl rfl) hwfSt' hExtSt'
                hwfAr' hExtAr' hCons').2 rfl (by framecalc using hFail))
          · have hResB : Res = B := by
              dsimp only [Res]; simp only [hsubZ]; rw [hAzero]; exact mpolyZero_add hcanB
            refine ⟨arena, hldAr, ?_⟩
            refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            refine ⟨st, ar, B, nvRes, allocRes, allocB', dRes, dB',
              F st ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
              hwfSt, hwfAr, by framecalc using hmU, ?_⟩
            dsimp only; intro rc ar' allocRes' dRes' m' hrc hwfAr' hExtAr' hCons' _
            refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
            · subst h1
              change ∀ rc st' ar' allocRes' dRes' m', _ → _ → _ → _ → _ → _ →
                (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar' ⋆
                  FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocRes' allocA allocB dRes' dA
                    dB ⋆
                  R) m' → Q (1#64, ()) m') ∧ _ at hQ
              rw [hResB] at hQ
              have hCtx' := mpolyCtxPtrs_pack (by framecalc using hm' :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                 FlintArenaAt arena ar' ⋆ _) m')
              have hPost := hToPost st B allocRes' dRes' m' (MpolyCtxPtrs ctx pool arena st ar' ⋆ R)
                (PoolState.Extends.refl st) (by framecalc using hCtx')
              exact hJ 1#64 m' ((hQ 1#64 st ar' allocRes' dRes' m' (Or.inr rfl) hwfSt
                (PoolState.Extends.refl st) hwfAr' hExtAr' hCons').1 rfl (by framecalc using hPost))
            · subst h0
              have hCtx' := mpolyCtxPtrs_pack (by framecalc using hm' :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                 FlintArenaAt arena ar' ⋆ _) m')
              have hFail := hToFail st allocRes' dRes' m' (MpolyCtxPtrs ctx pool arena st ar' ⋆ R)
                (PoolState.Extends.refl st) (by framecalc using hCtx')
              exact hJ 0#64 m' ((hQ 0#64 st ar' allocRes' dRes' m' (Or.inl rfl) hwfSt
                (PoolState.Extends.refl st) hwfAr' hExtAr' hCons').2 rfl (by framecalc using hFail))
      · have hcapNat : (BitVec.ofNat 64 A.terms.length + BitVec.ofNat 64 B.terms.length).toNat =
            A.terms.length + B.terms.length := by
          rw [BitVec.toNat_add, hlaNat, hlbNat, Nat.mod_eq_of_lt (by omega)]
        have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
          loadVal_cell64 (by unfold FlintArenaAt at hUnpCtx; framecalc using hUnpCtx)
        have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
          (by framecalc using hUnpCtx : (FlintArenaAt arena ar ⋆ _) m)
        refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
        refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
        refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired hwfAr, by framecalc using hmFrm, ?_⟩
        dsimp only; intro tmp arF dTmp csT0 esT0 m1 hwfF hExtF
        refine ⟨fun htmp0 hCons0 hm1 => ?_, fun htmpNz hcapLe hesT0Len hConsF hm1 => ?_⟩
        · subst htmp0
          wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hm1E : (FlintArenaAt arena arF ⋆ MemDom (fun _ => False) ⋆ MemDom ar.retired ⋆
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                 R)) m1 := by
            rw [memDom_empty]; framecalc using hm1
          have hcov0 : ∀ k, (False ∨ arF.retired k) ↔
              inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
            intro k; have hc := hCons0 k
            dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
            simp only [false_or] at hc ⊢; exact hc
          obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar) (arF := arF)
            (m := m1) hwfF hExtF.1 hExtF.2.1 hExtF.2.2.1 hcov0 hm1E
          have hCtx1 := mpolyCtxPtrs_pack (by framecalc using hmRel :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena ar ⋆ _) (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
          have hFail1 := fmpzMpolyBinCapPre_to_fail (by framecalc using hCtx1 :
            (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ _)
              (storeMem m1 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
          exact ⟨hstTop, (hQ 0#64 st ar allocRes dRes _ (Or.inl rfl) hwfSt
            (PoolState.Extends.refl st) hwfAr (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dRes)).2 rfl (by framecalc using hFail1)⟩
        · wp_unfold; refine ⟨fun h => absurd h htmpNz, fun _ => ?_⟩
          rw [hcapNat] at hcapLe; rw [hnvANat] at hesT0Len hm1
          obtain ⟨cT, eT, _, hcsT0Lt, _, _, hesT0BytesLt, hDT, hflatT⟩ :=
            fmpzMpolyBufAt_withDom_unpack (by framecalc using hm1 :
              (WithDom (FmpzMpolyBufAt tmp A.nvars 0 csT0 esT0) dTmp ⋆ _) m1)
          let cap := csT0.length
          have hcsT0Len : csT0.length = cap := rfl
          have hDT' : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
              inRange eT (4 * (cap * A.nvars)) k := by
            intro k; rw [hDT k, hcsT0Len, hesT0Len]
          have hesT0BytesLt' : 4 * (cap * A.nvars) < 2 ^ 64 := by
            rw [← hcsT0Len, ← hesT0Len]; exact hesT0BytesLt
          let loopInv := addsubLoopInv ctx pool arena resPtr aPtr bPtr tmp cT eT isSub st ar arF
            A B allocRes allocA allocB cap dRes dA dB R
          fwhile_vars (μ :=
                fun ia ib _ => (A.terms.length - ia.toNat) + (B.terms.length - ib.toNat))
            (inv := fun ia ib out ml => loopInv ia ib out ml)
          · rintro ⟨stl, outTs, csL, esL, hwfL, hExtL, hInv, hml⟩
            have hBackMain := hBack
            refine wp_join0_same (ia.toNat = A.terms.length ∨ ib.toNat = B.terms.length)
              (fun _ hDone => ?_) (fun Jexit hExit => ?_)
            · simp only [Blocks.get]
              exact addsub_tail_wp hSet hNegOom hExpCopy hwfAr hwfF hExtF hConsF hnvEq hcanA hu32A
                hcanB hu32B hnvALt hlaLt hlbLt hcsT0Lt hcapLe hesT0BytesLt' hDT' hDone hwfL hExtL
                hInv hml hQ
            · fbranch hiaLt hiaGe
              · rw [hlaNat] at hiaLt
                fbranch hibLt hibGe
                · rw [hlbNat] at hibLt
                  have hia' : (ia + 1#64).toNat = ia.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hib' : (ib + 1#64).toNat = ib.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hout' : (out + 1#64).toNat = out.toNat + 1 := by
                    have := hInv.2.2.1
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  obtain ⟨_, _, _, _, _, _, cAL, eAL, hsAL, hlenAL, hdenAL, hldCAL, hldEAL,
                        hldAiL⟩ :=
                    fmpzMpolyBinCapPre_read_a (by framecalc using hml :
                      (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB
                        ⋆ _) ml)
                  obtain ⟨_, _, _, _, _, _, cBL, eBL, hsBL, hlenBL, hdenBL, hldCBL, hldEBL,
                        hldBiL⟩ :=
                    fmpzMpolyBinCapPre_read_b (by framecalc using hml :
                      (FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB
                        ⋆ _) ml)
                  have hdAiL : BigInt.Denotes stl (hsAL[ia.toNat]'(by omega))
                      (A.terms[ia.toNat]'hiaLt).coeff := by
                    have h := BigIntListDenotes.getElem hdenAL ia.toNat (by omega) (by simp [hiaLt])
                    simpa [List.getElem_map] using h
                  have hdBiL : BigInt.Denotes stl (hsBL[ib.toNat]'(by omega))
                      (B.terms[ib.toNat]'hibLt).coeff := by
                    have h := BigIntListDenotes.getElem hdenBL ib.toNat (by omega) (by simp [hibLt])
                    simpa [List.getElem_map] using h
                  fjoin_vars (inv := fun cmp mlC =>
                    mlC = ml ∧ cmp = ordToBv64 (mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
                      (B.terms[ib.toNat]'hibLt).exp))
                  · rintro ⟨hmlCEq, hcmpEq⟩; rw [hmlCEq]
                    let stepInv := fun (ia' ib' out' : BitVec 64) (ml' : Mem 64) =>
                      (A.terms.length - ia'.toNat) + (B.terms.length - ib'.toNat) <
                        (A.terms.length - ia.toNat) + (B.terms.length - ib.toNat) ∧
                      loopInv ia' ib' out' ml'
                    fjoin_vars (inv := fun ia' ib' out' ml' => stepInv ia' ib' out' ml')
                    · rintro ⟨hdec, hLoop'⟩; wp_unfold; exact hBackMain ia' ib' out' ml' hdec hLoop'
                    · have hJStep0 := hJ
                      fbranch hgt0 hle0
                      · have hgtOrd : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
                            (B.terms[ib.toNat]'hibLt).exp = .gt := by
                          rw [hcmpEq] at hgt0
                          cases ho : mpolyExpCmp (A.terms[ia.toNat]'hiaLt).exp
                              (B.terms[ib.toNat]'hibLt).exp with
                          | gt => rfl
                          | eq => rw [ho] at hgt0; simp [ordToBv64] at hgt0
                          | lt => rw [ho] at hgt0; simp [ordToBv64] at hgt0
                        have hldCT : loadVal ml i64 tmp = some cT :=
                          loadVal_cell64 (by framecalc using hml)
                        obtain ⟨hstC, hmla⟩ := array64_store_idx_mp (i := out)
                          (v := hsAL[ia.toNat]'(by omega))
                            (by have := hInv.2.2.1; have := hInv.2.2.2.2.1; omega)
                          (by framecalc using hml : (array64 cT csL ⋆ _) ml)
                        refine ⟨cT, hldCT, cAL, hldCAL, hsAL[ia.toNat]'(by omega), hldAiL ia hiaLt,
                              hstC, ?_⟩
                        refine wp_join0 (fun mlb =>
                          ∃ esL' : List (BitVec 32),
                            esL'.length = cap * A.nvars ∧
                            esL'.take ((out.toNat + 1) * A.nvars) =
                              mpolyEncodeExps (outTs ++ [A.terms[ia.toNat]'hiaLt]) ∧
                            (BiPool.At pool stl ⋆
                              array64 cT (csL.set out.toNat (hsAL[ia.toNat]'(by omega))) ⋆
                             array (t := i32) eT esL' ⋆
                             FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes
                               dA dB ⋆
                             FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                             cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                             cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                             cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) mlb)
                          (fun _ mlb ⟨esL', hesL'L, hpref', hmlb⟩ => by
                            simp only [Blocks.get]; wp_unfold
                            have hStep := mpolyAddSub_step_take_a hcanA hu32A hcapLe hiaLt hdAiL
                              (fun _ => hgtOrd) hesL'L hpref' hInv
                            exact hJStep0 (ia + 1#64) ib (out + 1#64) mlb
                              ⟨by omega, stl, _, _, esL', hwfL, hExtL,
                               by rw [hia', hout']; exact hStep, hmlb⟩)
                          (fun J1 hJ1 => ?_)
                        fbranch hnvPos hnvZero
                        · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                          have hldET :
                            loadVal (storeMem ml i64 (cT + out * 8#64) (hsAL[ia.toNat]'(by omega)))
                              i64 (tmp + 8#64) = some eT := loadVal_cell64 (by framecalc using hmla)
                          obtain ⟨_, _, _, _, _, _, _, eA', _, _, _, _, hldEA', _⟩ :=
                            fmpzMpolyBinCapPre_read_a (m :=
                                  storeMem ml i64 (cT + out * 8#64) (hsAL[ia.toNat]'(by omega)))
                              (by framecalc using hmla)
                          refine ⟨eT, hldET, eA', hldEA', ?_⟩
                          wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
                          have hInvOut := hInv.2.2.1; have hInvEs := hInv.2.2.2.2.2.1
                          refine fmpzMpolyBinCapPre_focus_expCopy_a (A := A) (B := B) (capT := cap)
                            (m := storeMem ml i64 (cT + out * 8#64) (hsAL[ia.toNat]'(by omega)))
                            hnvGt0 (by omega) hiaLt hInvEs
                            (by rw [hInvEs, ← hcsT0Len, ← hesT0Len]; exact hesT0BytesLt)
                            hldEA' (by framecalc using hmla) (fun mlb hmlb => ?_)
                          obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok (by omega) hInvEs
                            (hcanA.1 _ (List.getElem_mem hiaLt)).2 hInv.2.2.2.2.2.2.2.2.2.1
                          exact hJ1 mlb ⟨_, hl', hp', by framecalc using hmlb⟩
                        · have hnv0 : A.nvars = 0 := by
                            have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                            rw [hnvANat] at this; exact this
                          have hp0 : esL.take ((out.toNat + 1) * A.nvars) =
                              mpolyEncodeExps (outTs ++ [A.terms[ia.toNat]'hiaLt]) := by
                            rw [hnv0, ← hInv.2.2.2.1]
                            exact mpoly_addsub_exps_nv0_ok
                              (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                              ((hcanA.1 _ (List.getElem_mem hiaLt)).2.trans hnv0)
                          exact hJ1 (storeMem ml i64 (cT + out * 8#64) (hsAL[ia.toNat]'(by omega)))
                            ⟨esL, hInv.2.2.2.2.2.1, hp0, by framecalc using hmla⟩
                      · fjoin_vars (inv := fun ia' ib' out' ml' => stepInv ia' ib' out' ml')
                        · exact hJStep0 ia' ib' out' ml'
                        · exact addsub_cmp_le_wp hNegOom hAddOom hSubOom hExpCopy hwfAr hwfF hExtF
                            hConsF hnvEq hcanA hu32A hcanB hu32B hnvALt hlaLt hlbLt hcsT0Lt hcapLe
                            hesT0BytesLt' hDT' hiaLt hibLt hia' hib' hout' hlenAL hlenBL hldCAL
                            hldCBL hldAiL hldBiL hdAiL hdBiL hcmpEq hle0 hwfL hExtL hInv hml hJ
                            (fun st' m' hwf' hExt' => (hQ 0#64 st' ar allocRes dRes m' (Or.inl rfl)
                              hwf' hExt' hwfAr (ArenaState.Extends.refl ar)
                              (ArenaState.Conserves.refl ar dRes)).2 rfl)
                  · fbranch hnvZ hnvNz
                    · have hnv0 : A.nvars = 0 := by
                        have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by rw [hnvZ]; rfl
                        rw [hnvANat] at this; exact this
                      have he1 : (A.terms[ia.toNat]'hiaLt).exp = [] :=
                        List.eq_nil_of_length_eq_zero
                          ((hcanA.1 _ (List.getElem_mem hiaLt)).2.trans hnv0)
                      have he2 : (B.terms[ib.toNat]'hibLt).exp = [] :=
                        List.eq_nil_of_length_eq_zero
                          (((hcanB.1 _ (List.getElem_mem hibLt)).2.trans hnvEq.symm).trans hnv0)
                      wp_unfold; exact hJ 0#64 ml ⟨rfl, by rw [he1, he2]; rfl⟩
                    · have hnvGt0 : 0 < A.nvars := by
                        have : (BitVec.ofNat 64 A.nvars).toNat ≠ 0 := fun h => hnvNz (by
                          apply BitVec.eq_of_toNat_eq; exact h)
                        rw [hnvANat] at this; omega
                      refine ⟨eAL, hldEAL, eBL, hldEBL, ?_⟩
                      wp_unfold; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
                      exact fmpzMpolyBinCapPre_focus_expCmp hnvEq hnvGt0 hiaLt hibLt hldEAL hldEBL
                        (by framecalc using hml) (hJ _ ml ⟨rfl, rfl⟩)
                · rw [hlbNat] at hibGe; exact hExit (Or.inr (by have := hInv.2.1; omega))
              · rw [hlaNat] at hiaGe; exact hExit (Or.inl (by have := hInv.1; omega))
          · wp_unfold
            exact hJ 0#64 0#64 0#64 m1 ⟨st, [], csT0, esT0, hwfSt, PoolState.Extends.refl st,
              mpolyAddSub_inv_init hcsT0Len (by rw [hcsT0Len] at hesT0Len; exact hesT0Len),
              by rw [hcsT0Len] at hflatT; framecalc using hflatT⟩

private theorem fmpz_mpoly_add_cap_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyAddCapSpec xs m Q X → Func.wp Γ fmpz_mpoly_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_add, fmpz_mpoly_add_body]
  refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
    hwfSt, hwfAr, hnvEq, hm, ?_⟩
  simpa using hQ

private theorem fmpz_mpoly_add_disj_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyAddDisjSpec xs m Q X → Func.wp Γ fmpz_mpoly_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hnvLt, hm, hQ⟩
  obtain ⟨pool, arena,
        hm1⟩ := mpolyCtxAt_to_ptrs (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocRes, allocA, allocB, dA, dB, hNeRA, hNeRB, hNeAB, hPre⟩ :=
    fmpzMpolyBinCapPre_of_disj hnvLt (by rw [← hnvEq]; exact hnvLt)
      (by framecalc using hm1 :
        (WithDom (FmpzMpolySlot res) dRes ⋆ FmpzMpolyAt st a A ⋆ FmpzMpolyAt st b B ⋆ _) m)
  refine fmpz_mpoly_add_cap_wp Γ hAddsub _ m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, by framecalc using hPre, ?_⟩
  intro rc st' ar' allocRes' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
    simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
    have hC :=
      mpolyCtxPtrs_to_at (by framecalc using hm' : (MpolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have hR' := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
      (by framecalc using hC : (WithDom (FmpzMpolyAtCap st' res (mpolyAdd A B) allocRes') dRes' ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hA' := sep_mono (P' := FmpzMpolyAt st' a A) (fun _ ha => fmpzMpolyAtCap_to_at ha.1)
      (by framecalc using hR' : (WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAt st' res (mpolyAdd A B)) dRes' ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hB' := sep_mono (P' := FmpzMpolyAt st' b B) (fun _ hb => fmpzMpolyAtCap_to_at hb.1)
      (by framecalc using hA' : (WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAt st' res (mpolyAdd A B)) dRes' ⋆
         FmpzMpolyAt st' a A ⋆ R)) m')
    exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 h1
      (by framecalc using hB')
  · unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
    simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
    have hC :=
      mpolyCtxPtrs_to_at (by framecalc using hm' : (MpolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have hR' := withDom_mono_pred (fun _ ha => fmpzMpolySlotCap_to_slot ha)
      (by framecalc using hC : (WithDom (FmpzMpolySlotCap res allocRes') dRes' ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hA' := sep_mono (P' := FmpzMpolyAt st' a A) (fun _ ha => fmpzMpolyAtCap_to_at ha.1)
      (by framecalc using hR' : (WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hB' := sep_mono (P' := FmpzMpolyAt st' b B) (fun _ hb => fmpzMpolyAtCap_to_at hb.1)
      (by framecalc using hA' : (WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆
         FmpzMpolyAt st' a A ⋆ R)) m')
    exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 h0
      (by framecalc using hB')

/-- `fmpz_mpoly_add(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe `BinCap`). -/
theorem fmpz_mpoly_add_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyAddFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_add.body xs m Q X :=
  Spec.impl_or (fmpz_mpoly_add_disj_wp Γ hAddsub) (fmpz_mpoly_add_cap_wp Γ hAddsub)

private theorem fmpz_mpoly_sub_cap_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolySubCapSpec xs m Q X → Func.wp Γ fmpz_mpoly_sub.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_sub, fmpz_mpoly_sub_body]
  refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
    hwfSt, hwfAr, hnvEq, hm, ?_⟩
  simpa using hQ

private theorem fmpz_mpoly_sub_disj_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolySubDisjSpec xs m Q X → Func.wp Γ fmpz_mpoly_sub.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hnvLt, hm, hQ⟩
  obtain ⟨pool, arena,
        hm1⟩ := mpolyCtxAt_to_ptrs (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocRes, allocA, allocB, dA, dB, hNeRA, hNeRB, hNeAB, hPre⟩ :=
    fmpzMpolyBinCapPre_of_disj hnvLt (by rw [← hnvEq]; exact hnvLt)
      (by framecalc using hm1 :
        (WithDom (FmpzMpolySlot res) dRes ⋆ FmpzMpolyAt st a A ⋆ FmpzMpolyAt st b B ⋆ _) m)
  refine fmpz_mpoly_sub_cap_wp Γ hAddsub _ m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, by framecalc using hPre, ?_⟩
  intro rc st' ar' allocRes' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
    simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
    have hC :=
      mpolyCtxPtrs_to_at (by framecalc using hm' : (MpolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have hR' := withDom_mono_pred (fun _ ha => fmpzMpolyAtCap_to_at ha)
      (by framecalc using hC : (WithDom (FmpzMpolyAtCap st' res (mpolySub A B) allocRes') dRes' ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hA' := sep_mono (P' := FmpzMpolyAt st' a A) (fun _ ha => fmpzMpolyAtCap_to_at ha.1)
      (by framecalc using hR' : (WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAt st' res (mpolySub A B)) dRes' ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hB' := sep_mono (P' := FmpzMpolyAt st' b B) (fun _ hb => fmpzMpolyAtCap_to_at hb.1)
      (by framecalc using hA' : (WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAt st' res (mpolySub A B)) dRes' ⋆
         FmpzMpolyAt st' a A ⋆ R)) m')
    exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 h1
      (by framecalc using hB')
  · unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
    simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
    have hC :=
      mpolyCtxPtrs_to_at (by framecalc using hm' : (MpolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
    have hR' := withDom_mono_pred (fun _ ha => fmpzMpolySlotCap_to_slot ha)
      (by framecalc using hC : (WithDom (FmpzMpolySlotCap res allocRes') dRes' ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hA' := sep_mono (P' := FmpzMpolyAt st' a A) (fun _ ha => fmpzMpolyAtCap_to_at ha.1)
      (by framecalc using hR' : (WithDom (FmpzMpolyAtCap st' a A allocA) dA ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆
         WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆ R)) m')
    have hB' := sep_mono (P' := FmpzMpolyAt st' b B) (fun _ hb => fmpzMpolyAtCap_to_at hb.1)
      (by framecalc using hA' : (WithDom (FmpzMpolyAtCap st' b B allocB) dB ⋆
        (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆
         FmpzMpolyAt st' a A ⋆ R)) m')
    exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 h0
      (by framecalc using hB')

/-- `fmpz_mpoly_sub(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe `BinCap`). -/
theorem fmpz_mpoly_sub_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolySubFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_sub.body xs m Q X :=
  Spec.impl_or (fmpz_mpoly_sub_disj_wp Γ hAddsub) (fmpz_mpoly_sub_cap_wp Γ hAddsub)

end

end LeanQbe.T.Examples.Flint.Proofs
