/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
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

private theorem ring_bv64_lt56 {n : Nat} (h : n < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
private theorem ring_bv64_add1 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 56) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hx hn) (by decide))]
private theorem ring_row_le {i m nv : Nat} (h : i < m) : i * nv + nv ≤ m * nv := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right nv h
private theorem ring_len_td {α} {xs : List α} {i m nv : Nat}
    (hl : xs.length = m * nv) (h : i < m) : ((xs.drop (i * nv)).take nv).length = nv :=
  List.length_take_of_le (by rw [List.length_drop, hl]; exact Nat.le_sub_of_add_le' (ring_row_le h))
private theorem ring_row_lt64 {i m nv : Nat} (hi : i < m) (hb : 4 * (m * nv) < 2 ^ 64) :
    i * nv < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right nv (Nat.le_of_lt hi))
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) hb
private theorem ring_row_ptr {e idx : BitVec 64} {m nv : Nat}
    (hnv : (BitVec.ofNat 64 nv).toNat = nv) (hi : idx.toNat < m) (hb : 4 * (m * nv) < 2 ^ 64) :
    e + idx * BitVec.ofNat 64 nv * 4 = e + BitVec.ofNat 64 (4 * (idx.toNat * nv)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hnv, show (4 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ring_row_lt64 hi hb), Nat.mul_comm]
private theorem ring_sub_dec {n i : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self i)
private theorem ring_out_lt {ia ib out la lb cap : Nat} (h1 : out ≤ ia + ib)
    (h2 : ia < la ∧ ib ≤ lb ∨ ia ≤ la ∧ ib < lb) (hcap : la + lb ≤ cap) : out < cap :=
  Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le
    (h2.elim (fun ⟨a, b⟩ => Nat.add_lt_add_of_lt_of_le a b)
      (fun ⟨a, b⟩ => Nat.add_lt_add_of_le_of_lt a b)) hcap)
private theorem ring_neg1_mul (z : Int) : (-1 : Int) * z = -z := by
  rw [Int.neg_mul, Int.one_mul]

theorem arena_release_withDom_single {arena : BitVec 64} {ar arF : ArenaState}
    {P : Mem 64 → Prop} {dTmp dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) (fun k => dTmp k ∨ dDead k))
    (hm : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆ WithDom P dTmp ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h2 : (MemDom dTmp ⋆ (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆ R)) m :=
    sep_mono (fun _ hw => hw.2) (fperm% hm)
  fsep_apply [memDom_merge (D1 := dTmp) (D2 := dDead)] at h2
  have hcov : ∀ k, ((dTmp k ∨ dDead k) ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
    intro k; have hc := hConsF k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc; simp only [false_or] at hc;
    exact hc
  exact arena_release_frame (ar0 := ar) (arF := arF) hwfF hExtF.1 hExtF.2.1 hExtF.2.2.1 hcov
    (fperm% h2)

theorem arena_release_empty_frame {arena : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena ar.clearRetired ⋆ MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hm0 : (FlintArenaAt arena ar ⋆ R) m := by
    unfold FlintArenaAt at hm ⊢; dsimp only [ArenaState.clearRetired] at hm
    rw [memDom_empty] at hm; exact fperm% hm
  unfold FlintArenaAt at hm0 ⊢
  obtain ⟨hst, hm1⟩ := store_cell64 (a := arena + 8#64) (m := m) (BitVec.ofNat 64 ar.top)
    (fperm% hm0)
  exact ⟨hst, fperm% hm1⟩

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
        loadVal m i64 (cA + i * 8#64) = some (hsA[i.toNat]'(by rw [hlenA]; exact hi)) := by
  have hAtA : ∃ allocA' dA' F, (WithDom (FmpzMpolyAtCap st aPtr A allocA') dA' ⋆ F) m := by
    rcases fmpzMpolyBinCapPre_view_ab hm with ⟨_, _, al, d, F, h, _⟩ | ⟨_, al, _, d, _, F, h, _⟩
    · exact ⟨al, d, F ⋆ R, fperm% h⟩
    · exact ⟨al, d, WithDom (FmpzMpolyAtCap st bPtr B _) _ ⋆ F ⋆ R, fperm% h⟩
  obtain ⟨allocA', dA', F, hA⟩ := hAtA
  have hcanA : mpolyIsCanonical A := by
    rcases sep_iff.mp hA with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cA, eA, hsA, cTailA, eTailA, _, hu32A, hnvALt, hlenA, halA, hltA, _, _, hdenA, _,
        hflat⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hA)
  refine ⟨hcanA, hu32A, hnvALt, Nat.lt_of_le_of_lt (hlenA ▸ halA ▸ Nat.le_add_right _ _) hltA,
    loadVal_cell64 (fperm% hflat), loadVal_cell64 (fperm% hflat),
    cA, eA, hsA, hlenA, hdenA,
    loadVal_cell64 (fperm% hflat), loadVal_cell64 (fperm% hflat),
    fun i hi => ?_⟩
  have h := array64_load_idx_mp (m := m) (a := cA) (xs := hsA ++ cTailA) (i := i)
    (by rw [List.length_append, hlenA]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
    (fperm% hflat)
  rwa [List.getElem_append_left (hlenA.symm ▸ hi)] at h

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
        loadVal m i64 (cB + j * 8#64) = some (hsB[j.toNat]'(by rw [hlenB]; exact hj)) := by
  have hAtB : ∃ allocB' dB' F, (WithDom (FmpzMpolyAtCap st bPtr B allocB') dB' ⋆ F) m := by
    rcases fmpzMpolyBinCapPre_view_ab hm with ⟨hab, hAB, al, d, F, h, _⟩ | ⟨_, _, al, _, d, F, h, _⟩
    · rw [hab, hAB] at h; exact ⟨al, d, F ⋆ R, fperm% h⟩
    · exact ⟨al, d, WithDom (FmpzMpolyAtCap st aPtr A _) _ ⋆ F ⋆ R, fperm% h⟩
  obtain ⟨allocB', dB', F, hB⟩ := hAtB
  have hcanB : mpolyIsCanonical B := by
    rcases sep_iff.mp hB with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
  obtain ⟨cB, eB, hsB, cTailB, eTailB, _, hu32B, hnvBLt, hlenB, halB, hltB, _, _, hdenB, _,
        hflat⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2) hB)
  refine ⟨hcanB, hu32B, hnvBLt, Nat.lt_of_le_of_lt (hlenB ▸ halB ▸ Nat.le_add_right _ _) hltB,
    loadVal_cell64 (fperm% hflat), loadVal_cell64 (fperm% hflat),
    cB, eB, hsB, hlenB, hdenB,
    loadVal_cell64 (fperm% hflat), loadVal_cell64 (fperm% hflat),
    fun j hj => ?_⟩
  have h := array64_load_idx_mp (m := m) (a := cB) (xs := hsB ++ cTailB) (i := j)
    (by rw [List.length_append, hlenB]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
    (fperm% hflat)
  rwa [List.getElem_append_left (hlenB.symm ▸ hj)] at h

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
  have _ := hnvPos
  rcases fmpzMpolyBinCapPre_view_ab hm with ⟨hab, hAB, alA, dA', F, hA, _⟩ |
      ⟨_, alA, alB, dA', dB', F, hABm, _⟩
  · subst hab; subst hAB
    have hA' : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ (F ⋆ R)) m := fperm% hA
    have hcanA : mpolyIsCanonical A := by
      rcases sep_iff.mp hA' with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨cA', eA', hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, _, hetA,
        hesBytesLt, _, _, hflat⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hA')
    have heAEq : eA = eA' :=
      Option.some.inj (heALd.symm.trans (loadVal_cell64 (fperm% hflat)))
    have heBEq : eB = eA' :=
      Option.some.inj (heBLd.symm.trans (loadVal_cell64 (fperm% hflat)))
    rw [heAEq, heBEq]
    have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
    have heLen : (mpolyEncodeExps A.terms ++ eTailA).length = alA * A.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA, ← hlenA, ← Nat.add_mul, halA]
    have hsumA : ia.toNat * A.nvars + A.nvars = (ia.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hsumB : ib.toNat * A.nvars + A.nvars = (ib.toNat + 1) * A.nvars := by
      rw [Nat.add_mul, Nat.one_mul]
    have hiaAl : ia.toNat < alA := Nat.lt_of_lt_of_le hia (hlenA ▸ halA ▸ Nat.le_add_right _ _)
    have hibAl : ib.toNat < alA := Nat.lt_of_lt_of_le hib (hlenA ▸ halA ▸ Nat.le_add_right _ _)
    have hptrA := ring_row_ptr (e := eA') hnvNat hiaAl hesBytesLt
    have hptrB := ring_row_ptr (e := eA') hnvNat hibAl hesBytesLt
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
        (off := ia.toNat * A.nvars) (len := A.nvars) (heLen.symm ▸ ring_row_le hiaAl)
      have hmF := hflat; rw [hFoc, hEq] at hmF
      rw [hptrA, hptrB, hEq]
      refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _,
        rfl, by rw [ring_len_td heLen hibAl, hnvNat], fperm% hmF, ?_⟩
      have hEqE : (A.terms[ia.toNat]'hia).exp = (A.terms[ib.toNat]'hib).exp := by congr 2
      rw [hEqE, mpolyExpCmp_refl] at hQ; exact hQ
    · left
      rw [hptrA, hptrB]
      by_cases hlt : ia.toNat < ib.toNat
      · have hoffLe : ia.toNat * A.nvars + A.nvars ≤ ib.toNat * A.nvars := by
          rw [hsumA]; exact Nat.mul_le_mul_right A.nvars hlt
        have hFoc2 := array32_slice_focus2 (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
          (off1 := ia.toNat * A.nvars) (off2 := ib.toNat * A.nvars) (len := A.nvars)
          hoffLe (heLen.symm ▸ ring_row_le hibAl)
        have hmF := hflat; rw [hFoc2] at hmF
        refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars,
          ((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _,
          by rw [ring_len_td heLen hiaAl, hnvNat], by rw [ring_len_td heLen hibAl, hnvNat],
          fperm% hmF, by rw [hdecA, hdecB]; exact hQ⟩
      · have hgt : ib.toNat < ia.toNat := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hEq)
        have hoffLe : ib.toNat * A.nvars + A.nvars ≤ ia.toNat * A.nvars := by
          rw [hsumB]; exact Nat.mul_le_mul_right A.nvars hgt
        have hFoc2 := array32_slice_focus2 (a := eA') (xs := mpolyEncodeExps A.terms ++ eTailA)
          (off1 := ib.toNat * A.nvars) (off2 := ia.toNat * A.nvars) (len := A.nvars)
          hoffLe (heLen.symm ▸ ring_row_le hiaAl)
        have hmF := hflat; rw [hFoc2] at hmF
        refine ⟨((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars,
          ((mpolyEncodeExps A.terms ++ eTailA).drop (ib.toNat * A.nvars)).take A.nvars, _,
          by rw [ring_len_td heLen hiaAl, hnvNat], by rw [ring_len_td heLen hibAl, hnvNat],
          fperm% hmF, by rw [hdecA, hdecB]; exact hQ⟩
  · left
    have hA' : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆
        (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ F ⋆ R)) m := fperm% hABm
    obtain ⟨cA', eA', hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, _, hetA,
        hesABytesLt, _, _, hflatA⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hA')
    have hB' : (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆
        (cell64 aPtr cA' ⋆ cell64 (aPtr + 8#64) eA' ⋆
         cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 alA) ⋆
         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         array64 cA' (hsA ++ cTailA) ⋆ array (t := i32) eA' (mpolyEncodeExps A.terms ++ eTailA) ⋆
         F ⋆ R)) m := fperm% hflatA
    obtain ⟨cB', eB', hsB, cTailB, eTailB, hlenEB, hu32B, hnvBLt, hlenB, halB, _, hetB,
        hesBBytesLt, _, _, hflatAll⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2) hB')
    have heAEq : eA = eA' :=
      Option.some.inj (heALd.symm.trans (loadVal_cell64 (fperm% hflatAll)))
    have heBEq : eB = eB' :=
      Option.some.inj (heBLd.symm.trans (loadVal_cell64 (fperm% hflatAll)))
    subst heAEq; subst heBEq
    have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
    have heALen : (mpolyEncodeExps A.terms ++ eTailA).length = alA * A.nvars := by
      rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA, ← hlenA, ← Nat.add_mul, halA]
    have heBLen : (mpolyEncodeExps B.terms ++ eTailB).length = alB * A.nvars := by
      rw [hnvEq, List.length_append, mpolyEncodeExps_length hlenEB, hetB, ← hlenB, ← Nat.add_mul,
          halB]
    have hiaAl : ia.toNat < alA := Nat.lt_of_lt_of_le hia (hlenA ▸ halA ▸ Nat.le_add_right _ _)
    have hibAl : ib.toNat < alB := Nat.lt_of_lt_of_le hib (hlenB ▸ halB ▸ Nat.le_add_right _ _)
    have hptrA := ring_row_ptr (e := eA) hnvNat hiaAl hesABytesLt
    have hptrB := ring_row_ptr (e := eB) hnvNat hibAl (hnvEq ▸ hesBBytesLt)
    have hFocA := array32_slice_focus (a := eA) (xs := mpolyEncodeExps A.terms ++ eTailA)
      (off := ia.toNat * A.nvars) (len := A.nvars) (heALen.symm ▸ ring_row_le hiaAl)
    have hFocB := array32_slice_focus (a := eB) (xs := mpolyEncodeExps B.terms ++ eTailB)
      (off := ib.toNat * A.nvars) (len := A.nvars) (heBLen.symm ▸ ring_row_le hibAl)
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
      by rw [ring_len_td heALen hiaAl, hnvNat], by rw [ring_len_td heBLen hibAl, hnvNat],
      fperm% hmF, by rw [hdecA, hdecB]; exact hQ⟩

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
  have _ := hnvPos
  have hView : ∃ alA dA' F,
      (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ array (t := i32) eT esT ⋆ F) m ∧
      ∀ m' esT', (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ array (t := i32) eT esT' ⋆ F) m' →
        (array (t := i32) eT esT' ⋆
         FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' := by
    have hm1 : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
        (array (t := i32) eT esT ⋆ R)) m := fperm% hm
    rcases fmpzMpolyBinCapPre_view_ab hm1 with ⟨_, _, alA, dA', F, hA, hRep⟩ |
        ⟨_, alA, alB, dA', dB', F, hAB, hRep⟩
    · refine ⟨alA, dA', F ⋆ R, fperm% hA, fun m' esT' hm' => ?_⟩
      exact fperm% (hRep m' (array (t := i32) eT esT' ⋆ R) (fperm% hm'))
    · refine ⟨alA, dA', WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ F ⋆ R,
        fperm% hAB, fun m' esT' hm' => ?_⟩
      exact fperm% (hRep m' (array (t := i32) eT esT' ⋆ R) (fperm% hm'))
  obtain ⟨alA, dA', F, hmA, hRepBin⟩ := hView
  have hmA' : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ (array (t := i32) eT esT ⋆ F)) m :=
    fperm% hmA
  have hcanA : mpolyIsCanonical A := by
    rcases sep_iff.mp hmA' with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  obtain ⟨cA', eA', hsA, cTailA, eTailA, hlenEA, hu32A, hnvALt, hlenA, halA, hltA, hetA,
      hesABytesLt, hdenA, hDA', hflat⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hmA')
  have heAEq : eA = eA' :=
    Option.some.inj (heALd.symm.trans (loadVal_cell64 (fperm% hflat)))
  subst heAEq
  have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have heALen : (mpolyEncodeExps A.terms ++ eTailA).length = alA * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenEA, hetA, ← hlenA, ← Nat.add_mul, halA]
  have hiaAl : ia.toNat < alA := Nat.lt_of_lt_of_le hia (hlenA ▸ halA ▸ Nat.le_add_right _ _)
  have hptrO := ring_row_ptr (e := eT) hnvNat hout (hesTLen ▸ hesTBytesLt)
  have hptrI := ring_row_ptr (e := eA) hnvNat hiaAl hesABytesLt
  have hFocT := array32_slice_focus (a := eT) (xs := esT) (off := out.toNat * A.nvars)
    (len := A.nvars) (hesTLen.symm ▸ ring_row_le hout)
  have hFocA := array32_slice_focus (a := eA) (xs := mpolyEncodeExps A.terms ++ eTailA)
    (off := ia.toNat * A.nvars) (len := A.nvars) (heALen.symm ▸ ring_row_le hiaAl)
  have hrowA : ((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars =
      (A.terms[ia.toNat]'hia).exp.map (BitVec.ofNat 32) :=
    mpolyEncodeExps_row hlenEA ia.toNat hia
  have hmF := hflat; rw [hFocT, hFocA] at hmF
  rw [hptrO, hptrI]
  refine ⟨(esT.drop (out.toNat * A.nvars)).take A.nvars,
    ((mpolyEncodeExps A.terms ++ eTailA).drop (ia.toNat * A.nvars)).take A.nvars, _,
    by rw [ring_len_td hesTLen hout, hnvNat], by rw [ring_len_td heALen hiaAl, hnvNat],
    fperm% hmF, ?_⟩
  intro m' hm'
  let row := (A.terms[ia.toNat]'hia).exp.map (BitVec.ofNat 32)
  have hRepT := array32_slice_repack (a := eT) (xs := esT) (ys := row)
    (off := out.toNat * A.nvars) (len := A.nvars) (hesTLen.symm ▸ ring_row_le hout)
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
          dsimp only [row]; rw [← hrowA]; exact fperm% hm'
  rw [hRepT, ← hFocA] at hm1
  have hpackA : (WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆
      (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ row ++
        esT.drop (out.toNat * A.nvars + A.nvars)) ⋆ F)) m' :=
    fmpzMpolyAtCap_withDom_pack (p := aPtr) (cPtr := cA') (ePtr := eA)
      (hs := hsA) (cTail := cTailA) (eTail := eTailA)
      hcanA hu32A hnvALt hlenA halA hltA hetA hdenA hDA' (fperm% hm1)
  exact hCont m' (hRepBin m' _ (fperm% hpackA))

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
  have _ := hnvPos
  have hView : ∃ alB dB' F,
      (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ array (t := i32) eT esT ⋆ F) m ∧
      ∀ m' esT', (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ array (t := i32) eT esT' ⋆ F) m' →
        (array (t := i32) eT esT' ⋆
         FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m' := by
    have hm1 : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
        (array (t := i32) eT esT ⋆ R)) m := fperm% hm
    rcases fmpzMpolyBinCapPre_view_ab hm1 with ⟨hab, hAB, alA, dA', F, hA, hRep⟩ |
        ⟨_, alA, alB, dA', dB', F, hAB, hRep⟩
    · rw [hab, hAB] at hA
      refine ⟨alA, dA', F ⋆ R, fperm% hA, fun m' esT' hm' => ?_⟩
      rw [← hab, ← hAB] at hm'
      exact fperm% (hRep m' (array (t := i32) eT esT' ⋆ R) (fperm% hm'))
    · refine ⟨alB, dB', WithDom (FmpzMpolyAtCap st aPtr A alA) dA' ⋆ F ⋆ R,
        fperm% hAB, fun m' esT' hm' => ?_⟩
      exact fperm% (hRep m' (array (t := i32) eT esT' ⋆ R) (fperm% hm'))
  obtain ⟨alB, dB', F, hmB, hRepBin⟩ := hView
  have hmB' : (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆ (array (t := i32) eT esT ⋆ F)) m :=
    fperm% hmB
  have hcanB : mpolyIsCanonical B := by
    rcases sep_iff.mp hmB' with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
  obtain ⟨cB', eB', hsB, cTailB, eTailB, hlenEB, hu32B, hnvBLt, hlenB, halB, hltB, hetB,
      hesBBytesLt, hdenB, hDB', hflat⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2) hmB')
  have heBEq : eB = eB' :=
    Option.some.inj (heBLd.symm.trans (loadVal_cell64 (fperm% hflat)))
  subst heBEq
  have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hnvEq ▸ hnvBLt)]
  have heBLen : (mpolyEncodeExps B.terms ++ eTailB).length = alB * A.nvars := by
    rw [hnvEq, List.length_append, mpolyEncodeExps_length hlenEB, hetB, ← hlenB, ← Nat.add_mul,
        halB]
  have hibAl : ib.toNat < alB := Nat.lt_of_lt_of_le hib (hlenB ▸ halB ▸ Nat.le_add_right _ _)
  have hptrO := ring_row_ptr (e := eT) hnvNat hout (hesTLen ▸ hesTBytesLt)
  have hptrI := ring_row_ptr (e := eB) hnvNat hibAl (hnvEq ▸ hesBBytesLt)
  have hFocT := array32_slice_focus (a := eT) (xs := esT) (off := out.toNat * A.nvars)
    (len := A.nvars) (hesTLen.symm ▸ ring_row_le hout)
  have hFocB := array32_slice_focus (a := eB) (xs := mpolyEncodeExps B.terms ++ eTailB)
    (off := ib.toNat * A.nvars) (len := A.nvars) (heBLen.symm ▸ ring_row_le hibAl)
  have hrowB : ((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars =
      (B.terms[ib.toNat]'hib).exp.map (BitVec.ofNat 32) := by
    rw [hnvEq]; exact mpolyEncodeExps_row hlenEB ib.toNat hib
  have hmF := hflat; rw [hFocT, hFocB] at hmF
  rw [hptrO, hptrI]
  refine ⟨(esT.drop (out.toNat * A.nvars)).take A.nvars,
    ((mpolyEncodeExps B.terms ++ eTailB).drop (ib.toNat * A.nvars)).take A.nvars, _,
    by rw [ring_len_td hesTLen hout, hnvNat], by rw [ring_len_td heBLen hibAl, hnvNat],
    fperm% hmF, ?_⟩
  intro m' hm'
  let row := (B.terms[ib.toNat]'hib).exp.map (BitVec.ofNat 32)
  have hRepT := array32_slice_repack (a := eT) (xs := esT) (ys := row)
    (off := out.toNat * A.nvars) (len := A.nvars) (hesTLen.symm ▸ ring_row_le hout)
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
          dsimp only [row]; rw [← hrowB]; exact fperm% hm'
  rw [hRepT, ← hFocB] at hm1
  have hpackB : (WithDom (FmpzMpolyAtCap st bPtr B alB) dB' ⋆
      (array (t := i32) eT (esT.take (out.toNat * A.nvars) ++ row ++
        esT.drop (out.toNat * A.nvars + A.nvars)) ⋆ F)) m' :=
    fmpzMpolyAtCap_withDom_pack (p := bPtr) (cPtr := cB') (ePtr := eB)
      (hs := hsB) (cTail := cTailB) (eTail := eTailB)
      hcanB hu32B hnvBLt hlenB halB hltB hetB hdenB hDB' (fperm% hm1)
  exact hCont m' (hRepBin m' _ (fperm% hpackB))

/-! ## 2. Pure 2-Pointer Merge Invariant for `addsub` -/

private def addsubSgn (isSub : BitVec 64) : Int := if isSub = 0#64 then 1 else -1

private theorem addsub_coeff_eq (isSub : BitVec 64) (A B : FmpzMpoly) (e : MpolyExp) :
    mpolyCoeffAt (if isSub = 0#64 then mpolyAdd A B else mpolySub A B) e =
      mpolyTermsCoeffAt A.terms e + addsubSgn isSub * mpolyTermsCoeffAt B.terms e := by
  by_cases hs : isSub = 0#64
  · simp only [hs, ↓reduceIte, addsubSgn, Int.one_mul]; exact mpolyCoeffAt_add A B e
  · simp only [hs, ↓reduceIte, addsubSgn]
    rw [mpolyCoeffAt_sub A B e, ring_neg1_mul]; rfl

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
      mpolyExpCmp (outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt ho Nat.zero_lt_one)).exp
        (A.terms[ia]'hia).exp = .gt) ∧
    (∀ hib : ib < B.terms.length,
      mpolyExpCmp (outTs[out - 1]'(houtLen.symm ▸ Nat.sub_lt ho Nat.zero_lt_one)).exp
        (B.terms[ib]'hib).exp = .gt)) ∧
  (∀ e, mpolyTermsCoeffAt outTs e + mpolyTermsCoeffAt (A.terms.drop ia) e +
        addsubSgn isSub * mpolyTermsCoeffAt (B.terms.drop ib) e =
        mpolyTermsCoeffAt A.terms e + addsubSgn isSub * mpolyTermsCoeffAt B.terms e)

private theorem mpolyAddSub_inv_init {st : PoolState} {A B : FmpzMpoly} {isSub : BitVec 64}
    {cap : Nat} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    (hcs : cs.length = cap) (hes : es.length = cap * A.nvars) :
    MpolyAddSubInv st A B isSub cap 0 0 0 [] cs es :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl 0, rfl, hcs, hes,
   ⟨(fun _ h => by cases h), trivial⟩, (fun _ h => by cases h),
   trivial, by simp [mpolyEncodeExps], fun ho => absurd ho (Nat.lt_irrefl 0),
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
  have houtLt : out < cap := ring_out_lt houtLe (Or.inl ⟨hia, hibLe⟩) hcap
  refine ⟨hia, hibLe, by rw [Nat.add_right_comm]; exact Nat.succ_le_succ houtLe,
    by simp [houtLen], by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term hcanO (hcanA.1 ta htaMem).1 (hcanA.1 ta htaMem).2 (fun hne => by
      have ho : 0 < out := by rw [← houtLen]; exact list_length_pos_of_ne_nil hne
      simpa [houtLen] using (hgtO ho).1 hia),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32A ta htaMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen, houtLt]), List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _
    have h1 : ((outTs ++ [ta])[out]'(by simp [houtLen])).exp = ta.exp := by
      rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen]
    simp only [Nat.add_sub_cancel]; rw [h1]
    exact ⟨fun hia1 => mpolyTermsSorted_getElem_lt hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1,
      fun hib1 => hgtB hib1⟩
  · intro e; have hc := hcf e; rw [hdropA, mpolyTermsCoeffAt_cons] at hc
    rw [mpolyTermsCoeffAt_append_singleton]; dsimp only [ta] at hc ⊢
    rw [← Int.add_assoc (mpolyTermsCoeffAt outTs e)] at hc; exact hc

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
    dsimp only [tb', addsubSgn]
    by_cases hs : isSub = 0#64
    · simp only [hs, ↓reduceIte, Int.one_mul]; exact hbNz
    · simp only [hs, ↓reduceIte, ring_neg1_mul]
      exact fun h => hbNz (by
        have h' := congrArg (-·) h; rw [Int.neg_neg, Int.neg_zero] at h'; exact h')
  have hdropB : B.terms.drop ib = tb :: B.terms.drop (ib + 1) := List.drop_eq_getElem_cons hib
  have houtLt : out < cap := ring_out_lt houtLe (Or.inr ⟨hiaLe, hib⟩) hcap
  refine ⟨hiaLe, hib, Nat.succ_le_succ houtLe, by simp [houtLen], by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term hcanO htb'Nz ((hcanB.1 tb htbMem).2.trans hnvEq.symm) (fun hne =>
      by
      have ho : 0 < out := by rw [← houtLen]; exact list_length_pos_of_ne_nil hne
      simpa [houtLen, tb'] using (hgtO ho).2 hib),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32B tb htbMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen, houtLt]), List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _
    have h1 : ((outTs ++ [tb'])[out]'(by simp [houtLen])).exp = tb.exp := by
      rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen, tb']
    simp only [Nat.add_sub_cancel]; rw [h1]
    exact ⟨fun hia1 => hgtA hia1,
      fun hib1 => mpolyTermsSorted_getElem_lt hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1⟩
  · intro e; have hc := hcf e; rw [hdropB, mpolyTermsCoeffAt_cons, Int.mul_add] at hc
    rw [mpolyTermsCoeffAt_append_singleton]; dsimp only [tb', tb] at hc ⊢
    by_cases he : (B.terms[ib]'hib).exp = e
    · simp only [he, ↓reduceIte] at hc ⊢
      rw [Int.add_right_comm (mpolyTermsCoeffAt outTs e), Int.add_assoc _ (_ * _)]
      exact hc
    · simp only [he, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add] at hc ⊢; exact hc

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
  refine ⟨hia, hib, Nat.le_trans houtLe (Nat.le_trans (Nat.le_add_right _ 1)
    (by rw [Nat.add_right_comm]; exact Nat.le_succ _)),
    houtLen, hcsLen, hesLen, hcanO, hu32O, hdenO, hpE, ?_, ?_⟩
  · intro ho; refine ⟨fun hia1 => ?_, fun hib1 => ?_⟩
    · exact mpolyExpCmp_gt_trans ((hgtO ho).1 hia)
        (mpolyTermsSorted_getElem_lt hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1)
    · exact mpolyExpCmp_gt_trans ((hgtO ho).2 hib)
        (mpolyTermsSorted_getElem_lt hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1)
  · intro e; have hc := hcf e
    rw [hdropA, hdropB, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons, Int.mul_add, hexp] at hc
    by_cases he : (B.terms[ib]'hib).exp = e
    · simp only [he, ↓reduceIte] at hc
      have hre : mpolyTermsCoeffAt outTs e + ((A.terms[ia]'hia).coeff +
          mpolyTermsCoeffAt (A.terms.drop (ia + 1)) e) +
          (addsubSgn isSub * (B.terms[ib]'hib).coeff +
           addsubSgn isSub * mpolyTermsCoeffAt (B.terms.drop (ib + 1)) e) =
          mpolyTermsCoeffAt outTs e + mpolyTermsCoeffAt (A.terms.drop (ia + 1)) e +
          addsubSgn isSub * mpolyTermsCoeffAt (B.terms.drop (ib + 1)) e +
          ((A.terms[ia]'hia).coeff + addsubSgn isSub * (B.terms[ib]'hib).coeff) := by
        ac_rfl
      rw [hre, hsum0, Int.add_zero] at hc; exact hc
    · simp only [he, ↓reduceIte, Int.mul_zero, Int.zero_add] at hc; exact hc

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
  have houtLt : out < cap := ring_out_lt houtLe (Or.inl ⟨hia, hibLe⟩) hcap
  refine ⟨hia, hib, Nat.le_trans (Nat.succ_le_succ houtLe)
    (by rw [Nat.add_right_comm]; exact Nat.le_succ _), by simp [houtLen], by simp [hcsLen], hes'Len,
    mpolyIsCanonical_append_term hcanO hsumNz (hcanA.1 ta htaMem).2 (fun hne => by
      have ho : 0 < out := by rw [← houtLen]; exact list_length_pos_of_ne_nil hne
      simpa [houtLen, tNew] using (hgtO ho).1 hia),
    ?_, ?_, hes'Pref, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hu32O u h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hu32A ta htaMem
  · rw [List.take_succ_eq_append_getElem (by simp [hcsLen, houtLt]), List.getElem_set_self,
      list_take_set_of_le (Nat.le_refl out), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hdenO ⟨hdch, trivial⟩
  · intro _
    have h1 : ((outTs ++ [tNew])[out]'(by simp [houtLen])).exp = ta.exp := by
      rw [List.getElem_append_right (Nat.le_of_eq houtLen)]; simp [houtLen, tNew]
    simp only [Nat.add_sub_cancel]; rw [h1]
    exact ⟨fun hia1 => mpolyTermsSorted_getElem_lt hcanA.2 ia (ia + 1) (Nat.lt_succ_self ia) hia1,
      fun hib1 => hexp ▸ mpolyTermsSorted_getElem_lt hcanB.2 ib (ib + 1) (Nat.lt_succ_self ib) hib1⟩
  · intro e; have hc := hcf e
    rw [hdropA, hdropB, mpolyTermsCoeffAt_cons, mpolyTermsCoeffAt_cons, Int.mul_add, hexp] at hc
    rw [mpolyTermsCoeffAt_append_singleton]; dsimp only [tNew, ta, tb] at hc ⊢; rw [hexp]
    by_cases he : (B.terms[ib]'hib).exp = e
    · simp only [he, ↓reduceIte] at hc ⊢
      have hre : mpolyTermsCoeffAt outTs e + ((A.terms[ia]'hia).coeff +
          addsubSgn isSub * (B.terms[ib]'hib).coeff) +
          mpolyTermsCoeffAt (A.terms.drop (ia + 1)) e +
          addsubSgn isSub * mpolyTermsCoeffAt (B.terms.drop (ib + 1)) e =
          mpolyTermsCoeffAt outTs e + ((A.terms[ia]'hia).coeff +
          mpolyTermsCoeffAt (A.terms.drop (ia + 1)) e) +
          (addsubSgn isSub * (B.terms[ib]'hib).coeff +
           addsubSgn isSub * mpolyTermsCoeffAt (B.terms.drop (ib + 1)) e) := by ac_rfl
      rw [hre]; exact hc
    · simp only [he, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add] at hc ⊢; exact hc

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
  have honvLe : out * nv ≤ esL.length := hesLen.symm ▸ Nat.mul_le_mul_right nv (Nat.le_of_lt hout)
  refine ⟨by rw [List.length_append, List.length_append, List.length_take_of_le honvLe,
      List.length_drop, hesLen, hrowL, hsum, Nat.add_sub_of_le hb], ?_⟩
  rw [← hsum, List.take_left' (by rw [List.length_append, List.length_take_of_le honvLe, hrowL]),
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

private noncomputable abbrev ringELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | e => e

private noncomputable abbrev ringELoad64 (v : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | e => e

private noncomputable abbrev ringECall64 (v : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | e => e

private noncomputable abbrev ringEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | e => e

private noncomputable abbrev ringEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | e => e

private noncomputable abbrev ringEGrp0Body (J : Cont []) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | e => e

private noncomputable abbrev ringEGrp0Entry (J : Cont []) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ())
  | e => e

private noncomputable abbrev ringEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ())
  | e => e

private noncomputable abbrev ringEGrp3Body (J : Cont [i64, i64, i64]) (a b c : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) bodies _ =>
    (bodies (J, ())).get .here (a, b, c, ())
  | e => e

private noncomputable abbrev ringEGrp3Entry (J : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) _ k => k (J, ())
  | e => e

private noncomputable abbrev addsubLoopBody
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

private noncomputable abbrev addsubTailExpr
    (ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp ia ib out : Val i64) :
    Expr Val Cont [i64] :=
  addsubLoopBody ctx resPtr aPtr bPtr isSub nv la lb arena pool savedTop tmp
    (fun _ _ => True) ia ib out
    |> ringEGrp0Body (fun _ _ => True)

private noncomputable abbrev addsubCmpLeExpr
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
      (Nat.zero_le _) (hcsLL ▸ hcapLt) hnvALt (by rw [hcsLL, hesLL])
      (by intro k; rw [hDT k, hcsLL, hesLL])
      (by rw [hcsLL]; exact fperm% hml)
  have hEmpty : (MemDom (fun _ => False) ⋆ WithDom (FmpzMpolyBufAt tmp A.nvars 0 csL esL) dTmp ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ BiPool.At pool stl ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) ml := by
    rw [memDom_empty]; exact fperm% hbuf
  obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
    (dTmp := dTmp) (dDead := fun _ => False) (m := ml) hwfF hExtF
    (by intro k; simpa using hConsF k) (fperm% hEmpty)
  fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx), fmpzMpolyBinCapPre_to_fail] at hmRel
  exact ⟨hstTop, hQ0 (fperm% hmRel)⟩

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
  obtain ⟨hstL, hml1⟩ := store_cell64 (a := tmp + 16#64) (m := ml) out (fperm% hml)
  have houtLeCap : out.toNat ≤ cap := Nat.le_trans houtLe hcapLe
  have houtBv : out = BitVec.ofNat 64 outTs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [houtLen, ring_bv64_lt56 (Nat.lt_of_le_of_lt (houtLen ▸ houtLeCap) hcapLt)]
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
      (by rw [List.length_take_of_le (hcsLL ▸ houtLeCap), houtLen])
      (by rw [List.length_take_of_le (hcsLL ▸ houtLeCap), List.length_drop, hcsLL,
        Nat.add_sub_of_le houtLeCap])
      hcapLt
      (by rw [List.length_drop, List.length_drop, hesLL, hcsLL, Nat.sub_mul])
      hdenO hDT ?_
    rw [← houtBv, ← hcsSp, ← hesSp]; exact fperm% hml1
  exact ⟨hstL, fperm% hpackT⟩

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
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := ring_bv64_lt56 hlaLt
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := ring_bv64_lt56 hlbLt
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
        hDone2.elim (fun h => absurd h (Nat.ne_of_lt hia2Lt)) id
      have hia2' : (ia2 + 1#64).toNat = ia2.toNat + 1 := ring_bv64_add1 hia2Lt hlaLt
      have hout2Lt : out2.toNat < cap := ring_out_lt hInv2.2.2.1 (Or.inl ⟨hia2Lt, hInv2.2.1⟩) hcapLe
      have hout2' : (out2 + 1#64).toNat = out2.toNat + 1 := ring_bv64_add1 hout2Lt hcapLt
      obtain ⟨_, _, _, _, _, _, cA2, eA2, hsA2, hlenA2, hdenA2, hldCA2, hldEA2, hldAi2⟩ :=
        fmpzMpolyBinCapPre_read_a (fperm% hml2)
      have hia2A : ia2.toNat < hsA2.length := hlenA2.symm ▸ hia2Lt
      have hldCT : loadVal ml2 i64 tmp = some cT := loadVal_cell64 (fperm% hml2)
      have hdAi2 : BigInt.Denotes stl2 (hsA2[ia2.toNat]'hia2A)
          (A.terms[ia2.toNat]'hia2Lt).coeff := by
        have h := BigIntListDenotes.getElem hdenA2 ia2.toNat hia2A (by simp [hia2Lt])
        simpa [List.getElem_map] using h
      obtain ⟨hstC, hml2a⟩ := array64_store_idx_mp (i := out2)
        (v := hsA2[ia2.toNat]'hia2A) (hInv2.2.2.2.2.1.symm ▸ hout2Lt) (fperm% hml2)
      refine ⟨cT, hldCT, cA2, hldCA2, hsA2[ia2.toNat]'hia2A, hldAi2 ia2 hia2Lt, hstC, ?_⟩
      refine wp_join0 (fun ml2b =>
        ∃ esL2' : List (BitVec 32),
          esL2'.length = cap * A.nvars ∧
          esL2'.take ((out2.toNat + 1) * A.nvars) =
            mpolyEncodeExps (outTs2 ++ [A.terms[ia2.toNat]'hia2Lt]) ∧
          (BiPool.At pool stl2 ⋆ array64 cT (csL2.set out2.toNat (hsA2[ia2.toNat]'hia2A)) ⋆
           array (t := i32) eT esL2' ⋆
           FmpzMpolyBinCapPre stl2 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
           FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
           cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
           cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) ml2b)
        (fun _ ml2b ⟨esL2', hesL2'L, hpref2', hml2b⟩ => by
          simp only [Blocks.get]; fsteps_straight
          have hStep := mpolyAddSub_step_take_a hcanA hu32A hcapLe hia2Lt hdAi2
            (fun h => absurd (hibEq ▸ h) (Nat.lt_irrefl _)) hesL2'L hpref2' hInv2
          exact hBack (ia2 + 1#64) (out2 + 1#64) ml2b (by rw [hia2']; exact ring_sub_dec hia2Lt)
            ⟨Or.inr hibEq, stl2, _, _, esL2', hwf2, hExt2,
             by rw [hia2', hout2']; exact hStep, hml2b⟩)
        (fun J2 hJ2 => ?_)
      fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
        have hldET : loadVal (storeMem ml2 i64 (cT + out2 * 8#64) (hsA2[ia2.toNat]'hia2A))
            i64 (tmp + 8#64) = some eT := loadVal_cell64 (fperm% hml2a)
        obtain ⟨_, _, _, _, _, _, _, eA2', _, _, _, _, hldEA2', _⟩ :=
          fmpzMpolyBinCapPre_read_a (m :=
                storeMem ml2 i64 (cT + out2 * 8#64) (hsA2[ia2.toNat]'hia2A))
            (fperm% hml2a)
        fsteps_straight; refine ⟨eT, hldET, ?_⟩; fsteps_straight; refine ⟨eA2', hldEA2', ?_⟩
        fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
        have hInvEs := hInv2.2.2.2.2.2.1
        refine fmpzMpolyBinCapPre_focus_expCopy_a (A := A) (B := B) (capT := cap)
          (m := storeMem ml2 i64 (cT + out2 * 8#64) (hsA2[ia2.toNat]'hia2A))
          hnvGt0 hout2Lt hia2Lt hInvEs (by rw [hInvEs]; exact hesT0BytesLt)
          hldEA2' (fperm% hml2a) (fun ml2b hml2b => ?_)
        obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok hout2Lt hInvEs
          (hcanA.1 _ (List.getElem_mem hia2Lt)).2 hInv2.2.2.2.2.2.2.2.2.2.1
        fsteps_straight; exact hJ2 ml2b ⟨_, hl', hp', fperm% hml2b⟩
      · have hnv0 : A.nvars = 0 := by
          have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
          rw [hnvANat] at this; exact this
        have hp0 : esL2.take ((out2.toNat + 1) * A.nvars) =
            mpolyEncodeExps (outTs2 ++ [A.terms[ia2.toNat]'hia2Lt]) := by
          rw [hnv0, ← hInv2.2.2.2.1]
          exact mpoly_addsub_exps_nv0_ok
            (fun u hu => (hInv2.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
            ((hcanA.1 _ (List.getElem_mem hia2Lt)).2.trans hnv0)
        fsteps_straight
        exact hJ2 (storeMem ml2 i64 (cT + out2 * 8#64) (hsA2[ia2.toNat]'hia2A))
          ⟨esL2, hInv2.2.2.2.2.2.1, hp0, fperm% hml2a⟩
    · rw [hlaNat] at hia2Ge
      have hia2Eq : ia2.toNat = A.terms.length := Nat.le_antisymm hInv2.1 hia2Ge
      fwhile_vars (μ := fun ib3 _ => B.terms.length - ib3.toNat)
        (inv := fun ib3 out3 ml3 => loopInv ia2 ib3 out3 ml3)
      · rintro ⟨stl3, outTs3, csL3, esL3, hwf3, hExt3, hInv3, hml3⟩
        fbranch hib3Lt hib3Ge
        · rw [hlbNat] at hib3Lt
          have hib3' : (ib3 + 1#64).toNat = ib3.toNat + 1 := ring_bv64_add1 hib3Lt hlbLt
          have hout3Lt : out3.toNat < cap :=
            ring_out_lt hInv3.2.2.1 (Or.inr ⟨hInv3.1, hib3Lt⟩) hcapLe
          have hout3' : (out3 + 1#64).toNat = out3.toNat + 1 := ring_bv64_add1 hout3Lt hcapLt
          obtain ⟨_, _, _, _, _, _, cB3, eB3, hsB3, hlenB3, hdenB3, hldCB3, hldEB3, hldBi3⟩ :=
            fmpzMpolyBinCapPre_read_b (fperm% hml3)
          have hib3B : ib3.toNat < hsB3.length := hlenB3.symm ▸ hib3Lt
          have hdBi3 : BigInt.Denotes stl3 (hsB3[ib3.toNat]'hib3B)
              (B.terms[ib3.toNat]'hib3Lt).coeff := by
            have h := BigIntListDenotes.getElem hdenB3 ib3.toNat hib3B (by simp [hib3Lt])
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
              have hldCT : loadVal ml3a i64 tmp = some cT := loadVal_cell64 (fperm% hml3a)
              obtain ⟨hstC, hml3b⟩ := array64_store_idx_mp (i := out3) (v := bc)
                (hInv3.2.2.2.2.1.symm ▸ hout3Lt) (fperm% hml3a)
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
                  simp only [Blocks.get]; fsteps_straight
                  have hStep := mpolyAddSub_step_take_b hnvEq hcanB hu32B hcapLe hib3Lt hdbc
                    (fun h => absurd (hia2Eq ▸ h) (Nat.lt_irrefl _)) hesL3'L hpref3'
                    (mpolyAddSub_inv_mono hExt3a hInv3)
                  exact hBack (ib3 + 1#64) (out3 + 1#64) ml3c
                    (by rw [hib3']; exact ring_sub_dec hib3Lt)
                    ⟨stl3a, _, _, esL3', hwf3a, hExt03a,
                     by rw [hib3', hout3']; exact hStep, hml3c⟩)
                (fun J3 hJ3 => ?_)
              fbranch hnvPos hnvZero
              · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                have hldET : loadVal (storeMem ml3a i64 (cT + out3 * 8#64) bc)
                    i64 (tmp + 8#64) = some eT := loadVal_cell64 (fperm% hml3b)
                obtain ⟨_, _, _, _, _, _, _, eB3', _, _, _, _, hldEB3', _⟩ :=
                  fmpzMpolyBinCapPre_read_b (m := storeMem ml3a i64 (cT + out3 * 8#64) bc)
                    (fperm% hml3b)
                fsteps_straight; refine ⟨eT, hldET, ?_⟩; fsteps_straight; refine ⟨eB3', hldEB3', ?_⟩
                fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
                have hInvEs := hInv3.2.2.2.2.2.1
                refine fmpzMpolyBinCapPre_focus_expCopy_b (A := A) (B := B) (capT := cap)
                  (m := storeMem ml3a i64 (cT + out3 * 8#64) bc)
                  hnvEq hnvGt0 hout3Lt hib3Lt hInvEs
                  (by rw [hInvEs]; exact hesT0BytesLt)
                  hldEB3' (fperm% hml3b) (fun ml3c hml3c => ?_)
                obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok (t := tb3)
                  hout3Lt hInvEs ((hcanB.1 _ (List.getElem_mem hib3Lt)).2.trans hnvEq.symm)
                  hInv3.2.2.2.2.2.2.2.2.2.1
                fsteps_straight; exact hJ3 ml3c ⟨_, hl', hp', fperm% hml3c⟩
              · have hnv0 : A.nvars = 0 := by
                  have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                  rw [hnvANat] at this; exact this
                have hp0 : esL3.take ((out3.toNat + 1) * A.nvars) =
                    mpolyEncodeExps (outTs3 ++ [tb3]) := by
                  rw [hnv0, ← hInv3.2.2.2.1]
                  exact mpoly_addsub_exps_nv0_ok
                    (fun u hu => (hInv3.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                    (((hcanB.1 _ (List.getElem_mem hib3Lt)).2.trans hnvEq.symm).trans hnv0)
                fsteps_straight
                exact hJ3 (storeMem ml3a i64 (cT + out3 * 8#64) bc)
                  ⟨esL3, hInv3.2.2.2.2.2.1, hp0, fperm% hml3b⟩
          · fbranch hsubNz hsubZ
            · refine ⟨cB3, hldCB3, hsB3[ib3.toNat]'hib3B, hldBi3 ib3 hib3Lt, ?_⟩
              refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stl3, (B.terms[ib3.toNat]'hib3Lt).coeff, _, hwf3, hdBi3,
                fperm% hml3, ?_⟩
              dsimp only; intro res stl3a ml3a hwf3a hExt3a hres hml3a
              fsep_apply [FmpzMpolyBinCapPre.mono hExt3a] at hml3a
              have hsgn : -(B.terms[ib3.toNat]'hib3Lt).coeff =
                  addsubSgn isSub * (B.terms[ib3.toNat]'hib3Lt).coeff := by
                have hsubNe : isSub ≠ 0#64 := hsubNz
                dsimp only [addsubSgn]; simp only [hsubNe, ↓reduceIte, ring_neg1_mul]
              rw [hsgn] at hres
              exact hJ res ml3a ⟨stl3a, hwf3a, hExt3a, hres, fperm% hml3a⟩
            · refine ⟨cB3, hldCB3, hsB3[ib3.toNat]'hib3B, hldBi3 ib3 hib3Lt, ?_⟩
              have hsgn : (B.terms[ib3.toNat]'hib3Lt).coeff =
                  addsubSgn isSub * (B.terms[ib3.toNat]'hib3Lt).coeff := by
                have hsubEq : isSub = 0#64 := hsubZ
                dsimp only [addsubSgn]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
              exact hJ (hsB3[ib3.toNat]'hib3B) ml3 ⟨stl3, hwf3, PoolState.Extends.refl stl3,
                Or.inr (hsgn ▸ hdBi3), hml3⟩
        · rw [hlbNat] at hib3Ge
          have hib3Eq : ib3.toNat = B.terms.length := Nat.le_antisymm hInv3.2.1 hib3Ge
          rw [hia2Eq, hib3Eq] at hInv3
          obtain ⟨hstL, hmlEnd⟩ :=
            addsub_finish_tmp hnvEq hcanA hcanB hnvALt hcapLt hcapLe hDT hInv3 hml3
          let mEnd := storeMem ml3 i64 (tmp + 16#64) out3
          have hmlEnd' : (WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
              FmpzMpolyBinCapPre stl3 resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
              FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
              cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R) mEnd := hmlEnd
          obtain ⟨nvRes, hExtRes⟩ := fmpzMpolyBinCapPre_extract_res (fperm% hmlEnd')
          have hBufR : ∃ nR csR esR, csR.length = allocRes ∧
              (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
               (FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R)) mEnd := by
            rcases sep_iff.mp (fperm% hExtRes :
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
          have hallocRNat : (BitVec.ofNat 64 allocRes).toNat = allocRes :=
            ring_bv64_lt56 (hcsRLen ▸ hcsRLt)
          have hldNvR : loadVal mEnd i64 (resPtr + 32#64) = some (BitVec.ofNat 64 nvRes) :=
            loadVal_cell64 (fperm% hflatR)
          have hldAlR : loadVal mEnd i64 (resPtr + 24#64) = some (BitVec.ofNat 64 allocRes) := by
            rw [hcsRLen] at hflatR; exact loadVal_cell64 (fperm% hflatR)
          have hResLenEq : Res.terms.length = out3.toNat := by
            have h := mpolyAddSub_inv_done hnvEq hcanA hcanB hInv3
            dsimp only [Res]; rw [← h]; exact hInv3.2.2.2.1
          have hResNvEq : Res.nvars = A.nvars := by
            have h := mpolyAddSub_inv_done hnvEq hcanA hcanB hInv3
            dsimp only [Res]; rw [← h]
          refine ⟨hstL, ?_⟩; dsimp only [lift2]
          refine wp_join0_same (nvRes ≠ A.nvars ∨ allocRes < Res.terms.length)
            (fun _ _ => ?_) (fun Jst hJst => ?_)
          · simp only [Blocks.get]; fsteps_straight
            have hEmpty : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom (fun _ => False) ⋆
                WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
                FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R)) mEnd := by
              rw [memDom_empty]; exact fperm% hExtRes
            obtain ⟨cT', eT', ar', dRes', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
              hwf', hExt', hCons', hmPost⟩ :=
              fmpzMpolyBinCap_steal_tmp hwfF hExtF (by intro k; simpa using hConsF k) hEmpty
            have hout3Eq : out3 = BitVec.ofNat 64 Res.terms.length := by
              apply BitVec.eq_of_toNat_eq
              rw [hResLenEq, ring_bv64_lt56
                (Nat.lt_of_le_of_lt (Nat.le_trans hInv3.2.2.1 hcapLe) hcapLt)]
            rw [← hout3Eq] at h3 hs3 hs4 hmPost
            rw [hResNvEq] at hmPost
            fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx)] at hmPost
            refine ⟨cT', h0, ?_⟩; fsteps_straight; refine ⟨hs0, ?_⟩
            fsteps_straight; refine ⟨eT', h1, ?_⟩; fsteps_straight; refine ⟨hs1, ?_⟩
            fsteps_straight; refine ⟨hs2, ?_⟩
            fsteps_straight; refine ⟨BitVec.ofNat 64 cap, h3, ?_⟩
            fsteps_straight; refine ⟨hs3, ?_⟩; fsteps_straight; refine ⟨hs4, ?_⟩
            dsimp only [Arg.val]; fsteps_straight
            exact (hQ 1#64 stl3 ar' cap dRes' _ (Or.inr rfl) hwf3 hExt3 hwf' hExt' hCons').1
              rfl (by dsimp only [mEnd] at hmPost; exact fperm% hmPost)
          · fsteps_straight; refine ⟨BitVec.ofNat 64 nvRes, hldNvR, ?_⟩
            fbranch hnvR_eq hnvR_ne
            · have hnvREqNat : nvRes = A.nvars := by
                have := congrArg BitVec.toNat hnvR_eq; rw [hnvRNat, hnvANat] at this; exact this
              fsteps_straight; refine ⟨BitVec.ofNat 64 allocRes, hldAlR, ?_⟩
              fbranch halGe halLt
              · have halGeNat : Res.terms.length ≤ allocRes := by
                  rw [hallocRNat] at halGe; rw [hResLenEq]; exact halGe
                have hNeTmp : resPtr ≠ tmp := by
                  have h1 := hExtRes
                  have h2 := sep_mono (P' := FmpzMpolySlot resPtr)
                    (fun _ hw => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1))
                    (fperm% h1 : (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆ _) mEnd)
                  have h3 := sep_mono (P' := FmpzMpolyAt stl3 tmp Res)
                    (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
                    (fperm% h2 : (WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆ _) mEnd)
                  exact fmpzMpolySlot_at_ne (m := mEnd) (fperm% h3)
                have hUnaryPre :
                  (FmpzMpolyUnaryCapPre stl3 resPtr tmp Res nvRes allocRes cap dRes dTmp ⋆
                    (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                     FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                     BiPool.At pool stl3 ⋆ R)) mEnd := by
                  unfold FmpzMpolyUnaryCapPre; simp only [hNeTmp, ↓reduceIte]; exact fperm% hExtRes
                fsteps_straight; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                refine ⟨stl3, arF, Res, nvRes, allocRes, cap, dRes, dTmp,
                  MemDom ar.retired ⋆
                  FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl3 ⋆ R,
                  hwf3, hwfF, by dsimp only [mEnd] at hUnaryPre; exact fperm% hUnaryPre, ?_⟩
                dsimp only; intro rcS arS allocS dResS mS hrcS hwfS hExtFS hConsFS hNoRealloc
                have ⟨hrc1, harEq, hdEq,
                      halEq⟩ := hNoRealloc (Or.inr ⟨by rw [hResNvEq, hnvREqNat], halGeNat⟩)
                refine ⟨fun _ hmS => ?_, fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
                subst arS; subst dResS; subst allocS
                unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hmS
                simp only [hNeTmp, ↓reduceIte] at hmS
                have hEmptyS : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                    MemDom (fun _ => False) ⋆
                    WithDom (FmpzMpolyAtCap stl3 tmp Res cap) dTmp ⋆
                    (WithDom (FmpzMpolyAtCap stl3 resPtr Res allocRes) dRes ⋆
                     FmpzMpolyBinCapRest stl3 resPtr aPtr bPtr A B allocA allocB dA dB ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                     BiPool.At pool stl3 ⋆ R)) mS := by
                  rw [memDom_empty]; exact fperm% hmS
                obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
                  (dTmp := dTmp) (dDead := fun _ => False) (m := mS)
                  hwfF hExtF (by intro k; simpa using hConsF k) hEmptyS
                fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx)] at hmRel
                fsteps_straight; refine ⟨hstTop, ?_⟩; dsimp only [Arg.val, lift2]; fsteps_straight
                exact (hQ 1#64 stl3 ar allocRes dRes _ (Or.inr rfl) hwf3 hExt3 hwfAr
                  (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dRes)).1 rfl
                  (fperm% [FmpzMpolyBinCapPost] hmRel)
              · fsteps_straight
                exact hJst (Or.inr (by rw [hallocRNat] at halLt; rw [hResLenEq]; exact halLt))
            · fsteps_straight; exact hJst (Or.inl (fun h => hnvR_ne (by rw [h])))
      · fsteps_straight; exact hJ ib out2 ml2 ⟨stl2, outTs2, csL2, esL2, hwf2, hExt2, hInv2, hml2⟩
  · fsteps_straight; exact hJ ia out ml ⟨hDone, stl, outTs, csL, esL, hwfL, hExtL, hInv, hml⟩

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
      loadVal ml i64 (cAL + i * 8#64) = some (hsAL[i.toNat]'(hlenAL.symm ▸ hi)))
    (hldBiL : ∀ i (hi : i.toNat < B.terms.length),
      loadVal ml i64 (cBL + i * 8#64) = some (hsBL[i.toNat]'(hlenBL.symm ▸ hi)))
    (hdAiL : BigInt.Denotes stl (hsAL[ia.toNat]'(hlenAL.symm ▸ hiaLt))
      (A.terms[ia.toNat]'hiaLt).coeff)
    (hdBiL : BigInt.Denotes stl (hsBL[ib.toNat]'(hlenBL.symm ▸ hibLt))
      (B.terms[ib.toNat]'hibLt).coeff)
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
  have houtLt : out.toNat < cap := ring_out_lt hInv.2.2.1 (Or.inl ⟨hiaLt, hInv.2.1⟩) hcapLe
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
        have hldCT : loadVal ml1 i64 tmp = some cT := loadVal_cell64 (fperm% hml1)
        obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := out) (v := bc)
          (hInv.2.2.2.2.1.symm ▸ houtLt) (fperm% hml1)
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
            simp only [Blocks.get]; fsteps_straight
            have hStep := mpolyAddSub_step_take_b hnvEq hcanB hu32B hcapLe hibLt hdbc
              (fun _ => hgtBA) hesL'L hpref' (mpolyAddSub_inv_mono hExt1 hInv)
            exact hJStep1 ia (ib + 1#64) (out + 1#64) ml1b
              ⟨by rw [hib']; exact Nat.add_lt_add_left (ring_sub_dec hibLt) _,
               stl1, _, _, esL', hwf1, hExt01, by rw [hib', hout']; exact hStep, hml1b⟩)
          (fun J1 hJ1 => ?_)
        fbranch hnvPos hnvZero
        · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
          have hldET : loadVal (storeMem ml1 i64 (cT + out * 8#64) bc)
              i64 (tmp + 8#64) = some eT := loadVal_cell64 (fperm% hml1a)
          obtain ⟨_, _, _, _, _, _, _, eB', _, _, _, _, hldEB', _⟩ :=
            fmpzMpolyBinCapPre_read_b (m := storeMem ml1 i64 (cT + out * 8#64) bc) (fperm% hml1a)
          fsteps_straight; refine ⟨eT, hldET, ?_⟩; fsteps_straight; refine ⟨eB', hldEB', ?_⟩
          fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
          have hInvEs := hInv.2.2.2.2.2.1
          refine fmpzMpolyBinCapPre_focus_expCopy_b (A := A) (B := B) (capT := cap)
            (m := storeMem ml1 i64 (cT + out * 8#64) bc)
            hnvEq hnvGt0 houtLt hibLt hInvEs
            (by rw [hInvEs]; exact hesT0BytesLt)
            hldEB' (fperm% hml1a) (fun ml1b hml1b => ?_)
          obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok (t := tb')
            houtLt hInvEs ((hcanB.1 _ (List.getElem_mem hibLt)).2.trans hnvEq.symm)
            hInv.2.2.2.2.2.2.2.2.2.1
          fsteps_straight; exact hJ1 ml1b ⟨_, hl', hp', fperm% hml1b⟩
        · have hnv0 : A.nvars = 0 := by
            have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
            rw [hnvANat] at this; exact this
          have hp0 : esL.take ((out.toNat + 1) * A.nvars) =
              mpolyEncodeExps (outTs ++ [tb']) := by
            rw [hnv0, ← hInv.2.2.2.1]
            exact mpoly_addsub_exps_nv0_ok
              (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
              (((hcanB.1 _ (List.getElem_mem hibLt)).2.trans hnvEq.symm).trans hnv0)
          fsteps_straight
          exact hJ1 (storeMem ml1 i64 (cT + out * 8#64) bc)
            ⟨esL, hInv.2.2.2.2.2.1, hp0, fperm% hml1a⟩
    · fbranch hsubNz hsubZ
      · refine ⟨cBL, hldCBL, hsBL[ib.toNat]'(hlenBL.symm ▸ hibLt), hldBiL ib hibLt, ?_⟩
        refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (B.terms[ib.toNat]'hibLt).coeff, _, hwfL, hdBiL, fperm% hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        fsep_apply [FmpzMpolyBinCapPre.mono hExt1] at hml1
        have hsgn : -(B.terms[ib.toNat]'hibLt).coeff =
            addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubNe : isSub ≠ 0#64 := hsubNz
          dsimp only [addsubSgn]; simp only [hsubNe, ↓reduceIte, ring_neg1_mul]
        rw [hsgn] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, fperm% hml1⟩
      · refine ⟨cBL, hldCBL, hsBL[ib.toNat]'(hlenBL.symm ▸ hibLt), hldBiL ib hibLt, ?_⟩
        have hsgn : (B.terms[ib.toNat]'hibLt).coeff =
            addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubEq : isSub = 0#64 := hsubZ
          dsimp only [addsubSgn]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
        exact hJ (hsBL[ib.toNat]'(hlenBL.symm ▸ hibLt)) ml ⟨stl, hwfL, PoolState.Extends.refl stl,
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
          exact hJStep1 (ia + 1#64) (ib + 1#64) out' ml2
            ⟨by rw [hia', hib']; exact Nat.add_lt_add (ring_sub_dec hiaLt) (ring_sub_dec hibLt),
             hInvOut'⟩
        · fbranch hchNe1 hchEq1
          · have hsumNz : (A.terms[ia.toNat]'hiaLt).coeff +
                addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff ≠ 0 :=
              fun h => hchNe1 ((BigInt.Denotes.eq_one_iff hdch).mpr h)
            have hldCT : loadVal ml1 i64 tmp = some cT := loadVal_cell64 (fperm% hml1)
            obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := out) (v := ch)
              (hInv.2.2.2.2.1.symm ▸ houtLt) (fperm% hml1)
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
                simp only [Blocks.get]; fsteps_straight
                have hStep := mpolyAddSub_step_eq_nz hcanA hcanB hu32A hcapLe hiaLt hibLt
                  heqOrd hdch hsumNz hesL'L hpref' (mpolyAddSub_inv_mono hExt1 hInv)
                exact hJ (out + 1#64) ml1b ⟨stl1, _, _, esL', hwf1, hExt01,
                  by rw [hia', hib', hout']; exact hStep, hml1b⟩)
              (fun J1 hJ1 => ?_)
            fbranch hnvPos hnvZero
            · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
              have hldET : loadVal (storeMem ml1 i64 (cT + out * 8#64) ch)
                  i64 (tmp + 8#64) = some eT := loadVal_cell64 (fperm% hml1a)
              obtain ⟨_, _, _, _, _, _, _, eA', _, _, _, _, hldEA', _⟩ :=
                fmpzMpolyBinCapPre_read_a (m := storeMem ml1 i64 (cT + out * 8#64) ch)
                  (fperm% hml1a)
              fsteps_straight; refine ⟨eT, hldET, ?_⟩; fsteps_straight; refine ⟨eA', hldEA', ?_⟩
              fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
              have hInvEs := hInv.2.2.2.2.2.1
              refine fmpzMpolyBinCapPre_focus_expCopy_a (A := A) (B := B) (capT := cap)
                (m := storeMem ml1 i64 (cT + out * 8#64) ch)
                hnvGt0 houtLt hiaLt hInvEs
                (by rw [hInvEs]; exact hesT0BytesLt)
                hldEA' (fperm% hml1a) (fun ml1b hml1b => ?_)
              obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok (t := tNew)
                houtLt hInvEs (hcanA.1 _ (List.getElem_mem hiaLt)).2
                hInv.2.2.2.2.2.2.2.2.2.1
              fsteps_straight; exact hJ1 ml1b ⟨_, hl', hp', fperm% hml1b⟩
            · have hnv0 : A.nvars = 0 := by
                have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                rw [hnvANat] at this; exact this
              have hp0 : esL.take ((out.toNat + 1) * A.nvars) =
                  mpolyEncodeExps (outTs ++ [tNew]) := by
                rw [hnv0, ← hInv.2.2.2.1]
                exact mpoly_addsub_exps_nv0_ok
                  (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                  ((hcanA.1 _ (List.getElem_mem hiaLt)).2.trans hnv0)
              fsteps_straight
              exact hJ1 (storeMem ml1 i64 (cT + out * 8#64) ch)
                ⟨esL, hInv.2.2.2.2.2.1, hp0, fperm% hml1a⟩
          · have hsum0 : (A.terms[ia.toNat]'hiaLt).coeff +
                addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff = 0 :=
              (BigInt.Denotes.eq_one_iff hdch).mp hchEq1
            have hStep := mpolyAddSub_step_eq_zero hcanA hcanB hiaLt hibLt
              heqOrd hsum0 (mpolyAddSub_inv_mono hExt1 hInv)
            exact hJ out ml1 ⟨stl1, outTs, csL, esL, hwf1, hExt01,
              by rw [hia', hib']; exact hStep, hml1⟩
    · fbranch hsubNz hsubZ
      · refine ⟨cAL, hldCAL, hsAL[ia.toNat]'(hlenAL.symm ▸ hiaLt), hldAiL ia hiaLt,
          cBL, hldCBL, hsBL[ib.toNat]'(hlenBL.symm ▸ hibLt), hldBiL ib hibLt, ?_⟩
        refine wp_call_spec hSubOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (A.terms[ia.toNat]'hiaLt).coeff,
          (B.terms[ib.toNat]'hibLt).coeff, _, hwfL, hdAiL, hdBiL, fperm% hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        fsep_apply [FmpzMpolyBinCapPre.mono hExt1] at hml1
        have hsgn : (A.terms[ia.toNat]'hiaLt).coeff - (B.terms[ib.toNat]'hibLt).coeff =
            (A.terms[ia.toNat]'hiaLt).coeff +
              addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubNe : isSub ≠ 0#64 := hsubNz
          dsimp only [addsubSgn]; simp only [hsubNe, ↓reduceIte, ring_neg1_mul]; rfl
        rw [hsgn] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, fperm% hml1⟩
      · refine ⟨cAL, hldCAL, hsAL[ia.toNat]'(hlenAL.symm ▸ hiaLt), hldAiL ia hiaLt,
          cBL, hldCBL, hsBL[ib.toNat]'(hlenBL.symm ▸ hibLt), hldBiL ib hibLt, ?_⟩
        refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, (A.terms[ia.toNat]'hiaLt).coeff,
          (B.terms[ib.toNat]'hibLt).coeff, _, hwfL, hdAiL, hdBiL, fperm% hml, ?_⟩
        dsimp only; intro res stl1 ml1 hwf1 hExt1 hres hml1
        fsep_apply [FmpzMpolyBinCapPre.mono hExt1] at hml1
        have hsgn : (A.terms[ia.toNat]'hiaLt).coeff + (B.terms[ib.toNat]'hibLt).coeff =
            (A.terms[ia.toNat]'hiaLt).coeff +
              addsubSgn isSub * (B.terms[ib.toNat]'hibLt).coeff := by
          have hsubEq : isSub = 0#64 := hsubZ
          dsimp only [addsubSgn]; simp only [hsubEq, ↓reduceIte, Int.one_mul]
        rw [hsgn] at hres
        exact hJ res ml1 ⟨stl1, hwf1, hExt1, hres, fperm% hml1⟩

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
  have hUnpCtx := mpolyCtxPtrs_unpack (fperm% hm)
  obtain ⟨hcanA, hu32A, hnvALt, hlaLt, hldLenA, hldNvA, cA, eA, hsA, hlenA, hdenA,
    hldCA, hldEA, hldAi⟩ := fmpzMpolyBinCapPre_read_a (fperm% hUnpCtx)
  obtain ⟨hcanB, hu32B, hnvBLt, hlbLt, hldLenB, hldNvB, cB, eB, hsB, hlenB, hdenB,
    hldCB, hldEB, hldBi⟩ := fmpzMpolyBinCapPre_read_b (fperm% hUnpCtx)
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := ring_bv64_lt56 hlaLt
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := ring_bv64_lt56 hlbLt
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hUnpCtx)
  dsimp only [Func.wp, fmpz_mpoly_addsub, fmpz_mpoly_addsub_body]
  fsteps_straight; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 B.nvars, hldNvB, ?_⟩
  fbranch hnvNe hnvEqBv
  · exact absurd (congrArg (BitVec.ofNat 64) hnvEq) hnvNe
  · fsteps_straight; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
    fsteps_straight; refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
    fsteps_straight; refine ⟨BitVec.ofNat 64 B.terms.length, hldLenB, ?_⟩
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
      obtain ⟨nvRes, F, hmU, hToPost, hToFail⟩ := fmpzMpolyBinCapPre_to_unary_a (fperm% hUnpCtx)
      fsteps_straight; refine ⟨arena, hldAr, ?_⟩
      fsteps_straight; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, nvRes, allocRes, allocA, dRes, dA,
        F st ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
        hwfSt, hwfAr, fperm% hmU, ?_⟩
      dsimp only; intro rc ar' allocRes' dRes' m' hrc hwfAr' hExtAr' hCons' _
      refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
      · subst h1
        fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx)] at hm'
        have hPost := hToPost st A allocRes' dRes' m' (MpolyCtxPtrs ctx pool arena st ar' ⋆ R)
          (PoolState.Extends.refl st) (fperm% hm')
        change ∀ rc st' ar' allocRes' dRes' m', _ → _ → _ → _ → _ → _ →
          (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar' ⋆
            FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocRes' allocA allocB dRes' dA dB ⋆
            R) m' → Q (1#64, ()) m') ∧ _ at hQ
        rw [hResA] at hQ; fsteps_straight
        exact (hQ 1#64 st ar' allocRes' dRes' m' (Or.inr rfl) hwfSt (PoolState.Extends.refl st)
          hwfAr' hExtAr' hCons').1 rfl (fperm% hPost)
      · subst h0
        fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx)] at hm'
        have hFail := hToFail st allocRes' dRes' m' (MpolyCtxPtrs ctx pool arena st ar' ⋆ R)
          (PoolState.Extends.refl st) (fperm% hm')
        fsteps_straight
        exact (hQ 0#64 st ar' allocRes' dRes' m' (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
          hwfAr' hExtAr' hCons').2 rfl (fperm% hFail)
    · fbranch hla0 hlaNz
      · have hAnil : A.terms = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg BitVec.toNat hla0; rw [hlaNat] at this; exact this)
        have hAzero : A = mpolyZero B.nvars := by
          cases A; dsimp only at hnvEq hAnil; rw [hnvEq]; subst hAnil; rfl
        obtain ⟨nvRes, allocB', dB', F, hmU, hToPost, hToFail⟩ :=
          fmpzMpolyBinCapPre_to_unary_b (fperm% hUnpCtx)
        fsteps_straight
        fjoin_vars (inv := fun rv m' => Q (rv, ()) m')
        · intro hInv; fsteps_straight; exact hInv
        · fbranch hsubNz hsubZ
          · have hResNeg : Res = mpolyNeg B := by
              have hsubNe : isSub ≠ 0#64 := hsubNz
              dsimp only [Res]; simp only [hsubNe, ↓reduceIte]; rw [hAzero]
              exact mpolyZero_sub (fun t ht => (hcanB.1 t ht).2)
            fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx)] at hmU
            fsteps_straight; refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st, ar, B, nvRes, allocRes, allocB', dRes, dB', F st ⋆ R,
              hwfSt, hwfAr, fperm% hmU, ?_⟩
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
                (MpolyCtxPtrs ctx pool arena st' ar' ⋆ R) hExtSt' (fperm% hm')
              fsteps_straight
              exact hJ 1#64 m' ((hQ 1#64 st' ar' allocRes' dRes' m' (Or.inr rfl) hwfSt' hExtSt'
                hwfAr' hExtAr' hCons').1 rfl (fperm% hPost))
            · subst h0
              have hFail := hToFail st' allocRes' dRes' m'
                (MpolyCtxPtrs ctx pool arena st' ar' ⋆ R) hExtSt' (fperm% hm')
              fsteps_straight
              exact hJ 0#64 m' ((hQ 0#64 st' ar' allocRes' dRes' m' (Or.inl rfl) hwfSt' hExtSt'
                hwfAr' hExtAr' hCons').2 rfl (fperm% hFail))
          · have hResB : Res = B := by
              dsimp only [Res]; simp only [hsubZ]; rw [hAzero]; exact mpolyZero_add hcanB
            fsteps_straight; refine ⟨arena, hldAr, ?_⟩
            fsteps_straight; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
            refine ⟨st, ar, B, nvRes, allocRes, allocB', dRes, dB',
              F st ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R,
              hwfSt, hwfAr, fperm% hmU, ?_⟩
            dsimp only; intro rc ar' allocRes' dRes' m' hrc hwfAr' hExtAr' hCons' _
            refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
            · subst h1
              change ∀ rc st' ar' allocRes' dRes' m', _ → _ → _ → _ → _ → _ →
                (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar' ⋆
                  FmpzMpolyBinCapPost st' resPtr aPtr bPtr A B Res allocRes' allocA allocB dRes' dA
                    dB ⋆
                  R) m' → Q (1#64, ()) m') ∧ _ at hQ
              rw [hResB] at hQ
              fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx)] at hm'
              have hPost := hToPost st B allocRes' dRes' m' (MpolyCtxPtrs ctx pool arena st ar' ⋆ R)
                (PoolState.Extends.refl st) (fperm% hm')
              fsteps_straight
              exact hJ 1#64 m' ((hQ 1#64 st ar' allocRes' dRes' m' (Or.inr rfl) hwfSt
                (PoolState.Extends.refl st) hwfAr' hExtAr' hCons').1 rfl (fperm% hPost))
            · subst h0
              fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx)] at hm'
              have hFail := hToFail st allocRes' dRes' m' (MpolyCtxPtrs ctx pool arena st ar' ⋆ R)
                (PoolState.Extends.refl st) (fperm% hm')
              fsteps_straight
              exact hJ 0#64 m' ((hQ 0#64 st ar' allocRes' dRes' m' (Or.inl rfl) hwfSt
                (PoolState.Extends.refl st) hwfAr' hExtAr' hCons').2 rfl (fperm% hFail))
      · have hcapNat : (BitVec.ofNat 64 A.terms.length + BitVec.ofNat 64 B.terms.length).toNat =
            A.terms.length + B.terms.length := by
          rw [BitVec.toNat_add, hlaNat, hlbNat,
            Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hlaLt hlbLt) (by decide))]
        have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
          loadVal_cell64 (fperm% [FlintArenaAt] hUnpCtx)
        have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar) (fperm% hUnpCtx)
        fsteps_straight; refine ⟨arena, hldAr, ?_⟩
        fsteps_straight; refine ⟨pool, hldPool, ?_⟩
        fsteps_straight; refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩
        fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
        refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired hwfAr, fperm% hmFrm, ?_⟩
        dsimp only; intro tmp arF dTmp csT0 esT0 m1 hwfF hExtF
        refine ⟨fun htmp0 hCons0 hm1 => ?_, fun htmpNz hcapLe hesT0Len hConsF hm1 => ?_⟩
        · subst htmp0; fguard; fsteps_straight
          have hm1E : (FlintArenaAt arena arF ⋆ MemDom (fun _ => False) ⋆ MemDom ar.retired ⋆
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆
                 R)) m1 := by
            rw [memDom_empty]; exact fperm% hm1
          have hcov0 : ∀ k, (False ∨ arF.retired k) ↔
              inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k := by
            intro k; have hc := hCons0 k
            dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
            simp only [false_or] at hc ⊢; exact hc
          obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar) (arF := arF)
            (m := m1) hwfF hExtF.1 hExtF.2.1 hExtF.2.2.1 hcov0 hm1E
          fsep_apply [mpolyCtxPtrs_pack (ctxPtr := ctx), fmpzMpolyBinCapPre_to_fail] at hmRel
          refine ⟨hstTop, ?_⟩; dsimp only [Arg.val]; fsteps_straight
          exact (hQ 0#64 st ar allocRes dRes _ (Or.inl rfl) hwfSt
            (PoolState.Extends.refl st) hwfAr (ArenaState.Extends.refl ar)
            (ArenaState.Conserves.refl ar dRes)).2 rfl (fperm% hmRel)
        · fguard; fsteps_straight
          rw [hcapNat] at hcapLe; rw [hnvANat] at hesT0Len hm1
          obtain ⟨cT, eT, _, hcsT0Lt, _, _, hesT0BytesLt, hDT, hflatT⟩ :=
            fmpzMpolyBufAt_withDom_unpack (fperm% hm1)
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
                  have hia' : (ia + 1#64).toNat = ia.toNat + 1 := ring_bv64_add1 hiaLt hlaLt
                  have hib' : (ib + 1#64).toNat = ib.toNat + 1 := ring_bv64_add1 hibLt hlbLt
                  have houtLt : out.toNat < cap :=
                    ring_out_lt hInv.2.2.1 (Or.inl ⟨hiaLt, hInv.2.1⟩) hcapLe
                  have hout' : (out + 1#64).toNat = out.toNat + 1 := ring_bv64_add1 houtLt hcsT0Lt
                  obtain ⟨_, _, _, _, _, _, cAL, eAL, hsAL, hlenAL, hdenAL, hldCAL, hldEAL,
                        hldAiL⟩ := fmpzMpolyBinCapPre_read_a (fperm% hml)
                  obtain ⟨_, _, _, _, _, _, cBL, eBL, hsBL, hlenBL, hdenBL, hldCBL, hldEBL,
                        hldBiL⟩ := fmpzMpolyBinCapPre_read_b (fperm% hml)
                  have hiaA : ia.toNat < hsAL.length := hlenAL.symm ▸ hiaLt
                  have hibB : ib.toNat < hsBL.length := hlenBL.symm ▸ hibLt
                  have hdAiL : BigInt.Denotes stl (hsAL[ia.toNat]'hiaA)
                      (A.terms[ia.toNat]'hiaLt).coeff := by
                    have h := BigIntListDenotes.getElem hdenAL ia.toNat hiaA (by simp [hiaLt])
                    simpa [List.getElem_map] using h
                  have hdBiL : BigInt.Denotes stl (hsBL[ib.toNat]'hibB)
                      (B.terms[ib.toNat]'hibLt).coeff := by
                    have h := BigIntListDenotes.getElem hdenBL ib.toNat hibB (by simp [hibLt])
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
                    · rintro ⟨hdec, hLoop'⟩; fsteps_straight
                      exact hBackMain ia' ib' out' ml' hdec hLoop'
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
                        have hldCT : loadVal ml i64 tmp = some cT := loadVal_cell64 (fperm% hml)
                        obtain ⟨hstC, hmla⟩ := array64_store_idx_mp (i := out)
                          (v := hsAL[ia.toNat]'hiaA) (hInv.2.2.2.2.1.symm ▸ houtLt) (fperm% hml)
                        refine ⟨cT, hldCT, cAL, hldCAL, hsAL[ia.toNat]'hiaA, hldAiL ia hiaLt,
                              hstC, ?_⟩
                        refine wp_join0 (fun mlb =>
                          ∃ esL' : List (BitVec 32),
                            esL'.length = cap * A.nvars ∧
                            esL'.take ((out.toNat + 1) * A.nvars) =
                              mpolyEncodeExps (outTs ++ [A.terms[ia.toNat]'hiaLt]) ∧
                            (BiPool.At pool stl ⋆
                              array64 cT (csL.set out.toNat (hsAL[ia.toNat]'hiaA)) ⋆
                             array (t := i32) eT esL' ⋆
                             FmpzMpolyBinCapPre stl resPtr aPtr bPtr A B allocRes allocA allocB dRes
                               dA dB ⋆
                             FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                             cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                             cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                             cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ R) mlb)
                          (fun _ mlb ⟨esL', hesL'L, hpref', hmlb⟩ => by
                            simp only [Blocks.get]; fsteps_straight
                            have hStep := mpolyAddSub_step_take_a hcanA hu32A hcapLe hiaLt hdAiL
                              (fun _ => hgtOrd) hesL'L hpref' hInv
                            exact hJStep0 (ia + 1#64) ib (out + 1#64) mlb
                              ⟨by rw [hia']; exact Nat.add_lt_add_right (ring_sub_dec hiaLt) _,
                               stl, _, _, esL', hwfL, hExtL, by rw [hia', hout']; exact hStep,
                               hmlb⟩)
                          (fun J1 hJ1 => ?_)
                        fbranch hnvPos hnvZero
                        · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                          have hldET :
                            loadVal (storeMem ml i64 (cT + out * 8#64) (hsAL[ia.toNat]'hiaA))
                              i64 (tmp + 8#64) = some eT := loadVal_cell64 (fperm% hmla)
                          obtain ⟨_, _, _, _, _, _, _, eA', _, _, _, _, hldEA', _⟩ :=
                            fmpzMpolyBinCapPre_read_a (m :=
                                  storeMem ml i64 (cT + out * 8#64) (hsAL[ia.toNat]'hiaA))
                              (fperm% hmla)
                          fsteps_straight; refine ⟨eT, hldET, ?_⟩
                          fsteps_straight; refine ⟨eA', hldEA', ?_⟩; fsteps_straight
                          refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
                          have hInvEs := hInv.2.2.2.2.2.1
                          refine fmpzMpolyBinCapPre_focus_expCopy_a (A := A) (B := B) (capT := cap)
                            (m := storeMem ml i64 (cT + out * 8#64) (hsAL[ia.toNat]'hiaA))
                            hnvGt0 houtLt hiaLt hInvEs
                            (by rw [hInvEs, ← hcsT0Len, ← hesT0Len]; exact hesT0BytesLt)
                            hldEA' (fperm% hmla) (fun mlb hmlb => ?_)
                          obtain ⟨hl', hp'⟩ := mpoly_addsub_exps_append_ok houtLt hInvEs
                            (hcanA.1 _ (List.getElem_mem hiaLt)).2 hInv.2.2.2.2.2.2.2.2.2.1
                          fsteps_straight; exact hJ1 mlb ⟨_, hl', hp', fperm% hmlb⟩
                        · have hnv0 : A.nvars = 0 := by
                            have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                            rw [hnvANat] at this; exact this
                          have hp0 : esL.take ((out.toNat + 1) * A.nvars) =
                              mpolyEncodeExps (outTs ++ [A.terms[ia.toNat]'hiaLt]) := by
                            rw [hnv0, ← hInv.2.2.2.1]
                            exact mpoly_addsub_exps_nv0_ok
                              (fun u hu => (hInv.2.2.2.2.2.2.1.1 u hu).2.trans hnv0)
                              ((hcanA.1 _ (List.getElem_mem hiaLt)).2.trans hnv0)
                          fsteps_straight
                          exact hJ1 (storeMem ml i64 (cT + out * 8#64) (hsAL[ia.toNat]'hiaA))
                            ⟨esL, hInv.2.2.2.2.2.1, hp0, fperm% hmla⟩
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
                      fsteps_straight; exact hJ 0#64 ml ⟨rfl, by rw [he1, he2]; rfl⟩
                    · have hnvGt0 : 0 < A.nvars := Nat.pos_of_ne_zero fun h =>
                        hnvNz (BitVec.eq_of_toNat_eq (by rw [hnvANat]; exact h))
                      fsteps_straight; refine ⟨eAL, hldEAL, ?_⟩
                      fsteps_straight; refine ⟨eBL, hldEBL, ?_⟩
                      fsteps_straight; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
                      exact fmpzMpolyBinCapPre_focus_expCmp hnvEq hnvGt0 hiaLt hibLt hldEAL hldEBL
                        (fperm% hml) (hJ _ ml ⟨rfl, rfl⟩)
                · rw [hlbNat] at hibGe; fsteps_straight
                  exact hExit (Or.inr (Nat.le_antisymm hInv.2.1 hibGe))
              · rw [hlaNat] at hiaGe; fsteps_straight
                exact hExit (Or.inl (Nat.le_antisymm hInv.1 hiaGe))
          · fsteps_straight
            exact hJ 0#64 0#64 0#64 m1 ⟨st, [], csT0, esT0, hwfSt, PoolState.Extends.refl st,
              mpolyAddSub_inv_init hcsT0Len (by rw [hcsT0Len] at hesT0Len; exact hesT0Len),
              by rw [hcsT0Len] at hflatT; exact fperm% hflatT⟩

private theorem fmpz_mpoly_binop_disj_wp {Γ : Env}
    {body : ∀ (V : Ty → Type) (K : List Ty → Type), Tup V [i64, i64, i64, i64] → Expr V K [i64]}
    (op : FmpzMpoly → FmpzMpoly → FmpzMpoly)
    {ctx res a b : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hCap : (∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly)
        (allocRes allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
        st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧
        (MpolyCtxPtrs ctx poolPtr arenaPtr st ar ⋆
         FmpzMpolyBinCapPre st res a b A B allocRes allocA allocB dRes dA dB ⋆ R) m ∧
        ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocRes' : Nat)
          (dRes' : BitVec 64 → Prop) (m' : Mem 64),
          (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
          ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
          (rc = 1#64 → (MpolyCtxPtrs ctx poolPtr arenaPtr st' ar' ⋆
             FmpzMpolyBinCapPost st' res a b A B (op A B) allocRes' allocA allocB
               dRes' dA dB ⋆ R) m' → Q (1#64, ()) m') ∧
          (rc = 0#64 → (MpolyCtxPtrs ctx poolPtr arenaPtr st' ar' ⋆
             FmpzMpolyBinCapFail st' res a b A B allocRes' allocA allocB
               dRes' dA dB ⋆ R) m' → Q (0#64, ()) m')) →
      Func.wp Γ body (ctx, res, a, b, ()) m Q X)
    (hDisj : ∃ (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (dRes : BitVec 64 → Prop)
        (R : Mem 64 → Prop),
        st.Wf ∧ ar.Wf ∧ A.nvars = B.nvars ∧ A.nvars < 2 ^ 64 ∧
        (FlintPolyCtxAt ctx st ar ⋆ WithDom (FmpzMpolySlot res) dRes ⋆
         FmpzMpolyAt st a A ⋆ FmpzMpolyAt st b B ⋆ R) m ∧
        ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
          (m' : Mem 64),
          (rc = 0#64 ∨ rc = 1#64) →
          st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
          (rc = 1#64 → (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolyAt st' res (op A B)) dRes' ⋆
             FmpzMpolyAt st' a A ⋆ FmpzMpolyAt st' b B ⋆ R) m' → Q (1#64, ()) m') ∧
          (rc = 0#64 → (FlintPolyCtxAt ctx st' ar' ⋆ WithDom (FmpzMpolySlot res) dRes' ⋆
             FmpzMpolyAt st' a A ⋆ FmpzMpolyAt st' b B ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ body (ctx, res, a, b, ()) m Q X := by
  rcases hDisj with ⟨st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvEq, hnvLt, hm, hQ⟩
  obtain ⟨pool, arena, hm1⟩ := mpolyCtxAt_to_ptrs (fperm% hm)
  obtain ⟨allocRes, allocA, allocB, dA, dB, hNeRA, hNeRB, hNeAB, hPre⟩ :=
    fmpzMpolyBinCapPre_of_disj hnvLt (by rw [← hnvEq]; exact hnvLt) (fperm% hm1)
  refine hCap ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
    hwfSt, hwfAr, hnvEq, fperm% hPre, ?_⟩
  intro rc st' ar' allocRes' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons'
  refine ⟨fun h1 hm' => ?_, fun h0 hm' => ?_⟩
  · unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hm'
    simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
    fsep_apply [mpolyCtxPtrs_to_at,
      withDom_mono_pred (D := dRes') (fun _ ha => fmpzMpolyAtCap_to_at ha),
      fun (m0 : Mem 64) (ha : WithDom (FmpzMpolyAtCap st' a A allocA) dA m0) =>
        fmpzMpolyAtCap_to_at ha.1,
      fun (m0 : Mem 64) (hb : WithDom (FmpzMpolyAtCap st' b B allocB) dB m0) =>
        fmpzMpolyAtCap_to_at hb.1] at hm'
    exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').1 h1 (fperm% hm')
  · unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hm'
    simp only [hNeRA, hNeRB, hNeAB, ↓reduceIte] at hm'
    fsep_apply [mpolyCtxPtrs_to_at,
      withDom_mono_pred (D := dRes') (fun _ ha => fmpzMpolySlotCap_to_slot ha),
      fun (m0 : Mem 64) (ha : WithDom (FmpzMpolyAtCap st' a A allocA) dA m0) =>
        fmpzMpolyAtCap_to_at ha.1,
      fun (m0 : Mem 64) (hb : WithDom (FmpzMpolyAtCap st' b B allocB) dB m0) =>
        fmpzMpolyAtCap_to_at hb.1] at hm'
    exact (hQ rc st' ar' dRes' m' hrc hwfSt' hExtSt' hwfAr' hExtAr' hCons').2 h0 (fperm% hm')

private theorem fmpz_mpoly_add_cap_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyAddCapSpec xs m Q X → Func.wp Γ fmpz_mpoly_add.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_add, fmpz_mpoly_add_body]
  refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
  exact ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
    hwfSt, hwfAr, hnvEq, hm, by simpa using hQ⟩

/-- `fmpz_mpoly_add(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe `BinCap`). -/
theorem fmpz_mpoly_add_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolyAddFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_add.body xs m Q X :=
  Spec.impl_or (fun ⟨ctx, res, a, b, ⟨⟩⟩ m Q X =>
    fmpz_mpoly_binop_disj_wp mpolyAdd (fmpz_mpoly_add_cap_wp Γ hAddsub (ctx, res, a, b, ()) m Q X))
    (fmpz_mpoly_add_cap_wp Γ hAddsub)

private theorem fmpz_mpoly_sub_cap_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolySubCapSpec xs m Q X → Func.wp Γ fmpz_mpoly_sub.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
     hwfSt, hwfAr, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_sub, fmpz_mpoly_sub_body]
  refine wp_call_spec hAddsub ?_; dsimp only [vals, Arg.val]
  exact ⟨pool, arena, st, ar, A, B, allocRes, allocA, allocB, dRes, dA, dB, R,
    hwfSt, hwfAr, hnvEq, hm, by simpa using hQ⟩

/-- `fmpz_mpoly_sub(ctx, res, a, b) -> {0, 1}`: dual-mode (disjoint ∨ aliasing-safe `BinCap`). -/
theorem fmpz_mpoly_sub_wp (Γ : Env)
    (hAddsub : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubSpec) :
    ∀ xs m Q X, fmpzMpolySubFullSpec xs m Q X → Func.wp Γ fmpz_mpoly_sub.body xs m Q X :=
  Spec.impl_or (fun ⟨ctx, res, a, b, ⟨⟩⟩ m Q X =>
    fmpz_mpoly_binop_disj_wp mpolySub (fmpz_mpoly_sub_cap_wp Γ hAddsub (ctx, res, a, b, ()) m Q X))
    (fmpz_mpoly_sub_cap_wp Γ hAddsub)

end

end LeanQbe.T.Examples.Flint.Proofs
