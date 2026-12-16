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
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FLINT `fmpz_mpoly`: Sort/Combine WP Proof (`21`)

Weakest-precondition proof (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `21` `fmpz_mpoly_sort_combine` — iterative bottom-up merge sort + duplicate combine + zero
  strip producing exact `mpolyCanon P` with mark/release scratch reclamation (`ar' = ar`).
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

/-! ## 1. Pure Merge-Sort & Combine Math Helpers -/

/-! ## 3. `fmpz_mpoly_sort_combine` (`21`) -/

public section

private c0_subexpr! sortMergeRunExpr from fmpz_mpoly_sort_combine_body at
  [letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
   letSkip 1, callSkip 1, letSkip 1, jnzF, body 0, loadSkip 1, letSkip 1, loadSkip 1, body 0,
   letSkip 1, jnzT, body 0, letSkip 1, jnzT, body 0, body 0]

private c0_subexpr! sortMergeTailsExpr from sortMergeRunExpr at
  [body 0, body 0]

private c0_subexpr! sortCombineLoopExpr from fmpz_mpoly_sort_combine_body at
  [letSkip 1, loadSkip 1, letSkip 1, jnzF, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
   letSkip 1, callSkip 1, letSkip 1, jnzF, body 0, loadSkip 1, letSkip 1, loadSkip 1, body 0,
   letSkip 1, jnzF]

private c0_subexpr! sortCombineSameExpr from sortCombineLoopExpr at
  [body 0, letSkip 1, jnzT, letSkip 2, loadSkip 1, entry, letSkip 1, jnzT, body 0]

private theorem sort_bv64_lt56 {n : Nat} (h : n < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
private theorem sort_bv64_add1 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 56) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hx hn) (by decide))]
private theorem sort_bv64_sub1 {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hx)]; rfl
private theorem sort_row_le {i m nv : Nat} (h : i < m) : i * nv + nv ≤ m * nv := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right nv h
private theorem sort_len_td {α} {xs : List α} {i m nv : Nat}
    (hl : xs.length = m * nv) (h : i < m) : ((xs.drop (i * nv)).take nv).length = nv :=
  List.length_take_of_le (by rw [List.length_drop, hl]; exact Nat.le_sub_of_add_le' (sort_row_le h))
private theorem sort_row_lt64 {i m nv : Nat} (hi : i < m) (hb : 4 * (m * nv) < 2 ^ 64) :
    i * nv < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right nv (Nat.le_of_lt hi))
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) hb
private theorem sort_row_ptr {e idx : BitVec 64} {m nv : Nat}
    (hnv : (BitVec.ofNat 64 nv).toNat = nv) (hi : idx.toNat < m) (hb : 4 * (m * nv) < 2 ^ 64) :
    e + idx * BitVec.ofNat 64 nv * 4 = e + BitVec.ofNat 64 (4 * (idx.toNat * nv)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hnv, show (4 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sort_row_lt64 hi hb), Nat.mul_comm]
private theorem sort_exp_nv0 {nv : Nat} {dTs : List MpolyTerm} (k : Nat) (t : MpolyTerm)
    (hnvNat : (BitVec.ofNat 64 nv).toNat = nv)
    (hnvZ : (BitVec.ofNat 64 nv).toNat ≤ (0 : BitVec 64).toNat)
    (hdE : ∀ u ∈ dTs, u.exp.length = nv) (htE : t.exp.length = nv) :
    mpolyEncodeExps (dTs.set k t) = mpolyEncodeExps dTs := by
  have hnv0 : nv = 0 := hnvNat ▸ Nat.eq_zero_of_le_zero hnvZ
  exact mpoly_sort_encode_nv0 (fun u hu => (hdE u hu).trans hnv0) (htE.trans hnv0)
private theorem sort_sub_dec {n i : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self i)
private theorem sort_k_lt {left mid right i j k len : Nat} (hli : left ≤ i) (hmj : mid ≤ j)
    (hk : k = left + (i - left) + (j - mid)) (h1 : i < mid ∨ j < right)
    (him : i ≤ mid) (hjr : j ≤ right) (_hml : left ≤ mid) (hrl : right ≤ len) : k < len := by
  have hsum : k + (mid - i) + (right - j) = right := by
    rw [hk, Nat.add_assoc left, Nat.add_comm (i - left), ← Nat.add_assoc,
      Nat.add_assoc left (j - mid), Nat.add_comm (j - mid), ← Nat.add_assoc,
      Nat.add_sub_of_le hli, Nat.add_assoc i, Nat.add_comm (j - mid), ← Nat.add_assoc,
      Nat.add_sub_of_le him, Nat.add_sub_of_le hmj, Nat.add_sub_of_le hjr]
  have hpos : 0 < (mid - i) + (right - j) :=
    h1.elim (fun h => Nat.add_pos_left (Nat.sub_pos_of_lt h) _)
      (fun h => Nat.add_pos_right _ (Nat.sub_pos_of_lt h))
  exact Nat.lt_of_lt_of_le (by rw [← hsum, Nat.add_assoc]; exact Nat.lt_add_of_pos_right hpos) hrl

private theorem sort_width_step_bounds {q w len : Nat} (hw1 : 1 ≤ w) (_hwLt : w < 2 ^ 57)
    (hlLt : w < len) (hlenLt : len < 2 ^ 56) :
    let w2 := 2 * w
    let left := q * w2
    (min left len < len → min left len = left) ∧
    (left < len → left + w < 2 ^ 64 ∧ min (left + w) len + w < 2 ^ 64 ∧
      min (min (left + w) len + w) len = min ((q + 1) * w2) len) ∧
    (1 ≤ 2 * w ∧ 2 * w < 2 ^ 57 ∧ 2 * w < 2 ^ 64 ∧ len - 2 * w < len - w) := by
  dsimp only
  have hlt56 : w < 2 ^ 56 := Nat.lt_trans hlLt hlenLt
  have h2w57 : 2 * w < 2 ^ 57 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt56 (by decide : 0 < 2)) (by decide)
  have hmul : (q + 1) * (2 * w) = q * (2 * w) + 2 * w := by rw [Nat.add_mul, Nat.one_mul]
  rw [hmul]
  refine ⟨fun h => ?_, fun h => ?_,
    Nat.le_trans hw1 (Nat.le_mul_of_pos_left w (by decide : 0 < 2)), h2w57,
    Nat.lt_trans h2w57 (by decide),
    Nat.sub_lt_sub_left hlLt (by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hw1)⟩
  · by_cases hle : q * (2 * w) ≤ len
    · exact Nat.min_eq_left hle
    · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at h; exact absurd h (Nat.lt_irrefl _)
  · refine ⟨Nat.lt_trans (Nat.add_lt_add (Nat.lt_trans h hlenLt) hlt56) (by decide),
      Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hlenLt) hlt56)
        (by decide), ?_⟩
    by_cases hle : q * (2 * w) + w ≤ len
    · rw [Nat.min_eq_left hle, Nat.add_assoc, ← Nat.two_mul]
    · rw [Nat.min_eq_right (Nat.le_of_not_le hle), Nat.min_eq_right (Nat.le_add_right _ _),
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_le hle)
          (by rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _))]

private def sortCiJoinInv (ctx pool arena p cPtr ePtr tc te srcC srcE : BitVec 64)
    (st : PoolState) (ar arF : ArenaState) (P : FmpzMpoly) (alloc : Nat)
    (cTail : List (BitVec 64)) (eTail : List (BitVec 32))
    (srcTs : List MpolyTerm) (hsrcLen : srcTs.length = P.terms.length)
    (srcCs tcCs : List (BitVec 64)) (teEs : List (BitVec 32))
    (_dP : BitVec 64 → Prop) (R : Mem 64 → Prop) (idx : BitVec 64)
    (out' : Val i64) (ml' : Mem 64) : Prop :=
  ∃ (stl' : PoolState) (outTs' : List MpolyTerm) (pCs' : List (BitVec 64))
    (pEs' : List (BitVec 32)),
    stl'.Wf ∧ st.Extends stl' ∧ out'.toNat ≤ idx.toNat + 1 ∧
    ∃ _hot' : outTs'.length = out'.toNat,
    pCs'.length = P.terms.length ∧
    pEs'.length = P.terms.length * P.nvars ∧
    mpolyIsCanonical ⟨P.nvars, outTs'⟩ ∧ mpolyExpsU32 outTs' ∧
    BigIntListDenotes stl' (pCs'.take out'.toNat) (outTs'.map (·.coeff)) ∧
    pEs'.take (out'.toNat * P.nvars) = mpolyEncodeExps outTs' ∧
    (∀ e, mpolyTermsCoeffAt outTs' e + mpolyTermsCoeffAt (srcTs.drop (idx.toNat + 1)) e =
          mpolyTermsCoeffAt srcTs e) ∧
    (∀ (ho : 0 < out'.toNat) (hi : idx.toNat + 1 < P.terms.length),
      mpolyExpCmp (outTs'[out'.toNat - 1]'(_hot'.symm ▸ Nat.sub_lt ho Nat.zero_lt_one)).exp
        (srcTs[idx.toNat + 1]'(hsrcLen.symm ▸ hi)).exp ≠ .lt) ∧
    ((srcC = cPtr ∧ srcE = ePtr ∧
      pCs'.drop (idx.toNat + 1) = srcCs.drop (idx.toNat + 1) ∧
      pEs'.drop ((idx.toNat + 1) * P.nvars) =
        (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars)) ∨
     (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧ teEs = mpolyEncodeExps srcTs)) ∧
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl' ⋆
     FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
     cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
     cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
     cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
     cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
     array64 cPtr pCs' ⋆
     array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
     array (t := i32) ePtr pEs' ⋆
     array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆
     array64 tc tcCs ⋆ array (t := i32) te teEs ⋆ R) ml'

private theorem sort_merge_tails_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {srcC srcE dstC dstE left mid right i j k : Val i64} {hJLeft : Cont [i64]}
    {st : PoolState} {P : FmpzMpoly} {alloc : Nat}
    {srcTs dstTsL dTs1 : List MpolyTerm} {srcCs dstCsL dCs1 : List (BitVec 64)}
    {tailF : Mem 64 → Prop} {ml1 : Mem 64}
    (hnvLt : P.nvars < 2 ^ 64)
    (_hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
    (hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars)
    (hlen : P.terms.length ≤ alloc) (_hlt : alloc < 2 ^ 56)
    (hesBytesLt : 4 * (alloc * P.nvars) < 2 ^ 64)
    (hsrcLen : srcTs.length = P.terms.length) (hsrcCsLen : srcCs.length = P.terms.length)
    (hsrcE : ∀ t ∈ srcTs, t.exp.length = P.nvars) (hsrcU : mpolyExpsU32 srcTs)
    (hsrcDen : BigIntListDenotes st srcCs (srcTs.map (·.coeff)))
    (hleftLeMid : left.toNat ≤ mid.toNat) (hmidLeRight : mid.toNat ≤ right.toNat)
    (hrightLeLen : right.toNat ≤ P.terms.length)
    (hwsL : MpolySliceWeakSorted srcTs left.toNat mid.toNat)
    (hwsR : MpolySliceWeakSorted srcTs mid.toNat right.toNat)
    (hDone : i.toNat = mid.toNat ∨ j.toNat = right.toNat)
    (htkT1 : dTs1.take left.toNat = dstTsL.take left.toNat)
    (htkC1 : dCs1.take left.toNat = dstCsL.take left.toNat)
    (hM1 : (MpolyMergeInv st P.nvars P.terms.length left.toNat mid.toNat
      right.toNat srcTs dstC dstE i.toNat j.toNat k.toNat dTs1 dCs1 ⋆
      (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml1)
    (hFinishRun : ∀ (dTs3 : List MpolyTerm) (dCs3 : List (BitVec 64)) (ml3 : Mem 64),
      dTs3.length = P.terms.length → dCs3.length = P.terms.length →
      (∀ t ∈ dTs3, t.exp.length = P.nvars) → mpolyExpsU32 dTs3 →
      BigIntListDenotes st (dCs3.take right.toNat) ((dTs3.take right.toNat).map (·.coeff)) →
      dTs3.take left.toNat = dstTsL.take left.toNat →
      MpolySliceWeakSorted dTs3 left.toNat right.toNat →
      (∀ e, mpolyTermsCoeffAt (dTs3.extract left.toNat right.toNat) e =
            mpolyTermsCoeffAt (srcTs.extract left.toNat right.toNat) e) →
      (array64 dstC dCs3 ⋆ array (t := i32) dstE (mpolyEncodeExps dTs3) ⋆
       array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml3 →
      hJLeft (right, ()) ml3) :
    wp Γ Q X (sortMergeTailsExpr (BitVec.ofNat 64 P.nvars) srcC srcE dstC dstE
      (hJLeft, ()) mid right i j k) ml1 := by
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec :=
    fun xs' m' Q' X' h => hExpCopy xs' m' Q' X' (Or.inl h)
  have hLenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars hlen
  have hLenLt56 : P.terms.length < 2 ^ 56 := Nat.lt_of_le_of_lt hlen _hlt
  have hbytesLt : 4 * (P.terms.length * P.nvars) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hLenNvLe) hesBytesLt
  have hmidLeLen : mid.toNat ≤ P.terms.length := Nat.le_trans hmidLeRight hrightLeLen
  dsimp only [sortMergeTailsExpr]
  fwhile_vars (μ := fun i2 _ => mid.toNat - i2.toNat)
    (inv := fun i2 k2 ml2 =>
      ∃ (dTs2 : List MpolyTerm) (dCs2 : List (BitVec 64)),
        (i2.toNat = mid.toNat ∨ j.toNat = right.toNat) ∧
        dTs2.take left.toNat = dstTsL.take left.toNat ∧
        dCs2.take left.toNat = dstCsL.take left.toNat ∧
        (MpolyMergeInv st P.nvars P.terms.length left.toNat mid.toNat
          right.toNat srcTs dstC dstE i2.toNat j.toNat k2.toNat dTs2 dCs2 ⋆
         (array64 srcC srcCs ⋆
          array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml2)
  · rintro ⟨dTs2, dCs2, hDone2, htkT2, htkC2, hM2⟩
    rcases sep_iff.mp hM2 with ⟨mD2, mR2, hu2, hd2, hInv2, hmR2⟩
    unfold MpolyMergeInv at hInv2
    rcases hInv2 with ⟨hli2, him2, hmj2, hjr2, hk2Eq, hd2Len, hd2CsLen,
      hd2E, hd2U, hd2Den, hws2, hlast2, hcf2, hmD2⟩
    have hm2Flat : (array64 dstC dCs2 ⋆
        array (t := i32) dstE (mpolyEncodeExps dTs2) ⋆
        array64 srcC srcCs ⋆
        array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml2 := by
      have h := sep_iff.mpr ⟨mD2, mR2, hu2, hd2, hmD2, hmR2⟩
      fperm h
    fbranch hi2Lt hi2Ge
    · have hjEqR : j.toNat = right.toNat :=
        hDone2.elim (fun h => absurd h (Nat.ne_of_lt hi2Lt)) id
      have hi2LtLen : i2.toNat < P.terms.length := Nat.lt_of_lt_of_le hi2Lt hmidLeLen
      have hi2SrcC : i2.toNat < srcCs.length := hsrcCsLen.symm ▸ hi2LtLen
      have hi2SrcT : i2.toNat < srcTs.length := hsrcLen.symm ▸ hi2LtLen
      have hk2Lt : k2.toNat < P.terms.length :=
        sort_k_lt hli2 hmj2 hk2Eq (Or.inl hi2Lt) him2 hjr2 hleftLeMid hrightLeLen
      have hldSi : loadVal ml2 i64 (srcC + i2 * 8#64) = some (srcCs[i2.toNat]'hi2SrcC) :=
        array64_load_idx_mp (m := ml2) (a := srcC) (xs := srcCs) (i := i2) hi2SrcC (fperm% hm2Flat)
      obtain ⟨hstC, hml2a⟩ := array64_store_idx_mp (i := k2)
        (v := srcCs[i2.toNat]'hi2SrcC) (hd2CsLen.symm ▸ hk2Lt)
        (fperm% hm2Flat : (array64 dstC dCs2 ⋆ _) ml2)
      refine ⟨srcCs[i2.toNat]'hi2SrcC, hldSi, hstC, ?_⟩
      refine wp_join0 (fun ml2b =>
        (array64 dstC (dCs2.set k2.toNat (srcCs[i2.toNat]'hi2SrcC)) ⋆
         array (t := i32) dstE (mpolyEncodeExps (dTs2.set k2.toNat (srcTs[i2.toNat]'hi2SrcT))) ⋆
         array64 srcC srcCs ⋆
         array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml2b)
        (fun _ ml2b hml2b => by
          simp only [Blocks.get]; fsteps_straight
          have hi2' : (i2 + 1#64).toNat = i2.toNat + 1 := sort_bv64_add1 hi2LtLen hLenLt56
          have hk2' : (k2 + 1#64).toNat = k2.toNat + 1 := sort_bv64_add1 hk2Lt hLenLt56
          rcases sep_iff.mp (fperm% hml2b :
            ((array64 dstC (dCs2.set k2.toNat (srcCs[i2.toNat]'hi2SrcC)) ⋆
              array (t := i32) dstE (mpolyEncodeExps
                (dTs2.set k2.toNat (srcTs[i2.toNat]'hi2SrcT)))) ⋆
             (array64 srcC srcCs ⋆
              array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml2b)
            with ⟨mA, mB, huA, hdA, hmA, hmB⟩
          have ⟨hSt', htkT', htkC'⟩ := mpolyMerge_step_left hmidLeLen hrightLeLen
            hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen hwsL hi2Lt
            (fun hj => absurd hj (Nat.not_lt.mpr (Nat.le_of_eq hjEqR.symm)))
            ⟨hli2, him2, hmj2, hjr2, hk2Eq, hd2Len, hd2CsLen, hd2E, hd2U,
             hd2Den, hws2, hlast2, hcf2, hmD2⟩ hmA
          exact hBack (i2 + 1#64) (k2 + 1#64) ml2b (by rw [hi2']; exact sort_sub_dec hi2Lt)
            ⟨_, _, Or.inr hjEqR, htkT'.trans htkT2, htkC'.trans htkC2,
             by rw [hi2', hk2']; exact sep_iff.mpr ⟨mA, mB, huA, hdA, hSt', hmB⟩⟩)
        (fun J2 hJ2 => ?_)
      fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
        fsteps_straight; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val]
        refine mpoly_sort_focus_expCopy
          (R := array64 dstC (dCs2.set k2.toNat (srcCs[i2.toNat]'hi2SrcC)) ⋆
            array64 srcC srcCs ⋆ tailF)
          (m := storeMem ml2 i64 (dstC + k2 * 8#64) (srcCs[i2.toNat]'hi2SrcC))
          hnvLt hnvGt0 hbytesLt hd2Len hsrcLen hd2E hsrcE hk2Lt hi2LtLen
          (fperm% hml2a) (fun ml2b hml2b => hJ2 ml2b (fperm% hml2b))
      · rw [← sort_exp_nv0 k2.toNat (srcTs[i2.toNat]'hi2SrcT) hnvNat hnvZero hd2E
          (hsrcE _ (List.getElem_mem hi2SrcT))] at hml2a
        fsteps_straight
        exact hJ2 (storeMem ml2 i64 (dstC + k2 * 8#64) (srcCs[i2.toNat]'hi2SrcC)) (fperm% hml2a)
    · have hi2EqM : i2.toNat = mid.toNat := Nat.le_antisymm him2 hi2Ge
      have hM2' : (MpolyMergeInv st P.nvars P.terms.length left.toNat mid.toNat
          right.toNat srcTs dstC dstE mid.toNat j.toNat k2.toNat dTs2 dCs2 ⋆
         (array64 srcC srcCs ⋆
          array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml2 := by
        rw [hi2EqM] at hM2; exact hM2
      clear hM1 hM2 hm2Flat hDone2 hli2 him2 hmj2 hjr2 hk2Eq hd2Len hd2CsLen
        hd2E hd2U hd2Den hws2 hlast2 hcf2 hmD2 hmR2 hu2 hd2 hi2Ge hi2EqM
        hBack
      fwhile_vars (μ := fun j3 _ => right.toNat - j3.toNat)
        (inv := fun j3 k3 ml3 =>
          ∃ (dTs3 : List MpolyTerm) (dCs3 : List (BitVec 64)),
            dTs3.take left.toNat = dstTsL.take left.toNat ∧
            dCs3.take left.toNat = dstCsL.take left.toNat ∧
            (MpolyMergeInv st P.nvars P.terms.length left.toNat mid.toNat
              right.toNat srcTs dstC dstE mid.toNat j3.toNat k3.toNat dTs3 dCs3 ⋆
             (array64 srcC srcCs ⋆
              array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml3)
      · rintro ⟨dTs3, dCs3, htkT3, htkC3, hM3⟩
        rcases sep_iff.mp hM3 with ⟨mD3, mR3, hu3, hd3, hInv3, hmR3⟩
        unfold MpolyMergeInv at hInv3
        rcases hInv3 with ⟨hli3, him3, hmj3, hjr3, hk3Eq, hd3Len, hd3CsLen,
          hd3E, hd3U, hd3Den, hws3, hlast3, hcf3, hmD3⟩
        have hm3Flat : (array64 dstC dCs3 ⋆
            array (t := i32) dstE (mpolyEncodeExps dTs3) ⋆
            array64 srcC srcCs ⋆
            array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml3 := by
          have h := sep_iff.mpr ⟨mD3, mR3, hu3, hd3, hmD3, hmR3⟩
          fperm h
        fbranch hj3Lt hj3Ge
        · have hj3LtLen : j3.toNat < P.terms.length := Nat.lt_of_lt_of_le hj3Lt hrightLeLen
          have hj3SrcC : j3.toNat < srcCs.length := hsrcCsLen.symm ▸ hj3LtLen
          have hj3SrcT : j3.toNat < srcTs.length := hsrcLen.symm ▸ hj3LtLen
          have hk3LtLen : k3.toNat < P.terms.length :=
            sort_k_lt hli3 hmj3 hk3Eq (Or.inr hj3Lt) him3 hjr3 hleftLeMid hrightLeLen
          have hldSj : loadVal ml3 i64 (srcC + j3 * 8#64) =
              some (srcCs[j3.toNat]'hj3SrcC) :=
            array64_load_idx_mp (m := ml3) (a := srcC) (xs := srcCs)
              (i := j3) hj3SrcC (fperm% hm3Flat)
          obtain ⟨hstC, hml3a⟩ := array64_store_idx_mp (i := k3)
            (v := srcCs[j3.toNat]'hj3SrcC) (hd3CsLen.symm ▸ hk3LtLen)
            (fperm% hm3Flat : (array64 dstC dCs3 ⋆ _) ml3)
          refine ⟨srcCs[j3.toNat]'hj3SrcC, hldSj, hstC, ?_⟩
          refine wp_join0 (fun ml3b =>
            (array64 dstC (dCs3.set k3.toNat (srcCs[j3.toNat]'hj3SrcC)) ⋆
             array (t := i32) dstE (mpolyEncodeExps
               (dTs3.set k3.toNat (srcTs[j3.toNat]'hj3SrcT))) ⋆
             array64 srcC srcCs ⋆
             array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml3b)
            (fun _ ml3b hml3b => by
              simp only [Blocks.get]; fsteps_straight
              have hj3' : (j3 + 1#64).toNat = j3.toNat + 1 := sort_bv64_add1 hj3LtLen hLenLt56
              have hk3' : (k3 + 1#64).toNat = k3.toNat + 1 := sort_bv64_add1 hk3LtLen hLenLt56
              rcases sep_iff.mp (fperm% hml3b :
                ((array64 dstC (dCs3.set k3.toNat (srcCs[j3.toNat]'hj3SrcC)) ⋆
                  array (t := i32) dstE (mpolyEncodeExps
                    (dTs3.set k3.toNat (srcTs[j3.toNat]'hj3SrcT)))) ⋆
                 (array64 srcC srcCs ⋆
                  array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml3b)
                with ⟨mA, mB, huA, hdA, hmA, hmB⟩
              have ⟨hSt', htkT', htkC'⟩ := mpolyMerge_step_right hmidLeLen hrightLeLen
                hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen hwsR hj3Lt
                (fun hi => absurd hi (Nat.lt_irrefl _))
                ⟨hli3, him3, hmj3, hjr3, hk3Eq, hd3Len, hd3CsLen, hd3E, hd3U,
                 hd3Den, hws3, hlast3, hcf3, hmD3⟩ hmA
              exact hBack (j3 + 1#64) (k3 + 1#64) ml3b (by rw [hj3']; exact sort_sub_dec hj3Lt)
                ⟨_, _, htkT'.trans htkT3, htkC'.trans htkC3,
                 by rw [hj3', hk3']; exact sep_iff.mpr ⟨mA, mB, huA, hdA, hSt', hmB⟩⟩)
            (fun J3 hJ3 => ?_)
          fbranch hnvPos hnvZero
          · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
            fsteps_straight; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val]
            refine mpoly_sort_focus_expCopy
              (R := array64 dstC (dCs3.set k3.toNat (srcCs[j3.toNat]'hj3SrcC)) ⋆
                array64 srcC srcCs ⋆ tailF)
              (m := storeMem ml3 i64 (dstC + k3 * 8#64) (srcCs[j3.toNat]'hj3SrcC))
              hnvLt hnvGt0 hbytesLt hd3Len hsrcLen hd3E hsrcE hk3LtLen hj3LtLen
              (fperm% hml3a) (fun ml3b hml3b => hJ3 ml3b (fperm% hml3b))
          · rw [← sort_exp_nv0 k3.toNat (srcTs[j3.toNat]'hj3SrcT) hnvNat hnvZero hd3E
              (hsrcE _ (List.getElem_mem hj3SrcT))] at hml3a
            fsteps_straight
            exact hJ3 (storeMem ml3 i64 (dstC + k3 * 8#64) (srcCs[j3.toNat]'hj3SrcC))
              (fperm% hml3a)
        · have hj3EqR : j3.toNat = right.toNat := Nat.le_antisymm hjr3 hj3Ge
          have hk3EqR : k3.toNat = right.toNat := by
            rw [hk3Eq, hj3EqR, Nat.add_sub_of_le hleftLeMid, Nat.add_sub_of_le hmidLeRight]
          rw [hk3EqR] at hd3Den hws3; fsteps_straight
          refine hFinishRun dTs3 dCs3 ml3 hd3Len hd3CsLen hd3E hd3U hd3Den
            htkT3 hws3 (fun e => ?_) hm3Flat
          have h1 := hcf3 e
          rw [hk3EqR, hj3EqR, list_extract_empty, list_extract_empty,
            mpolyTermsCoeffAt_nil, Int.add_zero, Int.add_zero] at h1
          exact h1
      · fsteps_straight
        exact hJ j k2 ml2 ⟨dTs2, dCs2, htkT2, htkC2, hM2'⟩
  · fsteps_straight; exact hJ i k ml1 ⟨dTs1, dCs1, hDone, htkT1, htkC1, hM1⟩

private theorem sort_merge_run_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {srcC srcE dstC dstE left mid right : Val i64} {hJLeft : Cont [i64]}
    {st : PoolState} {P : FmpzMpoly} {alloc : Nat}
    {srcTs dstTsL : List MpolyTerm} {srcCs dstCsL : List (BitVec 64)}
    {tailF : Mem 64 → Prop} {mlL : Mem 64}
    (hnvLt : P.nvars < 2 ^ 64)
    (_hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
    (hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars)
    (hlen : P.terms.length ≤ alloc) (hlt : alloc < 2 ^ 56)
    (hesBytesLt : 4 * (alloc * P.nvars) < 2 ^ 64)
    (hsrcLen : srcTs.length = P.terms.length) (hsrcCsLen : srcCs.length = P.terms.length)
    (hsrcE : ∀ t ∈ srcTs, t.exp.length = P.nvars) (hsrcU : mpolyExpsU32 srcTs)
    (hsrcDen : BigIntListDenotes st srcCs (srcTs.map (·.coeff)))
    (hdLen : dstTsL.length = P.terms.length) (hdCsLen : dstCsL.length = P.terms.length)
    (hdE : ∀ t ∈ dstTsL, t.exp.length = P.nvars) (hdU : mpolyExpsU32 dstTsL)
    (hdDen : BigIntListDenotes st (dstCsL.take left.toNat) ((dstTsL.take left.toNat).map (·.coeff)))
    (hleftLeMid : left.toNat ≤ mid.toNat) (hmidLeRight : mid.toNat ≤ right.toNat)
    (hrightLeLen : right.toNat ≤ P.terms.length)
    (hwsL : MpolySliceWeakSorted srcTs left.toNat mid.toNat)
    (hwsR : MpolySliceWeakSorted srcTs mid.toNat right.toNat)
    (hmlL : (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
      array64 dstC dstCsL ⋆ array (t := i32) dstE (mpolyEncodeExps dstTsL) ⋆ tailF) mlL)
    (hFinishRun : ∀ (dTs3 : List MpolyTerm) (dCs3 : List (BitVec 64)) (ml3 : Mem 64),
      dTs3.length = P.terms.length → dCs3.length = P.terms.length →
      (∀ t ∈ dTs3, t.exp.length = P.nvars) → mpolyExpsU32 dTs3 →
      BigIntListDenotes st (dCs3.take right.toNat) ((dTs3.take right.toNat).map (·.coeff)) →
      dTs3.take left.toNat = dstTsL.take left.toNat →
      MpolySliceWeakSorted dTs3 left.toNat right.toNat →
      (∀ e, mpolyTermsCoeffAt (dTs3.extract left.toNat right.toNat) e =
            mpolyTermsCoeffAt (srcTs.extract left.toNat right.toNat) e) →
      (array64 dstC dCs3 ⋆ array (t := i32) dstE (mpolyEncodeExps dTs3) ⋆
       array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml3 →
      hJLeft (right, ()) ml3) :
    wp Γ Q X (sortMergeRunExpr (BitVec.ofNat 64 P.nvars) srcC srcE dstC dstE
      (hJLeft, ()) left mid right) mlL := by
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec :=
    fun xs' m' Q' X' h => hExpCopy xs' m' Q' X' (Or.inl h)
  have hLenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars hlen
  have hLenLt56 : P.terms.length < 2 ^ 56 := Nat.lt_of_le_of_lt hlen hlt
  have hbytesLt : 4 * (P.terms.length * P.nvars) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hLenNvLe) hesBytesLt
  have hmidLeLen : mid.toNat ≤ P.terms.length := Nat.le_trans hmidLeRight hrightLeLen
  dsimp only [sortMergeRunExpr]
  fwhile_vars (μ := fun i j _ => (mid.toNat - i.toNat) + (right.toNat - j.toNat))
    (inv := fun i j k ml1 =>
      ∃ (dTs1 : List MpolyTerm) (dCs1 : List (BitVec 64)),
        dTs1.take left.toNat = dstTsL.take left.toNat ∧
        dCs1.take left.toNat = dstCsL.take left.toNat ∧
        (MpolyMergeInv st P.nvars P.terms.length left.toNat mid.toNat
          right.toNat srcTs dstC dstE i.toNat j.toNat k.toNat dTs1 dCs1 ⋆
         (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
          tailF)) ml1)
  · rintro ⟨dTs1, dCs1, htkT1, htkC1, hM1⟩
    refine wp_join0_same (i.toNat = mid.toNat ∨ j.toNat = right.toNat)
      (fun _ hDone => ?_) (fun Jexit hExit => ?_)
    · simp only [Blocks.get]
      exact sort_merge_tails_wp hExpCopy hnvLt _hlenNat hnvNat hlen hlt hesBytesLt hsrcLen hsrcCsLen
        hsrcE hsrcU hsrcDen hleftLeMid hmidLeRight hrightLeLen hwsL hwsR hDone htkT1 htkC1 hM1
          hFinishRun
    · rcases sep_iff.mp hM1 with ⟨mD1, mR1, hu1, hd1, hInv1, hmR1⟩
      unfold MpolyMergeInv at hInv1
      rcases hInv1 with ⟨hli1, him1, hmj1, hjr1, hk1Eq, hd1Len, hd1CsLen,
        hd1E, hd1U, hd1Den, hws1, hlast1, hcf1, hmD1⟩
      have hm1Flat : (array64 dstC dCs1 ⋆
          array (t := i32) dstE (mpolyEncodeExps dTs1) ⋆
          array64 srcC srcCs ⋆
          array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml1 := by
        have h := sep_iff.mpr ⟨mD1, mR1, hu1, hd1, hmD1, hmR1⟩
        fperm h
      fbranch hiLt hiGe
      · fbranch hjLt hjGe
        · have hiLtLen : i.toNat < P.terms.length := Nat.lt_of_lt_of_le hiLt hmidLeLen
          have hjLtLen : j.toNat < P.terms.length := Nat.lt_of_lt_of_le hjLt hrightLeLen
          have hkLtLen : k.toNat < P.terms.length :=
            sort_k_lt hli1 hmj1 hk1Eq (Or.inl hiLt) him1 hjr1 hleftLeMid hrightLeLen
          have hiSrcT : i.toNat < srcTs.length := hsrcLen.symm ▸ hiLtLen
          have hiSrcC : i.toNat < srcCs.length := hsrcCsLen.symm ▸ hiLtLen
          have hjSrcT : j.toNat < srcTs.length := hsrcLen.symm ▸ hjLtLen
          have hjSrcC : j.toNat < srcCs.length := hsrcCsLen.symm ▸ hjLtLen
          have hkDstC : k.toNat < dCs1.length := hd1CsLen.symm ▸ hkLtLen
          let ti := srcTs[i.toNat]'hiSrcT
          let tj := srcTs[j.toNat]'hjSrcT
          let ci := srcCs[i.toNat]'hiSrcC
          let cj := srcCs[j.toNat]'hjSrcC
          fjoin_vars (inv := fun cmp mlC =>
            mlC = ml1 ∧ cmp = ordToBv64 (mpolyExpCmp ti.exp tj.exp))
          · rintro ⟨hmlCEq, hcmpEq⟩; rw [hmlCEq]
            fjoin_vars (inv := fun i' j' mlS =>
              ∃ (dTs' : List MpolyTerm) (dCs' : List (BitVec 64)),
                (mid.toNat - i'.toNat) + (right.toNat - j'.toNat) <
                  (mid.toNat - i.toNat) + (right.toNat - j.toNat) ∧
                dTs'.take left.toNat = dstTsL.take left.toNat ∧
                dCs'.take left.toNat = dstCsL.take left.toNat ∧
                (MpolyMergeInv st P.nvars P.terms.length left.toNat mid.toNat
                  right.toNat srcTs dstC dstE i'.toNat j'.toNat (k.toNat + 1)
                  dTs' dCs' ⋆
                 (array64 srcC srcCs ⋆
                  array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) mlS)
            · rintro ⟨dTs', dCs', hdec, htkT', htkC', hM'⟩
              fsteps_straight
              have hk' : (k + 1#64).toNat = k.toNat + 1 := sort_bv64_add1 hkLtLen hLenLt56
              exact hBack i' j' (k + 1#64) mlS hdec
                ⟨dTs', dCs', htkT', htkC', by rw [hk']; exact hM'⟩
            · fbranch hge0 hlt0
              · have hgeOrd : mpolyExpCmp ti.exp tj.exp ≠ .lt := by
                  rw [hcmpEq] at hge0
                  exact (ordToBv64_toInt_nonneg_iff _).mp (by simpa using hge0)
                have hldSi : loadVal ml1 i64 (srcC + i * 8#64) = some ci :=
                  array64_load_idx_mp (m := ml1) (a := srcC) (xs := srcCs)
                    (i := i) hiSrcC (fperm% hm1Flat)
                obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := k)
                  (v := ci) hkDstC (fperm% hm1Flat : (array64 dstC dCs1 ⋆ _) ml1)
                refine ⟨ci, hldSi, hstC, ?_⟩
                refine wp_join0 (fun ml1b =>
                  (array64 dstC (dCs1.set k.toNat ci) ⋆
                   array (t := i32) dstE (mpolyEncodeExps (dTs1.set k.toNat ti)) ⋆
                   array64 srcC srcCs ⋆
                   array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml1b)
                  (fun _ ml1b hml1b => by
                    simp only [Blocks.get]; fsteps_straight
                    have hi' : (i + 1#64).toNat = i.toNat + 1 := sort_bv64_add1 hiLtLen hLenLt56
                    rcases sep_iff.mp (fperm% hml1b :
                      ((array64 dstC (dCs1.set k.toNat ci) ⋆
                        array (t := i32) dstE (mpolyEncodeExps (dTs1.set k.toNat ti))) ⋆
                       (array64 srcC srcCs ⋆
                        array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml1b)
                      with ⟨mA, mB, huA, hdA, hmA, hmB⟩
                    have ⟨hSt', htkT', htkC'⟩ := mpolyMerge_step_left hmidLeLen hrightLeLen
                      hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen hwsL hiLt
                      (fun _ => hgeOrd)
                      ⟨hli1, him1, hmj1, hjr1, hk1Eq, hd1Len, hd1CsLen, hd1E, hd1U,
                       hd1Den, hws1, hlast1, hcf1, hmD1⟩ hmA
                    exact hJ (i + 1#64) j ml1b ⟨_, _,
                      by rw [hi']; exact Nat.add_lt_add_right (sort_sub_dec hiLt) _,
                      htkT'.trans htkT1, htkC'.trans htkC1,
                      by rw [hi']; exact sep_iff.mpr ⟨mA, mB, huA, hdA, hSt', hmB⟩⟩)
                  (fun J1 hJ1 => ?_)
                fbranch hnvPos hnvZero
                · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
                  fsteps_straight; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val]
                  refine mpoly_sort_focus_expCopy
                    (R := array64 dstC (dCs1.set k.toNat ci) ⋆
                      array64 srcC srcCs ⋆ tailF)
                    (m := storeMem ml1 i64 (dstC + k * 8#64) ci)
                    hnvLt hnvGt0 hbytesLt hd1Len hsrcLen hd1E hsrcE hkLtLen hiLtLen
                    (fperm% hml1a) (fun ml1b hml1b => hJ1 ml1b (fperm% hml1b))
                · rw [← sort_exp_nv0 k.toNat ti hnvNat hnvZero hd1E
                    (hsrcE _ (List.getElem_mem _))] at hml1a
                  fsteps_straight; exact hJ1 (storeMem ml1 i64 (dstC + k * 8#64) ci) (fperm% hml1a)
              · have hltOrd : mpolyExpCmp ti.exp tj.exp = .lt := by
                  rw [hcmpEq] at hlt0
                  have hnot : ¬ 0 ≤ (ordToBv64 (mpolyExpCmp ti.exp tj.exp)).toInt := by
                    simpa using hlt0
                  cases ho : mpolyExpCmp ti.exp tj.exp with
                  | lt => rfl
                  | eq =>
                    exact absurd ((ordToBv64_toInt_nonneg_iff _).mpr (by rw [ho]; decide)) hnot
                  | gt =>
                    exact absurd ((ordToBv64_toInt_nonneg_iff _).mpr (by rw [ho]; decide)) hnot
                have hgtOrd : mpolyExpCmp tj.exp ti.exp ≠ .lt := by
                  rw [(mpolyExpCmp_gt_iff_lt _ _).mpr hltOrd]; decide
                have hldSj : loadVal ml1 i64 (srcC + j * 8#64) = some cj :=
                  array64_load_idx_mp (m := ml1) (a := srcC) (xs := srcCs)
                    (i := j) hjSrcC (fperm% hm1Flat)
                obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := k)
                  (v := cj) hkDstC (fperm% hm1Flat : (array64 dstC dCs1 ⋆ _) ml1)
                refine ⟨cj, hldSj, hstC, ?_⟩
                refine wp_join0 (fun ml1b =>
                  (array64 dstC (dCs1.set k.toNat cj) ⋆
                   array (t := i32) dstE (mpolyEncodeExps (dTs1.set k.toNat tj)) ⋆
                   array64 srcC srcCs ⋆
                   array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml1b)
                  (fun _ ml1b hml1b => by
                    simp only [Blocks.get]; fsteps_straight
                    have hj' : (j + 1#64).toNat = j.toNat + 1 := sort_bv64_add1 hjLtLen hLenLt56
                    rcases sep_iff.mp (fperm% hml1b :
                      ((array64 dstC (dCs1.set k.toNat cj) ⋆
                        array (t := i32) dstE (mpolyEncodeExps (dTs1.set k.toNat tj))) ⋆
                       (array64 srcC srcCs ⋆
                        array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml1b)
                      with ⟨mA, mB, huA, hdA, hmA, hmB⟩
                    have ⟨hSt', htkT', htkC'⟩ := mpolyMerge_step_right hmidLeLen hrightLeLen
                      hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen hwsR hjLt
                      (fun _ => hgtOrd)
                      ⟨hli1, him1, hmj1, hjr1, hk1Eq, hd1Len, hd1CsLen, hd1E, hd1U,
                       hd1Den, hws1, hlast1, hcf1, hmD1⟩ hmA
                    exact hJ i (j + 1#64) ml1b ⟨_, _,
                      by rw [hj']; exact Nat.add_lt_add_left (sort_sub_dec hjLt) _,
                      htkT'.trans htkT1, htkC'.trans htkC1,
                      by rw [hj']; exact sep_iff.mpr ⟨mA, mB, huA, hdA, hSt', hmB⟩⟩)
                  (fun J1 hJ1 => ?_)
                fbranch hnvPos hnvZero
                · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
                  fsteps_straight; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val]
                  refine mpoly_sort_focus_expCopy
                    (R := array64 dstC (dCs1.set k.toNat cj) ⋆
                      array64 srcC srcCs ⋆ tailF)
                    (m := storeMem ml1 i64 (dstC + k * 8#64) cj)
                    hnvLt hnvGt0 hbytesLt hd1Len hsrcLen hd1E hsrcE hkLtLen hjLtLen
                    (fperm% hml1a) (fun ml1b hml1b => hJ1 ml1b (fperm% hml1b))
                · rw [← sort_exp_nv0 k.toNat tj hnvNat hnvZero hd1E
                    (hsrcE _ (List.getElem_mem _))] at hml1a
                  fsteps_straight; exact hJ1 (storeMem ml1 i64 (dstC + k * 8#64) cj) (fperm% hml1a)
          · fbranch hnvZ hnvNz
            · have hnv0 : P.nvars = 0 := by
                have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by rw [hnvZ]; rfl
                rw [hnvNat] at this; exact this
              have he1 : ti.exp = [] :=
                List.eq_nil_of_length_eq_zero ((hsrcE _ (List.getElem_mem _)).trans hnv0)
              have he2 : tj.exp = [] :=
                List.eq_nil_of_length_eq_zero ((hsrcE _ (List.getElem_mem _)).trans hnv0)
              fsteps_straight; exact hJ 0#64 ml1 ⟨rfl, by rw [he1, he2]; rfl⟩
            · have hnvGt0 : 0 < P.nvars := Nat.pos_of_ne_zero fun h =>
                hnvNz (BitVec.eq_of_toNat_eq (by rw [hnvNat]; exact h))
              have hsumI : i.toNat * P.nvars + P.nvars = (i.toNat + 1) * P.nvars := by
                rw [Nat.add_mul, Nat.one_mul]
              have hoffLe : i.toNat * P.nvars + P.nvars ≤ j.toNat * P.nvars := by
                rw [hsumI]; exact Nat.mul_le_mul_right P.nvars (Nat.lt_of_lt_of_le hiLt hmj1)
              have hlenS : (mpolyEncodeExps srcTs).length = P.terms.length * P.nvars := by
                rw [mpolyEncodeExps_length hsrcE, hsrcLen]
              have hptrI := sort_row_ptr (e := srcE) hnvNat hiLtLen hbytesLt
              have hptrJ := sort_row_ptr (e := srcE) hnvNat hjLtLen hbytesLt
              have hFoc2 := array32_slice_focus2 (a := srcE)
                (xs := mpolyEncodeExps srcTs) (off1 := i.toNat * P.nvars)
                (off2 := j.toNat * P.nvars) (len := P.nvars) hoffLe
                (by rw [hlenS]; exact sort_row_le hjLtLen)
              have hmF := hm1Flat; rw [hFoc2] at hmF
              have hdecI : (((mpolyEncodeExps srcTs).drop (i.toNat * P.nvars)).take P.nvars).map
                  BitVec.toNat = ti.exp := by
                have h := mpolyEncodeExps_row (eTail := []) hsrcE i.toNat hiSrcT
                simp only [List.append_nil] at h; rw [h]
                exact bv32_map_ofNat_toNat (hsrcU _ (List.getElem_mem _))
              have hdecJ : (((mpolyEncodeExps srcTs).drop (j.toNat * P.nvars)).take P.nvars).map
                  BitVec.toNat = tj.exp := by
                have h := mpolyEncodeExps_row (eTail := []) hsrcE j.toNat hjSrcT
                simp only [List.append_nil] at h; rw [h]
                exact bv32_map_ofNat_toNat (hsrcU _ (List.getElem_mem _))
              fsteps_straight; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
              rw [hptrI, hptrJ]
              refine ⟨((mpolyEncodeExps srcTs).drop (i.toNat * P.nvars)).take P.nvars,
                ((mpolyEncodeExps srcTs).drop (j.toNat * P.nvars)).take P.nvars, _,
                by rw [sort_len_td hlenS hiLtLen, hnvNat],
                by rw [sort_len_td hlenS hjLtLen, hnvNat], fperm% hmF, ?_⟩
              rw [hdecI, hdecJ]; exact hJ _ ml1 ⟨rfl, rfl⟩
        · fsteps_straight; exact hExit (Or.inr (Nat.le_antisymm hjr1 hjGe))
      · fsteps_straight; exact hExit (Or.inl (Nat.le_antisymm him1 hiGe))
  · fsteps_straight
    have hM0 : (MpolyMergeInv st P.nvars P.terms.length left.toNat mid.toNat
        right.toNat srcTs dstC dstE left.toNat mid.toNat left.toNat dstTsL dstCsL ⋆
        (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
         tailF)) mlL := by
      rcases sep_iff.mp (fperm% hmlL :
        ((array64 dstC dstCsL ⋆ array (t := i32) dstE (mpolyEncodeExps dstTsL)) ⋆
         (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
          tailF)) mlL) with ⟨mA, mB, huA, hdA, hmA, hmB⟩
      refine sep_iff.mpr ⟨mA, mB, huA, hdA, ?_, hmB⟩
      unfold MpolyMergeInv
      exact ⟨Nat.le_refl _, hleftLeMid, Nat.le_refl _, hmidLeRight,
        by rw [Nat.sub_self, Nat.sub_self, Nat.add_zero],
        hdLen, hdCsLen, hdE, hdU, hdDen,
        mpolySliceWeakSorted_empty dstTsL left.toNat, fun hl _ => absurd hl (Nat.lt_irrefl _),
        fun e => by
          rw [list_extract_empty, mpolyTermsCoeffAt_nil, Int.zero_add,
            ← mpolyTermsCoeffAt_append,
            list_extract_split srcTs hleftLeMid hmidLeRight],
        hmA⟩
    exact hJ left mid left mlL ⟨dstTsL, dstCsL, rfl, rfl, hM0⟩

private theorem sort_combine_same_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {ctx pool arena p cPtr ePtr tc te srcC srcE out idx same : Val i64} {Jci : Cont [i64]}
    {st stl : PoolState} {ar arF : ArenaState} {P : FmpzMpoly} {alloc : Nat}
    {hs cTail srcCs pCs tcCs : List (BitVec 64)} {eTail pEs teEs : List (BitVec 32)}
    {srcTs outTs : List MpolyTerm} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False)
      (fun k => inRange tc (8 * P.terms.length) k ∨
        inRange te (4 * (P.terms.length * P.nvars)) k))
    (hnvLt : P.nvars < 2 ^ 64) (hlen : hs.length = P.terms.length)
    (hal : hs.length + cTail.length = alloc) (hlt : alloc < 2 ^ 56)
    (het : eTail.length = cTail.length * P.nvars) (hesBytesLt : 4 * (alloc * P.nvars) < 2 ^ 64)
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * P.nvars)) k)
    (_hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
    (hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars)
    (hsrcLen : srcTs.length = P.terms.length) (hsrcCsLen : srcCs.length = P.terms.length)
    (hsrcE : ∀ t ∈ srcTs, t.exp.length = P.nvars) (hsrcU : mpolyExpsU32 srcTs)
    (hsrcSorted : MpolySliceWeakSorted srcTs 0 P.terms.length)
    (hsrcEsLen : (mpolyEncodeExps srcTs).length = P.terms.length * P.nvars)
    (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (houtIdx : out.toNat ≤ idx.toNat) (hilt : idx.toNat < P.terms.length)
    (houtLen : outTs.length = out.toNat) (hpCsLen : pCs.length = P.terms.length)
    (htcCsLen : tcCs.length = P.terms.length) (hpEsLen : pEs.length = P.terms.length * P.nvars)
    (hteEsLen : teEs.length = P.terms.length * P.nvars)
    (hcanOut : mpolyIsCanonical ⟨P.nvars, outTs⟩) (hu32Out : mpolyExpsU32 outTs)
    (hdenOut : BigIntListDenotes stl (pCs.take out.toNat) (outTs.map (·.coeff)))
    (hpEsPref : pEs.take (out.toNat * P.nvars) = mpolyEncodeExps outTs)
    (hcoeffInv : ∀ e, mpolyTermsCoeffAt outTs e + mpolyTermsCoeffAt (srcTs.drop idx.toNat) e =
      mpolyTermsCoeffAt srcTs e)
    (hSrcTrack : (srcC = cPtr ∧ srcE = ePtr ∧ pCs.drop idx.toNat = srcCs.drop idx.toNat ∧
        pEs.drop (idx.toNat * P.nvars) = (mpolyEncodeExps srcTs).drop (idx.toNat * P.nvars)) ∨
      (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧ teEs = mpolyEncodeExps srcTs))
    (hmlC : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr pCs ⋆
      array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
      array (t := i32) ePtr pEs ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆
      array64 tc tcCs ⋆ array (t := i32) te teEs ⋆ R) ml)
    (hdci : BigInt.Denotes stl (srcCs[idx.toNat]'(hsrcCsLen.symm ▸ hilt))
      (srcTs[idx.toNat]'(hsrcLen.symm ▸ hilt)).coeff)
    (hsrcDrop : srcTs.drop idx.toNat =
      (srcTs[idx.toNat]'(hsrcLen.symm ▸ hilt)) :: srcTs.drop (idx.toNat + 1))
    (htrNext : (srcC = cPtr ∧ srcE = ePtr ∧
        pCs.drop (idx.toNat + 1) = srcCs.drop (idx.toNat + 1) ∧
        pEs.drop ((idx.toNat + 1) * P.nvars) =
          (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars)) ∨
      (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧ teEs = mpolyEncodeExps srcTs))
    (htiNz : (srcTs[idx.toNat]'(hsrcLen.symm ▸ hilt)).coeff ≠ 0)
    (hsame01 : same = 0#64 ∨ same = 1#64)
    (hsame1 : same = 1#64 → ∃ ho : 0 < out.toNat,
      (outTs[out.toNat - 1]'(houtLen.symm ▸ Nat.sub_lt ho Nat.zero_lt_one)).exp =
        (srcTs[idx.toNat]'(hsrcLen.symm ▸ hilt)).exp)
    (hsame0 : same = 0#64 → ∀ ho : 0 < out.toNat,
      mpolyExpCmp (outTs[out.toNat - 1]'(houtLen.symm ▸ Nat.sub_lt ho Nat.zero_lt_one)).exp
        (srcTs[idx.toNat]'(hsrcLen.symm ▸ hilt)).exp = .gt)
    (hJCi : ∀ out' ml', sortCiJoinInv ctx pool arena p cPtr ePtr tc te srcC srcE st ar arF P
      alloc cTail eTail srcTs hsrcLen srcCs tcCs teEs dP R idx out' ml' → Jci (out', ()) ml')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar ⋆
        WithDom (FmpzMpolyAtCap st' p (mpolyCanon P) alloc) dP ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (MpolyCtxPtrs ctx pool arena st' ar ⋆
        WithDom (FmpzMpolySlotCapNv p P.nvars alloc) dP ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (sortCombineSameExpr p (BitVec.ofNat 64 P.nvars) arena pool
      (BitVec.ofNat 64 ar.top) srcE out idx (srcCs[idx.toNat]'(hsrcCsLen.symm ▸ hilt))
      (Jci, ()) same) ml := by
  have hiSrcT : idx.toNat < srcTs.length := hsrcLen.symm ▸ hilt
  have hiSrcC : idx.toNat < srcCs.length := hsrcCsLen.symm ▸ hilt
  let ti := srcTs[idx.toNat]'hiSrcT
  let ci := srcCs[idx.toNat]'hiSrcC
  have htiMem : ti ∈ srcTs := List.getElem_mem _
  have hLenLeAl : P.terms.length ≤ alloc := hlen ▸ hal ▸ Nat.le_add_right _ _
  have hLenLt56 : P.terms.length < 2 ^ 56 := Nat.lt_of_le_of_lt hLenLeAl hlt
  have hLenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars hLenLeAl
  have hbytesLt : 4 * (P.terms.length * P.nvars) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hLenNvLe) hesBytesLt
  have houtLtLen : out.toNat < P.terms.length := Nat.lt_of_le_of_lt houtIdx hilt
  let ciJoinInv := sortCiJoinInv ctx pool arena p cPtr ePtr tc te srcC srcE st ar arF P
    alloc cTail eTail srcTs hsrcLen srcCs tcCs teEs dP R idx
  dsimp only [sortCombineSameExpr]
  fjoin_vars (inv := fun out' ml' => ciJoinInv out' ml')
  · intro h; fsteps_straight; apply hJCi; exact h
  fbranch hsameNz hsameZ
  · have hsameEq1 : same = 1#64 :=
      hsame01.elim (fun h => absurd h hsameNz) id
    obtain ⟨hoPos, hexpEq⟩ := hsame1 hsameEq1
    have hom1 : (out - 1#64).toNat = out.toNat - 1 := sort_bv64_sub1 hoPos
    have hom1LtO : out.toNat - 1 < out.toNat := Nat.sub_lt hoPos Nat.zero_lt_one
    have hom1LtP : out.toNat - 1 < pCs.length := hpCsLen.symm ▸ Nat.lt_trans hom1LtO houtLtLen
    have hom1LtOut : out.toNat - 1 < outTs.length := houtLen.symm ▸ hom1LtO
    have hldP : loadVal ml i64 p = some cPtr := loadVal_cell64 (fperm% hmlC)
    have hldPrev : loadVal ml i64 (cPtr + (out - 1#64) * 8#64) =
        some (pCs[out.toNat - 1]'hom1LtP) := by
      have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := pCs)
        (i := out - 1#64) (hom1.symm ▸ hom1LtP) (fperm% hmlC)
      simpa [hom1] using h
    let tPrev := outTs[out.toNat - 1]'hom1LtOut
    have hdPrev : BigInt.Denotes stl (pCs[out.toNat - 1]'hom1LtP) tPrev.coeff := by
      have h := BigIntListDenotes.getElem hdenOut (out.toNat - 1)
        (by rw [List.length_take_of_le (hpCsLen.symm ▸ Nat.le_of_lt houtLtLen)]; exact hom1LtO)
        (by rw [List.length_map]; exact hom1LtOut)
      simpa [List.getElem_take, List.getElem_map] using h
    refine ⟨cPtr, hldP, pCs[out.toNat - 1]'hom1LtP, hldPrev, ?_⟩
    refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
    refine ⟨stl, tPrev.coeff, ti.coeff, _, hwfL, hdPrev, hdci, fperm% hmlC, ?_⟩
    dsimp only; intro sH stl1 ml1 hwf1 hExtL1 hsRes hml1
    have hExt01 := PoolState.Extends.trans hExtL hExtL1
    fbranch hsOom hsOk
    · obtain ⟨hstTop, hmFail⟩ := mpoly_sort_combine_pack_fail (m := ml1) hwfF hExtF
        hnvLt (by rw [← hlen]; exact hal) hlt het hesBytesLt hpCsLen htcCsLen
        hpEsLen hteEsLen hConsF hD (fperm% hml1)
      exact ⟨hstTop, (hQ 0#64 stl1 _ (Or.inl rfl) hwf1 hExt01).2 rfl hmFail⟩
    · have hds : BigInt.Denotes stl1 sH (tPrev.coeff + ti.coeff) :=
        hsRes.elim (fun h => absurd h hsOk) id
      have hJAdd := hJ
      fjoin_vars (inv := fun out' ml' => ciJoinInv out' ml')
      · intro h; fsteps_straight; apply hJAdd; exact h
      fbranch hsZ hsNz
      · have hsum0 : tPrev.coeff + ti.coeff = 0 :=
          (BigInt.Denotes.eq_one_iff hds).mp hsZ
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mpoly_combine_cancel_pure
          hExtL1 hoPos houtIdx hilt houtLen hpCsLen hsrcLen hcanOut hu32Out
          hdenOut hpEsPref hcoeffInv hsrcSorted hexpEq hsum0
        exact hJ (out - 1#64) ml1 ⟨stl1, outTs.dropLast, pCs, pEs, hwf1,
          hExt01, hom1.symm ▸ Nat.le_trans (Nat.sub_le _ 1) (Nat.le_trans houtIdx (Nat.le_succ _)),
          by rw [hom1]; exact h1, hpCsLen, hpEsLen, h2, h3,
          by rw [hom1]; exact h4, by rw [hom1]; exact h5, h6,
          fun ho1 hi1 => by simpa only [hom1] using h7 (by rw [← hom1]; exact ho1) hi1,
          htrNext, fperm% hml1⟩
      · have hsumNz : tPrev.coeff + ti.coeff ≠ 0 :=
          fun h => hsNz ((BigInt.Denotes.eq_one_iff hds).mpr h)
        have hldP1 : loadVal ml1 i64 p = some cPtr := loadVal_cell64 (fperm% hml1)
        obtain ⟨hstS, hml2⟩ := array64_store_idx_mp (i := out - 1#64) (v := sH)
          (hom1.symm ▸ hom1LtP) (fperm% hml1 : (array64 cPtr pCs ⋆ _) ml1)
        rw [hom1] at hml2
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mpoly_combine_update_pure
          hExtL1 hoPos houtIdx hilt houtLen hpCsLen hsrcLen hcanOut hu32Out
          hdenOut hpEsPref hcoeffInv hsrcSorted hexpEq hds hsumNz
        have htrNext2 :
            (srcC = cPtr ∧ srcE = ePtr ∧
              (pCs.set (out.toNat - 1) sH).drop (idx.toNat + 1) =
                srcCs.drop (idx.toNat + 1) ∧
              pEs.drop ((idx.toNat + 1) * P.nvars) =
                (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars)) ∨
            (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧
              teEs = mpolyEncodeExps srcTs) := by
          rcases htrNext with ⟨rfl, rfl, hdC, hdE⟩ | h
          · left; refine ⟨rfl, rfl, ?_, hdE⟩
            rw [← hdC]; apply List.ext_getElem (by simp)
            intro k _ _
            have hne : out.toNat - 1 ≠ idx.toNat + 1 + k := Nat.ne_of_lt
              (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hom1LtO houtIdx)
                (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
            simp [List.getElem_set_ne hne]
          · exact Or.inr h
        fsteps_straight; refine ⟨cPtr, hldP1, ?_⟩; fsteps_straight; refine ⟨hstS, ?_⟩
        dsimp only [Arg.val]; fsteps_straight
        exact hJ out _ ⟨stl1, _, pCs.set (out.toNat - 1) sH,
          pEs, hwf1, hExt01, Nat.le_trans houtIdx (Nat.le_succ _), h1, by simp [hpCsLen],
          hpEsLen, h2, h3, h4, h5, h6, fun _ hi1 => h7 hi1, htrNext2, fperm% hml2⟩
  · have hsameEq0 : same = 0#64 := hsameZ
    have hgtPrev := hsame0 hsameEq0
    have hldP : loadVal ml i64 p = some cPtr := loadVal_cell64 (fperm% hmlC)
    obtain ⟨hstC, hml1⟩ := array64_store_idx_mp (i := out) (v := ci)
      (hpCsLen.symm ▸ houtLtLen) (fperm% hmlC : (array64 cPtr pCs ⋆ _) ml)
    have ho1 : (out + 1#64).toNat = out.toNat + 1 := sort_bv64_add1 houtLtLen hLenLt56
    refine ⟨cPtr, hldP, hstC, ?_⟩
    refine wp_join0 (fun ml2 =>
      ∃ pEs' : List (BitVec 32),
        pEs'.length = P.terms.length * P.nvars ∧
        pEs'.take ((out.toNat + 1) * P.nvars) = mpolyEncodeExps (outTs ++ [ti]) ∧
        ((srcC = cPtr ∧ srcE = ePtr ∧
          pEs'.drop ((idx.toNat + 1) * P.nvars) =
            (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars)) ∨
         (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧
          teEs = mpolyEncodeExps srcTs)) ∧
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
         cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array64 cPtr (pCs.set out.toNat ci) ⋆
         array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
         array (t := i32) ePtr pEs' ⋆
         array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆
         array64 tc tcCs ⋆ array (t := i32) te teEs ⋆ R) ml2)
      (fun _ ml2 hInv2 => ?_) (fun J3 hJ3 => ?_)
    · rcases hInv2 with ⟨pEs', hpEs'Len, hpEs'Pref, htrE, hml2⟩
      simp only [Blocks.get]; fsteps_straight
      have htrFull :
          (srcC = cPtr ∧ srcE = ePtr ∧
            (pCs.set out.toNat ci).drop (idx.toNat + 1) =
              srcCs.drop (idx.toNat + 1) ∧
            pEs'.drop ((idx.toNat + 1) * P.nvars) =
              (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars)) ∨
          (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧
            teEs = mpolyEncodeExps srcTs) := by
        rcases htrE with ⟨rfl, rfl, hdE⟩ | h
        · rcases htrNext with ⟨_, _, hdC, _⟩ | ⟨hEq, _, _, _⟩
          · left; refine ⟨rfl, rfl, ?_, hdE⟩
            rw [← hdC]; apply List.ext_getElem (by simp)
            intro k _ _
            have hne : out.toNat ≠ idx.toNat + 1 + k := Nat.ne_of_lt
              (Nat.lt_of_le_of_lt houtIdx (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                (Nat.le_add_right _ _)))
            simp [List.getElem_set_ne hne]
          · exfalso
            rcases hpC : pCs with _ | ⟨c0, _⟩
            · rw [hpC] at hpCsLen; exact absurd (hpCsLen.symm ▸ hilt) (Nat.not_lt_zero _)
            rcases htC : tcCs with _ | ⟨t0, _⟩
            · rw [htC] at htcCsLen; exact absurd (htcCsLen.symm ▸ hilt) (Nat.not_lt_zero _)
            have hmC' := hmlC; rw [hpC, htC] at hmC'
            simp only [array64_cons] at hmC'
            exact cell64_sep_ne (m := ml)
              (fperm% hmC' : (cell64 srcC c0 ⋆ cell64 tc t0 ⋆ _) ml) hEq
        · exact Or.inr h
      refine hJ (out + 1#64) ml2 ⟨stl, outTs ++ [ti], pCs.set out.toNat ci,
        pEs', hwfL, hExtL, ho1.symm ▸ Nat.succ_le_succ houtIdx, by simp [houtLen, ho1],
        by simp [hpCsLen], hpEs'Len,
        mpolyIsCanonical_append_term hcanOut htiNz (hsrcE ti htiMem)
          (fun hne => by
            have ho : 0 < out.toNat := by
              rw [← houtLen]; exact list_length_pos_of_ne_nil hne
            simpa [houtLen] using hgtPrev ho),
        ?_, ?_, by rw [ho1]; exact hpEs'Pref, ?_, ?_, htrFull, hml2⟩
      · intro u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hu32Out u h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hsrcU ti htiMem
      · rw [ho1, List.take_succ_eq_append_getElem (by simp [hpCsLen, houtLtLen]),
          List.getElem_set_self, list_take_set_of_le (Nat.le_refl _),
          List.map_append, List.map_cons, List.map_nil]
        exact BigIntListDenotes.append hdenOut ⟨hdci, trivial⟩
      · intro e; have hc := hcoeffInv e
        rw [hsrcDrop, mpolyTermsCoeffAt_cons] at hc
        rw [mpolyTermsCoeffAt_append_singleton, Int.add_assoc]; exact hc
      · intro _ hi1
        have hge2 := hsrcSorted idx.toNat (idx.toNat + 1) (Nat.zero_le _)
          (Nat.lt_succ_self _) hi1 (hsrcLen.symm ▸ hi1)
        have h1 : ((outTs ++ [ti])[(out + 1#64).toNat - 1]'(by
            simp [houtLen, ho1])).exp = ti.exp := by
          rw [List.getElem_append_right
            (by rw [houtLen, ho1, Nat.add_sub_cancel]; exact Nat.le_refl _)]
          simp [houtLen, ho1]
        rw [h1]; exact hge2
    · fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
        have hldE : loadVal (storeMem ml i64 (cPtr + out * 8#64) ci)
            i64 (p + 8#64) = some ePtr := loadVal_cell64 (fperm% hml1)
        have hsumO : out.toNat * P.nvars + P.nvars = (out.toNat + 1) * P.nvars := by
          rw [Nat.add_mul, Nat.one_mul]
        have hsumI : idx.toNat * P.nvars + P.nvars = (idx.toNat + 1) * P.nvars := by
          rw [Nat.add_mul, Nat.one_mul]
        have hptrO := sort_row_ptr (e := ePtr) hnvNat houtLtLen hbytesLt
        have hptrI := sort_row_ptr (e := srcE) hnvNat hilt hbytesLt
        fsteps_straight; refine ⟨ePtr, hldE, ?_⟩
        fsteps_straight; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val, lift2]
        rw [hptrO, hptrI]
        rcases hSrcTrack with ⟨hsrcC, hsrcE_, hdC, hdE⟩ | ⟨hsrcC, hsrcE_, htcEq, hteEq⟩
        · rw [hsrcE_]
          by_cases hoEqI : out.toNat = idx.toNat
          · right
            have hFoc := array32_slice_focus (a := ePtr) (xs := pEs)
              (off := out.toNat * P.nvars) (len := P.nvars) (hpEsLen.symm ▸ sort_row_le houtLtLen)
            have hmF := hml1; rw [hFoc] at hmF
            refine ⟨(pEs.drop (out.toNat * P.nvars)).take P.nvars, _,
              by rw [hoEqI], by rw [sort_len_td hpEsLen houtLtLen, hnvNat], fperm% hmF, ?_⟩
            have hrowTi : (pEs.drop (idx.toNat * P.nvars)).take P.nvars =
                ti.exp.map (BitVec.ofNat 32) := by
              rw [hdE]; have h := mpolyEncodeExps_row (eTail := []) hsrcE idx.toNat hiSrcT
              simpa using h
            have hpEsPref' : pEs.take ((out.toNat + 1) * P.nvars) =
                mpolyEncodeExps (outTs ++ [ti]) := by
              rw [← hsumO, List.take_add, hpEsPref, hoEqI, hrowTi,
                mpolyEncodeExps_append]; simp [mpolyEncodeExps]
            have hdE' : pEs.drop ((idx.toNat + 1) * P.nvars) =
                (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars) := by
              have h1 := congrArg (List.drop P.nvars) hdE
              simp only [List.drop_drop, hsumI] at h1; exact h1
            intro ml2 hml2; fsteps_straight
            have hml2' : ((array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out.toNat * P.nvars)))
                  ((pEs.drop (out.toNat * P.nvars)).take P.nvars) ⋆
                (array (t := i32) ePtr (pEs.take (out.toNat * P.nvars)) ⋆
                 array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (out.toNat * P.nvars + P.nvars)))
                   (pEs.drop (out.toNat * P.nvars + P.nvars)))) ⋆
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                 FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                 cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
                 cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
                 cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                 cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
                 array64 cPtr (pCs.set out.toNat ci) ⋆
                 array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
                 array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆
                 array64 tc tcCs ⋆ array (t := i32) te teEs ⋆ R)) ml2 := fperm% hml2
            rw [← hFoc] at hml2'
            exact hJ3 ml2 ⟨pEs, hpEsLen, hpEsPref', Or.inl ⟨hsrcC, hsrcE_, hdE'⟩, fperm% hml2'⟩
          · left
            have hoLtI : out.toNat < idx.toNat := Nat.lt_of_le_of_ne houtIdx hoEqI
            have hoffLe : out.toNat * P.nvars + P.nvars ≤ idx.toNat * P.nvars := by
              rw [hsumO]; exact Nat.mul_le_mul_right P.nvars hoLtI
            have hFoc2 := array32_slice_focus2 (a := ePtr) (xs := pEs)
              (off1 := out.toNat * P.nvars) (off2 := idx.toNat * P.nvars)
              (len := P.nvars) hoffLe (hpEsLen.symm ▸ sort_row_le hilt)
            have hmF := hml1; rw [hFoc2] at hmF
            refine ⟨(pEs.drop (out.toNat * P.nvars)).take P.nvars,
              (pEs.drop (idx.toNat * P.nvars)).take P.nvars, _,
              by rw [sort_len_td hpEsLen houtLtLen, hnvNat],
              by rw [sort_len_td hpEsLen hilt, hnvNat], fperm% hmF, ?_⟩
            intro ml2 hml2; fsteps_straight
            obtain ⟨pEs', hlen', hpref', hdE', hArr'⟩ :=
              mpoly_combine_exp_repack_inplace (m := ml2) hoLtI hilt hpEsLen hsrcE
                hsrcLen hpEsPref hdE (fperm% hml2)
            exact hJ3 ml2 ⟨pEs', hlen', hpref', Or.inl ⟨hsrcC, hsrcE_, hdE'⟩, fperm% hArr'⟩
        · left
          rw [hsrcE_]
          have hFocP := array32_slice_focus (a := ePtr) (xs := pEs)
            (off := out.toNat * P.nvars) (len := P.nvars) (hpEsLen.symm ▸ sort_row_le houtLtLen)
          have hFocS := array32_slice_focus (a := te)
            (xs := mpolyEncodeExps srcTs) (off := idx.toNat * P.nvars)
            (len := P.nvars) (hsrcEsLen.symm ▸ sort_row_le hilt)
          have hmF := hml1; rw [hteEq] at hmF; rw [hFocP, hFocS] at hmF
          refine ⟨(pEs.drop (out.toNat * P.nvars)).take P.nvars,
            ((mpolyEncodeExps srcTs).drop (idx.toNat * P.nvars)).take P.nvars, _,
            by rw [sort_len_td hpEsLen houtLtLen, hnvNat],
            by rw [sort_len_td hsrcEsLen hilt, hnvNat], fperm% hmF, ?_⟩
          intro ml2 hml2; fsteps_straight
          obtain ⟨pEs', hlen', hpref', hArr'⟩ :=
            mpoly_combine_exp_repack_disj (m := ml2) houtIdx hilt hpEsLen hsrcE
              hsrcLen hpEsPref (fperm% hml2)
          rw [← hteEq] at hArr'
          exact hJ3 ml2 ⟨pEs', hlen', hpref', Or.inr ⟨hsrcC, hsrcE_, htcEq, hteEq⟩, fperm% hArr'⟩
      · have hnv0 : P.nvars = 0 := by
          have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
          rw [hnvNat] at this; exact this
        have hpEs0 : pEs = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hpEsLen, hnv0, Nat.mul_zero])
        have henc0 : mpolyEncodeExps (outTs ++ [ti]) = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [mpolyEncodeExps_length (nv := 0), Nat.mul_zero]
          intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · rw [← hnv0]; exact (hcanOut.1 u h1).2
          · simp only [List.mem_singleton] at h2; subst h2; rw [← hnv0]
            exact hsrcE ti htiMem
        have htrE : (srcC = cPtr ∧ srcE = ePtr ∧
            pEs.drop ((idx.toNat + 1) * P.nvars) =
              (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars)) ∨
            (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧
             teEs = mpolyEncodeExps srcTs) := by
          rcases hSrcTrack with ⟨rfl, rfl, _, _⟩ | h
          · left; refine ⟨rfl, rfl, ?_⟩
            have h1 : mpolyEncodeExps srcTs = [] :=
              List.eq_nil_of_length_eq_zero (by rw [hsrcEsLen, hnv0, Nat.mul_zero])
            simp [hpEs0, h1]
          · exact Or.inr h
        fsteps_straight
        exact hJ3 (storeMem ml i64 (cPtr + out * 8#64) ci)
          ⟨pEs, hpEsLen, by simp [hpEs0, henc0], htrE, fperm% hml1⟩

private theorem sort_combine_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {ctx pool arena p cPtr ePtr tc te srcC srcE dstC dstE : Val i64}
    {st : PoolState} {ar arF : ArenaState} {P : FmpzMpoly} {alloc : Nat}
    {hs cTail srcCs dstCs : List (BitVec 64)} {eTail dstEs : List (BitVec 32)}
    {srcTs : List MpolyTerm} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64}
    (hwfSt : st.Wf) (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False)
      (fun k => inRange tc (8 * P.terms.length) k ∨
        inRange te (4 * (P.terms.length * P.nvars)) k))
    (hlenE : ∀ t ∈ P.terms, t.exp.length = P.nvars) (hnvLt : P.nvars < 2 ^ 64)
    (hlen : hs.length = P.terms.length) (hal : hs.length + cTail.length = alloc)
    (hlt : alloc < 2 ^ 56) (het : eTail.length = cTail.length * P.nvars)
    (hesBytesLt : 4 * (alloc * P.nvars) < 2 ^ 64)
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * P.nvars)) k)
    (hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
    (hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars)
    (hsrcLen : srcTs.length = P.terms.length) (hsrcCsLen : srcCs.length = P.terms.length)
    (hdstCsLen : dstCs.length = P.terms.length) (hdstEsLen :
          dstEs.length = P.terms.length * P.nvars)
    (hsrcE : ∀ t ∈ srcTs, t.exp.length = P.nvars) (hsrcU : mpolyExpsU32 srcTs)
    (hsrcDen : BigIntListDenotes st srcCs (srcTs.map (·.coeff)))
    (hsrcCoeff : ∀ e, mpolyTermsCoeffAt srcTs e = mpolyTermsCoeffAt P.terms e)
    (hsrcSorted : MpolySliceWeakSorted srcTs 0 P.terms.length)
    (hsrcEsLen : (mpolyEncodeExps srcTs).length = P.terms.length * P.nvars)
    (hBufs : (srcC = cPtr ∧ srcE = ePtr ∧ dstC = tc ∧ dstE = te) ∨
      (srcC = tc ∧ srcE = te ∧ dstC = cPtr ∧ dstE = ePtr))
    (hmlUnf : (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
      array64 dstC dstCs ⋆ array (t := i32) dstE dstEs ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
      cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
      array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆ R) ml)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar ⋆
        WithDom (FmpzMpolyAtCap st' p (mpolyCanon P) alloc) dP ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (MpolyCtxPtrs ctx pool arena st' ar ⋆
        WithDom (FmpzMpolySlotCapNv p P.nvars alloc) dP ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (sortCombineLoopExpr p (BitVec.ofNat 64 P.terms.length) (BitVec.ofNat 64 P.nvars)
      arena pool (BitVec.ofNat 64 ar.top) srcC srcE) ml := by
  have hLenLeAl : P.terms.length ≤ alloc := hlen ▸ hal ▸ Nat.le_add_right _ _
  have hLenLt56 : P.terms.length < 2 ^ 56 := Nat.lt_of_le_of_lt hLenLeAl hlt
  have hLenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars hLenLeAl
  have hbytesLt : 4 * (P.terms.length * P.nvars) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hLenNvLe) hesBytesLt
  dsimp only [sortCombineLoopExpr]
  fwhile_vars (μ := fun _ idx => P.terms.length - idx.toNat)
    (inv := fun out idx ml =>
      ∃ (stl : PoolState) (outTs : List MpolyTerm) (pCs tcCs : List (BitVec 64))
        (pEs teEs : List (BitVec 32)),
        stl.Wf ∧ st.Extends stl ∧
        out.toNat ≤ idx.toNat ∧ idx.toNat ≤ P.terms.length ∧
        ∃ houtLen : outTs.length = out.toNat,
        pCs.length = P.terms.length ∧
        tcCs.length = P.terms.length ∧
        pEs.length = P.terms.length * P.nvars ∧
        teEs.length = P.terms.length * P.nvars ∧
        mpolyIsCanonical ⟨P.nvars, outTs⟩ ∧ mpolyExpsU32 outTs ∧
        BigIntListDenotes stl (pCs.take out.toNat) (outTs.map (·.coeff)) ∧
        pEs.take (out.toNat * P.nvars) = mpolyEncodeExps outTs ∧
        (∀ e, mpolyTermsCoeffAt outTs e + mpolyTermsCoeffAt (srcTs.drop idx.toNat) e =
              mpolyTermsCoeffAt srcTs e) ∧
        (∀ (ho : 0 < out.toNat) (hi : idx.toNat < P.terms.length),
          mpolyExpCmp (outTs[out.toNat - 1]'(houtLen.symm ▸ Nat.sub_lt ho Nat.zero_lt_one)).exp
            (srcTs[idx.toNat]'(hsrcLen.symm ▸ hi)).exp ≠ .lt) ∧
        ((srcC = cPtr ∧ srcE = ePtr ∧
          pCs.drop idx.toNat = srcCs.drop idx.toNat ∧
          pEs.drop (idx.toNat * P.nvars) =
            (mpolyEncodeExps srcTs).drop (idx.toNat * P.nvars)) ∨
         (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧ teEs = mpolyEncodeExps srcTs)) ∧
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
         FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
         cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array64 cPtr pCs ⋆
         array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
         array (t := i32) ePtr pEs ⋆
         array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆
         array64 tc tcCs ⋆ array (t := i32) te teEs ⋆ R) ml)
  · rintro ⟨stl, outTs, pCs, tcCs, pEs, teEs, hwfL, hExtL, houtIdx, hidxLe,
      houtLen, hpCsLen, htcCsLen, hpEsLen, hteEsLen, hcanOut, hu32Out,
      hdenOut, hpEsPref, hcoeffInv, hlastGe, hSrcTrack, hmlC⟩
    fbranch hilt hige
    · rw [hlenNat] at hilt
      have hi1 : (idx + 1#64).toNat = idx.toNat + 1 := sort_bv64_add1 hilt hLenLt56
      have hiSrcT : idx.toNat < srcTs.length := hsrcLen.symm ▸ hilt
      have hiSrcC : idx.toNat < srcCs.length := hsrcCsLen.symm ▸ hilt
      have hiPCs : idx.toNat < pCs.length := hpCsLen.symm ▸ hilt
      let ti := srcTs[idx.toNat]'hiSrcT
      let ci := srcCs[idx.toNat]'hiSrcC
      have htiMem : ti ∈ srcTs := List.getElem_mem _
      have hdci : BigInt.Denotes stl ci ti.coeff := by
        have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hsrcDen)
          idx.toNat hiSrcC (by rw [List.length_map]; exact hiSrcT)
        simpa [List.getElem_map] using h
      have hldCi : loadVal ml i64 (srcC + idx * 8#64) = some ci := by
        rcases hSrcTrack with ⟨hsrcC, _, hdpC, _⟩ | ⟨hsrcC, _, htcEq, _⟩
        · rw [hsrcC]
          have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := pCs) (i := idx)
            hiPCs (fperm% hmlC)
          have heq : pCs[idx.toNat]'hiPCs = ci := by
            have h1 := congrArg (·.head?) hdpC
            rw [List.drop_eq_getElem_cons hiPCs, List.drop_eq_getElem_cons hiSrcC] at h1
            exact Option.some.inj h1
          rwa [heq] at h
        · rw [hsrcC]; rw [htcEq] at hmlC
          exact array64_load_idx_mp (m := ml) (a := tc) (xs := srcCs) (i := idx)
            hiSrcC (fperm% hmlC)
      have hsrcDrop : srcTs.drop idx.toNat = ti :: srcTs.drop (idx.toNat + 1) :=
        List.drop_eq_getElem_cons hiSrcT
      have htrNext :
          (srcC = cPtr ∧ srcE = ePtr ∧
            pCs.drop (idx.toNat + 1) = srcCs.drop (idx.toNat + 1) ∧
            pEs.drop ((idx.toNat + 1) * P.nvars) =
              (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars)) ∨
          (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧ teEs = mpolyEncodeExps srcTs) := by
        rcases hSrcTrack with ⟨rfl, rfl, hdC, hdE⟩ | h
        · left; refine ⟨rfl, rfl, ?_, ?_⟩
          · have h1 := congrArg (List.drop 1) hdC
            simp only [List.drop_drop] at h1; exact h1
          · have h1 := congrArg (List.drop P.nvars) hdE
            simp only [List.drop_drop,
              show idx.toNat * P.nvars + P.nvars = (idx.toNat + 1) * P.nvars by
                rw [Nat.add_mul, Nat.one_mul]] at h1; exact h1
        · exact Or.inr h
      refine ⟨ci, hldCi, ?_⟩
      let ciJoinInv :=
        sortCiJoinInv ctx pool arena p cPtr ePtr tc te srcC srcE st ar arF P alloc cTail eTail srcTs
          hsrcLen srcCs tcCs teEs dP R idx
      fjoin_vars (inv := fun out' ml' => ciJoinInv out' ml')
      · rintro ⟨stl', outTs', pCs', pEs', hwf', hExt', ho', hot', hpc', hpe',
          hcan', hu', hden', hpref', hcf', hlg', htr', hml'⟩
        fsteps_straight
        exact hBack out' (idx + 1#64) ml' (by rw [hi1]; exact sort_sub_dec hilt)
          ⟨stl', outTs', pCs', tcCs, pEs', teEs, hwf', hExt', hi1.symm ▸ ho', hi1.symm ▸ hilt, hot',
           hpc', htcCsLen, hpe', hteEsLen, hcan', hu', hden', hpref',
           by rw [hi1]; exact hcf',
           fun ho hi => by simpa only [hi1] using hlg' ho (by rw [← hi1]; exact hi),
           by rw [hi1]; exact htr', hml'⟩
      · have hJCi := hJ
        fbranch hciNz hciZ
        · have htiNz : ti.coeff ≠ 0 :=
            fun h => hciNz ((BigInt.Denotes.eq_one_iff hdci).mpr h)
          let samePred := fun (same : BitVec 64) (ml1 : Mem 64) =>
            ml1 = ml ∧ (same = 0#64 ∨ same = 1#64) ∧
            (same = 1#64 → ∃ ho : 0 < out.toNat,
              (outTs[out.toNat - 1]'(houtLen.symm ▸ Nat.sub_lt ho Nat.zero_lt_one)).exp = ti.exp) ∧
            (same = 0#64 → ∀ ho : 0 < out.toNat,
              mpolyExpCmp
                (outTs[out.toNat - 1]'(houtLen.symm ▸ Nat.sub_lt ho Nat.zero_lt_one)).exp
                ti.exp = .gt)
          fjoin_vars (inv := fun same ml1 => samePred same ml1)
          · rintro ⟨hml1Eq, hsame01, hsame1, hsame0⟩; rw [hml1Eq]
            exact sort_combine_same_wp hAddOom hExpCopy hwfF hExtF hConsF hnvLt hlen hal hlt het
              hesBytesLt hD hlenNat hnvNat hsrcLen hsrcCsLen hsrcE hsrcU hsrcSorted hsrcEsLen hwfL
                hExtL houtIdx hilt houtLen hpCsLen htcCsLen hpEsLen hteEsLen hcanOut hu32Out hdenOut
                  hpEsPref hcoeffInv hSrcTrack hmlC hdci hsrcDrop htrNext htiNz hsame01 hsame1
                    hsame0 hJCi hQ
          · have hJSame0 := hJ
            fbranch hoPos hoZ
            · have hoGt0 : 0 < out.toNat := by simpa using hoPos
              have hom1LtO : out.toNat - 1 < out.toNat := Nat.sub_lt hoGt0 Nat.zero_lt_one
              have hom1LtOut : out.toNat - 1 < outTs.length := houtLen.symm ▸ hom1LtO
              have hom1LtLen : out.toNat - 1 < P.terms.length :=
                Nat.lt_trans hom1LtO (Nat.lt_of_le_of_lt houtIdx hilt)
              fjoin_vars (inv := samePred)
              · intro h; fsteps_straight; apply hJSame0; exact h
              · have hJSame1 := hJ
                fbranch hnvZ hnvNz
                · have hnv0 : P.nvars = 0 := by
                    have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by rw [hnvZ]; rfl
                    rw [hnvNat] at this; exact this
                  have he1 : (outTs[out.toNat - 1]'hom1LtOut).exp = [] :=
                    List.eq_nil_of_length_eq_zero
                      ((hcanOut.1 _ (List.getElem_mem _)).2.trans hnv0)
                  have he2 : ti.exp = [] :=
                    List.eq_nil_of_length_eq_zero ((hsrcE ti htiMem).trans hnv0)
                  fsteps_straight
                  exact hJSame1 1#64 ml ⟨rfl, Or.inr rfl, fun _ => ⟨hoGt0, he1.trans he2.symm⟩,
                    fun h => absurd h (by decide)⟩
                · fjoin_vars (inv := samePred)
                  · intro h; fsteps_straight; apply hJSame1; exact h
                  · have hnvGt0 : 0 < P.nvars := Nat.pos_of_ne_zero fun h =>
                      hnvNz (BitVec.eq_of_toNat_eq (by rw [hnvNat]; exact h))
                    have hom1 : (out - (1 : BitVec 64)).toNat = out.toNat - 1 :=
                      sort_bv64_sub1 hoGt0
                    have hldE : loadVal ml i64 (p + 8#64) = some ePtr :=
                      loadVal_cell64 (fperm% hmlC)
                    have hsumO : (out.toNat - 1) * P.nvars + P.nvars = out.toNat * P.nvars := by
                      rw [← Nat.add_one_mul, Nat.sub_add_cancel hoGt0]
                    have hptrO : ePtr +
                        (out - (1 : BitVec 64)) * BitVec.ofNat 64 P.nvars * (4 : BitVec 64) =
                        ePtr + BitVec.ofNat 64 (4 * ((out.toNat - 1) * P.nvars)) := by
                      have h := sort_row_ptr (e := ePtr) (idx := out - (1 : BitVec 64)) hnvNat
                        (hom1.symm ▸ hom1LtLen) hbytesLt
                      rwa [hom1] at h
                    have hptrI := sort_row_ptr (e := srcE) hnvNat hilt hbytesLt
                    have hrowO : (pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars =
                        (outTs[out.toNat - 1]'hom1LtOut).exp.map (BitVec.ofNat 32) := by
                      have h1 : (pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars =
                          ((pEs.take (out.toNat * P.nvars)).drop
                            ((out.toNat - 1) * P.nvars)).take P.nvars := by
                        rw [List.drop_take, List.take_take,
                          Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.le_of_eq hsumO))]
                      rw [h1, hpEsPref]
                      have h2 := mpolyEncodeExps_row (eTail := []) (fun u hu => (hcanOut.1 u hu).2)
                        (out.toNat - 1) hom1LtOut
                      simpa using h2
                    have hdecO :
                      ((pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars).map BitVec.toNat =
                        (outTs[out.toNat - 1]'hom1LtOut).exp := by
                      rw [hrowO]; exact bv32_map_ofNat_toNat (hu32Out _ (List.getElem_mem _))
                    have hdecTi :
                      (((mpolyEncodeExps srcTs).drop (idx.toNat * P.nvars)).take P.nvars).map
                        BitVec.toNat = ti.exp := by
                      have h := mpolyEncodeExps_row (eTail := []) hsrcE idx.toNat hiSrcT
                      simp only [List.append_nil] at h; rw [h]
                      exact bv32_map_ofNat_toNat (hsrcU ti htiMem)
                    have hge := hlastGe hoGt0 hilt
                    have hAfterCmp : ∀ (res : BitVec 64),
                        res = ordToBv64 (mpolyExpCmp (outTs[out.toNat - 1]'hom1LtOut).exp ti.exp) →
                        (res = 0#64 → J (1#64, ()) ml) ∧ (res ≠ 0#64 → J (0#64, ()) ml) := by
                      intro res hres; subst hres; refine ⟨fun hceq => ?_, fun hcne => ?_⟩
                      · exact hJ 1#64 ml ⟨rfl, Or.inr rfl,
                          fun _ => ⟨hoGt0,
                            (mpolyExpCmp_eq_iff _ _).mp ((ordToBv64_eq_zero_iff _).mp hceq)⟩,
                          fun h => absurd h (by decide)⟩
                      · have hne : mpolyExpCmp (outTs[out.toNat - 1]'hom1LtOut).exp ti.exp ≠ .eq :=
                          fun h => hcne ((ordToBv64_eq_zero_iff _).mpr h)
                        have hgt : mpolyExpCmp (outTs[out.toNat - 1]'hom1LtOut).exp ti.exp =
                            .gt := by
                          cases ho : mpolyExpCmp (outTs[out.toNat - 1]'hom1LtOut).exp ti.exp with
                          | lt => exact absurd ho hge | eq => exact absurd ho hne | gt => rfl
                        exact hJ 0#64 ml ⟨rfl, Or.inl rfl, fun h => absurd h (by decide),
                          fun _ _ => hgt⟩
                    fsteps_straight; refine ⟨ePtr, hldE, ?_⟩
                    fsteps_straight; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
                    change mpolyExpCmpSpec
                      (ePtr + (out - (1 : BitVec 64)) * BitVec.ofNat 64 P.nvars * (4 : BitVec 64),
                       srcE + idx * BitVec.ofNat 64 P.nvars * (4 : BitVec 64),
                       BitVec.ofNat 64 P.nvars, ()) ml _ X
                    rw [hptrO, hptrI]
                    rcases hSrcTrack with ⟨_, hsrcE_, _, hdE⟩ | ⟨_, hsrcE_, _, hteEq⟩
                    · rw [hsrcE_]
                      have hoffLe : (out.toNat - 1) * P.nvars + P.nvars ≤ idx.toNat * P.nvars := by
                        rw [hsumO]; exact Nat.mul_le_mul_right P.nvars houtIdx
                      have hFoc2 := array32_slice_focus2 (a := ePtr) (xs := pEs)
                        (off1 := (out.toNat - 1) * P.nvars) (off2 := idx.toNat * P.nvars)
                        (len := P.nvars) hoffLe (hpEsLen.symm ▸ sort_row_le hilt)
                      have hmF := hmlC; rw [hFoc2] at hmF
                      refine ⟨(pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars,
                        (pEs.drop (idx.toNat * P.nvars)).take P.nvars, _,
                        by rw [sort_len_td hpEsLen hom1LtLen, hnvNat],
                        by rw [sort_len_td hpEsLen hilt, hnvNat], fperm% hmF, ?_⟩
                      rw [hdecO, hdE, hdecTi]
                      fbranch hceq hcne
                      · fsteps_straight; exact (hAfterCmp _ rfl).1 hceq
                      · fsteps_straight; exact (hAfterCmp _ rfl).2 hcne
                    · rw [hsrcE_]
                      have hFocP := array32_slice_focus (a := ePtr) (xs := pEs)
                        (off := (out.toNat - 1) * P.nvars) (len := P.nvars)
                        (hpEsLen.symm ▸ sort_row_le hom1LtLen)
                      have hFocS := array32_slice_focus (a := te)
                        (xs := mpolyEncodeExps srcTs) (off := idx.toNat * P.nvars)
                        (len := P.nvars) (hsrcEsLen.symm ▸ sort_row_le hilt)
                      have hmF := hmlC; rw [hteEq] at hmF; rw [hFocP, hFocS] at hmF
                      refine ⟨(pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars,
                        ((mpolyEncodeExps srcTs).drop (idx.toNat * P.nvars)).take P.nvars, _,
                        by rw [sort_len_td hpEsLen hom1LtLen, hnvNat],
                        by rw [sort_len_td hsrcEsLen hilt, hnvNat], fperm% hmF, ?_⟩
                      rw [hdecO, hdecTi]
                      fbranch hceq hcne
                      · fsteps_straight; exact (hAfterCmp _ rfl).1 hceq
                      · fsteps_straight; exact (hAfterCmp _ rfl).2 hcne
            · have hoEq0 : out.toNat = 0 := Nat.eq_zero_of_le_zero (by simpa using hoZ)
              fsteps_straight
              exact hJ 0#64 ml ⟨rfl, Or.inl rfl, fun h => absurd h (by decide),
                fun _ ho => absurd (hoEq0 ▸ ho) (Nat.lt_irrefl _)⟩
        · have htiZ : ti.coeff = 0 := (BigInt.Denotes.eq_one_iff hdci).mp hciZ
          fsteps_straight
          refine hJ out ml ⟨stl, outTs, pCs, pEs, hwfL, hExtL,
            Nat.le_trans houtIdx (Nat.le_succ _), houtLen,
            hpCsLen, hpEsLen, hcanOut, hu32Out, hdenOut, hpEsPref, ?_, ?_, htrNext, hmlC⟩
          · intro e; have hc := hcoeffInv e
            rw [hsrcDrop, mpolyTermsCoeffAt_cons, htiZ] at hc
            by_cases he : ti.exp = e
            · simp only [he, ↓reduceIte, Int.zero_add] at hc; exact hc
            · simp only [he, ↓reduceIte, Int.zero_add] at hc; exact hc
          · intro ho hi1
            exact mpolyExpCmp_ne_lt_of_ge (mpolyExpCmp_ge_trans
              (mpolyExpCmp_ge_of_ne_lt (hlastGe ho hilt))
              (mpolyExpCmp_ge_of_ne_lt (hsrcSorted idx.toNat (idx.toNat + 1)
                (Nat.zero_le _) (Nat.lt_succ_self _) hi1 (hsrcLen.symm ▸ hi1))))
    · rw [hlenNat] at hige
      have hidxEq : idx.toNat = P.terms.length := Nat.le_antisymm hidxLe hige
      have hcanonEq : ⟨P.nvars, outTs⟩ = mpolyCanon P := by
        apply mpolyCombine_eq_canon hcanOut hlenE
        intro e; have hc := hcoeffInv e
        rw [hidxEq, List.drop_of_length_le (hsrcLen ▸ Nat.le_refl _), mpolyTermsCoeffAt_nil,
          Int.add_zero] at hc
        exact hc.trans (hsrcCoeff e)
      obtain ⟨hstL, hstTop, hmOk⟩ := mpoly_sort_combine_pack_ok hwfF hExtF hnvLt
        (by rw [← hlen]; exact hal) hlt het hesBytesLt (hidxEq ▸ houtIdx) houtLen hpCsLen
        htcCsLen hpEsLen hteEsLen hcanOut hu32Out hdenOut hpEsPref hcanonEq hConsF hD hmlC
      exact ⟨hstL, hstTop, (hQ 1#64 stl _ (Or.inr rfl) hwfL hExtL).1 rfl hmOk⟩
  · fsteps_straight
    rcases hBufs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact hJ 0#64 0#64 ml ⟨st, [], srcCs, dstCs, mpolyEncodeExps srcTs, dstEs, hwfSt,
        PoolState.Extends.refl st, Nat.le_refl 0, Nat.zero_le _, rfl, hsrcCsLen,
        hdstCsLen, hsrcEsLen, hdstEsLen, ⟨(fun _ h => by cases h), trivial⟩,
        (fun _ h => by cases h), (by simp [BigIntListDenotes]), (by simp [mpolyEncodeExps]),
        (fun e => by simp [mpolyTermsCoeffAt_nil]), (fun ho => by simp at ho),
        Or.inl ⟨rfl, rfl, rfl, rfl⟩, fperm% hmlUnf⟩
    · exact hJ 0#64 0#64 ml ⟨st, [], dstCs, srcCs, dstEs, mpolyEncodeExps srcTs, hwfSt,
        PoolState.Extends.refl st, Nat.le_refl 0, Nat.zero_le _, rfl, hdstCsLen,
        hsrcCsLen, hdstEsLen, hsrcEsLen, ⟨(fun _ h => by cases h), trivial⟩,
        (fun _ h => by cases h), (by simp [BigIntListDenotes]), (by simp [mpolyEncodeExps]),
        (fun e => by simp [mpolyTermsCoeffAt_nil]), (fun ho => by simp at ho),
        Or.inr ⟨rfl, rfl, rfl, rfl⟩, fperm% hmlUnf⟩

/-- `fmpz_mpoly_sort_combine(ctx, p) -> {0, 1}`: bottom-up merge sort + combine + zero strip
producing exact `mpolyCanon P` while reclaiming all scratch (`ar' = ar`, `dP' = dP`). -/
theorem fmpz_mpoly_sort_combine_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec) :
    ∀ xs m Q X, fmpzMpolySortCombineSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_sort_combine.body xs m Q X := by
  rintro ⟨ctx, p, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, P, alloc, dP, R, hwfSt, hwfAr, hm, hQ⟩
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, hlenE, hu32, hnvLt, hlen, hal, hlt, het, hesBytesLt,
      hden, hD, hflat⟩ := fmpzMpolyRawAtCap_withDom_unpack
    (by fperm hm : (WithDom (FmpzMpolyRawAtCap st p P alloc) dP ⋆
      (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m)
  have hLenLeAl : P.terms.length ≤ alloc := hlen ▸ hal ▸ Nat.le_add_right _ _
  have hLenLt56 : P.terms.length < 2 ^ 56 := Nat.lt_of_le_of_lt hLenLeAl hlt
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := sort_bv64_lt56 hLenLt56
  have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (fperm% hflat)
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec :=
    fun xs' m' Q' X' h => hExpCopy xs' m' Q' X' (Or.inl h)
  dsimp only [Func.wp, fmpz_mpoly_sort_combine, fmpz_mpoly_sort_combine_body]
  fsteps_straight; refine ⟨BitVec.ofNat 64 P.terms.length, hldLen, ?_⟩
  fbranch hlen0 hlenNe0
  · have hnil : P.terms = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hlen0; rw [hlenNat] at this; exact this)
    have hcanP : mpolyIsCanonical P :=
      ⟨(fun _ ht => by rw [hnil] at ht; cases ht), by rw [hnil]; trivial⟩
    rw [mpolyCanon_of_isCanonical hcanP] at hQ
    have hpack : (WithDom (FmpzMpolyAtCap st p P alloc) dP ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m :=
      fmpzMpolyAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
        (hs := hs) (cTail := cTail) (eTail := eTail) hcanP hu32 hnvLt hlen hal hlt het hden hD
        (fperm% hflat)
    fsteps_straight
    exact (hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl (fperm% hpack)
  · fbranch hlen1 hlenGe2
    · have h1 : P.terms.length = 1 := by
        have := congrArg BitVec.toNat hlen1; rw [hlenNat] at this; exact this
      obtain ⟨h0, t0, _, _, _, hldC, hld0, hzeroCase, hnzCase⟩ :=
        mpoly_sort_combine_wp_len01 hlenE hu32 hnvLt hlen hal hlt het hden hD hflat h1
      fsteps_straight
      refine wp_join0 (fun m' =>
        (MpolyCtxPtrs ctx pool arena st ar ⋆
         WithDom (FmpzMpolyAtCap st p (mpolyCanon P) alloc) dP ⋆ R) m')
        (fun _ m' hm' => by
          simp only [Blocks.get]; fsteps_straight
          exact (hQ 1#64 st m' (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl hm')
        (fun J0 hJ0 => ?_)
      fsteps_straight; refine ⟨cPtr, hldC, ?_⟩; fsteps_straight; refine ⟨h0, hld0, ?_⟩
      fbranch h0z h0nz
      · obtain ⟨hst, hm'⟩ := hzeroCase h0z
        fsteps_straight; refine ⟨hst, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hJ0 _ hm'
      · fsteps_straight; exact hJ0 m (hnzCase h0nz)
    · have hlen2 : 2 ≤ P.terms.length := by
        have hne0 : P.terms.length ≠ 0 := fun h => hlenNe0 (by rw [h]; rfl)
        have hne1 : P.terms.length ≠ 1 := fun h => hlenGe2 (by rw [h]; rfl)
        rcases hT : P.terms with _ | ⟨_, _ | ⟨_, _⟩⟩
        · rw [hT] at hne0; exact absurd rfl hne0
        · rw [hT] at hne1; exact absurd rfl hne1
        · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      have hlenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
        Nat.mul_le_mul_right P.nvars hLenLeAl
      have hbytesLt : 4 * (P.terms.length * P.nvars) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hlenNvLe) hesBytesLt
      have h8lenLt : 8 * P.terms.length < 2 ^ 64 :=
        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hLenLt56 (by decide : 0 < 8)) (by decide)
      have hUnpCtx := mpolyCtxPtrs_unpack (fperm% hflat :
        (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
      have hldNv : loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
        loadVal_cell64 (fperm% hUnpCtx)
      have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (fperm% hUnpCtx)
      have hldPool : loadVal m i64 ctx = some pool :=
        loadVal_cell64 (fperm% hUnpCtx)
      have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        loadVal_cell64 (by unfold FlintArenaAt at hUnpCtx; fperm hUnpCtx)
      have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
        (fperm% hUnpCtx : (FlintArenaAt arena ar ⋆ _) m)
      have h8len : (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat =
          8 * P.terms.length := by
        rw [BitVec.toNat_mul, hlenNat, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mul_comm, Nat.mod_eq_of_lt h8lenLt]
      have htcAl : ((if (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat = 0 then 8
          else (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat) + 7) / 8 * 8 =
          8 * P.terms.length := by
        have hnz : 8 * P.terms.length ≠ 0 := Nat.ne_of_gt
          (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) hlen2))
        rw [h8len, ite_eq_right hnz, Nat.mul_add_div (by decide : 0 < 8),
          show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]
      have hFailRaw : ∀ m' : Mem 64,
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
           array64 cPtr (hs ++ cTail) ⋆
           array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) m' →
          Q (0#64, ()) m' := by
        intro m' hm'
        have hCtx' := mpolyCtxPtrs_pack (fperm% hm' :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar ⋆ _) m')
        have hRaw' : (WithDom (FmpzMpolyRawAtCap st p P alloc) dP ⋆
            (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m' :=
          fmpzMpolyRawAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
            (hs := hs) (cTail := cTail) (eTail := eTail) hlenE hu32 hnvLt hlen hal hlt het hden
            hD (fperm% hCtx')
        have hSl' := withDom_mono_pred (P' := FmpzMpolySlotCapNv p P.nvars alloc)
          (fun _ hr => ⟨P.terms.length, fmpzMpolyRawAtCap_to_bufAt hr⟩) hRaw'
        exact (hQ 0#64 st m' (Or.inl rfl) hwfSt (PoolState.Extends.refl st)).2 rfl (fperm% hSl')
      fsteps_straight; refine ⟨BitVec.ofNat 64 P.nvars, hldNv, ?_⟩
      fsteps_straight; refine ⟨arena, hldAr, ?_⟩
      fsteps_straight; refine ⟨pool, hldPool, ?_⟩
      fsteps_straight; refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired hwfAr, fperm% hmFrm, ?_⟩
      dsimp only; intro tc m1 hAlloc1
      fbranch htc0 htcNz
      · rcases hAlloc1 with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · fsteps_straight; apply hFailRaw m1
          unfold FlintArenaAt at hm1 ⊢; dsimp only [ArenaState.clearRetired] at hm1
          rw [memDom_empty] at hm1; fperm hm1
        · exact absurd htc0 hne
      · rcases hAlloc1 with ⟨h0, _⟩ | ⟨htcEq, _, htcLe, hwf1, hExt1, hm1⟩
        · exact absurd h0 htcNz
        rw [htcAl] at htcLe hwf1 hExt1 hm1
        let ar1 := ar.clearRetired.bump (8 * P.terms.length)
        have hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False)
            (inRange tc (8 * P.terms.length)) := by
          intro k; rw [htcEq]
          simp [ar1, ArenaState.clearRetired, ArenaState.bump, ArenaState.Delta]
        obtain ⟨tcWs, htcWsLen, hm1A⟩ := region_to_array64_sep_mp (n := P.terms.length)
          (Nat.le_of_lt h8lenLt) (fperm% hm1 : (region tc (8 * P.terms.length) ⋆ _) m1)
        fjoin_vars (inv := fun te m2 =>
          ∃ (arF : ArenaState) (teWs : List (BitVec 32)),
            arF.Wf ∧ ar.clearRetired.Extends arF ∧ teWs.length = P.terms.length * P.nvars ∧
            ar.clearRetired.Conserves arF (fun _ => False)
              (fun k => inRange tc (8 * P.terms.length) k ∨
                        inRange te (4 * (P.terms.length * P.nvars)) k) ∧
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
             cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
             cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
             array64 cPtr (hs ++ cTail) ⋆
             array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆
             array64 tc tcWs ⋆ array (t := i32) te teWs ⋆ R) m2)
        · rintro ⟨arF, teWs, hwfF, hExtF, hteWsLen, hConsF, hm2⟩
          have hldC2 : loadVal m2 i64 p = some cPtr := loadVal_cell64 (by fperm hm2)
          have hldE2 : loadVal m2 i64 (p + 8#64) = some ePtr :=
            loadVal_cell64 (by fperm hm2)
          have hSplitC : array64 cPtr (hs ++ cTail) =
              array64 cPtr hs ⋆ array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail := by
            rw [array64_append, hlen]
          have hSplitE : array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) =
              array (t := i32) ePtr (mpolyEncodeExps P.terms) ⋆
              array (t := i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail := by
            rw [array_append, mpolyEncodeExps_length hlenE]; rfl
          have hm2Sp := hm2; rw [hSplitC, hSplitE] at hm2Sp
          have hm2Tail : (array64 cPtr hs ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms) ⋆
              array64 tc tcWs ⋆ array (t := i32) te teWs ⋆
              MpolySortTail ctx pool arena p cPtr ePtr st ar arF P.terms.length alloc P.nvars
                cTail eTail R) m2 := by
            unfold MpolySortTail; fperm hm2Sp
          generalize hTF : MpolySortTail ctx pool arena p cPtr ePtr st ar arF P.terms.length alloc
            P.nvars cTail eTail R = tailF at hm2Tail
          fsteps_straight; refine ⟨cPtr, hldC2, ?_⟩; fsteps_straight; refine ⟨ePtr, hldE2, ?_⟩
          fsteps_straight
          fwhile_vars (μ := fun _ _ _ _ width => P.terms.length - width.toNat)
            (inv := fun srcC srcE dstC dstE width ml =>
              ∃ (srcTs : List MpolyTerm) (srcCs dstCs : List (BitVec 64)) (dstEs :
                List (BitVec 32)),
                1 ≤ width.toNat ∧ width.toNat < 2 ^ 57 ∧
                MpolyRunsSorted srcTs width.toNat ∧
                srcTs.length = P.terms.length ∧ srcCs.length = P.terms.length ∧
                dstCs.length = P.terms.length ∧ dstEs.length = P.terms.length * P.nvars ∧
                (∀ t ∈ srcTs, t.exp.length = P.nvars) ∧ mpolyExpsU32 srcTs ∧
                BigIntListDenotes st srcCs (srcTs.map (·.coeff)) ∧
                (∀ e, mpolyTermsCoeffAt srcTs e = mpolyTermsCoeffAt P.terms e) ∧
                ((srcC = cPtr ∧ srcE = ePtr ∧ dstC = tc ∧ dstE = te) ∨
                 (srcC = tc ∧ srcE = te ∧ dstC = cPtr ∧ dstE = ePtr)) ∧
                (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
                 array64 dstC dstCs ⋆ array (t := i32) dstE dstEs ⋆ tailF) ml)
          · rintro ⟨srcTs, srcCs, dstCs, dstEs, hw1, hwLt, hRuns, hsrcLen, hsrcCsLen, hdstCsLen,
              hdstEsLen, hsrcE, hsrcU, hsrcDen, hsrcCoeff, hBufs, hml⟩
            have hBackW := hBack
            fbranch hwLtLen hwGeLen
            · rw [hlenNat] at hwLtLen
              fwhile_vars (μ := fun left => P.terms.length - left.toNat)
                (inv := fun left mlL =>
                  ∃ (q : Nat) (dstTsL : List MpolyTerm) (dstCsL : List (BitVec 64)),
                    left.toNat = min (q * (2 * width.toNat)) P.terms.length ∧
                    dstTsL.length = P.terms.length ∧ dstCsL.length = P.terms.length ∧
                    (∀ t ∈ dstTsL, t.exp.length = P.nvars) ∧ mpolyExpsU32 dstTsL ∧
                    BigIntListDenotes st (dstCsL.take left.toNat)
                      ((dstTsL.take left.toNat).map (·.coeff)) ∧
                    (∀ b < q, MpolySliceWeakSorted dstTsL (b * (2 * width.toNat))
                      (min ((b + 1) * (2 * width.toNat)) P.terms.length)) ∧
                    (∀ e, mpolyTermsCoeffAt (dstTsL.take left.toNat) e =
                          mpolyTermsCoeffAt (srcTs.take left.toNat) e) ∧
                    (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
                     array64 dstC dstCsL ⋆ array (t := i32) dstE (mpolyEncodeExps dstTsL) ⋆
                     tailF) mlL)
              · rintro ⟨q, dstTsL, dstCsL, hleftEq, hdLen, hdCsLen, hdE, hdU, hdDen, hBlks,
                  hPrefCf, hmlL⟩
                let hJLeft := J
                have hBackL := hBack
                fbranch hlLt hlGe
                · rw [hlenNat] at hlLt
                  have hLenLeAl : P.terms.length ≤ alloc :=
                    hlen ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hal)
                  have hLenLt56 : P.terms.length < 2 ^ 56 := Nat.lt_of_le_of_lt hLenLeAl hlt
                  have ⟨hMinEq, hStepB, _⟩ :=
                    sort_width_step_bounds (q := q) hw1 hwLt hwLtLen hLenLt56
                  have hleftQ : left.toNat = q * (2 * width.toNat) :=
                    hleftEq.trans (hMinEq (hleftEq ▸ hlLt))
                  have ⟨hlw64, hmw64, hRightMinEq⟩ := hStepB (hleftQ ▸ hlLt)
                  have hlwNat : (left + width).toNat = left.toNat + width.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (hleftQ ▸ hlw64)]
                  fjoin_vars (inv := fun mid mlM =>
                    mlM = mlL ∧ mid.toNat = min (left.toNat + width.toNat) P.terms.length)
                  · rintro ⟨hmlMEq, hmidEq⟩; rw [hmlMEq]
                    have hmwNat : (mid + width).toNat = mid.toNat + width.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (hmidEq ▸ hleftQ ▸ hmw64)]
                    fjoin_vars (inv := fun right mlR =>
                      mlR = mlL ∧ right.toNat = min (mid.toNat + width.toNat) P.terms.length)
                    · rintro ⟨hmlREq, hrightEq⟩; rw [hmlREq]
                      have hrightQ : right.toNat =
                          min ((q + 1) * (2 * width.toNat)) P.terms.length := by
                        rw [hrightEq, hmidEq, hleftQ]; exact hRightMinEq
                      have hwsL : MpolySliceWeakSorted srcTs left.toNat mid.toNat := by
                        have h := hRuns (2 * q)
                        have h1 : 2 * q * width.toNat = left.toNat := by
                          rw [hleftQ, Nat.mul_comm 2 q, Nat.mul_assoc]
                        have h2 : (2 * q + 1) * width.toNat = left.toNat + width.toNat := by
                          rw [Nat.add_mul, Nat.one_mul, h1]
                        rw [h1, h2, hsrcLen, ← hmidEq] at h; exact h
                      have hwsR : MpolySliceWeakSorted srcTs mid.toNat right.toNat := by
                        by_cases hmL : left.toNat + width.toNat < P.terms.length
                        · have h := hRuns (2 * q + 1)
                          have h0 : 2 * q * width.toNat = left.toNat := by
                            rw [hleftQ, Nat.mul_comm 2 q, Nat.mul_assoc]
                          have h1 : (2 * q + 1) * width.toNat = mid.toNat := by
                            rw [Nat.add_mul, Nat.one_mul, h0, hmidEq,
                              Nat.min_eq_left (Nat.le_of_lt hmL)]
                          have h2 : (2 * q + 1 + 1) * width.toNat = mid.toNat + width.toNat := by
                            rw [Nat.add_mul, Nat.one_mul, h1]
                          rw [h1, h2, hsrcLen, ← hrightEq] at h; exact h
                        · have hmr : mid.toNat = right.toNat := by
                            rw [hrightEq, hmidEq, Nat.min_eq_right (Nat.le_of_not_lt hmL),
                              Nat.min_eq_right (Nat.le_add_right _ _)]
                          rw [hmr]; exact mpolySliceWeakSorted_empty srcTs right.toNat
                      have hleftLeMid : left.toNat ≤ mid.toNat := by
                        rw [hmidEq]; exact Nat.le_min.mpr ⟨Nat.le_add_right _ _, Nat.le_of_lt hlLt⟩
                      have hmidLeRight : mid.toNat ≤ right.toNat := by
                        rw [hrightEq]; exact Nat.le_min.mpr
                          ⟨Nat.le_add_right _ _, by rw [hmidEq]; exact Nat.min_le_right _ _⟩
                      have hrightLeLen : right.toNat ≤ P.terms.length := by
                        rw [hrightEq]; exact Nat.min_le_right _ _
                      have hleftLtRight : left.toNat < right.toNat := by
                        have hposW : 0 < width.toNat := Nat.lt_of_lt_of_le Nat.zero_lt_one hw1
                        rw [hrightEq, hmidEq]
                        exact Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le (Nat.lt_min.mpr
                          ⟨Nat.lt_add_of_pos_right hposW, hlLt⟩) (Nat.le_add_right _ _), hlLt⟩
                      have hFinishRun : ∀ (dTs3 : List MpolyTerm) (dCs3 : List (BitVec 64))
                          (ml3 : Mem 64),
                          dTs3.length = P.terms.length → dCs3.length = P.terms.length →
                          (∀ t ∈ dTs3, t.exp.length = P.nvars) → mpolyExpsU32 dTs3 →
                          BigIntListDenotes st (dCs3.take right.toNat)
                            ((dTs3.take right.toNat).map (·.coeff)) →
                          dTs3.take left.toNat = dstTsL.take left.toNat →
                          MpolySliceWeakSorted dTs3 left.toNat right.toNat →
                          (∀ e, mpolyTermsCoeffAt (dTs3.extract left.toNat right.toNat) e =
                                mpolyTermsCoeffAt (srcTs.extract left.toNat right.toNat) e) →
                          (array64 dstC dCs3 ⋆ array (t := i32) dstE (mpolyEncodeExps dTs3) ⋆
                           array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
                           tailF) ml3 → hJLeft (right, ()) ml3 := by
                        intro dTs3 dCs3 ml3 hd3Len hd3CsLen hd3E hd3U hd3Den htkT3 hws3 hcfR hm3Flat
                        refine hBackL right ml3 (Nat.sub_lt_sub_left hlLt hleftLtRight)
                          ⟨q + 1, dTs3, dCs3, hrightQ, hd3Len, hd3CsLen, hd3E, hd3U, hd3Den, ?_, ?_,
                           by fperm hm3Flat⟩
                        · intro b hb
                          by_cases hbq : b < q
                          · have hleL :
                              min ((b + 1) * (2 * width.toNat)) P.terms.length ≤ left.toNat :=
                                Nat.le_trans (Nat.min_le_left _ _)
                                  (hleftQ.symm ▸ Nat.mul_le_mul_right _ hbq)
                            have htkB :
                              dstTsL.take (min ((b + 1) * (2 * width.toNat)) P.terms.length) =
                                dTs3.take (min ((b + 1) * (2 * width.toNat)) P.terms.length) := by
                              have h := congrArg
                                (List.take (min ((b + 1) * (2 * width.toNat)) P.terms.length)) htkT3
                              simpa [List.take_take, Nat.min_eq_left hleL] using h.symm
                            exact mpolySliceWeakSorted_take_eq
                              (hdLen.symm ▸ Nat.min_le_right _ _) htkB (hBlks b hbq)
                          · have hbeq : b = q :=
                              Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hbq) hb
                            subst hbeq; rw [← hleftQ, ← hrightQ]; exact hws3
                        · intro e
                          rw [mpolyTermsCoeffAt_take_split dTs3
                              (Nat.le_trans hleftLeMid hmidLeRight),
                            mpolyTermsCoeffAt_take_split srcTs
                              (Nat.le_trans hleftLeMid hmidLeRight),
                            mpolyTermsCoeffAt_append, mpolyTermsCoeffAt_append,
                            htkT3, hPrefCf e, hcfR e]
                      exact sort_merge_run_wp hExpCmp hExpCopy hnvLt hlenNat hnvNat
                        hLenLeAl hlt hesBytesLt hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen
                        hdLen hdCsLen hdE hdU hdDen hleftLeMid hmidLeRight hrightLeLen
                        hwsL hwsR hmlL hFinishRun
                    · fbranch hmwLt hmwGe
                      · rw [hlenNat, hmwNat] at hmwLt
                        exact hJ (mid + width) mlL
                          ⟨rfl, hmwNat.trans (Nat.min_eq_left (Nat.le_of_lt hmwLt)).symm⟩
                      · rw [hlenNat, hmwNat] at hmwGe
                        exact hJ (BitVec.ofNat 64 P.terms.length) mlL
                          ⟨rfl, hlenNat.trans (Nat.min_eq_right hmwGe).symm⟩
                  · fbranch hlwLt hlwGe
                    · rw [hlenNat, hlwNat] at hlwLt
                      exact hJ (left + width) mlL
                        ⟨rfl, hlwNat.trans (Nat.min_eq_left (Nat.le_of_lt hlwLt)).symm⟩
                    · rw [hlenNat, hlwNat] at hlwGe
                      exact hJ (BitVec.ofNat 64 P.terms.length) mlL
                        ⟨rfl, hlenNat.trans (Nat.min_eq_right hlwGe).symm⟩
                · rw [hlenNat] at hlGe
                  have hLenLt56 : P.terms.length < 2 ^ 56 := Nat.lt_of_le_of_lt
                    (hlen ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hal)) hlt
                  have ⟨_, _, h2w1, h2w57, h2w64, hSubLt⟩ :=
                    sort_width_step_bounds (q := q) hw1 hwLt hwLtLen hLenLt56
                  have hlEq : left.toNat = P.terms.length :=
                    Nat.le_antisymm (hleftEq ▸ Nat.min_le_right _ _) hlGe
                  have hRuns2 : MpolyRunsSorted dstTsL (2 * width.toNat) := by
                    intro b
                    by_cases hbq : b < q
                    · rw [hdLen]; exact hBlks b hbq
                    · have hge : P.terms.length ≤ b * (2 * width.toNat) :=
                        Nat.le_trans (hlEq ▸ hleftEq ▸ Nat.min_le_left _ _)
                          (Nat.mul_le_mul_right _ (Nat.not_lt.mp hbq))
                      intro u v hu huv hv _; rw [hdLen] at hv
                      exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hge hu)
                        (Nat.lt_of_lt_of_le (Nat.lt_trans huv hv) (Nat.min_le_right _ _)))
                        (Nat.lt_irrefl _)
                  have hdenFull : BigIntListDenotes st dstCsL (dstTsL.map (·.coeff)) := by
                    rw [hlEq, List.take_of_length_le (hdCsLen ▸ Nat.le_refl _),
                      List.take_of_length_le (hdLen ▸ Nat.le_refl _)] at hdDen; exact hdDen
                  have hcfFull : ∀ e, mpolyTermsCoeffAt dstTsL e = mpolyTermsCoeffAt P.terms e := by
                    intro e; have h := hPrefCf e
                    rw [hlEq, List.take_of_length_le (hdLen ▸ Nat.le_refl _),
                      List.take_of_length_le (hsrcLen ▸ Nat.le_refl _)] at h
                    exact h.trans (hsrcCoeff e)
                  have hwShl : (width <<< 1#64).toNat = 2 * width.toNat := by
                    change (width <<< (1#64 : BitVec 64).toNat).toNat = 2 * width.toNat
                    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_shiftLeft,
                      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h2w64]
                  exact hBackW dstC dstE srcC srcE (width <<< 1#64) mlL (hwShl ▸ hSubLt)
                    ⟨dstTsL, dstCsL, srcCs, mpolyEncodeExps srcTs, hwShl ▸ h2w1, hwShl ▸ h2w57,
                     hwShl ▸ hRuns2, hdLen, hdCsLen, hsrcCsLen,
                     by rw [mpolyEncodeExps_length hsrcE, hsrcLen], hdE, hdU, hdenFull, hcfFull,
                     hBufs.elim (fun ⟨h1, h2, h3, h4⟩ => Or.inr ⟨h3, h4, h1, h2⟩)
                       (fun ⟨h1, h2, h3, h4⟩ => Or.inl ⟨h3, h4, h1, h2⟩), by fperm hmlL⟩
              · fsteps_straight
                obtain ⟨hd0Len, hd0E, hd0U, hd0Enc⟩ :=
                  mpolyDecodeDummyTerms_props P.nvars P.terms.length dstEs hdstEsLen
                exact hJ 0#64 ml ⟨0, mpolyDecodeDummyTerms P.nvars P.terms.length dstEs, dstCs,
                  by simp, hd0Len, hdstCsLen, hd0E, hd0U, by simp [BigIntListDenotes],
                  fun b hb => absurd hb (Nat.not_lt_zero _), fun e => rfl,
                  by rw [hd0Enc]; exact hml⟩
            · rw [hlenNat] at hwGeLen
              have hsrcSorted : MpolySliceWeakSorted srcTs 0 P.terms.length := by
                have h := hRuns 0
                simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, hsrcLen,
                  Nat.min_eq_right hwGeLen] at h
                exact h
              have hsrcEsLen : (mpolyEncodeExps srcTs).length = P.terms.length * P.nvars := by
                rw [mpolyEncodeExps_length hsrcE, hsrcLen]
              have hmlUnf : (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
                  array64 dstC dstCs ⋆ array (t := i32) dstE dstEs ⋆
                  cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                  FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                  cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
                  cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
                  cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
                  cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
                  array64 (cPtr + BitVec.ofNat 64 (8 * P.terms.length)) cTail ⋆
                  array (t :=
                        i32) (ePtr + BitVec.ofNat 64 (4 * (P.terms.length * P.nvars))) eTail ⋆
                          R) ml := by
                rw [← hTF] at hml; unfold MpolySortTail at hml; fperm hml
              exact sort_combine_loop_wp hAddOom hExpCmp hExpCopy hwfSt hwfF hExtF hConsF
                hlenE hnvLt hlen hal hlt het hesBytesLt hD hlenNat hnvNat hsrcLen hsrcCsLen
                hdstCsLen hdstEsLen hsrcE hsrcU hsrcDen hsrcCoeff hsrcSorted hsrcEsLen hBufs
                hmlUnf hQ
          · fsteps_straight
            exact hJ cPtr ePtr tc te 1#64 m2 ⟨P.terms, hs, tcWs, teWs, Nat.le_refl 1, by decide,
              mpolyRunsSorted_one P.terms, rfl, hlen, htcWsLen, hteWsLen, hlenE, hu32, hden,
              fun _ => rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩, hm2Tail⟩
        · fbranch hnvPos hnvZero
          · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
            have h4lenNv : (BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars *
                (4 : BitVec 64)).toNat = 4 * (P.terms.length * P.nvars) := by
              have hlnLt : P.terms.length * P.nvars < 2 ^ 64 :=
                Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hbytesLt
              rw [BitVec.toNat_mul, BitVec.toNat_mul, hlenNat, hnvNat,
                show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hlnLt,
                Nat.mul_comm, Nat.mod_eq_of_lt hbytesLt]
            have hteReqPos : 0 < 4 * (P.terms.length * P.nvars) :=
              Nat.mul_pos (by decide) (Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) hlen2) hnvGt0)
            have hteAlEq :
              ((if (BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars *
                (4 : BitVec 64)).toNat = 0 then 8 else (BitVec.ofNat 64 P.terms.length *
                BitVec.ofNat 64 P.nvars * (4 : BitVec 64)).toNat) + 7) / 8 * 8 =
                ((4 * (P.terms.length * P.nvars) + 7) / 8) * 8 := by
              rw [h4lenNv, ite_eq_right (Nat.ne_of_gt hteReqPos)]
            fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨ar1, _, hwf1, fperm% hm1A, ?_⟩
            dsimp only; intro te m2 hAlloc2
            fbranch hte0 hteNz
            · rcases hAlloc2 with ⟨_, hm2⟩ | ⟨_, hne, _⟩
              · fsteps_straight
                obtain ⟨hstTop, hmRel⟩ :=
                  mpoly_sort_release_frame (m := m2) (te := 0#64) (es := []) hwf1 hExt1
                    (by rw [htcWsLen]; exact Nat.le_of_lt h8lenLt) (by decide)
                    (by intro k; simpa [htcWsLen, inRange_zero] using hCons1 k)
                    (by rw [array_nil (a := 0#64)]; fperm hm2)
                refine ⟨hstTop, ?_⟩; dsimp only [Arg.val]; fsteps_straight
                exact hFailRaw _ (fperm% hmRel)
              · exact absurd hte0 hne
            · rcases hAlloc2 with ⟨h0, _⟩ | ⟨hteEq, _, hteLe, hwf2b, hExt12b, hm2⟩
              · exact absurd h0 hteNz
              rw [hteAlEq] at hteLe hwf2b hExt12b hm2
              obtain ⟨ar2, teWs, hwf2, hExt02, hteWsLen, hCons02, hm2A⟩ :=
                mpoly_sort_alloc_te_pack (m := m2) hlen2 hnvGt0 hbytesLt
                  hExt1 htcEq hteEq hwf2b hExt12b (fperm% hm2)
              fsteps_straight
              exact hJ te m2 ⟨ar2, teWs, hwf2, hExt02, hteWsLen, hCons02, fperm% hm2A⟩
          · have hnv0 : P.nvars = 0 := by
              have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
              rw [hnvNat] at this; exact this
            fsteps_straight
            exact hJ 0#64 m1 ⟨ar1, [], hwf1, hExt1, by simp [hnv0],
              by intro k; dsimp only; rw [hnv0, Nat.mul_zero, Nat.mul_zero, inRange_zero]
                 simpa using hCons1 k,
              by rw [array_nil (t := i32)]; fperm hm1A⟩

end

end LeanQbe.T.Examples.Flint.Proofs
