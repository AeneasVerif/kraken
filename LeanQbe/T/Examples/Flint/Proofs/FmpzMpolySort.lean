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
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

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

private abbrev sortELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | _ => .hlt

private abbrev sortELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | _ => .hlt

private abbrev sortECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | _ => .hlt

private abbrev sortEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | _ => .hlt

private abbrev sortEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | _ => .hlt

private abbrev sortEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | _ => .hlt

private abbrev sortEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ())
  | _ => .hlt

private abbrev sortEGrp1Entry (J : Cont [i64]) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) _ k => k (J, ())
  | _ => .hlt

private abbrev sortEGrp2Body (J : Cont [i64, i64]) (a b : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, b, ())
  | _ => .hlt

private abbrev sortEGrp3Body (J : Cont [i64, i64, i64]) (a b c : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64]]) bodies _ =>
    (bodies (J, ())).get .here (a, b, c, ())
  | _ => .hlt

private abbrev sortEGrp5Body (J : Cont [i64, i64, i64, i64, i64]) (a b c d e : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64]]) bodies _ =>
    (bodies (J, ())).get .here (a, b, c, d, e, ())
  | _ => .hlt

private abbrev sortWidthBody (p len nv arena pool savedTop srcC srcE dstC dstE width : Val i64) :
    Expr Val Cont [i64] :=
  fmpz_mpoly_sort_combine.body Val Cont (0#64, p, ())
    |> sortELet0 |> sortELoad64 len |> sortELet0 |> sortEElse |> sortELet0 |> sortEElse
    |> sortELet0 |> sortELoad64 nv |> sortELet0 |> sortELoad64 arena
    |> sortELoad64 pool |> sortELet0 |> sortELoad64 savedTop
    |> sortELet0 |> sortECall64 0#64 |> sortELet0 |> sortEElse
    |> sortEGrp1Body (fun _ _ => True) 0#64
    |> sortELoad64 0#64 |> sortELet0 |> sortELoad64 0#64
    |> sortEGrp5Body (fun _ _ => True) srcC srcE dstC dstE width

private abbrev sortMergeRunExpr (nv srcC srcE dstC dstE left mid right : Val i64)
    (Jleft : Cont [i64]) : Expr Val Cont [i64] :=
  sortWidthBody 0#64 0#64 nv 0#64 0#64 0#64 srcC srcE dstC dstE 0#64
    |> sortELet0 |> sortEThen
    |> sortEGrp1Body Jleft left
    |> sortELet0 |> sortEThen
    |> sortEGrp1Body (fun _ _ => True) mid
    |> sortEGrp1Body (fun _ _ => True) right

private abbrev sortMergeTailsExpr (nv srcC srcE dstC dstE mid right i j k : Val i64)
    (Jleft : Cont [i64]) : Expr Val Cont [i64] :=
  sortMergeRunExpr nv srcC srcE dstC dstE 0#64 mid right Jleft
    |> sortEGrp3Body (fun _ _ => True) i j k
    |> sortEGrp0Body (fun _ _ => True)

private abbrev sortCombineLoopExpr (p len nv arena pool savedTop srcC srcE : Val i64) :
    Expr Val Cont [i64] :=
  sortWidthBody p len nv arena pool savedTop srcC srcE 0#64 0#64 0#64
    |> sortELet0 |> sortEElse

private abbrev sortCombineSameExpr (p nv arena pool savedTop srcE out idx ci same : Val i64)
    (Jci : Cont [i64]) : Expr Val Cont [i64] :=
  sortCombineLoopExpr p 0#64 nv arena pool savedTop 0#64 srcE
    |> sortEGrp2Body (fun _ _ => True) out idx
    |> sortELet0 |> sortEThen
    |> sortELet0 |> sortELet0 |> sortELoad64 ci
    |> sortEGrp1Entry Jci
    |> sortELet0 |> sortEThen
    |> sortEGrp1Body (fun _ _ => True) same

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
      mpolyExpCmp (outTs'[out'.toNat - 1]'(by omega)).exp
        (srcTs[idx.toNat + 1]'(by omega)).exp ≠ .lt) ∧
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

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private theorem sort_merge_tails_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {srcC srcE dstC dstE left mid right i j k : Val i64} {hJLeft : Cont [i64]}
    {st : PoolState} {P : FmpzMpoly} {alloc : Nat}
    {srcTs dstTsL dTs1 : List MpolyTerm} {srcCs dstCsL dCs1 : List (BitVec 64)}
    {tailF : Mem 64 → Prop} {ml1 : Mem 64}
    (hnvLt : P.nvars < 2 ^ 64)
    (hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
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
      mid right i j k hJLeft) ml1 := by
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec :=
    fun xs' m' Q' X' h => hExpCopy xs' m' Q' X' (Or.inl h)
  have hLenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars hlen
  dsimp only [sortMergeTailsExpr, sortMergeRunExpr, sortWidthBody, sortEGrp0Body, sortEGrp1Body,
    sortEGrp3Body, sortEGrp5Body, sortECall64, sortELoad64, sortELet0, sortEThen, sortEElse,
    fmpz_mpoly_sort_combine, fmpz_mpoly_sort_combine_body, Blocks.get]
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
      framecalc using h
    fbranch hi2Lt hi2Ge
    · have hjEqR : j.toNat = right.toNat :=
        hDone2.elim (fun h => absurd h (by omega)) id
      have hldSi : loadVal ml2 i64 (srcC + i2 * 8#64) =
          some (srcCs[i2.toNat]'(by omega)) :=
        array64_load_idx_mp (m := ml2) (a := srcC) (xs := srcCs) (i := i2)
          (by omega) (by framecalc using hm2Flat)
      obtain ⟨hstC, hml2a⟩ := array64_store_idx_mp (i := k2)
        (v := srcCs[i2.toNat]'(by omega)) (by omega)
        (by framecalc using hm2Flat : (array64 dstC dCs2 ⋆ _) ml2)
      refine ⟨srcCs[i2.toNat]'(by omega), hldSi, hstC, ?_⟩
      refine wp_join0 (fun ml2b =>
        (array64 dstC (dCs2.set k2.toNat (srcCs[i2.toNat]'(by omega))) ⋆
         array (t := i32) dstE (mpolyEncodeExps
           (dTs2.set k2.toNat (srcTs[i2.toNat]'(by omega)))) ⋆
         array64 srcC srcCs ⋆
         array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml2b)
        (fun _ ml2b hml2b => by
          simp only [Blocks.get]; wp_unfold
          have hi2' : (i2 + 1#64).toNat = i2.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hk2' : (k2 + 1#64).toNat = k2.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rcases sep_iff.mp (by framecalc using hml2b :
            ((array64 dstC (dCs2.set k2.toNat (srcCs[i2.toNat]'(by omega))) ⋆
              array (t := i32) dstE (mpolyEncodeExps
                (dTs2.set k2.toNat (srcTs[i2.toNat]'(by omega))))) ⋆
             (array64 srcC srcCs ⋆
              array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml2b)
            with ⟨mA, mB, huA, hdA, hmA, hmB⟩
          have ⟨hSt', htkT', htkC'⟩ := mpolyMerge_step_left (by omega)
            (by omega) hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen hwsL hi2Lt
            (fun hj => absurd hj (by omega))
            ⟨hli2, him2, hmj2, hjr2, hk2Eq, hd2Len, hd2CsLen, hd2E, hd2U,
             hd2Den, hws2, hlast2, hcf2, hmD2⟩ hmA
          exact hBack (i2 + 1#64) (k2 + 1#64) ml2b (by omega)
            ⟨_, _, Or.inr hjEqR, htkT'.trans htkT2, htkC'.trans htkC2,
             by rw [hi2', hk2']; exact sep_iff.mpr ⟨mA, mB, huA, hdA, hSt', hmB⟩⟩)
        (fun J2 hJ2 => ?_)
      fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
        have hk2Lt : k2.toNat < P.terms.length := by omega
        have hi2LtLen : i2.toNat < P.terms.length := by omega
        have hbytesLt : 4 * (P.terms.length * P.nvars) < 2 ^ 64 := by omega
        wp_unfold; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val]
        refine mpoly_sort_focus_expCopy
          (R := array64 dstC
            (dCs2.set k2.toNat (srcCs[i2.toNat]'(by rw [hsrcCsLen]; exact hi2LtLen))) ⋆
            array64 srcC srcCs ⋆ tailF)
          (m := storeMem ml2 i64 (dstC +
                k2 * 8#64) (srcCs[i2.toNat]'(by rw [hsrcCsLen]; exact hi2LtLen)))
          hnvLt hnvGt0 hbytesLt hd2Len hsrcLen hd2E hsrcE hk2Lt hi2LtLen
          (by framecalc using hml2a) (fun ml2b hml2b => hJ2 ml2b (by framecalc using hml2b))
      · have hnv0 : P.nvars = 0 := by
          have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
          rw [hnvNat] at this; exact this
        have hencEq := mpoly_sort_encode_nv0 (dTs := dTs2) (k := k2.toNat)
          (t := srcTs[i2.toNat]'(by omega))
          (fun u hu => (hd2E u hu).trans hnv0) ((hsrcE _ (List.getElem_mem _)).trans hnv0)
        rw [← hencEq] at hml2a
        exact hJ2 (storeMem ml2 i64 (dstC + k2 * 8#64) (srcCs[i2.toNat]'(by omega)))
          (by framecalc using hml2a)
    · have hi2EqM : i2.toNat = mid.toNat := by omega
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
          framecalc using h
        fbranch hj3Lt hj3Ge
        · have hj3LtLen : j3.toNat < P.terms.length := Nat.lt_of_lt_of_le hj3Lt hrightLeLen
          have hj3SrcC : j3.toNat < srcCs.length := by rw [hsrcCsLen]; exact hj3LtLen
          have hj3SrcT : j3.toNat < srcTs.length := by rw [hsrcLen]; exact hj3LtLen
          have hk3LtLen : k3.toNat < P.terms.length := by omega
          have hldSj : loadVal ml3 i64 (srcC + j3 * 8#64) =
              some (srcCs[j3.toNat]'hj3SrcC) :=
            array64_load_idx_mp (m := ml3) (a := srcC) (xs := srcCs)
              (i := j3) hj3SrcC (by framecalc using hm3Flat)
          obtain ⟨hstC, hml3a⟩ := array64_store_idx_mp (i := k3)
            (v := srcCs[j3.toNat]'hj3SrcC) (by rw [hd3CsLen]; exact hk3LtLen)
            (by framecalc using hm3Flat : (array64 dstC dCs3 ⋆ _) ml3)
          refine ⟨srcCs[j3.toNat]'hj3SrcC, hldSj, hstC, ?_⟩
          refine wp_join0 (fun ml3b =>
            (array64 dstC (dCs3.set k3.toNat (srcCs[j3.toNat]'hj3SrcC)) ⋆
             array (t := i32) dstE (mpolyEncodeExps
               (dTs3.set k3.toNat (srcTs[j3.toNat]'hj3SrcT))) ⋆
             array64 srcC srcCs ⋆
             array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml3b)
            (fun _ ml3b hml3b => by
              simp only [Blocks.get]; wp_unfold
              have hj3' : (j3 + 1#64).toNat = j3.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hk3' : (k3 + 1#64).toNat = k3.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              rcases sep_iff.mp (by framecalc using hml3b :
                ((array64 dstC (dCs3.set k3.toNat (srcCs[j3.toNat]'hj3SrcC)) ⋆
                  array (t := i32) dstE (mpolyEncodeExps
                    (dTs3.set k3.toNat (srcTs[j3.toNat]'hj3SrcT)))) ⋆
                 (array64 srcC srcCs ⋆
                  array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml3b)
                with ⟨mA, mB, huA, hdA, hmA, hmB⟩
              have ⟨hSt', htkT', htkC'⟩ := mpolyMerge_step_right (by omega)
                (by omega) hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen hwsR hj3Lt
                (fun hi => absurd hi (by omega))
                ⟨hli3, him3, hmj3, hjr3, hk3Eq, hd3Len, hd3CsLen, hd3E, hd3U,
                 hd3Den, hws3, hlast3, hcf3, hmD3⟩ hmA
              exact hBack (j3 + 1#64) (k3 + 1#64) ml3b (by omega)
                ⟨_, _, htkT'.trans htkT3, htkC'.trans htkC3,
                 by rw [hj3', hk3']; exact sep_iff.mpr ⟨mA, mB, huA, hdA, hSt', hmB⟩⟩)
            (fun J3 hJ3 => ?_)
          fbranch hnvPos hnvZero
          · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
            have hbytesLt : 4 * (P.terms.length * P.nvars) < 2 ^ 64 := by omega
            wp_unfold; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val]
            refine mpoly_sort_focus_expCopy
              (R := array64 dstC (dCs3.set k3.toNat (srcCs[j3.toNat]'hj3SrcC)) ⋆
                array64 srcC srcCs ⋆ tailF)
              (m := storeMem ml3 i64 (dstC + k3 * 8#64) (srcCs[j3.toNat]'hj3SrcC))
              hnvLt hnvGt0 hbytesLt hd3Len hsrcLen hd3E hsrcE hk3LtLen hj3LtLen
              (by framecalc using hml3a) (fun ml3b hml3b => hJ3 ml3b (by framecalc using hml3b))
          · have hnv0 : P.nvars = 0 := by
              have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
              rw [hnvNat] at this; exact this
            have hencEq := mpoly_sort_encode_nv0 (dTs := dTs3) (k := k3.toNat)
              (t := srcTs[j3.toNat]'hj3SrcT)
              (fun u hu => (hd3E u hu).trans hnv0) ((hsrcE _ (List.getElem_mem _)).trans hnv0)
            rw [← hencEq] at hml3a
            exact hJ3 (storeMem ml3 i64 (dstC + k3 * 8#64) (srcCs[j3.toNat]'hj3SrcC))
              (by framecalc using hml3a)
        · have hj3EqR : j3.toNat = right.toNat := by omega
          have hk3EqR : k3.toNat = right.toNat := by omega
          rw [hk3EqR] at hd3Den hws3
          refine hFinishRun dTs3 dCs3 ml3 hd3Len hd3CsLen hd3E hd3U hd3Den
            htkT3 hws3 (fun e => ?_) hm3Flat
          have h1 := hcf3 e
          rw [hk3EqR, hj3EqR, list_extract_empty, list_extract_empty,
            mpolyTermsCoeffAt_nil, Int.add_zero, Int.add_zero] at h1
          exact h1
      · wp_unfold
        exact hJ j k2 ml2 ⟨dTs2, dCs2, htkT2, htkC2, hM2'⟩
  · wp_unfold; exact hJ i k ml1 ⟨dTs1, dCs1, hDone, htkT1, htkC1, hM1⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private theorem sort_merge_run_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExpCmp : Γ.Has "mpoly_exp_cmp" mpolyExpCmpSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {srcC srcE dstC dstE left mid right : Val i64} {hJLeft : Cont [i64]}
    {st : PoolState} {P : FmpzMpoly} {alloc : Nat}
    {srcTs dstTsL : List MpolyTerm} {srcCs dstCsL : List (BitVec 64)}
    {tailF : Mem 64 → Prop} {mlL : Mem 64}
    (hnvLt : P.nvars < 2 ^ 64)
    (hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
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
      left mid right hJLeft) mlL := by
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec :=
    fun xs' m' Q' X' h => hExpCopy xs' m' Q' X' (Or.inl h)
  have hLenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars hlen
  dsimp only [sortMergeRunExpr, sortWidthBody, sortEGrp1Body, sortEGrp5Body, sortECall64,
    sortELoad64, sortELet0, sortEThen, sortEElse, fmpz_mpoly_sort_combine,
    fmpz_mpoly_sort_combine_body, Blocks.get]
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
      exact sort_merge_tails_wp hExpCopy hnvLt hlenNat hnvNat hlen hlt hesBytesLt hsrcLen hsrcCsLen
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
        framecalc using h
      fbranch hiLt hiGe
      · fbranch hjLt hjGe
        · have hiLtLen : i.toNat < P.terms.length :=
            Nat.lt_of_lt_of_le hiLt (Nat.le_trans hmidLeRight hrightLeLen)
          have hjLtLen : j.toNat < P.terms.length := Nat.lt_of_lt_of_le hjLt hrightLeLen
          have hkLtLen : k.toNat < P.terms.length := by omega
          have hiSrcT : i.toNat < srcTs.length := by rw [hsrcLen]; exact hiLtLen
          have hiSrcC : i.toNat < srcCs.length := by rw [hsrcCsLen]; exact hiLtLen
          have hjSrcT : j.toNat < srcTs.length := by rw [hsrcLen]; exact hjLtLen
          have hjSrcC : j.toNat < srcCs.length := by rw [hsrcCsLen]; exact hjLtLen
          have hkDstC : k.toNat < dCs1.length := by rw [hd1CsLen]; exact hkLtLen
          have hbytesLt : 4 * (P.terms.length * P.nvars) < 2 ^ 64 := by omega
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
              wp_unfold
              have hk' : (k + 1#64).toNat = k.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              exact hBack i' j' (k + 1#64) mlS hdec
                ⟨dTs', dCs', htkT', htkC', by rw [hk']; exact hM'⟩
            · fbranch hge0 hlt0
              · have hgeOrd : mpolyExpCmp ti.exp tj.exp ≠ .lt := by
                  rw [hcmpEq] at hge0
                  exact (ordToBv64_toInt_nonneg_iff _).mp (by simpa using hge0)
                have hldSi : loadVal ml1 i64 (srcC + i * 8#64) = some ci :=
                  array64_load_idx_mp (m := ml1) (a := srcC) (xs := srcCs)
                    (i := i) hiSrcC (by framecalc using hm1Flat)
                obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := k)
                  (v := ci) hkDstC
                  (by framecalc using hm1Flat : (array64 dstC dCs1 ⋆ _) ml1)
                refine ⟨ci, hldSi, hstC, ?_⟩
                refine wp_join0 (fun ml1b =>
                  (array64 dstC (dCs1.set k.toNat ci) ⋆
                   array (t := i32) dstE (mpolyEncodeExps (dTs1.set k.toNat ti)) ⋆
                   array64 srcC srcCs ⋆
                   array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml1b)
                  (fun _ ml1b hml1b => by
                    simp only [Blocks.get]; wp_unfold
                    have hi' : (i + 1#64).toNat = i.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rcases sep_iff.mp (by framecalc using hml1b :
                      ((array64 dstC (dCs1.set k.toNat ci) ⋆
                        array (t := i32) dstE (mpolyEncodeExps (dTs1.set k.toNat ti))) ⋆
                       (array64 srcC srcCs ⋆
                        array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml1b)
                      with ⟨mA, mB, huA, hdA, hmA, hmB⟩
                    have ⟨hSt', htkT', htkC'⟩ := mpolyMerge_step_left
                      (Nat.le_trans hmidLeRight hrightLeLen) hrightLeLen
                      hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen hwsL hiLt
                      (fun _ => hgeOrd)
                      ⟨hli1, him1, hmj1, hjr1, hk1Eq, hd1Len, hd1CsLen, hd1E, hd1U,
                       hd1Den, hws1, hlast1, hcf1, hmD1⟩ hmA
                    exact hJ (i + 1#64) j ml1b ⟨_, _, by omega,
                      htkT'.trans htkT1, htkC'.trans htkC1,
                      by rw [hi']; exact sep_iff.mpr ⟨mA, mB, huA, hdA, hSt', hmB⟩⟩)
                  (fun J1 hJ1 => ?_)
                fbranch hnvPos hnvZero
                · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
                  wp_unfold; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val]
                  refine mpoly_sort_focus_expCopy
                    (R := array64 dstC (dCs1.set k.toNat ci) ⋆
                      array64 srcC srcCs ⋆ tailF)
                    (m := storeMem ml1 i64 (dstC + k * 8#64) ci)
                    hnvLt hnvGt0 hbytesLt hd1Len hsrcLen hd1E hsrcE hkLtLen hiLtLen
                    (by framecalc using hml1a) (fun ml1b hml1b =>
                          hJ1 ml1b (by framecalc using hml1b))
                · have hnv0 : P.nvars = 0 := by
                    have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
                    rw [hnvNat] at this; exact this
                  have hencEq := mpoly_sort_encode_nv0 (dTs := dTs1) (k := k.toNat)
                    (t := ti)
                    (fun u hu => (hd1E u hu).trans hnv0) ((hsrcE _ (List.getElem_mem _)).trans hnv0)
                  rw [← hencEq] at hml1a
                  exact hJ1 (storeMem ml1 i64 (dstC + k * 8#64) ci)
                    (by framecalc using hml1a)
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
                    (i := j) hjSrcC (by framecalc using hm1Flat)
                obtain ⟨hstC, hml1a⟩ := array64_store_idx_mp (i := k)
                  (v := cj) hkDstC
                  (by framecalc using hm1Flat : (array64 dstC dCs1 ⋆ _) ml1)
                refine ⟨cj, hldSj, hstC, ?_⟩
                refine wp_join0 (fun ml1b =>
                  (array64 dstC (dCs1.set k.toNat cj) ⋆
                   array (t := i32) dstE (mpolyEncodeExps (dTs1.set k.toNat tj)) ⋆
                   array64 srcC srcCs ⋆
                   array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF) ml1b)
                  (fun _ ml1b hml1b => by
                    simp only [Blocks.get]; wp_unfold
                    have hj' : (j + 1#64).toNat = j.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rcases sep_iff.mp (by framecalc using hml1b :
                      ((array64 dstC (dCs1.set k.toNat cj) ⋆
                        array (t := i32) dstE (mpolyEncodeExps (dTs1.set k.toNat tj))) ⋆
                       (array64 srcC srcCs ⋆
                        array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆ tailF)) ml1b)
                      with ⟨mA, mB, huA, hdA, hmA, hmB⟩
                    have ⟨hSt', htkT', htkC'⟩ := mpolyMerge_step_right
                      (Nat.le_trans hmidLeRight hrightLeLen) hrightLeLen
                      hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen hwsR hjLt
                      (fun _ => hgtOrd)
                      ⟨hli1, him1, hmj1, hjr1, hk1Eq, hd1Len, hd1CsLen, hd1E, hd1U,
                       hd1Den, hws1, hlast1, hcf1, hmD1⟩ hmA
                    exact hJ i (j + 1#64) ml1b ⟨_, _, by omega,
                      htkT'.trans htkT1, htkC'.trans htkC1,
                      by rw [hj']; exact sep_iff.mpr ⟨mA, mB, huA, hdA, hSt', hmB⟩⟩)
                  (fun J1 hJ1 => ?_)
                fbranch hnvPos hnvZero
                · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
                  wp_unfold; refine wp_call_spec hExpCopyDisj ?_; dsimp only [vals, Arg.val]
                  refine mpoly_sort_focus_expCopy
                    (R := array64 dstC (dCs1.set k.toNat cj) ⋆
                      array64 srcC srcCs ⋆ tailF)
                    (m := storeMem ml1 i64 (dstC + k * 8#64) cj)
                    hnvLt hnvGt0 hbytesLt hd1Len hsrcLen hd1E hsrcE hkLtLen hjLtLen
                    (by framecalc using hml1a) (fun ml1b hml1b =>
                          hJ1 ml1b (by framecalc using hml1b))
                · have hnv0 : P.nvars = 0 := by
                    have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
                    rw [hnvNat] at this; exact this
                  have hencEq := mpoly_sort_encode_nv0 (dTs := dTs1) (k := k.toNat)
                    (t := tj)
                    (fun u hu => (hd1E u hu).trans hnv0) ((hsrcE _ (List.getElem_mem _)).trans hnv0)
                  rw [← hencEq] at hml1a
                  exact hJ1 (storeMem ml1 i64 (dstC + k * 8#64) cj)
                    (by framecalc using hml1a)
          · fbranch hnvZ hnvNz
            · have hnv0 : P.nvars = 0 := by
                have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by rw [hnvZ]; rfl
                rw [hnvNat] at this; exact this
              have he1 : ti.exp = [] :=
                List.eq_nil_of_length_eq_zero ((hsrcE _ (List.getElem_mem _)).trans hnv0)
              have he2 : tj.exp = [] :=
                List.eq_nil_of_length_eq_zero ((hsrcE _ (List.getElem_mem _)).trans hnv0)
              wp_unfold; exact hJ 0#64 ml1 ⟨rfl, by rw [he1, he2]; rfl⟩
            · have hnvGt0 : 0 < P.nvars := by
                have : (BitVec.ofNat 64 P.nvars).toNat ≠ 0 := fun h => hnvNz (by
                  apply BitVec.eq_of_toNat_eq; exact h)
                rw [hnvNat] at this; omega
              have hsumI : i.toNat * P.nvars + P.nvars = (i.toNat + 1) * P.nvars := by
                rw [Nat.add_mul, Nat.one_mul]
              have hsumJ : j.toNat * P.nvars + P.nvars = (j.toNat + 1) * P.nvars := by
                rw [Nat.add_mul, Nat.one_mul]
              have hoffLe : i.toNat * P.nvars + P.nvars ≤ j.toNat * P.nvars := by
                rw [hsumI]; exact Nat.mul_le_mul_right P.nvars (by omega)
              have hbJ : (j.toNat + 1) * P.nvars ≤ P.terms.length * P.nvars :=
                Nat.mul_le_mul_right P.nvars hjLtLen
              have hlenS : (mpolyEncodeExps srcTs).length = P.terms.length * P.nvars := by
                rw [mpolyEncodeExps_length hsrcE, hsrcLen]
              have hptrI : srcE + i * BitVec.ofNat 64 P.nvars * (4 : BitVec 64) =
                  srcE + BitVec.ofNat 64 (4 * (i.toNat * P.nvars)) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
                  show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : i.toNat * P.nvars < 2 ^ 64),
                  Nat.mul_comm]
              have hptrJ : srcE + j * BitVec.ofNat 64 P.nvars * (4 : BitVec 64) =
                  srcE + BitVec.ofNat 64 (4 * (j.toNat * P.nvars)) := by
                congr 1; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
                  show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : j.toNat * P.nvars < 2 ^ 64),
                  Nat.mul_comm]
              have hFoc2 := array32_slice_focus2 (a := srcE)
                (xs := mpolyEncodeExps srcTs) (off1 := i.toNat * P.nvars)
                (off2 := j.toNat * P.nvars) (len := P.nvars) hoffLe (by rw [hlenS]; omega)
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
              wp_unfold; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
              rw [hptrI, hptrJ]
              refine ⟨((mpolyEncodeExps srcTs).drop (i.toNat * P.nvars)).take P.nvars,
                ((mpolyEncodeExps srcTs).drop (j.toNat * P.nvars)).take P.nvars, _,
                by rw [List.length_take_of_le (by rw [List.length_drop, hlenS]; omega), hnvNat],
                by rw [List.length_take_of_le (by rw [List.length_drop, hlenS]; omega), hnvNat],
                by framecalc using hmF, ?_⟩
              rw [hdecI, hdecJ]; exact hJ _ ml1 ⟨rfl, rfl⟩
        · exact hExit (Or.inr (by omega))
      · exact hExit (Or.inl (by omega))
  · wp_unfold
    have hM0 : (MpolyMergeInv st P.nvars P.terms.length left.toNat mid.toNat
        right.toNat srcTs dstC dstE left.toNat mid.toNat left.toNat dstTsL dstCsL ⋆
        (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
         tailF)) mlL := by
      rcases sep_iff.mp (by framecalc using hmlL :
        ((array64 dstC dstCsL ⋆ array (t := i32) dstE (mpolyEncodeExps dstTsL)) ⋆
         (array64 srcC srcCs ⋆ array (t := i32) srcE (mpolyEncodeExps srcTs) ⋆
          tailF)) mlL) with ⟨mA, mB, huA, hdA, hmA, hmB⟩
      refine sep_iff.mpr ⟨mA, mB, huA, hdA, ?_, hmB⟩
      unfold MpolyMergeInv
      exact ⟨Nat.le_refl _, by omega,
        Nat.le_refl _, by omega, by omega, hdLen, hdCsLen, hdE, hdU, hdDen,
        mpolySliceWeakSorted_empty dstTsL left.toNat, fun hl _ => by omega,
        fun e => by
          rw [list_extract_empty, mpolyTermsCoeffAt_nil, Int.zero_add,
            ← mpolyTermsCoeffAt_append,
            list_extract_split srcTs (by omega) (by omega)],
        hmA⟩
    exact hJ left mid left mlL ⟨dstTsL, dstCsL, rfl, rfl, hM0⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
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
    (hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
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
    (hdci : BigInt.Denotes stl (srcCs[idx.toNat]'(by omega)) (srcTs[idx.toNat]'(by omega)).coeff)
    (hsrcDrop : srcTs.drop idx.toNat = (srcTs[idx.toNat]'(by omega)) :: srcTs.drop (idx.toNat + 1))
    (htrNext : (srcC = cPtr ∧ srcE = ePtr ∧
        pCs.drop (idx.toNat + 1) = srcCs.drop (idx.toNat + 1) ∧
        pEs.drop ((idx.toNat + 1) * P.nvars) =
          (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars)) ∨
      (srcC = tc ∧ srcE = te ∧ tcCs = srcCs ∧ teEs = mpolyEncodeExps srcTs))
    (htiNz : (srcTs[idx.toNat]'(by omega)).coeff ≠ 0)
    (hsame01 : same = 0#64 ∨ same = 1#64)
    (hsame1 : same = 1#64 → ∃ ho : 0 < out.toNat,
      (outTs[out.toNat - 1]'(by omega)).exp = (srcTs[idx.toNat]'(by omega)).exp)
    (hsame0 : same = 0#64 → ∀ ho : 0 < out.toNat,
      mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp (srcTs[idx.toNat]'(by omega)).exp = .gt)
    (hJCi : ∀ out' ml', sortCiJoinInv ctx pool arena p cPtr ePtr tc te srcC srcE st ar arF P
      alloc cTail eTail srcTs hsrcLen srcCs tcCs teEs dP R idx out' ml' → Jci (out', ()) ml')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (MpolyCtxPtrs ctx pool arena st' ar ⋆
        WithDom (FmpzMpolyAtCap st' p (mpolyCanon P) alloc) dP ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (MpolyCtxPtrs ctx pool arena st' ar ⋆
        WithDom (FmpzMpolySlotCapNv p P.nvars alloc) dP ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (sortCombineSameExpr p (BitVec.ofNat 64 P.nvars) arena pool
      (BitVec.ofNat 64 ar.top) srcE out idx (srcCs[idx.toNat]'(by omega)) same Jci) ml := by
  let ti := srcTs[idx.toNat]'(by omega)
  let ci := srcCs[idx.toNat]'(by omega)
  have htiMem : ti ∈ srcTs := List.getElem_mem _
  have hLenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars (by omega)
  let ciJoinInv := sortCiJoinInv ctx pool arena p cPtr ePtr tc te srcC srcE st ar arF P
    alloc cTail eTail srcTs hsrcLen srcCs tcCs teEs dP R idx
  dsimp only [sortCombineSameExpr, sortCombineLoopExpr, sortWidthBody, sortEGrp1Body,
    sortEGrp1Entry, sortEGrp2Body, sortEGrp5Body, sortECall64, sortELoad64, sortELet0,
    sortEThen, sortEElse, fmpz_mpoly_sort_combine, fmpz_mpoly_sort_combine_body, Blocks.get]
  fjoin_vars (inv := fun out' ml' => ciJoinInv out' ml')
  · intro h; wp_unfold; apply hJCi; exact h
  fbranch hsameNz hsameZ
  · have hsameEq1 : same = 1#64 :=
      hsame01.elim (fun h => absurd h hsameNz) id
    obtain ⟨hoPos, hexpEq⟩ := hsame1 hsameEq1
    have hom1 : (out - 1#64).toNat = out.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ out.toNat; omega)]
      rfl
    have hldP : loadVal ml i64 p = some cPtr :=
      loadVal_cell64 (by framecalc using hmlC)
    have hldPrev : loadVal ml i64 (cPtr + (out - 1#64) * 8#64) =
        some (pCs[out.toNat - 1]'(by omega)) := by
      have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := pCs)
        (i := out - 1#64) (by omega) (by framecalc using hmlC)
      simpa [hom1] using h
    let tPrev := outTs[out.toNat - 1]'(by omega)
    have hdPrev : BigInt.Denotes stl (pCs[out.toNat - 1]'(by omega)) tPrev.coeff := by
      have h := BigIntListDenotes.getElem hdenOut (out.toNat - 1)
        (by simp [hpCsLen]; omega) (by simp [houtLen]; omega)
      simpa [List.getElem_take, List.getElem_map] using h
    refine ⟨cPtr, hldP, pCs[out.toNat - 1]'(by omega), hldPrev, ?_⟩
    refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
    refine ⟨stl, tPrev.coeff, ti.coeff, _, hwfL, hdPrev, hdci,
      by framecalc using hmlC, ?_⟩
    dsimp only; intro sH stl1 ml1 hwf1 hExtL1 hsRes hml1
    have hExt01 := PoolState.Extends.trans hExtL hExtL1
    fbranch hsOom hsOk
    · obtain ⟨hstTop, hmFail⟩ := mpoly_sort_combine_pack_fail (m := ml1) hwfF hExtF
        hnvLt (by rw [← hlen]; exact hal) hlt het hesBytesLt hpCsLen htcCsLen
        hpEsLen hteEsLen hConsF hD (by framecalc using hml1)
      exact ⟨hstTop, (hQ 0#64 stl1 _ (Or.inl rfl) hwf1 hExt01).2 rfl hmFail⟩
    · have hds : BigInt.Denotes stl1 sH (tPrev.coeff + ti.coeff) :=
        hsRes.elim (fun h => absurd h hsOk) id
      have hJAdd := hJ
      fjoin_vars (inv := fun out' ml' => ciJoinInv out' ml')
      · intro h; wp_unfold; apply hJAdd; exact h
      fbranch hsZ hsNz
      · have hsum0 : tPrev.coeff + ti.coeff = 0 :=
          (BigInt.Denotes.eq_one_iff hds).mp hsZ
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mpoly_combine_cancel_pure
          hExtL1 hoPos houtIdx hilt houtLen hpCsLen hsrcLen hcanOut hu32Out
          hdenOut hpEsPref hcoeffInv hsrcSorted hexpEq hsum0
        exact hJ (out - 1#64) ml1 ⟨stl1, outTs.dropLast, pCs, pEs, hwf1,
          hExt01, by omega, by rw [hom1]; exact h1, hpCsLen, hpEsLen, h2, h3,
          by rw [hom1]; exact h4, by rw [hom1]; exact h5, h6,
          fun ho1 hi1 => by simpa only [hom1] using h7 (by rw [← hom1]; exact ho1) hi1,
          htrNext, by framecalc using hml1⟩
      · have hsumNz : tPrev.coeff + ti.coeff ≠ 0 :=
          fun h => hsNz ((BigInt.Denotes.eq_one_iff hds).mpr h)
        have hldP1 : loadVal ml1 i64 p = some cPtr :=
          loadVal_cell64 (by framecalc using hml1)
        obtain ⟨hstS, hml2⟩ := array64_store_idx_mp (i := out - 1#64) (v := sH)
          (by omega) (by framecalc using hml1 : (array64 cPtr pCs ⋆ _) ml1)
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
            simp [List.getElem_set_ne (by omega : out.toNat - 1 ≠ idx.toNat + 1 + k)]
          · exact Or.inr h
        refine ⟨cPtr, hldP1, hstS, ?_⟩; wp_unfold
        exact hJ out _ ⟨stl1, _, pCs.set (out.toNat - 1) sH,
          pEs, hwf1, hExt01, by omega, h1, by simp [hpCsLen], hpEsLen, h2, h3,
          h4, h5, h6, fun _ hi1 => h7 hi1, htrNext2, by framecalc using hml2⟩
  · have hsameEq0 : same = 0#64 := hsameZ
    have hgtPrev := hsame0 hsameEq0
    have hldP : loadVal ml i64 p = some cPtr :=
      loadVal_cell64 (by framecalc using hmlC)
    obtain ⟨hstC, hml1⟩ := array64_store_idx_mp (i := out) (v := ci)
      (by omega) (by framecalc using hmlC : (array64 cPtr pCs ⋆ _) ml)
    have ho1 : (out + 1#64).toNat = out.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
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
      simp only [Blocks.get]; wp_unfold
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
            simp [List.getElem_set_ne (by omega : out.toNat ≠ idx.toNat + 1 + k)]
          · exfalso
            rcases hpC : pCs with _ | ⟨c0, _⟩
            · rw [hpC] at hpCsLen; simp at hpCsLen; omega
            rcases htC : tcCs with _ | ⟨t0, _⟩
            · rw [htC] at htcCsLen; simp at htcCsLen; omega
            have hmC' := hmlC; rw [hpC, htC] at hmC'
            simp only [array64_cons] at hmC'
            exact cell64_sep_ne (m := ml)
              (by framecalc using hmC' : (cell64 srcC c0 ⋆ cell64 tc t0 ⋆ _) ml)
              hEq
        · exact Or.inr h
      refine hJ (out + 1#64) ml2 ⟨stl, outTs ++ [ti], pCs.set out.toNat ci,
        pEs', hwfL, hExtL, by omega, by simp [houtLen, ho1], by simp [hpCsLen],
        hpEs'Len,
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
      · rw [ho1, List.take_succ_eq_append_getElem (by simp [hpCsLen]; omega),
          List.getElem_set_self, list_take_set_of_le (Nat.le_refl _),
          List.map_append, List.map_cons, List.map_nil]
        exact BigIntListDenotes.append hdenOut ⟨hdci, trivial⟩
      · intro e; have hc := hcoeffInv e
        rw [hsrcDrop, mpolyTermsCoeffAt_cons] at hc
        rw [mpolyTermsCoeffAt_append_singleton]; dsimp only [ti]; omega
      · intro _ hi1
        have hge2 := hsrcSorted idx.toNat (idx.toNat + 1) (Nat.zero_le _)
          (Nat.lt_succ_self _) hi1 (by omega)
        have h1 : ((outTs ++ [ti])[(out + 1#64).toNat - 1]'(by
            simp [houtLen, ho1])).exp = ti.exp := by
          rw [List.getElem_append_right (by omega)]; simp [houtLen, ho1]
        rw [h1]; exact hge2
    · fbranch hnvPos hnvZero
      · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
        have hldE : loadVal (storeMem ml i64 (cPtr + out * 8#64) ci)
            i64 (p + 8#64) = some ePtr :=
          loadVal_cell64 (by framecalc using hml1)
        have hsumO : out.toNat * P.nvars + P.nvars = (out.toNat + 1) * P.nvars := by
          rw [Nat.add_mul, Nat.one_mul]
        have hsumI : idx.toNat * P.nvars + P.nvars = (idx.toNat + 1) * P.nvars := by
          rw [Nat.add_mul, Nat.one_mul]
        have hbO : (out.toNat + 1) * P.nvars ≤ P.terms.length * P.nvars :=
          Nat.mul_le_mul_right P.nvars (by omega)
        have hbI : (idx.toNat + 1) * P.nvars ≤ P.terms.length * P.nvars :=
          Nat.mul_le_mul_right P.nvars (by omega)
        have hptrO : ePtr + out * BitVec.ofNat 64 P.nvars * (4 : BitVec 64) =
            ePtr + BitVec.ofNat 64 (4 * (out.toNat * P.nvars)) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
            show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : out.toNat * P.nvars < 2 ^ 64),
            Nat.mul_comm]
        have hptrI : srcE + idx * BitVec.ofNat 64 P.nvars * (4 : BitVec 64) =
            srcE + BitVec.ofNat 64 (4 * (idx.toNat * P.nvars)) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
            show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idx.toNat * P.nvars < 2 ^ 64),
            Nat.mul_comm]
        refine ⟨ePtr, hldE, ?_⟩
        wp_unfold; refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
        rw [hptrO, hptrI]
        rcases hSrcTrack with ⟨hsrcC, hsrcE_, hdC, hdE⟩ | ⟨hsrcC, hsrcE_, htcEq, hteEq⟩
        · rw [hsrcE_]
          by_cases hoEqI : out.toNat = idx.toNat
          · right
            have hFoc := array32_slice_focus (a := ePtr) (xs := pEs)
              (off := out.toNat * P.nvars) (len := P.nvars) (by rw [hpEsLen]; omega)
            have hmF := hml1; rw [hFoc] at hmF
            refine ⟨(pEs.drop (out.toNat * P.nvars)).take P.nvars, _,
              by rw [hoEqI],
              by rw [List.length_take_of_le (by rw [List.length_drop, hpEsLen]; omega), hnvNat],
              by framecalc using hmF, ?_⟩
            have hrowTi : (pEs.drop (idx.toNat * P.nvars)).take P.nvars =
                ti.exp.map (BitVec.ofNat 32) := by
              rw [hdE]; have h := mpolyEncodeExps_row (eTail := []) hsrcE idx.toNat (by omega)
              simpa using h
            have hpEsPref' : pEs.take ((out.toNat + 1) * P.nvars) =
                mpolyEncodeExps (outTs ++ [ti]) := by
              rw [← hsumO, List.take_add, hpEsPref, hoEqI, hrowTi,
                mpolyEncodeExps_append]; simp [mpolyEncodeExps]
            have hdE' : pEs.drop ((idx.toNat + 1) * P.nvars) =
                (mpolyEncodeExps srcTs).drop ((idx.toNat + 1) * P.nvars) := by
              have h1 := congrArg (List.drop P.nvars) hdE
              simp only [List.drop_drop, hsumI] at h1; exact h1
            intro ml2 hml2; wp_unfold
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
                 array64 tc tcCs ⋆ array (t := i32) te teEs ⋆ R)) ml2 := by
              framecalc using hml2
            rw [← hFoc] at hml2'
            exact hJ3 ml2 ⟨pEs, hpEsLen, hpEsPref', Or.inl ⟨hsrcC, hsrcE_, hdE'⟩,
              by framecalc using hml2'⟩
          · left
            have hoLtI : out.toNat < idx.toNat := by omega
            have hoffLe : out.toNat * P.nvars + P.nvars ≤ idx.toNat * P.nvars := by
              rw [hsumO]; exact Nat.mul_le_mul_right P.nvars hoLtI
            have hFoc2 := array32_slice_focus2 (a := ePtr) (xs := pEs)
              (off1 := out.toNat * P.nvars) (off2 := idx.toNat * P.nvars)
              (len := P.nvars) hoffLe (by rw [hpEsLen]; omega)
            have hmF := hml1; rw [hFoc2] at hmF
            refine ⟨(pEs.drop (out.toNat * P.nvars)).take P.nvars,
              (pEs.drop (idx.toNat * P.nvars)).take P.nvars, _,
              by rw [List.length_take_of_le (by rw [List.length_drop, hpEsLen]; omega), hnvNat],
              by rw [List.length_take_of_le (by rw [List.length_drop, hpEsLen]; omega), hnvNat],
              by framecalc using hmF, ?_⟩
            intro ml2 hml2; wp_unfold
            obtain ⟨pEs', hlen', hpref', hdE', hArr'⟩ :=
              mpoly_combine_exp_repack_inplace (m := ml2) hoLtI hilt hpEsLen hsrcE
                hsrcLen hpEsPref hdE (by framecalc using hml2)
            exact hJ3 ml2 ⟨pEs', hlen', hpref', Or.inl ⟨hsrcC, hsrcE_, hdE'⟩,
              by framecalc using hArr'⟩
        · left
          rw [hsrcE_]
          have hFocP := array32_slice_focus (a := ePtr) (xs := pEs)
            (off := out.toNat * P.nvars) (len := P.nvars) (by rw [hpEsLen]; omega)
          have hFocS := array32_slice_focus (a := te)
            (xs := mpolyEncodeExps srcTs) (off := idx.toNat * P.nvars)
            (len := P.nvars) (by rw [hsrcEsLen]; omega)
          have hmF := hml1; rw [hteEq] at hmF; rw [hFocP, hFocS] at hmF
          refine ⟨(pEs.drop (out.toNat * P.nvars)).take P.nvars,
            ((mpolyEncodeExps srcTs).drop (idx.toNat * P.nvars)).take P.nvars, _,
            by rw [List.length_take_of_le (by rw [List.length_drop, hpEsLen]; omega), hnvNat],
            by rw [List.length_take_of_le (by rw [List.length_drop, hsrcEsLen]; omega), hnvNat],
            by framecalc using hmF, ?_⟩
          intro ml2 hml2; wp_unfold
          obtain ⟨pEs', hlen', hpref', hArr'⟩ :=
            mpoly_combine_exp_repack_disj (m := ml2) houtIdx hilt hpEsLen hsrcE
              hsrcLen hpEsPref (by framecalc using hml2)
          rw [← hteEq] at hArr'
          exact hJ3 ml2 ⟨pEs', hlen', hpref',
            Or.inr ⟨hsrcC, hsrcE_, htcEq, hteEq⟩,
            by framecalc using hArr'⟩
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
        exact hJ3 (storeMem ml i64 (cPtr + out * 8#64) ci)
          ⟨pEs, hpEsLen, by simp [hpEs0, henc0], htrE,
           by framecalc using hml1⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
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
  have hLenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
    Nat.mul_le_mul_right P.nvars (by omega)
  dsimp only [sortCombineLoopExpr, sortWidthBody, sortEGrp1Body, sortEGrp5Body, sortECall64,
    sortELoad64, sortELet0, sortEThen, sortEElse, fmpz_mpoly_sort_combine,
    fmpz_mpoly_sort_combine_body, Blocks.get]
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
          mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp
            (srcTs[idx.toNat]'(by omega)).exp ≠ .lt) ∧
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
      have hi1 : (idx + 1#64).toNat = idx.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      let ti := srcTs[idx.toNat]'(by omega)
      let ci := srcCs[idx.toNat]'(by omega)
      have htiMem : ti ∈ srcTs := List.getElem_mem _
      have hdci : BigInt.Denotes stl ci ti.coeff := by
        have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hsrcDen)
          idx.toNat (by omega) (by simp; omega)
        simpa [List.getElem_map] using h
      have hldCi : loadVal ml i64 (srcC + idx * 8#64) = some ci := by
        rcases hSrcTrack with ⟨hsrcC, _, hdpC, _⟩ | ⟨hsrcC, _, htcEq, _⟩
        · rw [hsrcC]
          have h := array64_load_idx_mp (m := ml) (a := cPtr) (xs := pCs) (i := idx)
            (by omega) (by framecalc using hmlC)
          have heq : pCs[idx.toNat]'(by omega) = ci := by
            have h1 := congrArg (·.head?) hdpC
            rw [List.drop_eq_getElem_cons (by omega : idx.toNat < pCs.length),
                List.drop_eq_getElem_cons (by omega : idx.toNat < srcCs.length)] at h1
            exact Option.some.inj h1
          rwa [heq] at h
        · rw [hsrcC]; rw [htcEq] at hmlC
          exact array64_load_idx_mp (m := ml) (a := tc) (xs := srcCs) (i := idx)
            (by omega) (by framecalc using hmlC)
      have hsrcDrop : srcTs.drop idx.toNat = ti :: srcTs.drop (idx.toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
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
        wp_unfold
        exact hBack out' (idx + 1#64) ml' (by omega)
          ⟨stl', outTs', pCs', tcCs, pEs', teEs, hwf', hExt', by omega, by omega, hot',
           hpc', htcCsLen, hpe', hteEsLen, hcan', hu', hden', hpref',
           by rw [hi1]; exact hcf',
           fun ho hi => by simpa only [hi1] using hlg' ho (by rw [← hi1]; exact hi),
           by rw [hi1]; exact htr',
           hml'⟩
      · have hJCi := hJ
        fbranch hciNz hciZ
        · have htiNz : ti.coeff ≠ 0 :=
            fun h => hciNz ((BigInt.Denotes.eq_one_iff hdci).mpr h)
          let samePred := fun (same : BitVec 64) (ml1 : Mem 64) =>
            ml1 = ml ∧ (same = 0#64 ∨ same = 1#64) ∧
            (same = 1#64 → ∃ ho : 0 < out.toNat,
              (outTs[out.toNat - 1]'(by omega)).exp = ti.exp) ∧
            (same = 0#64 → ∀ ho : 0 < out.toNat,
              mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp ti.exp = .gt)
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
              fjoin_vars (inv := samePred)
              · intro h; wp_unfold; apply hJSame0; exact h
              · have hJSame1 := hJ
                fbranch hnvZ hnvNz
                · have hnv0 : P.nvars = 0 := by
                    have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by rw [hnvZ]; rfl
                    rw [hnvNat] at this; exact this
                  have he1 : (outTs[out.toNat - 1]'(by omega)).exp = [] :=
                    List.eq_nil_of_length_eq_zero
                      ((hcanOut.1 _ (List.getElem_mem _)).2.trans hnv0)
                  have he2 : ti.exp = [] :=
                    List.eq_nil_of_length_eq_zero ((hsrcE ti htiMem).trans hnv0)
                  exact hJSame1 1#64 ml ⟨rfl, Or.inr rfl, fun _ => ⟨hoGt0, he1.trans he2.symm⟩,
                    fun h => absurd h (by decide)⟩
                · fjoin_vars (inv := samePred)
                  · intro h; wp_unfold; apply hJSame1; exact h
                  · have hnvGt0 : 0 < P.nvars := by
                      have : (BitVec.ofNat 64 P.nvars).toNat ≠ 0 := fun h => hnvNz (by
                        apply BitVec.eq_of_toNat_eq; exact h)
                      rw [hnvNat] at this; omega
                    have hom1 : (out - (1 : BitVec 64)).toNat = out.toNat - 1 := by
                      rw [BitVec.toNat_sub_of_le
                          (by rw [BitVec.le_def]; change 1 ≤ out.toNat; omega)]
                      rfl
                    have hldE : loadVal ml i64 (p + 8#64) = some ePtr :=
                      loadVal_cell64 (by framecalc using hmlC)
                    have hsumO : (out.toNat - 1) * P.nvars + P.nvars = out.toNat * P.nvars := by
                      calc (out.toNat - 1) * P.nvars + P.nvars = (out.toNat - 1 + 1) * P.nvars := by
                            rw [Nat.add_mul, Nat.one_mul]
                        _ = out.toNat * P.nvars := by congr 1; omega
                    have hsumI : idx.toNat * P.nvars + P.nvars = (idx.toNat + 1) * P.nvars := by
                      rw [Nat.add_mul, Nat.one_mul]
                    have hbO : out.toNat * P.nvars ≤ P.terms.length * P.nvars :=
                      Nat.mul_le_mul_right P.nvars (by omega)
                    have hbI : (idx.toNat + 1) * P.nvars ≤ P.terms.length * P.nvars :=
                      Nat.mul_le_mul_right P.nvars (by omega)
                    have hptrO : ePtr +
                      (out - (1 : BitVec 64)) * BitVec.ofNat 64 P.nvars * (4 : BitVec 64) =
                        ePtr + BitVec.ofNat 64 (4 * ((out.toNat - 1) * P.nvars)) := by
                      congr 1; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, BitVec.toNat_mul, hom1, hnvNat,
                        show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : (out.toNat - 1) * P.nvars < 2 ^ 64),
                        Nat.mul_comm]
                    have hptrI : srcE + idx * BitVec.ofNat 64 P.nvars * (4 : BitVec 64) =
                        srcE + BitVec.ofNat 64 (4 * (idx.toNat * P.nvars)) := by
                      congr 1; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, BitVec.toNat_mul, hnvNat,
                        show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : idx.toNat * P.nvars < 2 ^ 64),
                        Nat.mul_comm]
                    have hrowO : (pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars =
                        (outTs[out.toNat - 1]'(by omega)).exp.map (BitVec.ofNat 32) := by
                      have h1 : (pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars =
                          ((pEs.take (out.toNat * P.nvars)).drop
                            ((out.toNat - 1) * P.nvars)).take P.nvars := by
                        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
                      rw [h1, hpEsPref]
                      have h2 := mpolyEncodeExps_row (eTail := []) (fun u hu => (hcanOut.1 u hu).2)
                        (out.toNat - 1) (by rw [houtLen]; omega)
                      simpa using h2
                    have hdecO :
                      ((pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars).map BitVec.toNat =
                        (outTs[out.toNat - 1]'(by omega)).exp := by
                      rw [hrowO]; exact bv32_map_ofNat_toNat (hu32Out _ (List.getElem_mem _))
                    have hdecTi :
                      (((mpolyEncodeExps srcTs).drop (idx.toNat * P.nvars)).take P.nvars).map
                        BitVec.toNat = ti.exp := by
                      have h := mpolyEncodeExps_row (eTail := []) hsrcE idx.toNat (by omega)
                      simp only [List.append_nil] at h; rw [h]
                      exact bv32_map_ofNat_toNat (hsrcU ti htiMem)
                    have hge := hlastGe hoGt0 hilt
                    refine ⟨ePtr, hldE, ?_⟩
                    wp_unfold; refine wp_call_spec hExpCmp ?_; dsimp only [vals, Arg.val]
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
                        (len := P.nvars) hoffLe (by rw [hpEsLen]; omega)
                      have hmF := hmlC; rw [hFoc2] at hmF
                      refine ⟨(pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars,
                        (pEs.drop (idx.toNat * P.nvars)).take P.nvars, _,
                        by rw [List.length_take_of_le (by rw [List.length_drop, hpEsLen]; omega),
                              hnvNat],
                        by rw [List.length_take_of_le (by rw [List.length_drop, hpEsLen]; omega),
                              hnvNat],
                        by framecalc using hmF, ?_⟩
                      rw [hdecO, hdE, hdecTi]
                      fbranch hceq hcne
                      · exact hJ 1#64 ml ⟨rfl, Or.inr rfl,
                          fun _ => ⟨hoGt0,
                                (mpolyExpCmp_eq_iff _ _).mp ((ordToBv64_eq_zero_iff _).mp hceq)⟩,
                          fun h => absurd h (by decide)⟩
                      · have hne : mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp ti.exp ≠ .eq :=
                          fun h => hcne ((ordToBv64_eq_zero_iff _).mpr h)
                        have hgt : mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp ti.exp = .gt :=
                          by
                          cases ho : mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp ti.exp with
                          | lt => exact absurd ho hge | eq => exact absurd ho hne | gt => rfl
                        exact hJ 0#64 ml ⟨rfl, Or.inl rfl, fun h => absurd h (by decide),
                              fun _ _ => hgt⟩
                    · rw [hsrcE_]
                      have hFocP := array32_slice_focus (a := ePtr) (xs := pEs)
                        (off := (out.toNat - 1) * P.nvars) (len := P.nvars) (by rw [hpEsLen]; omega)
                      have hFocS := array32_slice_focus (a := te)
                        (xs := mpolyEncodeExps srcTs) (off := idx.toNat * P.nvars)
                        (len := P.nvars) (by rw [hsrcEsLen]; omega)
                      have hmF := hmlC; rw [hteEq] at hmF; rw [hFocP, hFocS] at hmF
                      refine ⟨(pEs.drop ((out.toNat - 1) * P.nvars)).take P.nvars,
                        ((mpolyEncodeExps srcTs).drop (idx.toNat * P.nvars)).take P.nvars, _,
                        by rw [List.length_take_of_le (by rw [List.length_drop, hpEsLen]; omega),
                              hnvNat],
                        by rw [List.length_take_of_le (by rw [List.length_drop, hsrcEsLen]; omega),
                              hnvNat],
                        by framecalc using hmF, ?_⟩
                      rw [hdecO, hdecTi]
                      fbranch hceq hcne
                      · exact hJ 1#64 ml ⟨rfl, Or.inr rfl,
                          fun _ => ⟨hoGt0,
                                (mpolyExpCmp_eq_iff _ _).mp ((ordToBv64_eq_zero_iff _).mp hceq)⟩,
                          fun h => absurd h (by decide)⟩
                      · have hne : mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp ti.exp ≠ .eq :=
                          fun h => hcne ((ordToBv64_eq_zero_iff _).mpr h)
                        have hgt : mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp ti.exp = .gt :=
                          by
                          cases ho : mpolyExpCmp (outTs[out.toNat - 1]'(by omega)).exp ti.exp with
                          | lt => exact absurd ho hge | eq => exact absurd ho hne | gt => rfl
                        exact hJ 0#64 ml ⟨rfl, Or.inl rfl, fun h => absurd h (by decide),
                              fun _ _ => hgt⟩
            · have hoEq0 : out.toNat = 0 := by
                have : out.toNat ≤ 0 := by simpa using hoZ
                omega
              exact hJ 0#64 ml ⟨rfl, Or.inl rfl, fun h => absurd h (by decide),
                fun _ ho => by omega⟩
        · have htiZ : ti.coeff = 0 := (BigInt.Denotes.eq_one_iff hdci).mp hciZ
          refine hJ out ml ⟨stl, outTs, pCs, pEs, hwfL, hExtL, by omega, houtLen,
            hpCsLen, hpEsLen, hcanOut, hu32Out, hdenOut, hpEsPref, ?_, ?_, htrNext, hmlC⟩
          · intro e; have hc := hcoeffInv e
            rw [hsrcDrop, mpolyTermsCoeffAt_cons, htiZ] at hc
            by_cases he : ti.exp = e
            · simp only [he, ↓reduceIte] at hc; omega
            · simp only [he, ↓reduceIte] at hc; omega
          · intro ho hi1
            exact mpolyExpCmp_ne_lt_of_ge (mpolyExpCmp_ge_trans
              (mpolyExpCmp_ge_of_ne_lt (hlastGe ho hilt))
              (mpolyExpCmp_ge_of_ne_lt (hsrcSorted idx.toNat (idx.toNat + 1)
                (Nat.zero_le _) (Nat.lt_succ_self _) hi1 (by omega))))
    · rw [hlenNat] at hige
      have hidxEq : idx.toNat = P.terms.length := by omega
      have hcanonEq : ⟨P.nvars, outTs⟩ = mpolyCanon P := by
        apply mpolyCombine_eq_canon hcanOut hlenE
        intro e; have hc := hcoeffInv e
        rw [hidxEq, List.drop_of_length_le (by omega), mpolyTermsCoeffAt_nil,
          Int.add_zero] at hc
        exact hc.trans (hsrcCoeff e)
      obtain ⟨hstL, hstTop, hmOk⟩ := mpoly_sort_combine_pack_ok hwfF hExtF hnvLt
        (by rw [← hlen]; exact hal) hlt het hesBytesLt (by omega) houtLen hpCsLen
        htcCsLen hpEsLen hteEsLen hcanOut hu32Out hdenOut hpEsPref hcanonEq hConsF hD
        hmlC
      exact ⟨hstL, hstTop, (hQ 1#64 stl _ (Or.inr rfl) hwfL hExtL).1 rfl hmOk⟩
  · wp_unfold
    rcases hBufs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact hJ 0#64 0#64 ml ⟨st, [], srcCs, dstCs, mpolyEncodeExps srcTs, dstEs, hwfSt,
        PoolState.Extends.refl st, Nat.le_refl 0, Nat.zero_le _, rfl, hsrcCsLen,
        hdstCsLen, hsrcEsLen, hdstEsLen, ⟨(fun _ h => by cases h), trivial⟩,
        (fun _ h => by cases h), (by simp [BigIntListDenotes]), (by simp [mpolyEncodeExps]),
        (fun e => by simp [mpolyTermsCoeffAt_nil]), (fun ho => by simp at ho),
        Or.inl ⟨rfl, rfl, rfl, rfl⟩, by framecalc using hmlUnf⟩
    · exact hJ 0#64 0#64 ml ⟨st, [], dstCs, srcCs, dstEs, mpolyEncodeExps srcTs, hwfSt,
        PoolState.Extends.refl st, Nat.le_refl 0, Nat.zero_le _, rfl, hdstCsLen,
        hsrcCsLen, hdstEsLen, hsrcEsLen, ⟨(fun _ h => by cases h), trivial⟩,
        (fun _ h => by cases h), (by simp [BigIntListDenotes]), (by simp [mpolyEncodeExps]),
        (fun e => by simp [mpolyTermsCoeffAt_nil]), (fun ho => by simp at ho),
        Or.inr ⟨rfl, rfl, rfl, rfl⟩, by framecalc using hmlUnf⟩

set_option maxHeartbeats 2400000 in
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
    (by framecalc using hm : (WithDom (FmpzMpolyRawAtCap st p P alloc) dP ⋆
      (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m)
  have hlenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hldLen : loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
    loadVal_cell64 (by framecalc using hflat)
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec :=
    fun xs' m' Q' X' h => hExpCopy xs' m' Q' X' (Or.inl h)
  dsimp only [Func.wp, fmpz_mpoly_sort_combine, fmpz_mpoly_sort_combine_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.terms.length, hldLen, ?_⟩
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
        (by framecalc using hflat)
    exact (hQ 1#64 st m (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl
      (by framecalc using hpack)
  · fbranch hlen1 hlenGe2
    · have h1 : P.terms.length = 1 := by
        have := congrArg BitVec.toNat hlen1; rw [hlenNat] at this; exact this
      obtain ⟨h0, t0, _, _, _, hldC, hld0, hzeroCase, hnzCase⟩ :=
        mpoly_sort_combine_wp_len01 hlenE hu32 hnvLt hlen hal hlt het hden hD hflat h1
      refine wp_join0 (fun m' =>
        (MpolyCtxPtrs ctx pool arena st ar ⋆
         WithDom (FmpzMpolyAtCap st p (mpolyCanon P) alloc) dP ⋆ R) m')
        (fun _ m' hm' => by
          simp only [Blocks.get]; wp_unfold
          exact (hQ 1#64 st m' (Or.inr rfl) hwfSt (PoolState.Extends.refl st)).1 rfl hm')
        (fun J0 hJ0 => ?_)
      refine ⟨cPtr, hldC, h0, hld0, ?_⟩
      fbranch h0z h0nz
      · obtain ⟨hst, hm'⟩ := hzeroCase h0z; exact ⟨hst, hJ0 _ hm'⟩
      · exact hJ0 m (hnzCase h0nz)
    · have hlen2 : 2 ≤ P.terms.length := by
        have hne0 : P.terms.length ≠ 0 := fun h => hlenNe0 (by rw [h]; rfl)
        have hne1 : P.terms.length ≠ 1 := fun h => hlenGe2 (by rw [h]; rfl)
        omega
      have hlenNvLe : P.terms.length * P.nvars ≤ alloc * P.nvars :=
        Nat.mul_le_mul_right P.nvars (by omega)
      have hUnpCtx := mpolyCtxPtrs_unpack (by framecalc using hflat :
        (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
      have hldNv : loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
        loadVal_cell64 (by framecalc using hUnpCtx)
      have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (by framecalc using hUnpCtx)
      have hldPool : loadVal m i64 ctx = some pool :=
        loadVal_cell64 (by framecalc using hUnpCtx)
      have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        loadVal_cell64 (by unfold FlintArenaAt at hUnpCtx; framecalc using hUnpCtx)
      have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
        (by framecalc using hUnpCtx : (FlintArenaAt arena ar ⋆ _) m)
      have h8len : (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat = 8 * P.terms.length :=
        by
        rw [BitVec.toNat_mul, hlenNat, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      have htcAl : ((if (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat = 0 then 8
          else (BitVec.ofNat 64 P.terms.length * (8 : BitVec 64)).toNat) + 7) / 8 * 8 =
          8 * P.terms.length := by rw [h8len]; split <;> omega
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
        have hCtx' := mpolyCtxPtrs_pack (by framecalc using hm' :
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar ⋆ _) m')
        have hRaw' : (WithDom (FmpzMpolyRawAtCap st p P alloc) dP ⋆
            (MpolyCtxPtrs ctx pool arena st ar ⋆ R)) m' :=
          fmpzMpolyRawAtCap_withDom_pack (p := p) (cPtr := cPtr) (ePtr := ePtr)
            (hs := hs) (cTail := cTail) (eTail := eTail) hlenE hu32 hnvLt hlen hal hlt het hden
            hD (by framecalc using hCtx')
        have hSl' := withDom_mono_pred (P' := FmpzMpolySlotCapNv p P.nvars alloc)
          (fun _ hr => ⟨P.terms.length, fmpzMpolyRawAtCap_to_bufAt hr⟩) hRaw'
        exact (hQ 0#64 st m' (Or.inl rfl) hwfSt (PoolState.Extends.refl st)).2 rfl
          (by framecalc using hSl')
      refine ⟨BitVec.ofNat 64 P.nvars, hldNv, arena, hldAr, pool, hldPool,
        BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired hwfAr, by framecalc using hmFrm, ?_⟩
      dsimp only; intro tc m1 hAlloc1
      fbranch htc0 htcNz
      · rcases hAlloc1 with ⟨_, hm1⟩ | ⟨_, hne, _⟩
        · apply hFailRaw m1
          unfold FlintArenaAt at hm1 ⊢; dsimp only [ArenaState.clearRetired] at hm1
          rw [memDom_empty] at hm1; framecalc using hm1
        · exact absurd htc0 hne
      · rcases hAlloc1 with ⟨h0, _⟩ | ⟨htcEq, _, htcLe, hwf1, hExt1, hm1⟩
        · exact absurd h0 htcNz
        rw [htcAl] at htcLe hwf1 hExt1 hm1
        let ar1 := ar.clearRetired.bump (8 * P.terms.length)
        have hCons1 : ar.clearRetired.Conserves ar1 (fun _ => False)
            (inRange tc (8 * P.terms.length)) := by
          intro k; rw [htcEq]
          simp [ar1, ArenaState.clearRetired, ArenaState.bump, ArenaState.Delta]
        obtain ⟨tcWs, htcWsLen, hm1A⟩ := region_to_array64_sep_mp (n := P.terms.length) (by omega)
          (by framecalc using hm1 : (region tc (8 * P.terms.length) ⋆ _) m1)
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
          have hldC2 : loadVal m2 i64 p = some cPtr := loadVal_cell64 (by framecalc using hm2)
          have hldE2 : loadVal m2 i64 (p + 8#64) = some ePtr :=
            loadVal_cell64 (by framecalc using hm2)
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
            unfold MpolySortTail; framecalc using hm2Sp
          generalize hTF : MpolySortTail ctx pool arena p cPtr ePtr st ar arF P.terms.length alloc
            P.nvars cTail eTail R = tailF at hm2Tail
          refine ⟨cPtr, hldC2, ePtr, hldE2, ?_⟩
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
                  have hleftQ : left.toNat = q * (2 * width.toNat) := by omega
                  have hlwNat : (left + width).toNat = left.toNat + width.toNat := by
                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                  fjoin_vars (inv := fun mid mlM =>
                    mlM = mlL ∧ mid.toNat = min (left.toNat + width.toNat) P.terms.length)
                  · rintro ⟨hmlMEq, hmidEq⟩; rw [hmlMEq]
                    have hmwNat : (mid + width).toNat = mid.toNat + width.toNat := by
                      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                    fjoin_vars (inv := fun right mlR =>
                      mlR = mlL ∧ right.toNat = min (mid.toNat + width.toNat) P.terms.length)
                    · rintro ⟨hmlREq, hrightEq⟩; rw [hmlREq]
                      have hrightQ : right.toNat =
                        min ((q + 1) * (2 * width.toNat)) P.terms.length := by
                        have hmul : (q + 1) * (2 * width.toNat) =
                          q * (2 * width.toNat) + 2 * width.toNat := by
                          rw [Nat.add_mul, Nat.one_mul]
                        rw [hrightEq, hmidEq, hleftQ, hmul]
                        generalize q * (2 * width.toNat) = base; omega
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
                        refine hBackL right ml3 (by omega)
                          ⟨q + 1, dTs3, dCs3, hrightQ, hd3Len, hd3CsLen, hd3E, hd3U, hd3Den, ?_, ?_,
                           by framecalc using hm3Flat⟩
                        · intro b hb
                          by_cases hbq : b < q
                          · have hleL :
                              min ((b + 1) * (2 * width.toNat)) P.terms.length ≤ left.toNat := by
                              rw [hleftQ]
                              have h1 : (b + 1) * (2 * width.toNat) ≤ q * (2 * width.toNat) :=
                                Nat.mul_le_mul_right _ hbq
                              omega
                            have htkB :
                              dstTsL.take (min ((b + 1) * (2 * width.toNat)) P.terms.length) =
                                dTs3.take (min ((b + 1) * (2 * width.toNat)) P.terms.length) := by
                              have h := congrArg
                                (List.take (min ((b + 1) * (2 * width.toNat)) P.terms.length)) htkT3
                              simpa [List.take_take, Nat.min_eq_left hleL] using h.symm
                            exact mpolySliceWeakSorted_take_eq (by omega) htkB (hBlks b hbq)
                          · have hbeq : b = q := by omega
                            subst hbeq; rw [← hleftQ, ← hrightQ]; exact hws3
                        · intro e
                          rw [mpolyTermsCoeffAt_take_split dTs3
                              (Nat.le_trans hleftLeMid hmidLeRight),
                            mpolyTermsCoeffAt_take_split srcTs
                              (Nat.le_trans hleftLeMid hmidLeRight),
                            mpolyTermsCoeffAt_append, mpolyTermsCoeffAt_append,
                            htkT3, hPrefCf e, hcfR e]
                      exact sort_merge_run_wp hExpCmp hExpCopy hnvLt hlenNat hnvNat
                        (by omega) hlt hesBytesLt hsrcLen hsrcCsLen hsrcE hsrcU hsrcDen
                        hdLen hdCsLen hdE hdU hdDen hleftLeMid hmidLeRight hrightLeLen
                        hwsL hwsR hmlL hFinishRun
                    · fbranch hmwLt hmwGe
                      · exact hJ (mid + width) mlL ⟨rfl, by rw [hlenNat] at hmwLt; omega⟩
                      · exact hJ (BitVec.ofNat 64 P.terms.length) mlL
                          ⟨rfl, by rw [hlenNat] at hmwGe ⊢; omega⟩
                  · fbranch hlwLt hlwGe
                    · exact hJ (left + width) mlL ⟨rfl, by rw [hlenNat] at hlwLt; omega⟩
                    · exact hJ (BitVec.ofNat 64 P.terms.length) mlL
                        ⟨rfl, by rw [hlenNat] at hlwGe ⊢; omega⟩
                · rw [hlenNat] at hlGe
                  have hlEq : left.toNat = P.terms.length := by omega
                  have hRuns2 : MpolyRunsSorted dstTsL (2 * width.toNat) := by
                    intro b
                    by_cases hbq : b < q
                    · rw [hdLen]; exact hBlks b hbq
                    · have hge : P.terms.length ≤ b * (2 * width.toNat) := by
                        have h1 : q * (2 * width.toNat) ≤ b * (2 * width.toNat) :=
                          Nat.mul_le_mul_right _ (by omega)
                        omega
                      intro u v hu huv hv _; rw [hdLen] at hv; omega
                  have hdenFull : BigIntListDenotes st dstCsL (dstTsL.map (·.coeff)) := by
                    rw [hlEq, List.take_of_length_le (by omega),
                      List.take_of_length_le (by omega)] at hdDen; exact hdDen
                  have hcfFull : ∀ e, mpolyTermsCoeffAt dstTsL e = mpolyTermsCoeffAt P.terms e := by
                    intro e; have h := hPrefCf e
                    rw [hlEq, List.take_of_length_le (by omega),
                      List.take_of_length_le (by omega)] at h
                    exact h.trans (hsrcCoeff e)
                  have hwShl : (width <<< 1#64).toNat = 2 * width.toNat := by
                    change (width <<< (1#64 : BitVec 64).toNat).toNat = 2 * width.toNat
                    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_shiftLeft,
                      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
                  exact hBackW dstC dstE srcC srcE (width <<< 1#64) mlL (by omega)
                    ⟨dstTsL, dstCsL, srcCs, mpolyEncodeExps srcTs, by omega, by omega,
                     by rw [hwShl]; exact hRuns2, hdLen, hdCsLen, hsrcCsLen,
                     by rw [mpolyEncodeExps_length hsrcE, hsrcLen], hdE, hdU, hdenFull, hcfFull,
                     hBufs.elim (fun ⟨h1, h2, h3, h4⟩ => Or.inr ⟨h3, h4, h1, h2⟩)
                       (fun ⟨h1, h2, h3, h4⟩ => Or.inl ⟨h3, h4, h1, h2⟩), by framecalc using hmlL⟩
              · wp_unfold
                obtain ⟨hd0Len, hd0E, hd0U, hd0Enc⟩ :=
                  mpolyDecodeDummyTerms_props P.nvars P.terms.length dstEs hdstEsLen
                exact hJ 0#64 ml ⟨0, mpolyDecodeDummyTerms P.nvars P.terms.length dstEs, dstCs,
                  by simp, hd0Len, hdstCsLen, hd0E, hd0U, by simp [BigIntListDenotes],
                  fun b hb => by omega, fun e => rfl, by rw [hd0Enc]; exact hml⟩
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
                rw [← hTF] at hml; unfold MpolySortTail at hml; framecalc using hml
              exact sort_combine_loop_wp hAddOom hExpCmp hExpCopy hwfSt hwfF hExtF hConsF
                hlenE hnvLt hlen hal hlt het hesBytesLt hD hlenNat hnvNat hsrcLen hsrcCsLen
                hdstCsLen hdstEsLen hsrcE hsrcU hsrcDen hsrcCoeff hsrcSorted hsrcEsLen hBufs
                hmlUnf hQ
          · wp_unfold
            exact hJ cPtr ePtr tc te 1#64 m2 ⟨P.terms, hs, tcWs, teWs, Nat.le_refl 1, by decide,
              mpolyRunsSorted_one P.terms, rfl, hlen, htcWsLen, hteWsLen, hlenE, hu32, hden,
              fun _ => rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩, hm2Tail⟩
        · fbranch hnvPos hnvZero
          · have hnvGt0 : 0 < P.nvars := by rw [← hnvNat]; exact hnvPos
            have h4lenNv : (BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars *
                (4 : BitVec 64)).toNat = 4 * (P.terms.length * P.nvars) := by
              rw [BitVec.toNat_mul, BitVec.toNat_mul, hlenNat, hnvNat,
                show (4 : BitVec 64).toNat = 4 from rfl,
                Nat.mod_eq_of_lt (by omega : P.terms.length * P.nvars < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
            have hteReqPos : 0 < 4 * (P.terms.length * P.nvars) := by
              have h1 : 1 * 1 ≤ P.terms.length * P.nvars := Nat.mul_le_mul (by omega) hnvGt0
              omega
            have hteAlEq :
              ((if BitVec.toNat (BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars *
                4#64) = 0 then 8 else BitVec.toNat (BitVec.ofNat 64 P.terms.length *
                BitVec.ofNat 64 P.nvars * 4#64)) + 7) / 8 * 8 =
                ((4 * (P.terms.length * P.nvars) + 7) / 8) * 8 := by
              change ((if (BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars * (4 :
                BitVec 64)).toNat = 0
                then 8 else (BitVec.ofNat 64 P.terms.length * BitVec.ofNat 64 P.nvars * (4 :
                  BitVec 64)).toNat) + 7) / 8 * 8 = _
              rw [h4lenNv]; split <;> omega
            refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨ar1, _, hwf1, by framecalc using hm1A, ?_⟩
            dsimp only; intro te m2 hAlloc2
            fbranch hte0 hteNz
            · rcases hAlloc2 with ⟨_, hm2⟩ | ⟨_, hne, _⟩
              · wp_unfold
                obtain ⟨hstTop,
                      hmRel⟩ :=
                        mpoly_sort_release_frame (m := m2) (te := 0#64) (es := []) hwf1 hExt1
                  (by rw [htcWsLen]; omega) (by decide)
                  (by intro k; simpa [htcWsLen, inRange_zero] using hCons1 k)
                  (by rw [array_nil (a := 0#64)]; framecalc using hm2)
                exact ⟨hstTop, hFailRaw _ (by framecalc using hmRel)⟩
              · exact absurd hte0 hne
            · rcases hAlloc2 with ⟨h0, _⟩ | ⟨hteEq, _, hteLe, hwf2b, hExt12b, hm2⟩
              · exact absurd h0 hteNz
              have hSzEq : ((if BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 =>
                x1 && x2) i64
                  (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 =>
                        x1 && x2) i64 (BitVec.ofNat 64 P.terms.length)
                    (BitVec.ofNat 64 P.nvars)) 4#64) = 0 then 8
                else BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2) i64
                  (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 =>
                        x1 && x2) i64 (BitVec.ofNat 64 P.terms.length)
                    (BitVec.ofNat 64 P.nvars)) 4#64)) + 7) / 8 * 8 =
                ((4 * (P.terms.length * P.nvars) + 7) / 8) * 8 := hteAlEq
              generalize hSzDef : ((if BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 =>
                x1 && x2) i64
                  (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 =>
                        x1 && x2) i64 (BitVec.ofNat 64 P.terms.length)
                    (BitVec.ofNat 64 P.nvars)) 4#64) = 0 then 8
                else BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2) i64
                  (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 =>
                        x1 && x2) i64 (BitVec.ofNat 64 P.terms.length)
                    (BitVec.ofNat 64 P.nvars)) 4#64)) + 7) / 8 * 8 =
                      teAlSz at hteLe hwf2b hExt12b hm2 hSzEq
              subst hSzEq
              obtain ⟨ar2, teWs, hwf2, hExt02, hteWsLen, hCons02, hm2A⟩ :=
                mpoly_sort_alloc_te_pack (m :=
                      m2) hlen2 hnvGt0 (by omega) hExt1 htcEq hteEq hwf2b hExt12b
                  (by framecalc using hm2)
              exact hJ te m2 ⟨ar2, teWs, hwf2, hExt02, hteWsLen, hCons02,
                by framecalc using hm2A⟩
          · have hnv0 : P.nvars = 0 := by
              have : (BitVec.ofNat 64 P.nvars).toNat = 0 := by simpa using hnvZero
              rw [hnvNat] at this; exact this
            exact hJ 0#64 m1 ⟨ar1, [], hwf1, hExt1, by simp [hnv0],
              by intro k; dsimp only; rw [hnv0, Nat.mul_zero, Nat.mul_zero, inRange_zero]
                 simpa using hCons1 k,
              by rw [array_nil (t := i32)]; framecalc using hm1A⟩

end

end LeanQbe.T.Examples.Flint.Proofs
