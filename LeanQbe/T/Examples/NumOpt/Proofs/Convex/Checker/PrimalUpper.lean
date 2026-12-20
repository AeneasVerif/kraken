/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Checker.PrimalUpperBase
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
import LeanQbe.T.Examples.NumOpt.Interval.VecF64LoopKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Checker.PrimalUpper`: Verified WP Proof for `bwen_primal_upper` (`<= std3`)

Verifies `bwen_primal_upper` (`bwen_checker.h:321-465`) with zero `sorry`:
1. Reusable per-row Rump residual accumulation invariant (`PrimalResRowState`,
   `primalResRowState_init`, `primalResRowState_step`, `primalResRowState_zero_eq`,
   `primalResRowState_rump_upper`, `primalResRowState_rump_lower`) and 4-way unrolled + tail
   column accumulation lemmas (`PrimalResOuterInv`, `PrimalResColInnerInv`) shared with
   `Solver/PrimalLower.lean`.
2. Pure box-feasibility, Rump fit-term, and block-regularizer upper-bound step lemmas.
3. Full FrameCalc WP theorem `bwen_primal_upper_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.Checker
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.PrimalResMath
open LeanQbe.T.Examples.NumOpt.Proofs.VecF64LoopKit
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

open PrimalUpperBase

/-! ## 1. Compact Sub-AST Slices & O(1) Separation-Logic Combinators -/

private c0_subexpr_slice! puBoxInitSlice from bwen_primal_upper_body at []
  cut [kRes at [to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]]

private c0_subexpr_slice! puBoxSlice from puBoxInitSlice at []
  cut [kInit at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! puInitSlice from puBoxInitSlice at
  [to_group, body 0, to_jnz, jnzF]

private c0_subexpr_slice! puResSlice from puResSub at []
  cut [kFit at [to_group, body 0, to_jnz, jnzF],
       kTail at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, body 0],
       kT1 at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzT],
       kT2 at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT],
       kT3 at [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]]

private c0_subexpr! puColTailSub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT, to_group, body 0]

private c0_subexpr_slice! puColTier1L1Slice from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT]
  cut [kL2 at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! puColTier1L2Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_group, body 0, to_jnz, jnzF]

private c0_subexpr_slice! puColTier2L1Slice from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT]
  cut [kL2 at [to_group, body 0, to_jnz, jnzF]]

private c0_subexpr! puColTier2L2Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzT,
   to_group, body 0, to_jnz, jnzF]

private c0_subexpr! puColTier3Sub from puResSub at
  [to_group, body 0, to_jnz, jnzT, to_group, entry, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzF, to_group, entry, to_jnz, jnzF]

private c0_subexpr_slice! puColTier3HeadSlice from puColTier3Sub at []
  cut [kR at [to_group, body 0, to_jnz, jnzT, to_load 5]]

private c0_subexpr_slice! puColTier3RSlice from puColTier3Sub at
  [to_group, body 0, to_jnz, jnzT, to_load 5]
  cut [kA at [to_load 5]]

private c0_subexpr! puColTier3ASub from puColTier3Sub at
  [to_group, body 0, to_jnz, jnzT, to_load 9]

private c0_subexpr_slice! puFitNormSlice from puFitSub at []
  cut [kAfterNorm at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
         to_group, entry, to_jnz, jnzT, to_jnz, jnzT]]

private c0_subexpr! puFitAfterNormSub from puFitSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT,
   to_group, entry, to_jnz, jnzT, to_jnz, jnzT]

private c0_subexpr_slice! puFitAfterNormSlice from puFitAfterNormSub at []
  cut [kReg at [to_jnz, jnzT, to_group, body 0],
       kNnz0 at [to_jnz, jnzT, to_group, entry, to_jnz, jnzT],
       kNnzNe at [to_jnz, jnzT, to_group, entry, to_jnz, jnzF]]

private c0_subexpr! puFitNnz0Sub from puFitAfterNormSub at
  [to_jnz, jnzT, to_group, entry, to_jnz, jnzT]

private c0_subexpr! puFitNnzNeSub from puFitAfterNormSub at
  [to_jnz, jnzT, to_group, entry, to_jnz, jnzF]

private c0_subexpr_slice! puFitNnzNePreSlice from puFitNnzNeSub at []
  cut [kTail at [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]]

private c0_subexpr! puFitNnzNeTailSub from puFitNnzNeSub at
  [to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_jnz, jnzT]

private theorem sep4_to1 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ R)) m := fperm% h

private theorem sep4_to2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ R)) m := fperm% h

private theorem sep4_from2 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := fperm% h

private theorem sep4_to3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ R)) m := fperm% h

private theorem sep4_from3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ R) m := fperm% h

private theorem sep4_to4 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E)) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m := fperm% h

private theorem sep6_to1 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ R)) m := fperm% h

private theorem sep6_to3 {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ R)) m := fperm% h

private theorem ldV_0 {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {B C R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ B ⋆ C ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) :=
  ldV a off hp (sep4_to1 h) hi hw

private theorem ldV_1 {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {A C R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ array64 a xs ⋆ C ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) :=
  ldV a off hp (sep4_to2 h) hi hw

private theorem ldV_2 {d : Nat} (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {A B R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ B ⋆ array64 a xs ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64) :
    loadVal m (Ty.vec d f64) p = some (vecF64OfList d ((xs.drop off).take (2 ^ d))) :=
  ldV a off hp (sep4_to3 h) hi hw

private theorem stV_1 {Γ : Env} {rs : List Ty} {d : Nat} {Q : Post rs} {X : XPost}
    (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    (v : Val (Ty.vec d f64)) {A C R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ array64 a xs ⋆ C ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m', (A ⋆ array64 a (xs.take off ++ vecF64ToList d v ++ xs.drop (off + 2 ^ d)) ⋆
      C ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := Ty.vec d f64) (Arg.var v) (Arg.var p) cont) m :=
  stV a off v hp (sep4_to2 h) hi hw fun m' hm' => hk m' (sep4_from2 hm')

private theorem stV_2 {Γ : Env} {rs : List Ty} {d : Nat} {Q : Post rs} {X : XPost}
    (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)}
    (v : Val (Ty.vec d f64)) {A B R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ B ⋆ array64 a xs ⋆ R) m)
    (hi : off + 2 ^ d ≤ xs.length) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m',
      (A ⋆ B ⋆ array64 a (xs.take off ++ vecF64ToList d v ++ xs.drop (off + 2 ^ d)) ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X (.store (t := Ty.vec d f64) (Arg.var v) (Arg.var p) cont) m :=
  stV a off v hp (sep4_to3 h) hi hw fun m' hm' => hk m' (sep4_from3 hm')

private theorem ldF_0 (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {B C R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (array64 a xs ⋆ B ⋆ C ⋆ R) m)
    (hi : off < xs.length) : loadVal m f64 p = some xs[off] :=
  ldF a off hp (sep4_to1 h) hi

private theorem ldF_1 (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {A C R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ array64 a xs ⋆ C ⋆ R) m)
    (hi : off < xs.length) : loadVal m f64 p = some xs[off] :=
  ldF a off hp (sep4_to2 h) hi

private theorem ldF_2 (a : BitVec 64) (off : Nat) {p : BitVec 64}
    {xs : List (BitVec 64)} {A B R : Mem 64 → Prop} {m : Mem 64}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ B ⋆ array64 a xs ⋆ R) m)
    (hi : off < xs.length) : loadVal m f64 p = some xs[off] :=
  ldF a off hp (sep4_to3 h) hi

private theorem stF_1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64)
    {A C R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ array64 a xs ⋆ C ⋆ R) m)
    (hi : off < xs.length)
    (hk : ∀ m', (A ⋆ array64 a (xs.set off v) ⋆ C ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) (Arg.var v) (Arg.var p) cont) m :=
  stF a off v hp (sep4_to2 h) hi fun m' hm' => hk m' (sep4_from2 hm')

private theorem stF_2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (a : BitVec 64) (off : Nat) {p : BitVec 64} {xs : List (BitVec 64)} (v : BitVec 64)
    {A B R : Mem 64 → Prop} {m : Mem 64} {cont : Expr Val Cont rs}
    (hp : p = a + BitVec.ofNat 64 (8 * off)) (h : (A ⋆ B ⋆ array64 a xs ⋆ R) m)
    (hi : off < xs.length)
    (hk : ∀ m', (A ⋆ B ⋆ array64 a (xs.set off v) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) (Arg.var v) (Arg.var p) cont) m :=
  stF a off v hp (sep4_to3 h) hi fun m' hm' => hk m' (sep4_from3 hm')

private abbrev PuCore (probPtr betaPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆ R

private theorem puMem_split_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (cell64 (outPtr + 32#64) outS.tmp_lo ⋆ cell64 (outPtr + 40#64) outS.tmp_hi ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
          array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
          PuCore probPtr betaPtr ps pb betaWs R))) m := by
  have hm1 : (BwenCertOutMem outPtr outS ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ PuCore probPtr betaPtr ps pb betaWs R)) m := by
    unfold PuMem at hm; unfold BwenCertOutMem BwenCertOutStruct.toWords PuCore; exact fperm% hm
  rw [bwenCertOutMem_split_tmp] at hm1; exact fperm% hm1

private theorem puMem_join_tmp {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {lo' hi' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (outPtr + 32#64) lo' ⋆ cell64 (outPtr + 40#64) hi' ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
        (Shield (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi] ⋆
          array64 (outPtr + 48#64) [outS.certified, outS.screenedCount, outS.errCode]) ⋆
          PuCore probPtr betaPtr ps pb betaWs R))) m) :
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
      { outS with tmp_lo := lo', tmp_hi := hi' } R m := by
  have hm1 : (BwenCertOutMem outPtr { outS with tmp_lo := lo', tmp_hi := hi' } ⋆
      (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ PuCore probPtr betaPtr ps pb betaWs R)) m := by
    rw [← bwenCertOutMem_join_tmp outPtr outS lo' hi']; exact fperm% hm
  unfold BwenCertOutMem BwenCertOutStruct.toWords PuCore at hm1; unfold PuMem; exact fperm% hm1

private theorem puMem_view_r_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 work2nPtr rWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 aPtr aWs ⋆ Rest, sep_cast hm (by fperm)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by fperm)⟩⟩

private theorem puMem_view_a_a {work2nPtr aPtr : BitVec 64} {rWs aWs : List (BitVec 64)}
    {Rest : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ Rest) m) :
    (∃ Ra, (array64 aPtr aWs ⋆ Ra) m) ∧ (∃ Rb, (array64 aPtr aWs ⋆ Rb) m) :=
  ⟨⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by fperm)⟩,
   ⟨array64 work2nPtr rWs ⋆ Rest, sep_cast hm (by fperm)⟩⟩

private theorem puMem_beta_lo_hi {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (∃ R0, (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆ R0) m) ∧
    (∃ R1, (array64 betaPtr betaWs ⋆ R1) m) ∧
    (∃ R2, (array64 ps.pLo pb.loWs ⋆ R2) m) ∧
    (∃ R3, (array64 ps.pHi pb.hiWs ⋆ R3) m) := by
  dsimp only [PuMem] at hm
  exact ⟨⟨_, fperm% hm⟩, ⟨_, fperm% hm⟩, ⟨_, fperm% hm⟩, ⟨_, fperm% hm⟩⟩

private theorem puMem_work {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    ∃ R1, (array64 work2nPtr rWs ⋆ R1) m := by
  dsimp only [PuMem] at hm; exact ⟨_, fperm% hm⟩

private theorem puMem_out {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {outS : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    ∃ R1, (array64 outPtr [outS.D_lo, outS.P_hi, outS.gap_hi, outS.rad_hi, outS.tmp_lo,
      outS.tmp_hi, outS.certified, outS.screenedCount, outS.errCode] ⋆ R1) m := by
  dsimp only [PuMem] at hm; exact ⟨_, fperm% hm⟩

private theorem pu_normSq_dim {n n' : Nat} (heq : n' = n) (ws : List (BitVec 64)) :
    normSq (fun i : Fin n' => f64ValRat (ws.getD i.val 0#64)) =
      normSq (fun i : Fin n => f64ValRat (ws.getD i.val 0#64)) := by
  subst heq; rfl

private theorem and_drop4 {A B C D E : Prop} (h : A ∧ B ∧ C ∧ D ∧ E) : E := h.2.2.2.2
private theorem and_drop6 {A B C D E F G : Prop} (h : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G) : G :=
  h.2.2.2.2.2.2

private theorem pu_val_extract {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    (hVal : ValidatedProb ps pb P) :
    ps.n.toNat = P.n ∧ ps.p.toNat = P.p ∧
    pb.xWs.length = P.n * P.p ∧ pb.yWs.length = P.n ∧
    pb.loWs.length = P.p ∧ pb.hiWs.length = P.p ∧
    (∀ (i : Fin P.n) (j : Fin P.p),
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j) ∧
    (∀ i : Fin P.n, f64ValRat (pb.yWs.getD i.val 0#64) = P.y i) ∧
    (∀ j : Fin P.p, decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j)) ∧
    (∀ j : Fin P.p, decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j)) := by
  have t1 := and_drop6 hVal
  have t2 := and_drop4 t1
  have t3 := and_drop6 t2
  have t4 := t3.2.2.2
  exact ⟨hVal.1, hVal.2.1, t2.2.1, t2.2.2.1, t3.1, t3.2.1,
    fun i j => (t4.1 i j).2, fun i => (t4.2.1 i).2,
    fun j => (and_drop6 (t4.2.2.1 j)).1, fun j => (and_drop6 (t4.2.2.1 j)).2⟩

private theorem puMem_of_probMem {probPtr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs w2nWs : List (BitVec 64)} {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hPn : ps.n.toNat = P.n) (hnLe : P.n ≤ w2nWs.length)
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) m) :
    PuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb betaWs
      (w2nWs.take P.n) (w2nWs.drop P.n) out0 R m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords at hm
  rw [array64_split_at work2nPtr w2nWs P.n hnLe, (addr_mul8 work2nPtr ps.n P.n hPn).symm] at hm
  dsimp only [PuMem]; exact fperm% hm

private theorem probMem_of_puMem {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs aWs : List (BitVec 64)} {outS : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hrL : rWs.length = P.n) (haPtr : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr)
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs outS R m) :
    (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr (rWs ++ aWs) ⋆ BwenCertOutMem outPtr outS ⋆ R) m := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords BwenCertOutMem BwenCertOutStruct.toWords
  dsimp only [PuMem] at hm; rw [array64_append work2nPtr rWs aWs, hrL, haPtr]; exact fperm% hm

private abbrev PuInitRest (betaPtr outPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (betaWs : List (BitVec 64)) (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws) ⋆
    array64 betaPtr betaWs ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R

private abbrev PuProbHdr (probPtr : BitVec 64) (ps : BwenProbStruct) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
    ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]

private abbrev PuResRest (outPtr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (out0 : BwenCertOutStruct) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆ array (t := i32) ps.pGroupKind pb.gKindWs ⋆
       array64 ps.pGroupW pb.gWws) ⋆
    array64 outPtr [out0.D_lo, out0.P_hi, out0.gap_hi, out0.rad_hi, out0.tmp_lo,
      out0.tmp_hi, out0.certified, out0.screenedCount, out0.errCode] ⋆ R

private theorem puMem_split_init {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    (array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
      (PuProbHdr probPtr ps ⋆ PuInitRest betaPtr outPtr ps pb betaWs out0 R)) m := by
  dsimp only [PuMem, PuProbHdr, PuInitRest] at hm ⊢; exact fperm% hm

private theorem puMem_join_init {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆
      (PuProbHdr probPtr ps ⋆ PuInitRest betaPtr outPtr ps pb betaWs out0 R)) m) :
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m := by
  dsimp only [PuMem, PuProbHdr, PuInitRest] at hm ⊢; exact fperm% hm

private theorem puMem_split_res {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m) :
    (PuProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ PuResRest outPtr ps pb out0 R) m := by
  dsimp only [PuMem, PuProbHdr, PuResRest] at hm ⊢; exact fperm% hm

private theorem puMem_join_res {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs rWs aWs : List (BitVec 64)}
    {out0 : BwenCertOutStruct} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (PuProbHdr probPtr ps ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ PuResRest outPtr ps pb out0 R) m) :
    PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R m := by
  dsimp only [PuMem, PuProbHdr, PuResRest] at hm ⊢; exact fperm% hm

private theorem puRes_slice_enter {A B C D E H F G : Mem 64 → Prop} {m : Mem 64}
    (hEq : B = (G ⋆ F)) (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ H) m) :
    (G ⋆ D ⋆ E ⋆ (A ⋆ F ⋆ C ⋆ H)) m := by
  rw [hEq] at hm; exact fperm% hm

private theorem puRes_slice_exit {A B C D E H F G : Mem 64 → Prop} {m : Mem 64}
    (hEq : B = (G ⋆ F)) (hm : (G ⋆ D ⋆ E ⋆ (A ⋆ F ⋆ C ⋆ H)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ H) m := by
  rw [hEq]; exact fperm% hm

/-! ## 2. Fit-Term WP Proofs (DefEq-Parameterized Slices) -/

private theorem pu_fit_nnz0_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr psn r2Raw etaN inv1mcHi : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {rWs3 aWs3 : List (BitVec 64)}
    {out1 : BwenCertOutStruct} {probPtr betaPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {betaWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m4 : Mem 64} {Jr2 : Cont [f64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hPn : psn.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hrL3 : rWs3.length = P.n) (hNormCtx : PuNormCtx P.n etaN inv1mcHi)
    (hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) +
          c_eta * eta64)
    (hBothFin' : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true)
    (hResEqR : ∀ i : Fin P.n, P.res β i = f64ValRat (rWs3.getD i.val 0#64))
    (hm41 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4)
    (hJr2 : ∀ (r2_hi : BitVec 64),
      (f64IsFinite r2_hi = true → rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi) →
      Jr2 (r2_hi, ()) m4) :
    wp Γ Q X (puFitNnz0Sub work2nPtr psn etaN inv1mcHi r2Raw (Jr2, ())) m4 := by
  unfold puFitNnz0Sub
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  obtain ⟨Rw, hmW⟩ := puMem_work hm41
  fsteps_straight; refine wp_join_same_eb (ts := [.bool])
    (fun xs => xs.1 = true → ∀ i : Fin P.n, rVec i = 0)
    (fun Jez hJez => ?_) (fun _ (exactZero, ()) hEz => ?_)
  · fsteps_straight
    fguard => _ _
    · fsteps_straight
      refine wp_while_break_state (brkTs := [.bool, i64]) (lpTs := [i64])
        (fun x => x) (fun (ez, _, ()) mB => mB = m4 ∧ (ez = true → ∀ i : Fin P.n, rVec i = 0))
        (fun x => x) (fun (zi, ()) => P.n - zi.toNat)
        (fun (zi, ()) mL => mL = m4 ∧ zi.toNat ≤ P.n ∧
          ∀ i : Fin P.n, i.val < zi.toNat → rVec i = 0)
        (fun _ _ _ ⟨hmB, hB⟩ => by subst hmB; fsteps_straight; exact hJez _ hB)
        (fun _ Jb (zi, ()) mL hBrk ihz ⟨hmL, hziLe, hziInv⟩ => ?_)
        (fun _ _ _ hInit => by
          fsteps_straight
          exact hInit _ _ ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      subst hmL; fsteps_straight
      fguard => hziLt0 hziGe0
      · have hziLt : zi.toNat < P.n := hPn ▸ hziLt0
        fsteps_straight
        refine wp_ld (ldF work2nPtr zi.toNat (a8 _ zi) hmW (hrL3.symm ▸ hziLt)) ?_
        fsteps_straight; fguard => _ hcf
        · fsteps_straight; exact hBrk _ _ ⟨rfl, fun h => nomatch h⟩
        · fsteps_straight
          obtain ⟨hzi1, hzi1Le, hziDec⟩ := bv64_measure_sub1 hziLt hPnLt64
          refine ihz (zi + 1, ()) mL hziDec ⟨rfl, hzi1Le, fun i hi => ?_⟩
          rw [hzi1] at hi
          by_cases hik : i.val = zi.toNat
          · have hgr := getElem_eq_getD rWs3 0#64 (hrL3.symm ▸ hziLt) hik.symm
            by_cases hv0 : rVec i = 0
            · exact hv0
            · exfalso
              have h1 := (fcmpLeaf_ne_zero_iff (hBothFin' i).1).mpr hv0
              rw [hgr] at hcf; exact Bool.false_ne_true (hcf.symm.trans h1)
          · exact hziInv i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik)
      · fsteps_straight
        have hziEq : zi.toNat = P.n := Nat.le_antisymm hziLe (hPn ▸ hziGe0)
        exact hBrk _ _ ⟨rfl, fun _ i => hziInv i (hziEq.symm ▸ i.isLt)⟩
    · fsteps_straight; exact hJez (false, ()) (fun h => nomatch h)
  · dsimp only [Blocks.get] at *; fsteps_straight
    refine wp_join_same_eb (ts := [f64])
      (fun xs => f64IsFinite xs.1 = true →
        rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat xs.1)
      (fun Jr2z hJr2z => ?_)
      (fun _ (r2Out, ()) hr2z => by
        dsimp only [Blocks.get] at *; fsteps_straight; exact hJr2 r2Out hr2z)
    fsteps_straight; fguard => hezT _
    · fsteps_straight
      exact hJr2z (0#64, ()) fun _ => primalFit_exactZero_bound (fun i => by
        rw [hResEqR i]; exact hEz hezT i)
    · fsteps_straight
      refine wp_call_addHi hAddHi fun sumR hsumR => ?_; fsteps_straight
      refine wp_call_mulHi hMulHi fun r2Out hr2Out => ?_; fsteps_straight
      refine hJr2z (r2Out, ()) fun hr2F => ?_
      obtain ⟨_, hsumF, hmulLe⟩ := hr2Out hr2F
      obtain ⟨_, _, hsumLe⟩ := hsumR hsumF
      have hbd := pu_normSq_le hNormCtx hR2Bd' hsumLe hmulLe
      rw [rangeSum_full]
      have hEq : finSum (fun k : Fin P.n => ratSq (P.res β k)) = normSq rVec :=
        finSum_congr fun k => by rw [hResEqR k]
      rw [hEq]; exact hbd

private theorem pu_fit_nnz_ne_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {outPtr nf etaN inv1mcHi r2Raw sumR r2Base coeffHi etaTermHi a2Raw : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {nnz : BitVec 64} {rWs3 aWs3 : List (BitVec 64)}
    {m5 : Mem 64} {Jr2 : Cont [f64]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hnfEq : f64ValRat nf = (P.n : Rat))
    (hnnzPos : 1 ≤ nnz.toNat) (hnnzMax : nnz.toNat + 1 < 2 ^ 51)
    (hOutFull : PrimalResOuterInv P β P.p nnz.toNat rWs3 aWs3)
    (hNormCtx : PuNormCtx P.n etaN inv1mcHi)
    (hCoeffs : PrimalRumpCoeffs nnz.toNat coeffHi etaTermHi)
    (hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) +
          c_eta * eta64)
    (hA2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2Raw - normSq (fun i : Fin P.n => f64ValRat (aWs3.getD i.val 0#64))).abs ≤
        (ratPow (1 + u64) d - 1) * normSq (fun i : Fin P.n => f64ValRat (aWs3.getD i.val 0#64)) +
          c_eta * eta64)
    (hBothFin' : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true)
    (hr2Base : f64IsFinite r2Base = true →
      f64IsFinite inv1mcHi = true ∧ f64IsFinite sumR = true ∧
      f64ValRat inv1mcHi * f64ValRat sumR ≤ f64ValRat r2Base)
    (hsumR : f64IsFinite sumR = true →
      f64IsFinite r2Raw = true ∧ f64IsFinite etaN = true ∧
      f64ValRat r2Raw + f64ValRat etaN ≤ f64ValRat sumR)
    (hLdTmpHi : loadVal m5 f64 (outPtr + 40#64) = some a2Raw)
    (hJr2 : ∀ (r2_hi : BitVec 64),
      (f64IsFinite r2_hi = true → rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi) →
      Jr2 (r2_hi, ()) m5) :
    wp Γ Q X (puFitNnzNeTailSub outPtr nf etaN inv1mcHi (Jr2, ()) r2Base coeffHi etaTermHi) m5 := by
  unfold puFitNnzNeTailSub
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
  fsteps_straight; refine wp_ld hLdTmpHi ?_; fsteps_straight
  refine wp_call_addHi hAddHi fun sumA hsumA => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun a2Hi ha2Hi => ?_; fsteps_straight
  refine wp_call_sqrtHi hSqrtHi fun rNormHi hrNormHi => ?_; fsteps_straight
  refine wp_call_sqrtHi hSqrtHi fun aNormHi haNormHi => ?_; fsteps_straight
  refine wp_call_sqrtHi hSqrtHi fun sqrtNHi hsqrtNHi => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun caNorm hcaNorm => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun snEta hsnEta => ?_; fsteps_straight
  refine wp_call_addHi hAddHi fun errNormHi herrNormHi => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun rErr hrErr => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun crossHi hcrossHi => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun err2Hi herr2Hi => ?_; fsteps_straight
  refine wp_call_addHi hAddHi fun ceSum hceSum => ?_; fsteps_straight
  refine wp_call_addHi hAddHi fun r2Fin hr2Fin => ?_; fsteps_straight
  refine hJr2 r2Fin fun hr2FinF => ?_
  obtain ⟨hr2BaseF, hceF, hTotLe⟩ := hr2Fin hr2FinF
  obtain ⟨hcrossF, herr2F, hceLe⟩ := hceSum hceF
  obtain ⟨herrNormF, _, herr2Le⟩ := herr2Hi herr2F
  obtain ⟨_, hrErrF, hcrossLe⟩ := hcrossHi hcrossF
  obtain ⟨hrNormF, _, hrErrLe⟩ := hrErr hrErrF
  obtain ⟨hcaF, hsnF, herrNormLe⟩ := herrNormHi herrNormF
  obtain ⟨hcoeffF, haNormF, hcaLe⟩ := hcaNorm hcaF
  obtain ⟨hsqrtNF, hetaTermF, hsnLe⟩ := hsnEta hsnF
  obtain ⟨_, _, hrNorm0, hrNormSq⟩ := hrNormHi hrNormF
  obtain ⟨ha2HiF, _, haNorm0, haNormSq⟩ := haNormHi haNormF
  obtain ⟨_, _, hsqrtN0, hsqrtNSq⟩ := hsqrtNHi hsqrtNF
  obtain ⟨_, hsumRF, hr2BaseMul⟩ := hr2Base hr2BaseF
  obtain ⟨_, _, hsumRLe⟩ := hsumR hsumRF
  obtain ⟨_, hsumAF, ha2HiMul⟩ := ha2Hi ha2HiF
  obtain ⟨_, _, hsumALe⟩ := hsumA hsumAF
  have hr2BaseBd := pu_normSq_le hNormCtx hR2Bd' hsumRLe hr2BaseMul
  have ha2HiBd := pu_normSq_le hNormCtx hA2Bd' hsumALe ha2HiMul
  have hRowAll : ∀ i : Fin P.n,
      0 ≤ aVec i ∧ 0 ≤ f64ValRat coeffHi ∧ 0 ≤ f64ValRat etaTermHi ∧
      (P.res β i).abs ≤ (rVec i).abs + (f64ValRat coeffHi * aVec i + f64ValRat etaTermHi) :=
    fun i => primalResRowState_rump_vec_err hnnzPos hnnzMax
      (primalResRowState_at_full hOutFull i) hCoeffs
      (hBothFin' i).1 (hBothFin' i).2 hcoeffF hetaTermF
  have h0i : Fin P.n := ⟨0, P.hn.1⟩
  have hsqrtNSq' : (P.n : Rat) ≤ ratSq (f64ValRat sqrtNHi) := by
    change f64ValRat nf ≤ _ at hsqrtNSq; rwa [hnfEq] at hsqrtNSq
  have hcross2 : 2 * (f64ValRat rNormHi * f64ValRat errNormHi) ≤ f64ValRat crossHi := by
    change f64ValRat 0x4000000000000000#64 * f64ValRat rErr ≤ f64ValRat crossHi at hcrossLe
    rw [f64ValRat_two] at hcrossLe
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hrErrLe (by decide : (0 : Rat) ≤ 2)) hcrossLe
  exact primalFit_vec_bound hr2BaseBd ha2HiBd (hRowAll h0i).2.1 (hRowAll h0i).2.2.1
    (fun i => ⟨(hRowAll i).1, (hRowAll i).2.2.2⟩)
    hrNorm0 hrNormSq haNorm0 haNormSq hsqrtN0 hsqrtNSq'
    (Rat.le_trans (rat_add_le_add hcaLe hsnLe) herrNormLe) hcross2 herr2Le
    (Rat.le_trans (rat_add_le_left (f64ValRat r2Base) hceLe) hTotLe)

private theorem pu_fit_nnz_ne_pre_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr nnz r2Raw etaN inv1mcHi : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out1 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    {kTail : Val f64 → Val f64 → Val f64 → Expr Val Cont [.bool]}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec) (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec) (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hPn : ps.n.toNat = P.n)
    (hnnzLeP : nnz.toNat ≤ P.p) (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hm41 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hTail : ∀ (sumR r2Base coeffHi etaTermHi a2Raw : BitVec 64) (out2 : BwenCertOutStruct)
      (m5 : Mem 64),
      (f64IsFinite sumR = true →
        f64IsFinite r2Raw = true ∧ f64IsFinite etaN = true ∧
        f64ValRat r2Raw + f64ValRat etaN ≤ f64ValRat sumR) →
      (f64IsFinite r2Base = true →
        f64IsFinite inv1mcHi = true ∧ f64IsFinite sumR = true ∧
        f64ValRat inv1mcHi * f64ValRat sumR ≤ f64ValRat r2Base) →
      PrimalRumpCoeffs nnz.toNat coeffHi etaTermHi →
      (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat a2Raw - normSq (fun i : Fin P.n => f64ValRat (aWs3.getD i.val 0#64))).abs ≤
          (ratPow (1 + u64) d - 1) * normSq (fun i : Fin P.n => f64ValRat (aWs3.getD i.val 0#64)) +
            c_eta * eta64) →
      loadVal m5 f64 (outPtr + 40#64) = some a2Raw →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out2 R m5 →
      wp Γ Q X (kTail r2Base coeffHi etaTermHi) m5) :
    wp Γ Q X (puFitNnzNePreSlice outPtr ps.n aPtr nnz etaN inv1mcHi r2Raw kTail) m4 := by
  unfold puFitNnzNePreSlice
  let aVec : RVec P.n := fun i => f64ValRat (aWs3.getD i.val 0#64)
  fsteps_straight
  refine wp_call_addHi hAddHi fun sumR hsumR => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun r2Base hr2Base => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun kuHi hkuHi => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun twoKuHi h2kuHi => ?_; fsteps_straight
  refine wp_call_subLo hSubLo fun denomLo hdenLo => ?_; fsteps_straight
  apply wp_unroll_group; intro Jnf4 hJnf4
  have hNonfin4 : Jnf4 () m4 := hJnf4 () m4 <| by
    fsteps_straight; refine wp_pu_st_out_err hm41 rfl fun _ hm1 => ?_
    fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
    fsteps_straight; exact hRetFalse rWs3 aWs3 out1 3#64 _ hrL3 haL3 hm2
  clear hJnf4; fsteps_straight
  fguard => hdenFinB _; rotate_left 1; · fsteps_straight; exact hNonfin4
  fsteps_straight; fguard => hdenPosB _; rotate_left 1; · fsteps_straight; exact hNonfin4
  clear hNonfin4; fsteps_straight
  refine wp_call_divHi hDivHi fun coeffHi hcoeffHi => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun etaTermHi hetaTermHi => ?_; fsteps_straight
  have hdenF : f64IsFinite denomLo = true := (f64IsFinite_iff_expMask denomLo).mpr hdenFinB
  have hdenPos : 0 < f64ValRat denomLo := (fcmpLeaf_gt_zero_iff hdenF).mp hdenPosB
  have hnnzLt53 : nnz.toNat < 2 ^ 53 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hnnzLeP P.hp.2) (by decide)
  have hnnz1Lt53 : nnz.toNat + 1 < 2 ^ 53 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hnnzLeP P.hp.2) 1) (by decide)
  have hnnz1Eq : (nnz + 1#64).toNat = nnz.toNat + 1 :=
    bv64_add1_toNat nnz (Nat.lt_of_lt_of_le hnnz1Lt53 (by decide))
  have hCoeffs : PrimalRumpCoeffs nnz.toNat coeffHi etaTermHi := by
    obtain ⟨_, h2kuF, hdenLe⟩ := hdenLo hdenF
    obtain ⟨_, hkuF, h2kuLe⟩ := h2kuHi h2kuF
    obtain ⟨_, _, hkuLe⟩ := hkuHi hkuF
    have hkfExact := uitofp64_exact_lt_2_53 (nnz.toNat + 1) hnnz1Lt53
    have hnnzExact := uitofp64_exact_lt_2_53 nnz.toNat hnnzLt53
    change f64ValRat denomLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat twoKuHi at hdenLe
    change f64ValRat 0x4000000000000000#64 * f64ValRat kuHi ≤ f64ValRat twoKuHi at h2kuLe
    rw [f64ValRat_one] at hdenLe; rw [f64ValRat_two] at h2kuLe
    change f64ValRat (f64OfInt ((nnz + 1#64).toNat : Int)) *
      f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat kuHi at hkuLe
    rw [hnnz1Eq, hkfExact.2, f64ValRat_u64] at hkuLe
    intro _
    refine ⟨kuHi, twoKuHi, denomLo, hdenPos, hkuLe, h2kuLe, hdenLe,
      fun hcF => (hcoeffHi hcF).2.2.2, fun heF => ?_⟩
    have heLe := (hetaTermHi heF).2.2
    change f64ValRat (f64OfInt (nnz.toNat : Int)) * f64ValRat 1#64 ≤ f64ValRat etaTermHi at heLe
    rw [hnnzExact.2, f64ValRat_ivEta] at heLe; exact heLe
  refine head_wp_call
    (vs := (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
    (hDotNorm (aPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m4 _ X
      ⟨aWs3, aWs3, out1.tmp_lo, out1.tmp_hi, _,
      puMem_split_tmp hm41, fun _ hmR => puMem_view_a_a hmR,
      hPn.symm ▸ haL3, hPn.symm ▸ haL3,
      Nat.lt_of_le_of_lt (hPn.symm ▸ P.hn.2) (by decide),
      fun ok2 s2 a2Raw m5 hmDot2 hok2 => ?_⟩)
  let out2 : BwenCertOutStruct := { out1 with tmp_lo := s2, tmp_hi := a2Raw }
  have hm5 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out2 R m5 :=
    puMem_join_tmp hmDot2
  clear hmDot2 hm41
  dsimp only; fsteps_straight
  cases ok2
  · refine wp_jnz_f rfl ?_; fsteps_straight
    refine wp_pu_st_out_err hm5 rfl fun _ hm1 => ?_; fsteps_straight
    refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_; fsteps_straight
    exact hRetFalse rWs3 aWs3 out2 3#64 _ hrL3 haL3 hm2
  refine wp_jnz_t rfl ?_
  obtain ⟨_, _, _, _, _, hA2Bd⟩ := hok2 rfl
  have hA2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat a2Raw - normSq aVec).abs ≤
        (ratPow (1 + u64) d - 1) * normSq aVec + c_eta * eta64 := by
    obtain ⟨d, c, hd, hc, hbd⟩ := hA2Bd
    refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩; rwa [pu_normSq_dim hPn aWs3] at hbd
  obtain ⟨_, hOut⟩ := puMem_out hm5
  have hLdTmpHi : loadVal m5 f64 (outPtr + 40#64) = some a2Raw :=
    loadVal_array64 (i := 5) (by dsimp only [List.length]; decide) hOut
  exact hTail sumR r2Base coeffHi etaTermHi a2Raw out2 m5 hsumR hr2Base hCoeffs hA2Bd' hLdTmpHi hm5

private theorem pu_fit_norm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    {kAfterNorm : Val f64 → Val f64 → Val f64 → Expr Val Cont [.bool]}
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hPn : ps.n.toNat = P.n) (hrL3 : rWs3.length = P.n) (haL3 : aWs3.length = P.n)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hAfter : ∀ (nf etaN inv1mcHi : BitVec 64),
      f64ValRat nf = (P.n : Rat) → PuNormCtx P.n etaN inv1mcHi →
      wp Γ Q X (kAfterNorm nf etaN inv1mcHi) m3) :
    wp Γ Q X (puFitNormSlice outPtr ps.n kAfterNorm) m3 := by
  unfold puFitNormSlice
  have hnfExact := uitofp64_exact_lt_2_53 P.n (Nat.lt_of_le_of_lt P.hn.2 (by decide))
  fsteps_straight; refine wp_call_mulHi hMulHi fun nuHi hnuHi => ?_; fsteps_straight
  refine wp_call_subLo hSubLo fun nDenLo hnDenLo => ?_; fsteps_straight
  apply wp_unroll_group; intro Jnf1 hJnf1
  have hNonfin1 : Jnf1 () m3 := hJnf1 () m3 <| by
    fsteps_straight; refine wp_pu_st_out_err hm4 rfl fun _ hm1 => ?_
    fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
    fsteps_straight; exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3 hm2
  clear hJnf1; fsteps_straight
  fguard => hnDenFinB _; rotate_left 1; · fsteps_straight; exact hNonfin1
  fsteps_straight; fguard => hnDenPosB _; rotate_left 1; · fsteps_straight; exact hNonfin1
  clear hNonfin1; fsteps_straight
  refine wp_call_divHi hDivHi fun nCoeffHi hnCoeffHi => ?_; fsteps_straight
  refine wp_call_mulHi hMulHi fun nEtaNum hnEtaNum => ?_; fsteps_straight
  refine wp_call_divHi hDivHi fun etaN hetaN => ?_; fsteps_straight
  refine wp_call_subLo hSubLo fun oneMcLo honeMcLo => ?_; fsteps_straight
  apply wp_unroll_group; intro Jnf2 hJnf2
  have hNonfin2 : Jnf2 () m3 := hJnf2 () m3 <| by
    fsteps_straight; refine wp_pu_st_out_err hm4 rfl fun _ hm1 => ?_
    fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
    fsteps_straight; exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3 hm2
  clear hJnf2; fsteps_straight
  fguard => honeMcFinB _; rotate_left 1; · fsteps_straight; exact hNonfin2
  fsteps_straight; fguard => honeMcPosB _; rotate_left 1; · fsteps_straight; exact hNonfin2
  clear hNonfin2; fsteps_straight
  refine wp_call_divHi hDivHi fun inv1mcHi hinv1mcHi => ?_; fsteps_straight
  apply wp_unroll_group; intro Jnf3 hJnf3
  have hNonfin3 : Jnf3 () m3 := hJnf3 () m3 <| by
    fsteps_straight; refine wp_pu_st_out_err hm4 rfl fun _ hm1 => ?_
    fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
    fsteps_straight; exact hRetFalse rWs3 aWs3 out0 3#64 _ hrL3 haL3 hm2
  clear hJnf3; fsteps_straight
  fguard => hinvFinB _; rotate_left 1; · fsteps_straight; exact hNonfin3
  fsteps_straight; fguard => hetaNFinB _; rotate_left 1; · fsteps_straight; exact hNonfin3
  clear hNonfin3
  have hnDenF : f64IsFinite nDenLo = true := (f64IsFinite_iff_expMask nDenLo).mpr hnDenFinB
  have hnDenPos : 0 < f64ValRat nDenLo := (fcmpLeaf_gt_zero_iff hnDenF).mp hnDenPosB
  have honeMcF : f64IsFinite oneMcLo = true := (f64IsFinite_iff_expMask oneMcLo).mpr honeMcFinB
  have honeMcPos : 0 < f64ValRat oneMcLo := (fcmpLeaf_gt_zero_iff honeMcF).mp honeMcPosB
  have hinvF : f64IsFinite inv1mcHi = true := (f64IsFinite_iff_expMask inv1mcHi).mpr hinvFinB
  have hetaNF : f64IsFinite etaN = true := (f64IsFinite_iff_expMask etaN).mpr hetaNFinB
  have hNormCtx : PuNormCtx P.n etaN inv1mcHi := by
    obtain ⟨_, hnuF, hnDenLe⟩ := hnDenLo hnDenF
    obtain ⟨_, _, hnuLe⟩ := hnuHi hnuF
    obtain ⟨_, _, honeMcLe⟩ := honeMcLo honeMcF
    obtain ⟨_, _, _, hinvLe⟩ := hinv1mcHi hinvF
    obtain ⟨hnEtaF, _, _, hetaNLe⟩ := hetaN hetaNF
    obtain ⟨_, _, hnEtaLe⟩ := hnEtaNum hnEtaF
    obtain ⟨_, _, _, hnCoeffLe⟩ := hnCoeffHi (honeMcLo honeMcF).2.1
    change f64ValRat (f64OfInt (ps.n.toNat : Int)) *
      f64ValRat 0x3CA0000000000000#64 ≤ f64ValRat nuHi at hnuLe
    rw [hPn, hnfExact.2, f64ValRat_u64] at hnuLe
    change f64ValRat nDenLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat nuHi at hnDenLe
    rw [f64ValRat_one] at hnDenLe
    change f64ValRat oneMcLo ≤ f64ValRat 0x3FF0000000000000#64 - f64ValRat nCoeffHi at honeMcLe
    rw [f64ValRat_one] at honeMcLe
    change f64ValRat 0x3FF0000000000000#64 / f64ValRat oneMcLo ≤ f64ValRat inv1mcHi at hinvLe
    rw [f64ValRat_one] at hinvLe
    change f64ValRat (f64OfInt (ps.n.toNat : Int)) * f64ValRat 1#64 ≤ f64ValRat nEtaNum at hnEtaLe
    rw [hPn, hnfExact.2, f64ValRat_ivEta] at hnEtaLe
    have h12 : eta64 ≤ 2 * eta64 := by
      have h := rat_add_le_left eta64 (Rat.le_of_lt eta64_pos)
      rw [Rat.add_zero] at h
      rwa [show eta64 + eta64 = 2 * eta64 by
        rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.add_mul, Rat.one_mul]] at h
    have hEtaLe : (P.n : Rat) * eta64 ≤ f64ValRat nEtaNum :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h12 Rat.natCast_nonneg) hnEtaLe
    have hetaN' : ((P.n : Rat) * eta64) / f64ValRat nDenLo ≤ f64ValRat etaN :=
      Rat.le_trans (rat_div_le_div_of_nonneg_right hEtaLe hnDenPos) hetaNLe
    have hinvNN : 0 ≤ f64ValRat inv1mcHi :=
      Rat.le_trans (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) honeMcPos) hinvLe
    exact ⟨nuHi, nDenLo, nCoeffHi, oneMcLo, hnuLe, hnDenLe, hnDenPos,
      hnCoeffLe, hetaN', honeMcLe, honeMcPos, hinvLe, hinvNN⟩
  exact hAfter _ etaN inv1mcHi (by rw [hPn, hnfExact.2]) hNormCtx

private theorem pu_fit_after_norm_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr nnz : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs3 aWs3 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    {kReg : Val f64 → Expr Val Cont [.bool]}
    {kNnz0 kNnzNe : Val f64 → Tup Cont [[f64]] → Expr Val Cont [.bool]}
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec)
    (hPn : ps.n.toNat = P.n)
    (hOutFull : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
      P.p nnz.toNat rWs3 aWs3)
    (hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3)
    (hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m')
    (hReg : ∀ (r2_hi : BitVec 64) (outJ : BwenCertOutStruct) (mJoin : Mem 64),
      (f64IsFinite r2_hi = true →
        rangeSum 0 P.n (fun k => ratSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) k)) ≤
          f64ValRat r2_hi) →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin →
      wp Γ Q X (kReg r2_hi) mJoin)
    (hNnz0 : ∀ (r2Raw : BitVec 64) (out1 : BwenCertOutStruct) (m4 : Mem 64) (Jr2 : Cont [f64]),
      (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat r2Raw - normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
          (ratPow (1 + u64) d - 1) * normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) +
            c_eta * eta64) →
      (∀ i : Fin P.n, f64IsFinite (rWs3.getD i.val 0#64) = true ∧
        f64IsFinite (aWs3.getD i.val 0#64) = true) →
      (∀ i : Fin P.n, P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) i =
        f64ValRat (rWs3.getD i.val 0#64)) →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4 →
      (∀ (r2_hi : BitVec 64),
        (f64IsFinite r2_hi = true →
          rangeSum 0 P.n (fun k => ratSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) k)) ≤
            f64ValRat r2_hi) →
        Jr2 (r2_hi, ()) m4) →
      wp Γ Q X (kNnz0 r2Raw (Jr2, ())) m4)
    (hNnzNe : ∀ (r2Raw : BitVec 64) (out1 : BwenCertOutStruct) (m4 : Mem 64) (Jr2 : Cont [f64]),
      1 ≤ nnz.toNat →
      (∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat r2Raw - normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64))).abs ≤
          (ratPow (1 + u64) d - 1) * normSq (fun i : Fin P.n => f64ValRat (rWs3.getD i.val 0#64)) +
            c_eta * eta64) →
      (∀ i : Fin P.n, f64IsFinite (rWs3.getD i.val 0#64) = true ∧
        f64IsFinite (aWs3.getD i.val 0#64) = true) →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4 →
      (∀ (r2_hi : BitVec 64) (outJ : BwenCertOutStruct) (mJoin : Mem 64),
        (f64IsFinite r2_hi = true →
          rangeSum 0 P.n (fun k => ratSq (P.res (fun j => f64ValRat (betaWs.getD j.val 0#64)) k)) ≤
            f64ValRat r2_hi) →
        PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin →
        Jr2 (r2_hi, ()) mJoin) →
      wp Γ Q X (kNnzNe r2Raw (Jr2, ())) m4) :
    wp Γ Q X (puFitAfterNormSlice work2nPtr outPtr ps.n aPtr nnz kReg kNnz0 kNnzNe) m3 := by
  unfold puFitAfterNormSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  have hrL3 : rWs3.length = P.n := hOutFull.2.2.1
  have haL3 : aWs3.length = P.n := hOutFull.2.2.2.1
  fsteps_straight; refine head_wp_call
    (vs := (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ())) rfl
    (hDotNorm (work2nPtr, aPtr, ps.n, outPtr + 32#64, outPtr + 40#64, ()) m3 _ X
      ⟨rWs3, aWs3, out0.tmp_lo, out0.tmp_hi, _,
      puMem_split_tmp hm4, fun _ hmR => puMem_view_r_a hmR,
      hPn.symm ▸ hrL3, hPn.symm ▸ haL3,
      Nat.lt_of_le_of_lt (hPn.symm ▸ P.hn.2) (by decide),
      fun ok1 s1 r2Raw m4 hmDot1 hok1 => ?_⟩)
  let out1 : BwenCertOutStruct := { out0 with tmp_lo := s1, tmp_hi := r2Raw }
  have hm41 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out1 R m4 :=
    puMem_join_tmp hmDot1
  clear hmDot1 hm4
  dsimp only; fsteps_straight
  cases ok1
  · refine wp_jnz_f rfl ?_; fsteps_straight
    refine wp_pu_st_out_err hm41 rfl fun _ hm1 => ?_; fsteps_straight
    refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_; fsteps_straight
    exact hRetFalse rWs3 aWs3 out1 3#64 _ hrL3 haL3 hm2
  refine wp_jnz_t rfl ?_; fsteps_straight
  refine wp_pu_ld_out_tmpHi hm41 rfl ?_; fsteps_straight
  obtain ⟨_, _, _, hBothFin, _, hR2Bd⟩ := hok1 rfl
  let rVec : RVec P.n := fun i => f64ValRat (rWs3.getD i.val 0#64)
  have hR2Bd' : ∃ d c_eta, d ≤ P.n ∧ c_eta ≤ (P.n : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat r2Raw - normSq rVec).abs ≤
        (ratPow (1 + u64) d - 1) * normSq rVec + c_eta * eta64 := by
    obtain ⟨d, c, hd, hc, hbd⟩ := hR2Bd
    refine ⟨d, c, hPn ▸ hd, hPn ▸ hc, ?_⟩; rwa [pu_normSq_dim hPn rWs3] at hbd
  have hBothFin' : ∀ i : Fin P.n,
      f64IsFinite (rWs3.getD i.val 0#64) = true ∧ f64IsFinite (aWs3.getD i.val 0#64) = true :=
    fun i => hBothFin ⟨i.val, hPn.symm ▸ i.isLt⟩
  refine wp_join_group (ts := [f64])
    (fun (r2_hi, ()) mJoin =>
      (f64IsFinite r2_hi = true → rangeSum 0 P.n (fun k => ratSq (P.res β k)) ≤ f64ValRat r2_hi) ∧
      ∃ outJ : BwenCertOutStruct,
        PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 outJ R mJoin)
    (fun _ (r2_hi, ()) mJoin ⟨hr2Inv, outJ, hmJ⟩ => hReg r2_hi outJ mJoin hr2Inv hmJ)
    (fun Jr2 hJr2 => ?_)
  fsteps_straight; refine wp_jnz_split (fun hnnz0B => ?_) (fun hnnzNeB => ?_)
  · have hnnz0 : nnz.toNat = 0 := by rw [beq_iff_eq.mp hnnz0B]; rfl
    have hResEqR : ∀ i : Fin P.n, P.res β i = rVec i := fun i =>
      (primalResRowState_zero_eq
        (by have h := primalResRowState_at_full hOutFull i; rwa [hnnz0] at h)
        (hBothFin' i).1 (hBothFin' i).2).1.symm
    exact hNnz0 r2Raw out1 m4 Jr2 hR2Bd' hBothFin' hResEqR hm41 fun r2_hi hr2 =>
      hJr2 (r2_hi, ()) m4 ⟨hr2, out1, hm41⟩
  · have hnnzPos : 1 ≤ nnz.toNat :=
      Nat.pos_of_ne_zero fun h =>
        Bool.false_ne_true (hnnzNeB.symm.trans (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h)))
    exact hNnzNe r2Raw out1 m4 Jr2 hnnzPos hR2Bd' hBothFin' hm41 fun r2_hi outJ mJoin hr2 hmJ =>
      hJr2 (r2_hi, ()) mJoin ⟨hr2, outJ, hmJ⟩

/-! ## 3. Column Vector & 4-Way Unrolled Tier WP Proofs (Zero `fperm%`, Micro-Sliced) -/

private theorem pu_col_tier1_l2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj k0 : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rW0 aW0 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m0 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hk0Le : k0.toNat ≤ P.n - P.n % 8) (hk0Mod8 : k0.toNat % 8 = 0)
    (hCol0 : PrimalResColInnerInv P β j nnz k0.toNat rW0 aW0)
    (hm0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW0 ⋆ array64 aPtr aW0 ⋆ R_in) m0)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier1L2Sub work2nPtr n aPtr xjPtr (Jtail, ())
      ((((bj, bj), (bj, bj)), ((bj, bj), (bj, bj)))) k0) m0 := by
  unfold puColTier1L2Sub; let n8 := P.n - P.n % 8
  have hw : 8 * 2 ^ 3 ≤ 2 ^ 64 := by decide
  have hn8 : (n &&& ~~~7#64).toNat = n8 := by
    dsimp only [n8]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3b => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
    (fun (k, ()) => n8 - k.toNat)
    (fun _ hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨hk0Le, hk0Mod8, rW0, aW0, hCol0, hm0⟩)
    (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
  clear hm0; rcases hinv3b with ⟨hkLe2, hkMod8, rW2, aW2, hCol2, hm3b⟩
  have hrW2L := hCol2.1; have haW2L := hCol2.2.1; fguard => hkLt20 hkGe20
  · have hkLt : k.toNat < n8 := hn8 ▸ hkLt20
    have hk8Le : k.toNat + 8 ≤ n8 := nat_mul_step_le hkMod8 hkLt
    have hk8Pn : k.toNat + 8 ≤ P.n := Nat.le_trans hk8Le (Nat.sub_le _ _)
    have hk8 : (k + 8#64).toNat = k.toNat + 8 := bv64_add_small hk8Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV_0 (d := 3) xjPtr k.toNat (a8 _ k) hm3b (hxjWsL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV_1 (d := 3) work2nPtr k.toNat (a8 _ k) hm3b (hrW2L.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV_1 (d := 3) work2nPtr k.toNat r0 (a8 _ k) hm3b (hrW2L.symm ▸ hk8Pn) hw
      fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 3) aPtr k.toNat (a8 _ k) hmR0 (haW2L.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV_2 (d := 3) aPtr k.toNat a0 (a8 _ k) hmR0 (haW2L.symm ▸ hk8Pn) hw
      fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColInnerInv_stepVec (d := 3) hjLt3 hk8Pn hxjWsL hCol2
      hxjGet hgbj (lane_splatV8 bj) hp0 hr0 ha0
    exact ih3b (k + 8#64, ()) _
      (by dsimp only; rw [hk8]; exact nat_sub_step_lt (by decide : 0 < 8) hkLt)
      ⟨hk8.symm ▸ hk8Le, hk8.symm ▸ nat_add_mod_zero hkMod8, _, _, hk8.symm ▸ hS0, hmA0⟩
  · fsteps_straight; exact hJtail k rW2 aW2 m3b (Nat.le_trans hkLe2 (Nat.sub_le _ _)) hCol2 hm3b

private theorem pu_col_tier1_l1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {kL2 : Val (((f64.pair f64).pair (f64.pair f64)).pair
      ((f64.pair f64).pair (f64.pair f64))) → Val i64 → Expr Val Cont [.bool]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hL2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n - P.n % 8 → k.toNat % 8 = 0 →
      PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      wp Γ Q X (kL2 (((bj, bj), (bj, bj)), ((bj, bj), (bj, bj))) k) m') :
    wp Γ Q X (puColTier1L1Slice work2nPtr n aPtr bj xjPtr kL2) m3 := by
  unfold puColTier1L1Slice; let n16 := P.n - P.n % 16
  have hw : 8 * 2 ^ 3 ≤ 2 ^ 64 := by decide
  have hn16 : (n &&& ~~~15#64).toNat = n16 := by
    dsimp only [n16]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 4 (by decide) n
  fsteps_straight; refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n16 ∧ k.toNat % 16 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n16 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod16, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n16 := hn16 ▸ hkLt0
    have hk16Le : k.toNat + 16 ≤ n16 := nat_mul_step_le hkMod16 hkLt
    have hk16Pn : k.toNat + 16 ≤ P.n := Nat.le_trans hk16Le (Nat.sub_le _ _)
    have hk8Pn : k.toNat + 8 ≤ P.n :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) k.toNat) hk16Pn
    have hk88Pn : k.toNat + 8 + 8 ≤ P.n := (Nat.add_assoc k.toNat 8 8).symm ▸ hk16Pn
    have hk16 : (k + 16#64).toNat = k.toNat + 16 := bv64_add_small hk16Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV_0 (d := 3) xjPtr k.toNat (a8 _ k) hm3a (hxjWsL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV_1 (d := 3) work2nPtr k.toNat (a8 _ k) hm3a (hrWL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV_1 (d := 3) work2nPtr k.toNat r0 (a8 _ k) hm3a (hrWL.symm ▸ hk8Pn) hw
      fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 3) aPtr k.toNat (a8 _ k) hmR0 (haWL.symm ▸ hk8Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV_2 (d := 3) aPtr k.toNat a0 (a8 _ k) hmR0 (haWL.symm ▸ hk8Pn) hw
      fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColInnerInv_stepVec (d := 3) hjLt3 hk8Pn hxjWsL hCol
      hxjGet hgbj (lane_splatV8 bj) hp0 hr0 ha0
    have hr1L := hS0.1; have ha1L := hS0.2.1
    refine wp_ld (ldV_0 (d := 3) xjPtr (k.toNat + 8) (a8o _ k 8) hmA0 (hxjWsL.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldV_1 (d := 3) work2nPtr (k.toNat + 8) (a8o _ k 8) hmA0
      (hr1L.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stV_1 (d := 3) work2nPtr (k.toNat + 8) r1 (a8o _ k 8) hmA0
      (hr1L.symm ▸ hk88Pn) hw fun _ hmR1 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 3) aPtr (k.toNat + 8) (a8o _ k 8) hmR1 (ha1L.symm ▸ hk88Pn) hw) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stV_2 (d := 3) aPtr (k.toNat + 8) a1 (a8o _ k 8) hmR1
      (ha1L.symm ▸ hk88Pn) hw fun _ hmA1 => ?_; fsteps_straight
    have hS1 := primalResColInnerInv_stepVec (d := 3) hjLt3 hk88Pn hxjWsL hS0
      hxjGet hgbj (lane_splatV8 bj) hp1 hr1 ha1
    exact ih3a (k + 16#64, ()) _
      (by dsimp only; rw [hk16]; exact nat_sub_step_lt (by decide : 0 < 16) hkLt)
      ⟨hk16.symm ▸ hk16Le, hk16.symm ▸ nat_add_mod_zero hkMod16, _, _,
        (hk16.trans (Nat.add_assoc k.toNat 8 8).symm).symm ▸ hS1, hmA1⟩
  · exact hL2 k rW aW m3a (Nat.le_trans hkLe (nat_mod_sub_le_half (s := 8)))
      (nat_mod_of_mul2 (s := 8) hkMod16) hCol hm3a

private theorem pu_col_tier2_l2_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj k0 : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rW0 aW0 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m0 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hk0Le : k0.toNat ≤ P.n - P.n % 4) (hk0Mod4 : k0.toNat % 4 = 0)
    (hCol0 : PrimalResColInnerInv P β j nnz k0.toNat rW0 aW0)
    (hm0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW0 ⋆ array64 aPtr aW0 ⋆ R_in) m0)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier2L2Sub work2nPtr n aPtr xjPtr (Jtail, ()) ((bj, bj), (bj, bj)) k0) m0 := by
  unfold puColTier2L2Sub; let n4 := P.n - P.n % 4
  have hw : 8 * 2 ^ 2 ≤ 2 ^ 64 := by decide
  have hn4 : (n &&& ~~~3#64).toNat = n4 := by
    dsimp only [n4]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3b => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3b)
    (fun (k, ()) => n4 - k.toNat)
    (fun _ hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨hk0Le, hk0Mod4, rW0, aW0, hCol0, hm0⟩)
    (fun J3b (k, ()) m3b hinv3b ih3b => ?_)
  clear hm0; rcases hinv3b with ⟨hkLe2, hkMod4, rW2, aW2, hCol2, hm3b⟩
  have hrW2L := hCol2.1; have haW2L := hCol2.2.1; fguard => hkLt20 hkGe20
  · have hkLt : k.toNat < n4 := hn4 ▸ hkLt20
    have hk4Le : k.toNat + 4 ≤ n4 := nat_mul_step_le hkMod4 hkLt
    have hk4Pn : k.toNat + 4 ≤ P.n := Nat.le_trans hk4Le (Nat.sub_le _ _)
    have hk4 : (k + 4#64).toNat = k.toNat + 4 := bv64_add_small hk4Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV_0 (d := 2) xjPtr k.toNat (a8 _ k) hm3b (hxjWsL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV_1 (d := 2) work2nPtr k.toNat (a8 _ k) hm3b (hrW2L.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV_1 (d := 2) work2nPtr k.toNat r0 (a8 _ k) hm3b (hrW2L.symm ▸ hk4Pn) hw
      fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 2) aPtr k.toNat (a8 _ k) hmR0 (haW2L.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV_2 (d := 2) aPtr k.toNat a0 (a8 _ k) hmR0 (haW2L.symm ▸ hk4Pn) hw
      fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColInnerInv_stepVec (d := 2) hjLt3 hk4Pn hxjWsL hCol2
      hxjGet hgbj (lane_splatV4 bj) hp0 hr0 ha0
    exact ih3b (k + 4#64, ()) _
      (by dsimp only; rw [hk4]; exact nat_sub_step_lt (by decide : 0 < 4) hkLt)
      ⟨hk4.symm ▸ hk4Le, hk4.symm ▸ nat_add_mod_zero hkMod4, _, _, hk4.symm ▸ hS0, hmA0⟩
  · fsteps_straight; exact hJtail k rW2 aW2 m3b (Nat.le_trans hkLe2 (Nat.sub_le _ _)) hCol2 hm3b

private theorem pu_col_tier2_l1_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {kL2 : Val ((f64.pair f64).pair (f64.pair f64)) → Val i64 → Expr Val Cont [.bool]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hL2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n - P.n % 4 → k.toNat % 4 = 0 →
      PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      wp Γ Q X (kL2 ((bj, bj), (bj, bj)) k) m') :
    wp Γ Q X (puColTier2L1Slice work2nPtr n aPtr bj xjPtr kL2) m3 := by
  unfold puColTier2L1Slice; let n8 := P.n - P.n % 8
  have hw : 8 * 2 ^ 2 ≤ 2 ^ 64 := by decide
  have hn8 : (n &&& ~~~7#64).toNat = n8 := by
    dsimp only [n8]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 3 (by decide) n
  fsteps_straight; refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n8 ∧ k.toNat % 8 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n8 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod8, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n8 := hn8 ▸ hkLt0
    have hk8Le : k.toNat + 8 ≤ n8 := nat_mul_step_le hkMod8 hkLt
    have hk8Pn : k.toNat + 8 ≤ P.n := Nat.le_trans hk8Le (Nat.sub_le _ _)
    have hk4Pn : k.toNat + 4 ≤ P.n :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) k.toNat) hk8Pn
    have hk44Pn : k.toNat + 4 + 4 ≤ P.n := (Nat.add_assoc k.toNat 4 4).symm ▸ hk8Pn
    have hk8 : (k + 8#64).toNat = k.toNat + 8 := bv64_add_small hk8Pn hPnLt64
    fsteps_straight
    refine wp_ld (ldV_0 (d := 2) xjPtr k.toNat (a8 _ k) hm3a (hxjWsL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldV_1 (d := 2) work2nPtr k.toNat (a8 _ k) hm3a (hrWL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
    refine stV_1 (d := 2) work2nPtr k.toNat r0 (a8 _ k) hm3a (hrWL.symm ▸ hk4Pn) hw
      fun _ hmR0 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 2) aPtr k.toNat (a8 _ k) hmR0 (haWL.symm ▸ hk4Pn) hw) ?_
    fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
    refine stV_2 (d := 2) aPtr k.toNat a0 (a8 _ k) hmR0 (haWL.symm ▸ hk4Pn) hw
      fun _ hmA0 => ?_; fsteps_straight
    have hS0 := primalResColInnerInv_stepVec (d := 2) hjLt3 hk4Pn hxjWsL hCol
      hxjGet hgbj (lane_splatV4 bj) hp0 hr0 ha0
    have hr1L := hS0.1; have ha1L := hS0.2.1
    refine wp_ld (ldV_0 (d := 2) xjPtr (k.toNat + 4) (a8o _ k 4) hmA0 (hxjWsL.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldV_1 (d := 2) work2nPtr (k.toNat + 4) (a8o _ k 4) hmA0
      (hr1L.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
    refine stV_1 (d := 2) work2nPtr (k.toNat + 4) r1 (a8o _ k 4) hmA0
      (hr1L.symm ▸ hk44Pn) hw fun _ hmR1 => ?_; fsteps_straight
    refine wp_ld (ldV_2 (d := 2) aPtr (k.toNat + 4) (a8o _ k 4) hmR1 (ha1L.symm ▸ hk44Pn) hw) ?_
    fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
    refine stV_2 (d := 2) aPtr (k.toNat + 4) a1 (a8o _ k 4) hmR1
      (ha1L.symm ▸ hk44Pn) hw fun _ hmA1 => ?_; fsteps_straight
    have hS1 := primalResColInnerInv_stepVec (d := 2) hjLt3 hk44Pn hxjWsL hS0
      hxjGet hgbj (lane_splatV4 bj) hp1 hr1 ha1
    exact ih3a (k + 8#64, ()) _
      (by dsimp only; rw [hk8]; exact nat_sub_step_lt (by decide : 0 < 8) hkLt)
      ⟨hk8.symm ▸ hk8Le, hk8.symm ▸ nat_add_mod_zero hkMod8, _, _,
        (hk8.trans (Nat.add_assoc k.toNat 4 4).symm).symm ▸ hS1, hmA1⟩
  · exact hL2 k rW aW m3a (Nat.le_trans hkLe (nat_mod_sub_le_half (s := 4)))
      (nat_mod_of_mul2 (s := 4) hkMod8) hCol hm3a

private theorem pu_col_tier3_r_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr k p0 p1 p2 p3 : BitVec 64}
    {P : UnifiedProb} {xjWs rW aW : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3a : Mem 64}
    {kA : Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hPnLt64 : P.n < 2 ^ 64) (hrWL : rW.length = P.n) (hk3 : k.toNat + 3 < P.n)
    (hm3a : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (hCont : ∀ r0 r1 r2 r3 m',
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d (rW[k.toNat]'(hrWL.symm ▸ nat_lt3_0 hk3))) (unpackFloat .d p0)) r0 →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d ((rW.set k.toNat r0)[k.toNat + 1]'
          ((List.length_set ..).symm ▸ hrWL.symm ▸ nat_lt3_1 hk3)))
        (unpackFloat .d p1)) r1 →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d (((rW.set k.toNat r0).set (k.toNat + 1) r1)[k.toNat + 2]'
          ((List.length_set ..).symm ▸ (List.length_set ..).symm ▸
            hrWL.symm ▸ nat_lt3_2 hk3)))
        (unpackFloat .d p2)) r2 →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d ((((rW.set k.toNat r0).set (k.toNat + 1) r1).set
          (k.toNat + 2) r2)[k.toNat + 3]'
          ((List.length_set ..).symm ▸ (List.length_set ..).symm ▸
            (List.length_set ..).symm ▸ hrWL.symm ▸ hk3)))
        (unpackFloat .d p3)) r3 →
      (array64 xjPtr xjWs ⋆
        array64 work2nPtr ((((rW.set k.toNat r0).set (k.toNat + 1) r1).set (k.toNat + 2) r2).set
          (k.toNat + 3) r3) ⋆ array64 aPtr aW ⋆ R_in) m' →
      wp Γ Q X (kA (aPtr + k * 8#64) (aPtr + k * 8#64)) m') :
    wp Γ Q X (puColTier3RSlice work2nPtr aPtr k p0 p1 p2 p3
      (work2nPtr + k * 8#64) (work2nPtr + k * 8#64) kA) m3a := by
  unfold puColTier3RSlice
  have hk0 := nat_lt3_0 hk3; have hk1 := nat_lt3_1 hk3; have hk2 := nat_lt3_2 hk3
  have h164 := Nat.lt_trans hk1 hPnLt64; have h264 := Nat.lt_trans hk2 hPnLt64
  have h364 := Nat.lt_trans hk3 hPnLt64
  refine wp_ld (ldF_1 work2nPtr k.toNat (a8 _ k) hm3a (hrWL.symm ▸ hk0)) ?_
  fsteps_straight; rename_i hr0; revert r hr0; intro r0 hr0
  refine stF_1 work2nPtr k.toNat r0 (a8 _ k) hm3a (hrWL.symm ▸ hk0) fun _ hmr0 => ?_
  fsteps_straight; have hr1L : (rW.set k.toNat r0).length = P.n := by rw [List.length_set, hrWL]
  refine wp_ld (ldF_1 work2nPtr (k.toNat + 1) (a8a _ k 1 h164) hmr0 (hr1L.symm ▸ hk1)) ?_
  fsteps_straight; rename_i hr1; revert r hr1; intro r1 hr1
  refine stF_1 work2nPtr (k.toNat + 1) r1 (a8a _ k 1 h164) hmr0 (hr1L.symm ▸ hk1)
    fun _ hmr1 => ?_; fsteps_straight
  have hr2L : ((rW.set k.toNat r0).set (k.toNat + 1) r1).length = P.n := by
    rw [List.length_set, hr1L]
  refine wp_ld (ldF_1 work2nPtr (k.toNat + 2) (a8a _ k 2 h264) hmr1 (hr2L.symm ▸ hk2)) ?_
  fsteps_straight; rename_i hr2; revert r hr2; intro r2 hr2
  refine stF_1 work2nPtr (k.toNat + 2) r2 (a8a _ k 2 h264) hmr1 (hr2L.symm ▸ hk2)
    fun _ hmr2 => ?_; fsteps_straight
  have hr3L : (((rW.set k.toNat r0).set (k.toNat + 1) r1).set (k.toNat + 2) r2).length = P.n := by
    rw [List.length_set, hr2L]
  refine wp_ld (ldF_1 work2nPtr (k.toNat + 3) (a8a _ k 3 h364) hmr2 (hr3L.symm ▸ hk3)) ?_
  fsteps_straight; rename_i hr3; revert r hr3; intro r3 hr3
  refine stF_1 work2nPtr (k.toNat + 3) r3 (a8a _ k 3 h364) hmr2 (hr3L.symm ▸ hk3)
    fun _ hmr3 => ?_; fsteps_straight
  exact hCont r0 r1 r2 r3 _ hr0 hr1 hr2 hr3 hmr3

private theorem pu_col_tier3_a_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr k p0 p1 p2 p3 : BitVec 64}
    {P : UnifiedProb} {xjWs rW' aW : List (BitVec 64)} {R_in : Mem 64 → Prop} {m' : Mem 64}
    {J3a : Cont [i64]}
    (hPnLt64 : P.n < 2 ^ 64) (haWL : aW.length = P.n) (hk3 : k.toNat + 3 < P.n)
    (hmr3 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW' ⋆ array64 aPtr aW ⋆ R_in) m')
    (hCont : ∀ a0 a1 a2 a3 m'',
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d (aW[k.toNat]'(haWL.symm ▸ nat_lt3_0 hk3)))
        (unpackFloat .d (p0 &&& ivAbsMask))) a0 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d ((aW.set k.toNat a0)[k.toNat + 1]'
          ((List.length_set ..).symm ▸ haWL.symm ▸ nat_lt3_1 hk3)))
        (unpackFloat .d (p1 &&& ivAbsMask))) a1 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d (((aW.set k.toNat a0).set (k.toNat + 1) a1)[k.toNat + 2]'
          ((List.length_set ..).symm ▸ (List.length_set ..).symm ▸
            haWL.symm ▸ nat_lt3_2 hk3)))
        (unpackFloat .d (p2 &&& ivAbsMask))) a2 →
      floatResultRel .d (UnpackedFloat.add .binary64
        (unpackFloat .d ((((aW.set k.toNat a0).set (k.toNat + 1) a1).set
          (k.toNat + 2) a2)[k.toNat + 3]'
          ((List.length_set ..).symm ▸ (List.length_set ..).symm ▸
            (List.length_set ..).symm ▸ haWL.symm ▸ hk3)))
        (unpackFloat .d (p3 &&& ivAbsMask))) a3 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW' ⋆
        array64 aPtr ((((aW.set k.toNat a0).set (k.toNat + 1) a1).set (k.toNat + 2) a2).set
          (k.toNat + 3) a3) ⋆ R_in) m'' →
      J3a (k + 4#64, ()) m'') :
    wp Γ Q X (puColTier3ASub aPtr (J3a, ()) k p0 p1 p2 p3
      (aPtr + k * 8#64) (aPtr + k * 8#64)) m' := by
  unfold puColTier3ASub
  have hk0 := nat_lt3_0 hk3; have hk1 := nat_lt3_1 hk3; have hk2 := nat_lt3_2 hk3
  have h164 := Nat.lt_trans hk1 hPnLt64; have h264 := Nat.lt_trans hk2 hPnLt64
  have h364 := Nat.lt_trans hk3 hPnLt64
  refine wp_ld (ldF_2 aPtr k.toNat (a8 _ k) hmr3 (haWL.symm ▸ hk0)) ?_
  fsteps_straight; rename_i ha0; revert r ha0; intro a0 ha0
  refine stF_2 aPtr k.toNat a0 (a8 _ k) hmr3 (haWL.symm ▸ hk0) fun _ hma0 => ?_
  fsteps_straight; have ha1L : (aW.set k.toNat a0).length = P.n := by rw [List.length_set, haWL]
  refine wp_ld (ldF_2 aPtr (k.toNat + 1) (a8a _ k 1 h164) hma0 (ha1L.symm ▸ hk1)) ?_
  fsteps_straight; rename_i ha1; revert r ha1; intro a1 ha1
  refine stF_2 aPtr (k.toNat + 1) a1 (a8a _ k 1 h164) hma0 (ha1L.symm ▸ hk1)
    fun _ hma1 => ?_; fsteps_straight
  have ha2L : ((aW.set k.toNat a0).set (k.toNat + 1) a1).length = P.n := by
    rw [List.length_set, ha1L]
  refine wp_ld (ldF_2 aPtr (k.toNat + 2) (a8a _ k 2 h264) hma1 (ha2L.symm ▸ hk2)) ?_
  fsteps_straight; rename_i ha2; revert r ha2; intro a2 ha2
  refine stF_2 aPtr (k.toNat + 2) a2 (a8a _ k 2 h264) hma1 (ha2L.symm ▸ hk2)
    fun _ hma2 => ?_; fsteps_straight
  have ha3L : (((aW.set k.toNat a0).set (k.toNat + 1) a1).set (k.toNat + 2) a2).length = P.n := by
    rw [List.length_set, ha2L]
  refine wp_ld (ldF_2 aPtr (k.toNat + 3) (a8a _ k 3 h364) hma2 (ha3L.symm ▸ hk3)) ?_
  fsteps_straight; rename_i ha3; revert r ha3; intro a3 ha3
  refine stF_2 aPtr (k.toNat + 3) a3 (a8a _ k 3 h364) hma2 (ha3L.symm ▸ hk3)
    fun _ hma3 => ?_; fsteps_straight
  exact hCont a0 a1 a2 a3 _ ha0 ha1 ha2 ha3 hma3

private theorem pu_col_tier3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j nnz : Nat}
    {xjWs rWs3 aWs3 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m3 : Mem 64}
    {Jtail : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j < P.p) (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j, hjLt3⟩)
    (hCol0 : PrimalResColInnerInv P β j nnz 0 rWs3 aWs3)
    (hmIn0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3)
    (hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
      k.toNat ≤ P.n → PrimalResColInnerInv P β j nnz k.toNat rW aW →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
      Jtail (k, ()) m') :
    wp Γ Q X (puColTier3HeadSlice work2nPtr n bj xjPtr (Jtail, ())
      (fun J3a k p0 p1 p2 p3 r0A1 r0A2 =>
        puColTier3RSlice work2nPtr aPtr k p0 p1 p2 p3 r0A1 r0A2
          (fun a0A1 a0A2 => puColTier3ASub aPtr J3a k p0 p1 p2 p3 a0A1 a0A2))) m3 := by
  let kR := fun (J3a : Tup Cont [[i64]]) (k : Val i64) (p0 p1 p2 p3 : Val f64)
      (r0A1 r0A2 : Val i64) =>
    puColTier3RSlice work2nPtr aPtr k p0 p1 p2 p3 r0A1 r0A2
      (fun a0A1 a0A2 => puColTier3ASub aPtr J3a k p0 p1 p2 p3 a0A1 a0A2)
  change wp Γ Q X (puColTier3HeadSlice work2nPtr n bj xjPtr (Jtail, ()) kR) m3
  unfold puColTier3HeadSlice; let n4 := P.n - P.n % 4
  have hn4 : (n &&& ~~~3#64).toNat = n4 := by
    dsimp only [n4]; rw [← hPn]; exact bv64_and_not_pow2_sub1_toNat 2 (by decide) n
  fsteps_straight; refine wp_loop_inv_mu (ts := [i64])
    (fun (k, ()) m3a => k.toNat ≤ n4 ∧ k.toNat % 4 = 0 ∧
      ∃ rW aW : List (BitVec 64), PrimalResColInnerInv P β j nnz k.toNat rW aW ∧
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m3a)
    (fun (k, ()) => n4 - k.toNat)
    (fun _ h => by fsteps_straight; exact h _ _ ⟨Nat.zero_le _, rfl, rWs3, aWs3, hCol0, hmIn0⟩)
    (fun J3a (k, ()) m3a hinv3a ih3a => ?_)
  clear hmIn0; rcases hinv3a with ⟨hkLe, hkMod4, rW, aW, hCol, hm3a⟩
  have hrWL := hCol.1; have haWL := hCol.2.1; fguard => hkLt0 hkGe0
  · have hkLt : k.toNat < n4 := hn4 ▸ hkLt0
    obtain ⟨hk4, hk3, hkDec, hk4Le, hk4Mod⟩ := bv64_measure_sub4 hkLt hkMod4 hPnLt64
    have hk0 := nat_lt3_0 hk3; have hk1 := nat_lt3_1 hk3; have hk2 := nat_lt3_2 hk3
    have h164 := Nat.lt_trans hk1 hPnLt64; have h264 := Nat.lt_trans hk2 hPnLt64
    have h364 := Nat.lt_trans hk3 hPnLt64
    fsteps_straight; refine wp_ld (ldF_0 xjPtr k.toNat (a8 _ k) hm3a (hxjWsL.symm ▸ hk0)) ?_
    fsteps_straight; rename_i hp0; revert r hp0; intro p0 hp0
    refine wp_ld (ldF_0 xjPtr (k.toNat + 1) (a8a _ k 1 h164) hm3a (hxjWsL.symm ▸ hk1)) ?_
    fsteps_straight; rename_i hp1; revert r hp1; intro p1 hp1
    refine wp_ld (ldF_0 xjPtr (k.toNat + 2) (a8a _ k 2 h264) hm3a (hxjWsL.symm ▸ hk2)) ?_
    fsteps_straight; rename_i hp2; revert r hp2; intro p2 hp2
    refine wp_ld (ldF_0 xjPtr (k.toNat + 3) (a8a _ k 3 h364) hm3a (hxjWsL.symm ▸ hk3)) ?_
    fsteps_straight; rename_i hp3; revert r hp3; intro p3 hp3
    dsimp only [kR]
    refine pu_col_tier3_r_wp hPnLt64 hrWL hk3 hm3a fun r0 r1 r2 r3 m' hr0 hr1 hr2 hr3 hmr3 => ?_
    refine pu_col_tier3_a_wp hPnLt64 haWL hk3 hmr3 fun a0 a1 a2 a3 m'' ha0 ha1 ha2 ha3 hma3 => ?_
    have hStep4 := primalResColInnerInv_step4_pk hjLt3 hk3 hCol
      (hxjGet k.toNat hk0) (hxjGet (k.toNat + 1) hk1) (hxjGet (k.toNat + 2) hk2)
      (hxjGet (k.toNat + 3) hk3) hgbj hp0 hp1 hp2 hp3
      rfl rfl rfl rfl rfl rfl rfl rfl hr0 hr1 hr2 hr3 ha0 ha1 ha2 ha3
    exact ih3a (k + 4#64, ()) m'' hkDec ⟨hk4Le, hk4Mod, _, _, hk4.symm ▸ hStep4, hma3⟩
  · fsteps_straight; exact hJtail k rW aW m3a (Nat.le_trans hkLe (Nat.sub_le _ _)) hCol hm3a

private theorem pu_col_tail_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {work2nPtr aPtr xjPtr n bj k0 nnz : BitVec 64}
    {P : UnifiedProb} {β : RVec P.p} {j3 : Nat}
    {xjWs rW0 aW0 : List (BitVec 64)} {R_in : Mem 64 → Prop} {m0 : Mem 64}
    {Jcol : Cont [i64]}
    (hPn : n.toNat = P.n) (hPnLt64 : P.n < 2 ^ 64)
    (hjLt3 : j3 < P.p) (hnnzLe3 : nnz.toNat ≤ j3) (hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1)
    (hxjWsL : xjWs.length = P.n)
    (hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
      f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j3, hjLt3⟩)
    (hgbj : f64ValRat bj = β ⟨j3, hjLt3⟩)
    (hk0Le : k0.toNat ≤ P.n) (hCol0 : PrimalResColInnerInv P β j3 nnz.toNat k0.toNat rW0 aW0)
    (hm0 : (array64 xjPtr xjWs ⋆ array64 work2nPtr rW0 ⋆ array64 aPtr aW0 ⋆ R_in) m0)
    (hJcol : ∀ (rWt aWt : List (BitVec 64)) (m' : Mem 64),
      PrimalResOuterInv P β (j3 + 1) (nnz + 1#64).toNat rWt aWt →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m' →
      Jcol (nnz + 1#64, ()) m') :
    wp Γ Q X (puColTailSub work2nPtr n aPtr bj (Jcol, ()) (nnz + 1#64) xjPtr k0) m0 := by
  unfold puColTailSub; fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (kt, ()) m3b => kt.toNat ≤ P.n ∧ ∃ rWt aWt : List (BitVec 64),
      PrimalResColInnerInv P β j3 nnz.toNat kt.toNat rWt aWt ∧
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m3b)
    (fun (kt, ()) => P.n - kt.toNat)
    (fun _ hJ3b => by fsteps_straight; exact hJ3b _ _ ⟨hk0Le, rW0, aW0, hCol0, hm0⟩)
    (fun J3b (kt, ()) m3b hinv3b ih3b => ?_)
  clear hm0; rcases hinv3b with ⟨hktLe, rWt, aWt, hColT, hm3b⟩
  have hrWtL := hColT.1; have haWtL := hColT.2.1; fguard => hktLt0 hktGe0
  · have hktLt : kt.toNat < P.n := hPn ▸ hktLt0
    obtain ⟨hkt1, hkt1Le, hktDec⟩ := bv64_measure_sub1 hktLt hPnLt64
    fsteps_straight
    refine wp_ld (ldF_0 xjPtr kt.toNat (a8 _ kt) hm3b (hxjWsL.symm ▸ hktLt)) ?_
    fsteps_straight; rename_i hpk; revert r hpk; intro pk hpk
    refine wp_ld (ldF_1 work2nPtr kt.toNat (a8 _ kt) hm3b (hrWtL.symm ▸ hktLt)) ?_
    fsteps_straight; rename_i hrk; revert r hrk; intro rk hrk
    refine stF_1 work2nPtr kt.toNat rk (a8 _ kt) hm3b (hrWtL.symm ▸ hktLt)
      fun _ hmr => ?_; fsteps_straight
    refine wp_ld (ldF_2 aPtr kt.toNat (a8 _ kt) hmr (haWtL.symm ▸ hktLt)) ?_
    fsteps_straight; rename_i hak; revert r hak; intro ak hak
    refine stF_2 aPtr kt.toNat ak (a8 _ kt) hmr (haWtL.symm ▸ hktLt)
      fun _ hma => ?_; fsteps_straight
    rw [getElem_eq_getD rWt 0#64 (hrWtL.symm ▸ hktLt) rfl] at hrk
    rw [getElem_eq_getD aWt 0#64 (haWtL.symm ▸ hktLt) rfl] at hak
    have hStep1 := primalResColInnerInv_step1 hjLt3 hktLt hColT
      (hxjGet kt.toNat hktLt) hgbj hpk hrk hak
    exact ih3b (kt + 1#64, ()) _ hktDec ⟨hkt1Le, _, _, hkt1.symm ▸ hStep1, hma⟩
  · fsteps_straight
    have hktEq : kt.toNat = P.n := Nat.le_antisymm hktLe (hPn ▸ hktGe0)
    have hDone := primalResOuterInv_of_col_done hjLt3 hnnzLe3 (hktEq ▸ hColT)
    exact hJcol rWt aWt m3b (hnnz1.symm ▸ hDone) hm3b

/-! ## 4. Parameterized Residual Outer Loop, Init Loop, Box Loop & Top-Level WP -/

private theorem pu_res_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs aWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {kFit : Val i64 → Val i64 → Expr Val Cont [.bool]}
    {kTail : Val f64 → Tup Cont [[i64]] → Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    {kT1 kT2 kT3 : Val f64 → Val i64 → Tup Cont [[i64]] → Expr Val Cont [.bool]}
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hxL : pb.xWs.length = P.n * P.p)
    (hX : ∀ (i : Fin P.n) (j : Fin P.p),
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j)
    (hbetaL : betaWs.length = P.p)
    (hBetaFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hInitAll : PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64)) 0 0 rWs aWs)
    (hml : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml)
    (hTail : ∀ (j3 nnz bj xjPtr k0 : BitVec 64) (xjWs rW0 aW0 : List (BitVec 64))
      (R_in : Mem 64 → Prop) (m0 : Mem 64) (Jcol : Cont [i64]) (hjLt3 : j3.toNat < P.p),
      nnz.toNat ≤ j3.toNat → (nnz + 1#64).toNat = nnz.toNat + 1 →
      ∀ (hxjWsL : xjWs.length = P.n),
      (∀ (idx : Nat) (hi : idx < P.n),
        f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩) →
      f64ValRat bj = f64ValRat (betaWs.getD j3.toNat 0#64) → k0.toNat ≤ P.n →
      PrimalResColInnerInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
        j3.toNat nnz.toNat k0.toNat rW0 aW0 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rW0 ⋆ array64 aPtr aW0 ⋆ R_in) m0 →
      (∀ (rWt aWt : List (BitVec 64)) (m' : Mem 64),
        PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
          (j3.toNat + 1) (nnz + 1#64).toNat rWt aWt →
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_in) m' →
        Jcol (nnz + 1#64, ()) m') →
      wp Γ Q X (kTail bj (Jcol, ()) (nnz + 1#64) xjPtr k0) m0)
    (hT1 : ∀ (j3 nnz bj xjPtr : BitVec 64) (xjWs rWs3 aWs3 : List (BitVec 64))
      (R_in : Mem 64 → Prop) (m3 : Mem 64) (Jtail : Cont [i64])
      (hjLt3 : j3.toNat < P.p) (hxjWsL : xjWs.length = P.n),
      (∀ (idx : Nat) (hi : idx < P.n),
        f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩) →
      f64ValRat bj = f64ValRat (betaWs.getD j3.toNat 0#64) →
      PrimalResColInnerInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
        j3.toNat nnz.toNat 0 rWs3 aWs3 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 →
      (∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
        k.toNat ≤ P.n →
        PrimalResColInnerInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
          j3.toNat nnz.toNat k.toNat rW aW →
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
        Jtail (k, ()) m') →
      wp Γ Q X (kT1 bj xjPtr (Jtail, ())) m3)
    (hT2 : ∀ (j3 nnz bj xjPtr : BitVec 64) (xjWs rWs3 aWs3 : List (BitVec 64))
      (R_in : Mem 64 → Prop) (m3 : Mem 64) (Jtail : Cont [i64])
      (hjLt3 : j3.toNat < P.p) (hxjWsL : xjWs.length = P.n),
      (∀ (idx : Nat) (hi : idx < P.n),
        f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩) →
      f64ValRat bj = f64ValRat (betaWs.getD j3.toNat 0#64) →
      PrimalResColInnerInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
        j3.toNat nnz.toNat 0 rWs3 aWs3 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 →
      (∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
        k.toNat ≤ P.n →
        PrimalResColInnerInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
          j3.toNat nnz.toNat k.toNat rW aW →
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
        Jtail (k, ()) m') →
      wp Γ Q X (kT2 bj xjPtr (Jtail, ())) m3)
    (hT3 : ∀ (j3 nnz bj xjPtr : BitVec 64) (xjWs rWs3 aWs3 : List (BitVec 64))
      (R_in : Mem 64 → Prop) (m3 : Mem 64) (Jtail : Cont [i64])
      (hjLt3 : j3.toNat < P.p) (hxjWsL : xjWs.length = P.n),
      (∀ (idx : Nat) (hi : idx < P.n),
        f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩) →
      f64ValRat bj = f64ValRat (betaWs.getD j3.toNat 0#64) →
      PrimalResColInnerInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
        j3.toNat nnz.toNat 0 rWs3 aWs3 →
      (array64 xjPtr xjWs ⋆ array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 →
      (∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
        k.toNat ≤ P.n →
        PrimalResColInnerInv P (fun j => f64ValRat (betaWs.getD j.val 0#64))
          j3.toNat nnz.toNat k.toNat rW aW →
        (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
        Jtail (k, ()) m') →
      wp Γ Q X (kT3 bj xjPtr (Jtail, ())) m3)
    (hFit : ∀ (j3 nnz : BitVec 64) (rWs3 aWs3 : List (BitVec 64)) (m3 : Mem 64),
      j3.toNat = P.p →
      PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64)) P.p nnz.toNat rWs3 aWs3 →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 →
      wp Γ Q X (kFit j3 nnz) m3) :
    wp Γ Q X (puResSlice probPtr betaPtr ps.n ps.p kFit kTail kT1 kT2 kT3) ml := by
  unfold puResSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let pHdr := PuProbHdr probPtr ps
  let R_l3 := PuResRest outPtr ps pb out0 R
  have hmL3 : (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ R_l3) ml := puMem_split_res hml
  clear hml
  refine wp_loop_inv_mu (ts := [i64, i64])
    (fun (j3, nnz, ()) m3 => ∃ rWs3 aWs3 : List (BitVec 64),
      PrimalResOuterInv P β j3.toNat nnz.toNat rWs3 aWs3 ∧
      (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_l3) m3)
    (fun (j3, _, ()) => P.p - j3.toNat)
    (fun _ hJ3 => by fsteps_straight; exact hJ3 _ _ ⟨rWs, aWs, hInitAll, hmL3⟩)
    (fun J3 (j3, nnz, ()) m3 hinv3 ih3 => ?_)
  clear hmL3; rcases hinv3 with ⟨rWs3, aWs3, hOut3, hm3⟩
  have hjLe3 := hOut3.1; have hnnzLe3 := hOut3.2.1
  fguard => hjLt30 hjGe30
  · have hjLt3 : j3.toNat < P.p := hPp ▸ hjLt30
    have hjBeta : j3.toNat < betaWs.length := hbetaL.symm ▸ hjLt3
    fsteps_straight; refine wp_ld (ldF betaPtr j3.toNat (a8 _ j3) (sep6_to3 hm3) hjBeta) ?_
    fsteps_straight; apply wp_unroll_group; intro Jcol hJcol
    have hJcolOk : ∀ (nnz' : BitVec 64) (rWs' aWs' : List (BitVec 64)) (m' : Mem 64),
        PrimalResOuterInv P β (j3.toNat + 1) nnz'.toNat rWs' aWs' →
        (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
          array64 work2nPtr rWs' ⋆ array64 aPtr aWs' ⋆ R_l3) m' → Jcol (nnz', ()) m' := by
      intro nnz' rWs' aWs' m' hOutNext hmNext
      apply hJcol (nnz', ()) m'; fsteps_straight
      have hj1 : (j3 + 1#64).toNat = j3.toNat + 1 := bv64_add1_max hjLt3 P.hp.2
      exact ih3 (j3 + 1#64, nnz', ()) m' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt3)
        ⟨rWs', aWs', hj1.symm ▸ hOutNext, hmNext⟩
    clear hJcol; fguard => _ hbjEq0
    · fsteps_straight
      have hLdX : loadVal m3 i64 (probPtr + 24#64) = some ps.pX :=
        loadVal_array64 (i := 3) (by dsimp only [List.length]; decide) (sep6_to1 hm3)
      refine wp_ld hLdX ?_; fsteps_straight
      have hnnz1 : (nnz + 1#64).toNat = nnz.toNat + 1 :=
        bv64_add1_max (Nat.lt_of_le_of_lt hnnzLe3 hjLt3) P.hp.2
      let xjOff : Nat := j3.toNat * P.n
      have hxjMul : (j3 * ps.n).toNat = xjOff := by
        rw [BitVec.toNat_mul, hPn]
        have h1 := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hjLt3) P.hp.2) P.hn.2
        exact Nat.mod_eq_of_lt
          (Nat.lt_of_le_of_lt h1 (by decide : bwenMaxDim * bwenMaxDim < 2 ^ 64))
      have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) = ps.pX + (j3 * ps.n) * 8#64 :=
        (addr_mul8 ps.pX (j3 * ps.n) xjOff hxjMul).symm
      have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
        dsimp only [xjOff]
        have h1 : (j3.toNat + 1) * P.n ≤ P.p * P.n := Nat.mul_le_mul_right P.n hjLt3
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; exact hxL.symm ▸ h1
      obtain ⟨xjWs, hxjWsDef⟩ : ∃ xjWs : List (BitVec 64),
          xjWs = (pb.xWs.drop xjOff).take P.n := ⟨_, rfl⟩
      have hxjWsL : xjWs.length = P.n := by
        rw [hxjWsDef, List.length_take, List.length_drop,
          Nat.min_eq_left (Nat.le_sub_of_add_le' hxjBound)]
      obtain ⟨Rxj, hRxjDef⟩ : ∃ Rxj : Mem 64 → Prop,
          Rxj = (array64 ps.pX (pb.xWs.take xjOff) ⋆
            array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
              (pb.xWs.drop (xjOff + P.n))) := ⟨_, rfl⟩
      have hSliceEq : array64 ps.pX pb.xWs =
          (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆ Rxj) := by
        rw [hxjWsDef, hRxjDef, array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
      obtain ⟨R_in, hRinDef⟩ : ∃ R_in : Mem 64 → Prop,
          R_in = (pHdr ⋆ Rxj ⋆ array64 betaPtr betaWs ⋆ R_l3) := ⟨_, rfl⟩
      have hmIn0 : (array64 (ps.pX + (j3 * ps.n) * 8#64) xjWs ⋆
          array64 work2nPtr rWs3 ⋆ array64 aPtr aWs3 ⋆ R_in) m3 := by
        rw [hRinDef]; exact puRes_slice_enter hSliceEq hm3
      clear hm3 hLdX
      generalize hxjPtrDef : ps.pX + (j3 * ps.n) * 8#64 = xjPtr at hSliceEq hmIn0 ⊢
      have hxjGet : ∀ (idx : Nat) (hi : idx < P.n),
          f64ValRat (xjWs[idx]'(hxjWsL.symm ▸ hi)) = P.X ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩ :=
        fun idx hi => by
        have hget : xjWs[idx]'(hxjWsL.symm ▸ hi) = pb.xWs.getD (xjOff + idx) 0#64 := by
          simp only [hxjWsDef, List.getElem_take, List.getElem_drop]
          exact getElem_eq_getD pb.xWs 0#64
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi xjOff) hxjBound) rfl
        rw [hget]; exact hX ⟨idx, hi⟩ ⟨j3.toNat, hjLt3⟩
      have hgbj : f64ValRat (betaWs[j3.toNat]'hjBeta) = β ⟨j3.toNat, hjLt3⟩ := by
        rw [getElem_eq_getD betaWs 0#64 hjBeta rfl]
      apply wp_unroll_group; intro Jtail hJtail0
      have hJtail : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
          k.toNat ≤ P.n → PrimalResColInnerInv P β j3.toNat nnz.toNat k.toNat rW aW →
          (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
          Jtail (k, ()) m' := by
        intro k0 rW0 aW0 m0 hk0Le hCol0 hm0
        apply hJtail0 (k0, ()) m0
        exact hTail j3 nnz (betaWs[j3.toNat]'hjBeta) xjPtr k0 xjWs rW0 aW0 R_in m0 Jcol hjLt3
          hnnzLe3 hnnz1 hxjWsL (fun idx hi => hxjGet idx hi) hgbj hk0Le hCol0 hm0
          fun rWt aWt m3b hDone hm3b => by
            have hmBack : (pHdr ⋆ array64 ps.pX pb.xWs ⋆ array64 betaPtr betaWs ⋆
                array64 work2nPtr rWt ⋆ array64 aPtr aWt ⋆ R_l3) m3b := by
              rw [hRinDef] at hm3b; exact puRes_slice_exit hSliceEq hm3b
            exact hJcolOk (nnz + 1#64) rWt aWt m3b hDone hmBack
      clear hJtail0
      fguard => _ _
      · exact hT1 j3 nnz _ xjPtr xjWs rWs3 aWs3 R_in m3 Jtail hjLt3 hxjWsL hxjGet hgbj
          (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail
      · fsteps_straight; apply wp_unroll_group; intro Jt2 hJt2
        have hJtail2 : ∀ (k : BitVec 64) (rW aW : List (BitVec 64)) (m' : Mem 64),
            k.toNat ≤ P.n → PrimalResColInnerInv P β j3.toNat nnz.toNat k.toNat rW aW →
            (array64 xjPtr xjWs ⋆ array64 work2nPtr rW ⋆ array64 aPtr aW ⋆ R_in) m' →
            Jt2 (k, ()) m' := fun k0 rW0 aW0 m0 hk0 hCol0 hm0 =>
          hJt2 (k0, ()) m0 <| by fsteps_straight; exact hJtail k0 rW0 aW0 m0 hk0 hCol0 hm0
        clear hJt2; fguard => _ _
        · exact hT2 j3 nnz _ xjPtr xjWs rWs3 aWs3 R_in m3 Jt2 hjLt3 hxjWsL hxjGet hgbj
            (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail2
        · exact hT3 j3 nnz _ xjPtr xjWs rWs3 aWs3 R_in m3 Jt2 hjLt3 hxjWsL hxjGet hgbj
            (primalResColInnerInv_of_outer hOut3) hmIn0 hJtail2
    · fsteps_straight
      have hbjF := hBetaFin ⟨j3.toNat, hjLt3⟩
      have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
      have hbj0 : β ⟨j3.toNat, hjLt3⟩ = 0 := by
        by_cases h0 : β ⟨j3.toNat, hjLt3⟩ = 0; · exact h0
        · exfalso; have h1 := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
          rw [hgb] at hbjEq0; exact Bool.false_ne_true (hbjEq0.symm.trans h1)
      exact hJcolOk nnz rWs3 aWs3 m3 (primalResOuterInv_step_zero hjLt3 hOut3 hbj0) hm3
  · fsteps_straight
    have hj3Eq : j3.toNat = P.p := Nat.le_antisymm hjLe3 (hPp ▸ hjGe30)
    have hOutFull : PrimalResOuterInv P β P.p nnz.toNat rWs3 aWs3 := hj3Eq ▸ hOut3
    have hm4 : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs3 aWs3 out0 R m3 :=
      puMem_join_res hm3
    exact hFit j3 nnz rWs3 aWs3 m3 hj3Eq hOutFull hm4

private theorem pu_init_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr aPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs rWs0 aWs0 : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    {kRes : Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hPn : ps.n.toNat = P.n) (hyL : pb.yWs.length = P.n)
    (hY : ∀ i : Fin P.n, f64ValRat (pb.yWs.getD i.val 0#64) = P.y i)
    (hrWs0L : rWs0.length = P.n) (haWs0L : aWs0.length = P.n)
    (hmUnf : PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs0 aWs0 out0 R mem)
    (hRes : ∀ (rWs aWs : List (BitVec 64)) (ml : Mem 64),
      PrimalResOuterInv P (fun j => f64ValRat (betaWs.getD j.val 0#64)) 0 0 rWs aWs →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs out0 R ml →
      wp Γ Q X (kRes ps.n ps.p aPtr) ml) :
    wp Γ Q X (puInitSlice probPtr work2nPtr kRes ps.n ps.p aPtr) mem := by
  unfold puInitSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let pHdr := PuProbHdr probPtr ps
  let R_l2 := PuInitRest betaPtr outPtr ps pb betaWs out0 R
  have hmL2 : (array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs0 ⋆ array64 aPtr aWs0 ⋆
      (pHdr ⋆ R_l2)) mem := puMem_split_init hmUnf
  clear hmUnf
  fsteps_straight
  refine wp_loop_inv_mu (ts := [i64])
    (fun (i, ()) ml => i.toNat ≤ P.n ∧ ∃ rWs aWs : List (BitVec 64),
      rWs.length = P.n ∧ aWs.length = P.n ∧
      (array64 ps.pY pb.yWs ⋆ array64 work2nPtr rWs ⋆ array64 aPtr aWs ⋆ (pHdr ⋆ R_l2)) ml ∧
      ∀ k : Fin P.n, k.val < i.toNat →
        rWs.getD k.val 0#64 = pb.yWs.getD k.val 0#64 ∧
        aWs.getD k.val 0#64 = (pb.yWs.getD k.val 0#64) &&& ivAbsMask)
    (fun (i, ()) => P.n - i.toNat)
    (fun _ hJ2 => by
      fsteps_straight; exact hJ2 _ _ ⟨Nat.zero_le _, rWs0, aWs0, hrWs0L, haWs0L, hmL2,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun J2 (i, ()) ml hinv2 ih2 => ?_)
  clear hmL2; rcases hinv2 with ⟨hiLe, rWs, aWs, hrL, haL, hml, hinit⟩; fguard => hiLt0 hiGe0
  · have hiLt : i.toNat < P.n := hPn ▸ hiLt0
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_max hiLt P.hn.2
    fsteps_straight
    have hLdY : loadVal ml i64 (probPtr + 32#64) = some ps.pY :=
      loadVal_array64 (i := 4) (by dsimp only [List.length]; decide) (sep4_to4 hml)
    refine wp_ld hLdY ?_; fsteps_straight
    refine wp_ld (ldF_0 ps.pY i.toNat (a8 _ i) hml (hyL.symm ▸ hiLt)) ?_; fsteps_straight
    refine stF_1 work2nPtr i.toNat (pb.yWs[i.toNat]'(hyL.symm ▸ hiLt)) (a8 _ i) hml
      (hrL.symm ▸ hiLt) fun _ hmr => ?_; fsteps_straight
    refine stF_2 aPtr i.toNat ((pb.yWs[i.toNat]'(hyL.symm ▸ hiLt)) &&& ivAbsMask) (a8 _ i)
      hmr (haL.symm ▸ hiLt) fun _ hma => ?_; fsteps_straight
    refine ih2 (i + 1#64, ()) _ (by dsimp only; rw [hi1]; exact nat_sub_succ_lt hiLt)
      ⟨hi1.symm ▸ hiLt, _, _, by rw [List.length_set, hrL], by rw [List.length_set, haL],
       hma, fun k hk => ?_⟩
    rw [hi1] at hk
    by_cases hki : k.val = i.toNat
    · rw [hki, getD_set_self rWs i.toNat _ 0#64 (hrL.symm ▸ hiLt),
        getD_set_self aWs i.toNat _ 0#64 (haL.symm ▸ hiLt),
        getElem_eq_getD pb.yWs 0#64 (hyL.symm ▸ hiLt) rfl]
      exact ⟨rfl, rfl⟩
    · rw [getD_set_ne rWs i.toNat k.val _ 0#64 hki, getD_set_ne aWs i.toNat k.val _ 0#64 hki]
      exact hinit k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hki)
  · fsteps_straight
    have hiEq : i.toNat = P.n := Nat.le_antisymm hiLe (hPn ▸ hiGe0)
    have hInitAll : PrimalResOuterInv P β 0 0 rWs aWs :=
      primalResOuterInv_of_init hrL haL hY (fun k => hinit k (hiEq.symm ▸ k.isLt))
    exact hRes rWs aWs ml hInitAll (puMem_join_init hml)

private theorem pu_box_slice_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr betaPtr work2nPtr outPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb}
    {betaWs w2nWs : List (BitVec 64)} {out0 : BwenCertOutStruct}
    {R : Mem 64 → Prop} {mem : Mem 64}
    {kInit : Val i64 → Val i64 → Val i64 → Expr Val Cont [.bool]}
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p)
    (hloL : pb.loWs.length = P.p) (hhiL : pb.hiWs.length = P.p)
    (hLo : ∀ j : Fin P.p, decodeLoBound (pb.loWs.getD j.val 0#64) = some (P.lo j))
    (hHi : ∀ j : Fin P.p, decodeHiBound (pb.hiWs.getD j.val 0#64) = some (P.hi j))
    (hbetaL : betaWs.length = P.p) (hw2nL : w2nWs.length = 2 * P.n)
    (hm : (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
      array64 work2nPtr w2nWs ⋆ BwenCertOutMem outPtr out0 ⋆ R) mem)
    (hQ : ∀ (ok : Bool) (w2nWs' : List (BitVec 64)) (out' : BwenCertOutStruct) (m' : Mem 64),
      w2nWs'.length = 2 * P.n →
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆
        array64 work2nPtr w2nWs' ⋆ BwenCertOutMem outPtr out' ⋆ R) m' →
      (ok = true →
        f64IsFinite out'.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        (let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
         P.BoxFeas β ∧ ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧
           P.unifiedObj β sβ ≤ f64ValRat out'.P_hi)) →
      Q (ok, ()) m')
    (hInit : ∀ (aPtr : BitVec 64) (rWs0 aWs0 : List (BitVec 64)),
      rWs0.length = P.n → aWs0.length = P.n →
      (∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true) →
      P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs0 aWs0 out0 R mem →
      (∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
        (errC : BitVec 64) (m' : Mem 64),
        rWs.length = P.n → aWs.length = P.n →
        PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
          { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m') →
      (∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
        (pHi : BitVec 64) (m' : Mem 64),
        rWs.length = P.n → aWs.length = P.n →
        PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
          { outS with P_hi := pHi } R m' →
        (f64IsFinite pHi = true ∧
          (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
          P.BoxFeas (fun j => f64ValRat (betaWs.getD j.val 0#64)) ∧
          ∃ sβ : Fin P.effNg → Rat,
            P.NormBounds (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ∧
            P.unifiedObj (fun j => f64ValRat (betaWs.getD j.val 0#64)) sβ ≤ f64ValRat pHi) →
        Q (true, ()) m') →
      wp Γ Q X (kInit ps.n ps.p aPtr) mem) :
    wp Γ Q X (puBoxSlice probPtr betaPtr work2nPtr outPtr kInit) mem := by
  unfold puBoxSlice
  let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
  let rWs0 : List (BitVec 64) := w2nWs.take P.n; let aWs0 : List (BitVec 64) := w2nWs.drop P.n
  have hnLeW2 : P.n ≤ w2nWs.length := hw2nL.symm ▸ Nat.le_mul_of_pos_left P.n (by decide : 0 < 2)
  have hrWs0L : rWs0.length = P.n := List.length_take_of_le hnLeW2
  have haWs0L : aWs0.length = P.n := by
    dsimp only [aWs0]; rw [List.length_drop, hw2nL, Nat.two_mul, Nat.add_sub_cancel]
  have hmUnf0 : PuMem probPtr betaPtr work2nPtr (work2nPtr + ps.n * 8#64) outPtr ps pb
      betaWs rWs0 aWs0 out0 R mem := puMem_of_probMem hPn hnLeW2 hm
  clear hm
  obtain ⟨⟨_, hmProb⟩, ⟨_, hmBeta⟩, ⟨_, hmLo⟩, ⟨_, hmHi⟩⟩ := puMem_beta_lo_hi hmUnf0
  have hLdN : loadVal mem i64 probPtr = some ps.n := by
    simpa [BitVec.add_zero] using
      loadVal_array64 (i := 0) (by dsimp only [List.length]; decide) hmProb
  have hLdP : loadVal mem i64 (probPtr + 8#64) = some ps.p :=
    loadVal_array64 (i := 1) (by dsimp only [List.length]; decide) hmProb
  have hLdLo : loadVal mem i64 (probPtr + 64#64) = some ps.pLo :=
    loadVal_array64 (i := 8) (by dsimp only [List.length]; decide) hmProb
  have hLdHi : loadVal mem i64 (probPtr + 72#64) = some ps.pHi :=
    loadVal_array64 (i := 9) (by dsimp only [List.length]; decide) hmProb
  clear hmProb
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight; refine wp_ld hLdP ?_; fsteps_straight
  generalize haPtrDef : work2nPtr + ps.n * 8#64 = aPtr at hmUnf0 ⊢
  have haPtrEq : work2nPtr + BitVec.ofNat 64 (8 * P.n) = aPtr :=
    (addr_mul8 work2nPtr ps.n P.n hPn).symm.trans haPtrDef
  have hmUnf := hmUnf0; clear hmUnf0
  have hRetFalse : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (errC : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := ivPInfBits, errCode := errC } R m' → Q (false, ()) m' := by
    intro rWs aWs outS errC m' hrL haL hm'
    exact hQ false (rWs ++ aWs) { outS with P_hi := ivPInfBits, errCode := errC } m'
      (by rw [List.length_append, hrL, haL, Nat.two_mul])
      (probMem_of_puMem hrL haPtrEq hm') (fun h => nomatch h)
  have hRetTrue : ∀ (rWs aWs : List (BitVec 64)) (outS : BwenCertOutStruct)
      (pHi : BitVec 64) (m' : Mem 64),
      rWs.length = P.n → aWs.length = P.n →
      PuMem probPtr betaPtr work2nPtr aPtr outPtr ps pb betaWs rWs aWs
        { outS with P_hi := pHi } R m' →
      (f64IsFinite pHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
        P.BoxFeas β ∧
        ∃ sβ : Fin P.effNg → Rat, P.NormBounds β sβ ∧ P.unifiedObj β sβ ≤ f64ValRat pHi) →
      Q (true, ()) m' := by
    intro rWs aWs outS pHi m' hrL haL hm' hres
    exact hQ true (rWs ++ aWs) { outS with P_hi := pHi } m'
      (by rw [List.length_append, hrL, haL, Nat.two_mul])
      (probMem_of_puMem hrL haPtrEq hm') (fun _ => hres)
  refine wp_loop_inv_same (ts := [i64])
    (fun (j, ()) => j.toNat ≤ P.p ∧
      ∀ c : Fin P.p, c.val < j.toNat →
        f64IsFinite (betaWs.getD c.val 0#64) = true ∧ loSat (P.lo c) (β c) ∧ hiSat (P.hi c) (β c))
    (fun (j, ()) => P.p - j.toNat)
    (fun _ hJb => by
      fsteps_straight; exact hJb _ ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun Jb (j, ()) hinvB ihB => ?_)
  rcases hinvB with ⟨hjLe, hfeas⟩; fguard => hjLt0 hjGe0
  · have hjLt : j.toNat < P.p := hPp ▸ hjLt0
    have hjBeta : j.toNat < betaWs.length := hbetaL.symm ▸ hjLt
    have hjLo : j.toNat < pb.loWs.length := hloL.symm ▸ hjLt
    have hjHi : j.toNat < pb.hiWs.length := hhiL.symm ▸ hjLt
    fsteps_straight; refine wp_ld (ldF betaPtr j.toNat (a8 _ j) hmBeta hjBeta) ?_
    fsteps_straight; apply wp_unroll_group; intro Jret hJret
    have hRetJ : Jret () mem := hJret () mem <| by
      fsteps_straight; refine wp_pu_st_out_err hmUnf rfl fun _ hm1 => ?_
      fsteps_straight; refine wp_pu_st_out_phi hm1 rfl fun _ hm2 => ?_
      fsteps_straight; exact hRetFalse rWs0 aWs0 out0 2#64 _ hrWs0L haWs0L hm2
    clear hJret; fsteps_straight
    fguard => hbfF _; rotate_left 1; · fsteps_straight; exact hRetJ
    fsteps_straight; refine wp_ld hLdLo ?_; fsteps_straight
    refine wp_ld (ldF ps.pLo j.toNat (a8 _ j) hmLo hjLo) ?_
    fguard => hloLe _; rotate_left 1; · fsteps_straight; exact hRetJ
    fsteps_straight; refine wp_ld hLdHi ?_; fsteps_straight
    refine wp_ld (ldF ps.pHi j.toNat (a8 _ j) hmHi hjHi) ?_
    fguard => hhiLe _; rotate_left 1; · fsteps_straight; exact hRetJ
    clear hRetJ; fsteps_straight
    have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_max hjLt P.hp.2
    refine ihB (j + 1#64, ()) (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
      ⟨hj1.symm ▸ hjLt, fun c hc => ?_⟩
    rw [hj1] at hc
    by_cases hcj : c.val = j.toNat
    · have hcEq : c = ⟨j.toNat, hjLt⟩ := Fin.ext hcj; subst hcEq
      have hgb := getElem_eq_getD betaWs 0#64 hjBeta rfl
      have hglo := getElem_eq_getD pb.loWs 0#64 hjLo rfl
      have hghi := getElem_eq_getD pb.hiWs 0#64 hjHi rfl
      have hbf : f64IsFinite (betaWs.getD j.toNat 0#64) = true :=
        hgb ▸ (f64IsFinite_iff_expMask _).mpr hbfF
      have hlo : loSat (P.lo ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) :=
        loSat_of_fcmp_le (hLo ⟨j.toNat, hjLt⟩) hbf (by rwa [← hglo, ← hgb])
      have hhi : hiSat (P.hi ⟨j.toNat, hjLt⟩) (β ⟨j.toNat, hjLt⟩) :=
        hiSat_of_fcmp_le (hHi ⟨j.toNat, hjLt⟩) hbf (by rwa [← hghi, ← hgb])
      exact ⟨hbf, hlo, hhi⟩
    · exact hfeas c (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) hcj)
  · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGe0)
    exact hInit aPtr rWs0 aWs0 hrWs0L haWs0L
      (fun c => (hfeas c (hjEq.symm ▸ c.isLt)).1)
      (fun c => (hfeas c (hjEq.symm ▸ c.isLt)).2) hmUnf hRetFalse hRetTrue

/-- `bwen_primal_upper` satisfies `bwenPrimalUpperSpec` with zero `sorry`. -/
public theorem bwen_primal_upper_wp (Γ : Env)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubLo : Γ.Has "f64_sub_lo" f64SubLoSpec)
    (hMulHi : Γ.Has "f64_mul_hi" f64MulHiSpec)
    (hDivHi : Γ.Has "f64_div_hi" f64DivHiSpec)
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hDotNorm : Γ.Has "iv_dot_and_norm_f64" ivDotAndNormF64Spec) :
    ∀ xs m Q X, bwenPrimalUpperSpec xs m Q X →
      Func.wp Γ bwen_primal_upper_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, work2nPtr, outPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, w2nWs, out0, R, hm, hVal, hbetaL, hw2nL, hQ⟩
  obtain ⟨hPn, hPp, hxL, hyL, hloL, hhiL, hX, hY, hLo, hHi⟩ := pu_val_extract hVal
  have hPnLt64 : P.n < 2 ^ 64 := nat_dim_lt_pow64 P.hn.2
  change wp Γ Q X (puBoxSlice probPtr betaPtr work2nPtr outPtr (fun n p aPtr =>
    puInitSlice probPtr work2nPtr
      (fun n' p' aPtr' => puResSlice probPtr betaPtr n' p'
        (fun j3 nnz => puFitNormSlice outPtr n' (fun nf etaN inv1mcHi =>
          puFitAfterNormSlice work2nPtr outPtr n' aPtr' nnz
            (fun r2 => puRegSub probPtr betaPtr outPtr j3 r2)
            (fun r2Raw Jr2 => puFitNnz0Sub work2nPtr n' etaN inv1mcHi r2Raw Jr2)
            (fun r2Raw Jr2 => puFitNnzNePreSlice outPtr n' aPtr' nnz etaN inv1mcHi r2Raw
              (fun r2Base coeffHi etaTermHi =>
                puFitNnzNeTailSub outPtr nf etaN inv1mcHi Jr2 r2Base coeffHi etaTermHi))))
        (fun bj Jcol nnz1 xjPtr k0 => puColTailSub work2nPtr n' aPtr' bj Jcol nnz1 xjPtr k0)
        (fun bj xjPtr Jtail => puColTier1L1Slice work2nPtr n' aPtr' bj xjPtr
          (fun vbj k0 => puColTier1L2Sub work2nPtr n' aPtr' xjPtr Jtail vbj k0))
        (fun bj xjPtr Jtail => puColTier2L1Slice work2nPtr n' aPtr' bj xjPtr
          (fun vbj k0 => puColTier2L2Sub work2nPtr n' aPtr' xjPtr Jtail vbj k0))
        (fun bj xjPtr Jtail => puColTier3HeadSlice work2nPtr n' bj xjPtr Jtail
          (fun J3a k p0 p1 p2 p3 r0A1 r0A2 =>
            puColTier3RSlice work2nPtr aPtr' k p0 p1 p2 p3 r0A1 r0A2
              (fun a0A1 a0A2 => puColTier3ASub aPtr' J3a k p0 p1 p2 p3 a0A1 a0A2))))
      n p aPtr)) mem
  refine pu_box_slice_wp hPn hPp hloL hhiL hLo hHi hbetaL hw2nL hm hQ
    fun aPtr rWs0 aWs0 hrWs0L haWs0L hBetaFin hBoxFeas hmUnf hRetFalse hRetTrue => ?_
  refine pu_init_slice_wp hPn hyL hY hrWs0L haWs0L hmUnf fun rWs aWs ml hInitAll hml => ?_
  refine pu_res_slice_wp hPn hPp hxL hX hbetaL hBetaFin hInitAll hml ?_ ?_ ?_ ?_ ?_
  · intro j3 nnz bj xjPtr k0 xjWs rW0 aW0 R_in m0 Jcol hjLt3 hnnzLe3 hnnz1 hxjWsL hxjGet hgbj
      hk0Le hCol0 hm0 hJcol
    exact pu_col_tail_wp hPn hPnLt64 hjLt3 hnnzLe3 hnnz1 hxjWsL
      (fun idx hi => hxjGet idx hi) hgbj hk0Le hCol0 hm0 hJcol
  · intro j3 nnz bj xjPtr xjWs rWs3 aWs3 R_in m3 Jtail hjLt3 hxjWsL hxjGet hgbj hCol0 hmIn0 hJtail
    exact pu_col_tier1_l1_wp hPn hPnLt64 hjLt3 hxjWsL hxjGet hgbj hCol0 hmIn0
      fun k rW aW m' hkLe hkMod hCol hm' =>
        pu_col_tier1_l2_wp hPn hPnLt64 hjLt3 hxjWsL hxjGet hgbj hkLe hkMod hCol hm' hJtail
  · intro j3 nnz bj xjPtr xjWs rWs3 aWs3 R_in m3 Jtail hjLt3 hxjWsL hxjGet hgbj hCol0 hmIn0 hJtail
    exact pu_col_tier2_l1_wp hPn hPnLt64 hjLt3 hxjWsL hxjGet hgbj hCol0 hmIn0
      fun k rW aW m' hkLe hkMod hCol hm' =>
        pu_col_tier2_l2_wp hPn hPnLt64 hjLt3 hxjWsL hxjGet hgbj hkLe hkMod hCol hm' hJtail
  · intro j3 nnz bj xjPtr xjWs rWs3 aWs3 R_in m3 Jtail hjLt3 hxjWsL hxjGet hgbj hCol0 hmIn0 hJtail
    exact pu_col_tier3_wp hPn hPnLt64 hjLt3 hxjWsL hxjGet hgbj hCol0 hmIn0 hJtail
  · intro j3 nnz rWs3 aWs3 m3 hj3Eq hOutFull hm4
    have hrL3 : rWs3.length = P.n := hOutFull.2.2.1
    have haL3 : aWs3.length = P.n := hOutFull.2.2.2.1
    have hnnzLeP : nnz.toNat ≤ P.p := hOutFull.2.1
    have hnnzMax : nnz.toNat + 1 < 2 ^ 51 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hnnzLeP P.hp.2) 1) (by decide)
    refine pu_fit_norm_wp hSubLo hMulHi hDivHi hPn hrL3 haL3 hm4 hRetFalse
      fun nf etaN inv1mcHi hnfEq hNormCtx => ?_
    refine pu_fit_after_norm_wp hDotNorm hPn hOutFull hm4 hRetFalse ?_ ?_ ?_
    · intro r2_hi outJ mJoin hr2Inv hmJ
      exact pu_reg_wp hAddHi hMulHi hSqrtHi hVal hbetaL hrL3 haL3 hBetaFin hBoxFeas hr2Inv hmJ
        (fun rWs aWs errC m' hr ha hm => hRetFalse rWs aWs outJ errC m' hr ha hm)
        (fun rWs aWs pHi m' hr ha hm hres => hRetTrue rWs aWs outJ pHi m' hr ha hm hres)
    · intro r2Raw out1 m4 Jr2 hR2Bd' hBothFin' hResEqR hm41 hJr2
      exact pu_fit_nnz0_wp hAddHi hMulHi hPn hPnLt64 hrL3 hNormCtx hR2Bd' hBothFin' hResEqR
        hm41 hJr2
    · intro r2Raw out1 m4 Jr2 hnnzPos hR2Bd' hBothFin' hm41 hJr2
      refine pu_fit_nnz_ne_pre_wp hAddHi hSubLo hMulHi hDivHi hDotNorm hPn hnnzLeP hrL3 haL3
        hm41 hRetFalse fun sumR r2Base coeffHi etaTermHi a2Raw out2 m5 hsumR hr2Base hCoeffs
          hA2Bd' hLdTmpHi hm5 => ?_
      exact pu_fit_nnz_ne_tail_wp hAddHi hMulHi hSqrtHi hnfEq hnnzPos hnnzMax hOutFull
        hNormCtx hCoeffs hR2Bd' hA2Bd' hBothFin' hr2Base hsumR hLdTmpHi
        fun r2_hi hr2 => hJr2 r2_hi out2 m5 hr2 hm5

#assert_std3 primalResRowState_init
#assert_std3 primalResRowState_step
#assert_std3 primalResRowState_zero_eq
#assert_std3 primalResRowState_rump_upper
#assert_std3 primalResRowState_rump_lower
#assert_std3 primalResColInnerInv_step1
#assert_std3 primalResColInnerInv_step4
#assert_std3 bwen_primal_upper_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Checker.PrimalUpper
