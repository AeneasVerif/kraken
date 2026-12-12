/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmCore
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsDfsHelpers
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# FrameCalc WP Proof for `qqbar_sturm_isolate_dfs` (Fn 11) Loop Body Phases
(`Proofs/QqbarRootsDfsBody.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 11: `qqbar_sturm_isolate_dfs` (`qqbarSturmIsolateDfsSpec`)

Proves total termination via `wp_loop_group` with an exact Sturm variation + halving-steps
measure, strictly ascending disjoint IVT isolating intervals, unique real roots, refined
`AcbAt` enclosures, completeness over all real roots via `sturm_roots_complete`, and complete
arena/scratch frame reclamation.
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
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarRootsDeps
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section


/-! ## Factored DFS Loop Phases (1–6) -/

@[expose] def dfsTriesCheckExpr {rs : List Ty}
    (poolPtr sturmPtr scnt rwPtr rw4 rw5 rw6 rw7 err vmlT vmrT tr sl sr : BitVec 64)
    (J16 : Cont [i64, i64, i64, i64, i64]) (J18 : Cont [i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64, i64, i64]]) (fun _Js_2 => Blocks.cons (fun p_14 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul" (Arg.var poolPtr,
    Arg.var rw4, Arg.var rw4, Arg.var rw7, ()) fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_15.fst, Arg.imm 0, ()) } fun p_16 =>
    Expr.jnz (Arg.var p_16.fst)
    (Expr.jump J16 (Arg.imm 1, Arg.var p_14.snd.fst, Arg.var p_14.snd.snd.fst,
    Arg.var p_14.snd.snd.snd.fst, Arg.var tr, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tr, Arg.imm 1,
      ()) } fun p =>
    Expr.jump J18 (Arg.var p_14.snd.fst, Arg.var p_14.snd.snd.fst, Arg.var p.fst,
    ()))) Blocks.nil) fun Js_2 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_14 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var sl,
      Arg.var p_14.fst, ()) } fun p_15 => Expr.jnz (Arg.var p_15.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var sr,
      Arg.var p_16.fst, ()) } fun p_17 =>
    Expr.jnz (Arg.var p_17.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_sturm_var" (Arg.var poolPtr, Arg.var rwPtr, Arg.var sturmPtr,
    Arg.var scnt, Arg.var rw5, ()) fun p_18 =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_sturm_var" (Arg.var poolPtr, Arg.var rwPtr, Arg.var sturmPtr,
    Arg.var scnt, Arg.var rw6, ()) fun p_19 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_18.fst, Arg.imm 18446744073709551615, ()) } fun p_20 =>
    Expr.jnz (Arg.var p_20.fst)
    (Expr.jump J16 (Arg.imm 1, Arg.var p_18.fst, Arg.var p_19.fst, Arg.imm 0, Arg.var tr,
    ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_19.fst, Arg.imm 18446744073709551615, ()) } fun p_21 =>
    Expr.jnz (Arg.var p_21.fst)
    (Expr.jump J16 (Arg.imm 1, Arg.var p_18.fst, Arg.var p_19.fst, Arg.imm 0, Arg.var tr,
    ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
      args := (Arg.var p_18.fst, Arg.var p_19.fst, ()) } fun p_22 =>
    Expr.jnz (Arg.var p_22.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p_18.fst, Arg.var p_19.fst,
      ()) } fun p_23 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_23.fst, Arg.imm 1, ()) } fun p_24 =>
    Expr.jnz (Arg.var p_24.fst)
    (Expr.jump J16 (Arg.var err, Arg.var p_18.fst, Arg.var p_19.fst, Arg.imm 1, Arg.var tr,
    ()))
    (Expr.jump Js_2.fst (Arg.var err, Arg.var p_18.fst, Arg.var p_19.fst, Arg.imm 0,
    ())))
    (Expr.jump Js_2.fst (Arg.var err, Arg.var p_18.fst, Arg.var p_19.fst, Arg.imm 0,
    ())))))
    (Expr.jump Js_2.fst (Arg.var err, Arg.var vmlT, Arg.var vmrT, Arg.imm 0, ())))
    (Expr.jump Js_2.fst (Arg.var err, Arg.var vmlT, Arg.var vmrT, Arg.imm 0, ()))

private def DfsTriesFailMem (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
    tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr found : BitVec 64)
    (scrCap deg stCap : Nat) (ar ar2 : ArenaState) (S : List FmpzPoly)
    (dSturm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (rest : List DfsItem) (ivals : List (Rat × Rat)) (encs : List AcbVal)
    (wsV : List (BitVec 64)) (stX : PoolState) (mX : Mem 64) : Prop :=
  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
    (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
   QqbarIsoIntervalArrayAt stX tmpIvPtr ivals ⋆
   QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
   AcbArrayAt stX tmpEncPtr encs ⋆
   AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
   QqbarIsoIntervalArrayAt stX ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
   QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
   array64 vStPtr wsV ⋆
   BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
   BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
   BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
   MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX

private def DfsTriesStepMem (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
    tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr found : BitVec 64)
    (scrCap deg stCap : Nat) (ar ar2 : ArenaState) (S : List FmpzPoly)
    (dSturm : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (rest : List DfsItem) (top : DfsItem) (ivals : List (Rat × Rat)) (encs : List AcbVal)
    (wsV : List (BitVec 64)) (del : Rat) (stX : PoolState) (mX : Mem 64) : Prop :=
  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
    (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
   QqbarIsoIntervalArrayAt stX tmpIvPtr ivals ⋆
   QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
   AcbArrayAt stX tmpEncPtr encs ⋆
   AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
   QqbarIsoIntervalArrayAt stX ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
   QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
   array64 vStPtr wsV ⋆
   BigRat.Slot rwPtr ⋆ BigRat.AtRat stX (rwPtr + 16#64) top.lo ⋆
   BigRat.AtRat stX (rwPtr + 32#64) top.hi ⋆
   BigRat.AtRat stX (rwPtr + 48#64) ((top.lo + top.hi) / 2) ⋆
   BigRat.AtRat stX (rwPtr + 64#64) del ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
   BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.AtRat stX (rwPtr + 112#64) (1 / 2) ⋆
   MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX

set_option maxHeartbeats 600000 in
private theorem dfs_tries_check_wp {rs : List Ty} {Γ : Env}
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr rwPtr scnt found err vmlT vmrT tr sl sr : BitVec 64}
    {scrCap deg stCap : Nat} {st stSr : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {S : List FmpzPoly} {B : Int} {del : Rat}
    {rest : List DfsItem} {top : DfsItem} {ivals : List (Rat × Rat)}
    {encs : List AcbVal} {wsV : List (BitVec 64)}
    {dSturm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mSr : Mem 64}
    {Q : Post rs} {X : XPost}
    {J16 : Cont [i64, i64, i64, i64, i64]} {J18 : Cont [i64, i64, i64]}
    (_hPge2 : 2 ≤ P.length) (_hPlenLt : P.length < 2 ^ 54) (_hPnorm : zPolyIsNormal P)
    (_hPne : P ≠ []) (_hSimp : ZPolySimpleRoots P)
    (hSturm : IsSturmChain S P) (hSlenLt : S.length < 2 ^ 54) (hscntEq : scnt.toNat = S.length)
    (_hdegEq : deg = P.length - 1) (_hstCapEq : stCap = 2 * deg + 8)
    (hTopWf : DfsItemWf P S B top) (_hRestLen : rest.length < stCap)
    (_hfLe : found.toNat ≤ deg) (_hivL : ivals.length = found.toNat) (_henL : encs.length =
      found.toNat)
    (_hwsLen : wsV.length = 2 * stCap)
    (_hMidZero : evalZPoly P ((top.lo + top.hi) / 2) = 0)
    (htr64 : tr.toNat < 64) (hdelPos : 0 < del) (hdelLe : del ≤ (top.hi - top.lo) / 4)
    (herrZ : err = 0#64)
    (hslEq : sl = BitVec.ofInt 64 (zPolySgnRat P ((top.lo + top.hi) / 2 - del)))
    (hsrEq : sr = BitVec.ofInt 64 (zPolySgnRat P ((top.lo + top.hi) / 2 + del)))
    (hwfSr : stSr.Wf) (hExt0Sr : st.Extends stSr)
    (hSr9 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stSr ar2
      (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
      QqbarIsoIntervalArrayAt stSr tmpIvPtr ivals ⋆
      QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
      AcbArrayAt stSr tmpEncPtr encs ⋆
      AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      QqbarIsoIntervalArrayAt stSr ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
      array64 vStPtr wsV ⋆
      BigRat.Slot rwPtr ⋆ BigRat.AtRat stSr (rwPtr + 16#64) top.lo ⋆
      BigRat.AtRat stSr (rwPtr + 32#64) top.hi ⋆
      BigRat.AtRat stSr (rwPtr + 48#64) ((top.lo + top.hi) / 2) ⋆
      BigRat.AtRat stSr (rwPtr + 64#64) del ⋆
      BigRat.AtRat stSr (rwPtr + 80#64) ((top.lo + top.hi) / 2 - del) ⋆
      BigRat.AtRat stSr (rwPtr + 96#64) ((top.lo + top.hi) / 2 + del) ⋆
      BigRat.AtRat stSr (rwPtr + 112#64) (1 / 2) ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stSr sturmPtr S) dSturm ⋆ R) mSr)
    (hFailTr : ∀ (stX : PoolState) (mX : Mem 64) (eT v1 v2 bT : BitVec 64),
      stX.Wf → st.Extends stX → (eT ≠ 0#64 ∨ bT = 0#64) → (bT = 0#64 ∨ bT = 1#64) →
      DfsTriesFailMem ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
        ivStPtr vStPtr rwPtr found scrCap deg stCap ar ar2 S dSturm R rest ivals encs wsV
        stX mX →
      J16 (eT, v1, v2, bT, tr, ()) mX)
    (hJ16_5 : ∀ eT v1 v2 bT tT mT,
      DfsTriesExitInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
        tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr found
        scrCap deg stCap st ar ar2 P S dSturm R rest top ivals encs wsV
        (eT, v1, v2, bT, tT, ()) mT → J16 (eT, v1, v2, bT, tT, ()) mT)
    (hBackTr : ∀ v1' v2' tr' mN, 64 - tr'.toNat < 64 - tr.toNat →
      (∃ (stTr : PoolState) (del' : Rat),
        tr'.toNat ≤ 64 ∧ stTr.Wf ∧ st.Extends stTr ∧
        0 < del' ∧ del' ≤ (top.hi - top.lo) / 4 ∧
        DfsTriesStepMem ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
          ivStPtr vStPtr rwPtr found scrCap deg stCap ar ar2 S dSturm R rest top ivals encs wsV
          del' stTr mN) →
      J18 (v1', v2', tr', ()) mN) :
    wp Γ Q X (dfsTriesCheckExpr poolPtr sturmPtr scnt rwPtr
      (rwPtr + 64#64) (rwPtr + 80#64) (rwPtr + 96#64) (rwPtr + 112#64)
      err vmlT vmrT tr sl sr J16 J18) mSr := by
  let mid : Rat := (top.lo + top.hi) / 2
  have hS0 : S[0]? = some P := hSturm.2.1
  unfold dfsTriesCheckExpr
  refine wp_join_vars4 (fun _ v1C v2C brkC mC =>
    ∃ stC : PoolState, stC.Wf ∧ st.Extends stC ∧ (brkC = 0#64 ∨ brkC = 1#64) ∧
      DfsTriesStepMem ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
        ivStPtr vStPtr rwPtr found scrCap deg stCap ar ar2 S dSturm R rest top ivals encs wsV
        del stC mC) ?_ ?_
  · rintro _ _ v1C v2C brkC mC ⟨stC, hwfC, hExt0C, hbrkC, hmC⟩
    dsimp only [DfsTriesStepMem] at hmC
    refine dfs_br_bin_inplaceL_call hBrMul hwfC (by framecalc using hmC)
      (fun rcH stH mH _ hwfH hExtCH => ⟨?_, ?_⟩)
    · rintro rfl hmH
      have hExt0H := PoolState.Extends.trans hExt0C hExtCH
      have hH1 := sep_mono (P' := QqbarIsoIntervalArrayAt stH tmpIvPtr ivals)
        (fun _ h => QqbarIsoIntervalArrayAt.mono hExtCH h)
        (by framecalc using hmH : (QqbarIsoIntervalArrayAt stC tmpIvPtr ivals ⋆ _) mH)
      have hH2 := sep_mono (P' := AcbArrayAt stH tmpEncPtr encs)
        (fun _ h => AcbArrayAt.mono hExtCH h)
        (by framecalc using hH1 : (AcbArrayAt stC tmpEncPtr encs ⋆ _) mH)
      have hH3 :=
        sep_mono (P' := QqbarIsoIntervalArrayAt stH ivStPtr (rest.map fun e => (e.lo,
        e.hi)))
        (fun _ h => QqbarIsoIntervalArrayAt.mono hExtCH h)
        (by
          framecalc using hH2 : (QqbarIsoIntervalArrayAt stC ivStPtr (rest.map fun e =>
          (e.lo, e.hi)) ⋆ _) mH)
      have hH4 := sep_mono (P' := BigRat.AtRat stH (rwPtr + 16#64) top.lo)
        (fun _ h => BigRat.AtRat.mono hExtCH h)
        (by framecalc using hH3 : (BigRat.AtRat stC (rwPtr + 16#64) top.lo ⋆ _) mH)
      have hH5 := sep_mono (P' := BigRat.AtRat stH (rwPtr + 32#64) top.hi)
        (fun _ h => BigRat.AtRat.mono hExtCH h)
        (by framecalc using hH4 : (BigRat.AtRat stC (rwPtr + 32#64) top.hi ⋆ _) mH)
      have hH6 := sep_mono (P' := BigRat.AtRat stH (rwPtr + 48#64) mid)
        (fun _ h => BigRat.AtRat.mono hExtCH h)
        (by framecalc using hH5 : (BigRat.AtRat stC (rwPtr + 48#64) mid ⋆ _) mH)
      have hH7 := sep_mono (P' := WithDom (FmpzPolyArrayAt stH sturmPtr S) dSturm)
        (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtCH ha, hb⟩)
        (by
          framecalc using hH6 : (WithDom (FmpzPolyArrayAt stC sturmPtr S) dSturm ⋆
          _) mH)
      fbranch hh0 hh1
      · exact absurd hh0 (by decide)
      · have htr1 : (tr + 1#64).toNat = tr.toNat + 1 := q_bv64_add1_toNat (by omega)
        wp_unfold
        exact hBackTr v1C v2C (tr + 1#64) mH (by rw [htr1]; omega)
          ⟨stH, del * (1 / 2), by rw [htr1]; omega, hwfH, hExt0H,
           by grind, by grind, by unfold DfsTriesStepMem; framecalc using hH7⟩
    · rintro rfl hmH
      have hExt0H := PoolState.Extends.trans hExt0C hExtCH
      have hH1 := sep_mono (P' := QqbarIsoIntervalArrayAt stH tmpIvPtr ivals)
        (fun _ h => QqbarIsoIntervalArrayAt.mono hExtCH h)
        (by framecalc using hmH : (QqbarIsoIntervalArrayAt stC tmpIvPtr ivals ⋆ _) mH)
      have hH2 := sep_mono (P' := AcbArrayAt stH tmpEncPtr encs)
        (fun _ h => AcbArrayAt.mono hExtCH h)
        (by framecalc using hH1 : (AcbArrayAt stC tmpEncPtr encs ⋆ _) mH)
      have hH3 :=
        sep_mono (P' := QqbarIsoIntervalArrayAt stH ivStPtr (rest.map fun e => (e.lo,
        e.hi)))
        (fun _ h => QqbarIsoIntervalArrayAt.mono hExtCH h)
        (by
          framecalc using hH2 : (QqbarIsoIntervalArrayAt stC ivStPtr (rest.map fun e =>
          (e.lo, e.hi)) ⋆ _) mH)
      have hH4 := sep_mono (P' := WithDom (FmpzPolyArrayAt stH sturmPtr S) dSturm)
        (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtCH ha, hb⟩)
        (by
          framecalc using hH3 : (WithDom (FmpzPolyArrayAt stC sturmPtr S) dSturm ⋆
          _) mH)
      have a1 :=
        sep_mono (P := BigRat.AtRat stC (rwPtr + 16#64) top.lo) (P' :=
        BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using hH4 : (BigRat.AtRat stC (rwPtr + 16#64) top.lo ⋆ _) mH)
      have a2 :=
        sep_mono (P := BigRat.AtRat stC (rwPtr + 32#64) top.hi) (P' :=
        BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using a1 : (BigRat.AtRat stC (rwPtr + 32#64) top.hi ⋆ _) mH)
      have a3 :=
        sep_mono (P := BigRat.AtRat stC (rwPtr + 48#64) mid) (P' :=
        BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using a2 : (BigRat.AtRat stC (rwPtr + 48#64) mid ⋆ _) mH)
      have a4 :=
        sep_mono (P := BigRat.AtRat stH (rwPtr + 112#64) (1 / 2)) (P' :=
        BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using a3 : (BigRat.AtRat stH (rwPtr + 112#64) (1 / 2) ⋆ _) mH)
      fbranch hh0 hh1
      · exact hFailTr stH mH 1#64 v1C v2C brkC hwfH hExt0H (Or.inl (by
          decide)) hbrkC (by unfold DfsTriesFailMem; framecalc using a4)
      · exact absurd rfl hh1
  · intro _ hJ22
    have hDropMlMr : ∀ (stX : PoolState) (mX : Mem 64),
        (BigRat.AtRat stX (rwPtr + 80#64) (mid - del) ⋆
          BigRat.AtRat stX (rwPtr + 96#64) (mid + del) ⋆
         (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
           (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
          QqbarIsoIntervalArrayAt stX tmpIvPtr ivals ⋆
          QqbarIsoIntervalSlotsAt (tmpIvPtr +
            BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
          AcbArrayAt stX tmpEncPtr encs ⋆
          AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg -
            found.toNat) ⋆
          QqbarIsoIntervalArrayAt stX ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
          QqbarIsoIntervalSlotsAt (ivStPtr +
            BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
          array64 vStPtr wsV ⋆
          BigRat.Slot rwPtr ⋆ BigRat.AtRat stX (rwPtr + 16#64) top.lo ⋆
          BigRat.AtRat stX (rwPtr + 32#64) top.hi ⋆
            BigRat.AtRat stX (rwPtr + 48#64) mid ⋆
          BigRat.AtRat stX (rwPtr + 64#64) del ⋆
            BigRat.AtRat stX (rwPtr + 112#64) (1 / 2) ⋆
          MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R)) mX →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
          (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
         QqbarIsoIntervalArrayAt stX tmpIvPtr ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
           found.toNat) ⋆
         AcbArrayAt stX tmpEncPtr encs ⋆
         AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg -
           found.toNat) ⋆
         QqbarIsoIntervalArrayAt stX ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
         QqbarIsoIntervalSlotsAt (ivStPtr +
           BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
         array64 vStPtr wsV ⋆
         BigRat.Slot rwPtr ⋆ BigRat.AtRat stX (rwPtr + 16#64) top.lo ⋆
         BigRat.AtRat stX (rwPtr + 32#64) top.hi ⋆
           BigRat.AtRat stX (rwPtr + 48#64) mid ⋆
         BigRat.AtRat stX (rwPtr + 64#64) del ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
         BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.AtRat stX (rwPtr + 112#64) (1 / 2) ⋆
         MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX :=
           fun stX mX h => by
      have a1 :=
        sep_mono (P := BigRat.AtRat stX (rwPtr + 80#64) (mid - del)) (P' :=
        BigRat.Slot (rwPtr + 80#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using h : (BigRat.AtRat stX (rwPtr + 80#64) (mid - del) ⋆ _) mX)
      have a2 :=
        sep_mono (P := BigRat.AtRat stX (rwPtr + 96#64) (mid + del)) (P' :=
        BigRat.Slot (rwPtr + 96#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using a1 : (BigRat.AtRat stX (rwPtr + 96#64) (mid + del) ⋆ _) mX)
      framecalc using a2
    fbranch hslNz hslZ
    · fbranch hsrNz hsrZ
      · have hMlNe : evalZPoly P (mid - del) ≠ 0 := fun h0 => by
          dsimp only [mid] at h0
          rw [hslEq] at hslNz; unfold zPolySgnRat at hslNz; simp [h0] at hslNz
        have hMrNe : evalZPoly P (mid + del) ≠ 0 := fun h0 => by
          dsimp only [mid] at h0
          rw [hsrEq] at hsrNz; unfold zPolySgnRat at hsrNz; simp [h0] at hsrNz
        refine dfs_sturm_var_ctx_call hSturmVar hwfSr hscntEq hSlenLt (by
          framecalc using hSr9)
          (fun vml' stVl mVl hwfVl hExtSrVl hvmlRes hmVl => ?_)
        have hExt0Vl := PoolState.Extends.trans hExt0Sr hExtSrVl
        have hVl1 :=
          sep_mono (P' := QqbarIsoIntervalArrayAt stVl tmpIvPtr ivals) (fun _ h =>
          QqbarIsoIntervalArrayAt.mono hExtSrVl h) (by
          framecalc using hmVl : (QqbarIsoIntervalArrayAt stSr tmpIvPtr ivals ⋆ _) mVl)
        have hVl2 :=
          sep_mono (P' := AcbArrayAt stVl tmpEncPtr encs) (fun _ h =>
          AcbArrayAt.mono hExtSrVl h) (by
          framecalc using hVl1 : (AcbArrayAt stSr tmpEncPtr encs ⋆ _) mVl)
        have hVl3 :=
          sep_mono (P' :=
          QqbarIsoIntervalArrayAt stVl ivStPtr (rest.map fun e => (e.lo,
          e.hi))) (fun _ h => QqbarIsoIntervalArrayAt.mono hExtSrVl h) (by
          framecalc using hVl2 :
          (QqbarIsoIntervalArrayAt stSr ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
          _) mVl)
        have hVl4 :=
          sep_mono (P' := BigRat.AtRat stVl (rwPtr + 16#64) top.lo) (fun _ h =>
          BigRat.AtRat.mono hExtSrVl h) (by
          framecalc using hVl3 : (BigRat.AtRat stSr (rwPtr + 16#64) top.lo ⋆ _) mVl)
        have hVl5 :=
          sep_mono (P' := BigRat.AtRat stVl (rwPtr + 32#64) top.hi) (fun _ h =>
          BigRat.AtRat.mono hExtSrVl h) (by
          framecalc using hVl4 : (BigRat.AtRat stSr (rwPtr + 32#64) top.hi ⋆ _) mVl)
        have hVl6 :=
          sep_mono (P' := BigRat.AtRat stVl (rwPtr + 48#64) mid) (fun _ h =>
          BigRat.AtRat.mono hExtSrVl h) (by
          framecalc using hVl5 : (BigRat.AtRat stSr (rwPtr + 48#64) mid ⋆ _) mVl)
        have hVl7 :=
          sep_mono (P' := BigRat.AtRat stVl (rwPtr + 64#64) del) (fun _ h =>
          BigRat.AtRat.mono hExtSrVl h) (by
          framecalc using hVl6 : (BigRat.AtRat stSr (rwPtr + 64#64) del ⋆ _) mVl)
        have hVl8 :=
          sep_mono (P' := BigRat.AtRat stVl (rwPtr + 96#64) (mid + del)) (fun _ h =>
          BigRat.AtRat.mono hExtSrVl h) (by
          framecalc using hVl7 : (BigRat.AtRat stSr (rwPtr + 96#64) (mid + del) ⋆
          _) mVl)
        have hVl9 :=
          sep_mono (P' := BigRat.AtRat stVl (rwPtr + 112#64) (1 / 2)) (fun _ h =>
          BigRat.AtRat.mono hExtSrVl h) (by
          framecalc using hVl8 : (BigRat.AtRat stSr (rwPtr + 112#64) (1 / 2) ⋆ _) mVl)
        refine dfs_sturm_var_ctx_call hSturmVar hwfVl hscntEq hSlenLt (by
          framecalc using hVl9)
          (fun vmr' stVr mVr hwfVr hExtVlVr hvmrRes hmVr => ?_)
        have hExt0Vr := PoolState.Extends.trans hExt0Vl hExtVlVr
        have hVr1 :=
          sep_mono (P' := QqbarIsoIntervalArrayAt stVr tmpIvPtr ivals) (fun _ h =>
          QqbarIsoIntervalArrayAt.mono hExtVlVr h) (by
          framecalc using hmVr : (QqbarIsoIntervalArrayAt stVl tmpIvPtr ivals ⋆ _) mVr)
        have hVr2 :=
          sep_mono (P' := AcbArrayAt stVr tmpEncPtr encs) (fun _ h =>
          AcbArrayAt.mono hExtVlVr h) (by
          framecalc using hVr1 : (AcbArrayAt stVl tmpEncPtr encs ⋆ _) mVr)
        have hVr3 :=
          sep_mono (P' :=
          QqbarIsoIntervalArrayAt stVr ivStPtr (rest.map fun e => (e.lo,
          e.hi))) (fun _ h => QqbarIsoIntervalArrayAt.mono hExtVlVr h) (by
          framecalc using hVr2 :
          (QqbarIsoIntervalArrayAt stVl ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
          _) mVr)
        have hVr4 :=
          sep_mono (P' := BigRat.AtRat stVr (rwPtr + 16#64) top.lo) (fun _ h =>
          BigRat.AtRat.mono hExtVlVr h) (by
          framecalc using hVr3 : (BigRat.AtRat stVl (rwPtr + 16#64) top.lo ⋆ _) mVr)
        have hVr5 :=
          sep_mono (P' := BigRat.AtRat stVr (rwPtr + 32#64) top.hi) (fun _ h =>
          BigRat.AtRat.mono hExtVlVr h) (by
          framecalc using hVr4 : (BigRat.AtRat stVl (rwPtr + 32#64) top.hi ⋆ _) mVr)
        have hVr6 :=
          sep_mono (P' := BigRat.AtRat stVr (rwPtr + 48#64) mid) (fun _ h =>
          BigRat.AtRat.mono hExtVlVr h) (by
          framecalc using hVr5 : (BigRat.AtRat stVl (rwPtr + 48#64) mid ⋆ _) mVr)
        have hVr7 :=
          sep_mono (P' := BigRat.AtRat stVr (rwPtr + 64#64) del) (fun _ h =>
          BigRat.AtRat.mono hExtVlVr h) (by
          framecalc using hVr6 : (BigRat.AtRat stVl (rwPtr + 64#64) del ⋆ _) mVr)
        have hVr8 :=
          sep_mono (P' := BigRat.AtRat stVr (rwPtr + 80#64) (mid - del)) (fun _ h =>
          BigRat.AtRat.mono hExtVlVr h) (by
          framecalc using hVr7 : (BigRat.AtRat stVl (rwPtr + 80#64) (mid - del) ⋆
          _) mVr)
        have hVr9 :=
          sep_mono (P' := BigRat.AtRat stVr (rwPtr + 112#64) (1 / 2)) (fun _ h =>
          BigRat.AtRat.mono hExtVlVr h) (by
          framecalc using hVr8 : (BigRat.AtRat stVl (rwPtr + 112#64) (1 / 2) ⋆ _) mVr)
        have hColSr : ∀ (stX : PoolState) (mX : Mem 64),
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
              (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
             QqbarIsoIntervalArrayAt stX tmpIvPtr ivals ⋆
             QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat))
               (deg - found.toNat) ⋆
             AcbArrayAt stX tmpEncPtr encs ⋆
             AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
             QqbarIsoIntervalArrayAt stX ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
             QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length))
               (stCap - rest.length) ⋆
             array64 vStPtr wsV ⋆
             BigRat.Slot rwPtr ⋆ BigRat.AtRat stX (rwPtr + 16#64) top.lo ⋆
             BigRat.AtRat stX (rwPtr + 32#64) top.hi ⋆ BigRat.AtRat stX (rwPtr + 48#64) mid ⋆
             BigRat.AtRat stX (rwPtr + 64#64) del ⋆ BigRat.AtRat stX (rwPtr + 80#64) (mid - del) ⋆
             BigRat.AtRat stX (rwPtr + 96#64) (mid + del) ⋆
               BigRat.AtRat stX (rwPtr + 112#64) (1 / 2) ⋆
             MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX →
            DfsTriesFailMem ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr
              sturmPtr ivStPtr vStPtr rwPtr found scrCap deg stCap ar ar2 S dSturm R rest ivals
              encs wsV stX mX := fun stX mX hmX => by
          have a1 := sep_mono (P := BigRat.AtRat stX (rwPtr + 16#64) top.lo)
            (P' := BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x)
            (by framecalc using hmX : (BigRat.AtRat stX (rwPtr + 16#64) top.lo ⋆ _) mX)
          have a2 := sep_mono (P := BigRat.AtRat stX (rwPtr + 32#64) top.hi)
            (P' := BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x)
            (by framecalc using a1 : (BigRat.AtRat stX (rwPtr + 32#64) top.hi ⋆ _) mX)
          have a3 := sep_mono (P := BigRat.AtRat stX (rwPtr + 48#64) mid)
            (P' := BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x)
            (by framecalc using a2 : (BigRat.AtRat stX (rwPtr + 48#64) mid ⋆ _) mX)
          have a4 := sep_mono (P := BigRat.AtRat stX (rwPtr + 64#64) del)
            (P' := BigRat.Slot (rwPtr + 64#64)) (fun _ x => q_bigRatAtRat_to_slot x)
            (by framecalc using a3 : (BigRat.AtRat stX (rwPtr + 64#64) del ⋆ _) mX)
          have a5 := sep_mono (P := BigRat.AtRat stX (rwPtr + 80#64) (mid - del))
            (P' := BigRat.Slot (rwPtr + 80#64)) (fun _ x => q_bigRatAtRat_to_slot x)
            (by framecalc using a4 : (BigRat.AtRat stX (rwPtr + 80#64) (mid - del) ⋆ _) mX)
          have a6 := sep_mono (P := BigRat.AtRat stX (rwPtr + 96#64) (mid + del))
            (P' := BigRat.Slot (rwPtr + 96#64)) (fun _ x => q_bigRatAtRat_to_slot x)
            (by framecalc using a5 : (BigRat.AtRat stX (rwPtr + 96#64) (mid + del) ⋆ _) mX)
          have a7 := sep_mono (P := BigRat.AtRat stX (rwPtr + 112#64) (1 / 2))
            (P' := BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x)
            (by framecalc using a6 : (BigRat.AtRat stX (rwPtr + 112#64) (1 / 2) ⋆ _) mX)
          unfold DfsTriesFailMem; framecalc using a7
        fbranch hvmlErr hvmlOk
        · exact hFailTr stVr mVr 1#64 vml' vmr' 0#64 hwfVr hExt0Vr (Or.inl (by
            decide)) (Or.inl rfl) (hColSr stVr mVr (by framecalc using hVr9))
        · fbranch hvmrErr hvmrOk
          · exact hFailTr stVr mVr 1#64 vml' vmr' 0#64 hwfVr hExt0Vr (Or.inl (by
              decide)) (Or.inl rfl) (hColSr stVr mVr (by framecalc using hVr9))
          · fbranch hvge hvlt
            · fbranch hdiff1 hdiffNe1
              · have hvmlE : vml' = BitVec.ofNat 64 (sturmVarList S (mid - del)) := by
                  rcases hvmlRes with h | h; exact absurd h hvmlOk; exact h
                have hvmrE : vmr' = BitVec.ofNat 64 (sturmVarList S (mid + del)) := by
                  rcases hvmrRes with h | h; exact absurd h hvmrOk; exact h
                have hleL : sturmVarList S (mid - del) ≤ S.length :=
                  dfs_sturm_var_lt_bound
                have hleR : sturmVarList S (mid + del) ≤ S.length :=
                  dfs_sturm_var_lt_bound
                have hD1' : sturmVarList S (mid - del) - sturmVarList S (mid + del) =
                  1 := by
                  have h1 := congrArg BitVec.toNat hdiff1
                  have hleBv : vmr' ≤ vml' := by rw [BitVec.le_def]; exact hvge
                  rw [BitVec.toNat_sub_of_le hleBv, hvmlE, hvmrE,
                    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    show (1 : BitVec 64).toNat = 1 from rfl] at h1; exact h1
                have a1 :=
                  sep_mono (P := BigRat.AtRat stVr (rwPtr + 48#64) mid) (P' :=
                  BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using hVr9 : (BigRat.AtRat stVr (rwPtr + 48#64) mid ⋆
                  _) mVr)
                have a2 :=
                  sep_mono (P := BigRat.AtRat stVr (rwPtr + 64#64) del) (P' :=
                  BigRat.Slot (rwPtr + 64#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using a1 : (BigRat.AtRat stVr (rwPtr + 64#64) del ⋆ _) mVr)
                exact hJ16_5 err vml' vmr' 1#64 tr mVr ⟨stVr, hwfVr, hExt0Vr,
                  fun _ => ⟨mid - del, mid + del,
                    by dsimp [mid]; have := hTopWf.2.1; grind,
                    by grind, by dsimp [mid]; have := hTopWf.2.1; grind,
                    hMlNe, hMrNe, hvmlE, hvmrE, hD1', by framecalc using a2⟩,
                  fun h => by
                    rcases h with h1 | h2; exact absurd herrZ h1; exact absurd h2 (by
                    decide),
                  Or.inr rfl⟩
              · exact hJ22 err vml' vmr' 0#64 mVr ⟨stVr, hwfVr, hExt0Vr, Or.inl rfl,
                  by unfold DfsTriesStepMem; exact hDropMlMr stVr mVr (by framecalc using hVr9)⟩
            · exact hJ22 err vml' vmr' 0#64 mVr ⟨stVr, hwfVr, hExt0Vr, Or.inl rfl,
                by unfold DfsTriesStepMem; exact hDropMlMr stVr mVr (by framecalc using hVr9)⟩
      · exact hJ22 err vmlT vmrT 0#64 mSr ⟨stSr, hwfSr, hExt0Sr, Or.inl rfl,
          by unfold DfsTriesStepMem; exact hDropMlMr stSr mSr (by framecalc using hSr9)⟩
    · exact hJ22 err vmlT vmrT 0#64 mSr ⟨stSr, hwfSr, hExt0Sr, Or.inl rfl,
        by unfold DfsTriesStepMem; exact hDropMlMr stSr mSr (by framecalc using hSr9)⟩

@[expose] def dfsTriesLoopExpr {rs : List Ty}
    (poolPtr sturmPtr scnt rwPtr rw3 rw4 rw5 rw6 rw7 err : BitVec 64)
    (J16 : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Js_1 => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p.snd.snd.fst, Arg.imm 64, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub" (Arg.var poolPtr,
    Arg.var rw5, Arg.var rw3, Arg.var rw4, ()) fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_2.fst,
      Arg.imm 0, ()) } fun p_3 =>
    Expr.jnz (Arg.var p_3.fst)
    (Expr.jump J16 (Arg.imm 1, Arg.var p.fst, Arg.var p.snd.fst, Arg.imm 0,
    Arg.var p.snd.snd.fst, ()))
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add" (Arg.var poolPtr,
    Arg.var rw6, Arg.var rw3, Arg.var rw4, ()) fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_4.fst,
      Arg.imm 0, ()) } fun p_5 =>
    Expr.jnz (Arg.var p_5.fst)
    (Expr.jump J16 (Arg.imm 1, Arg.var p.fst, Arg.var p.snd.fst, Arg.imm 0,
    Arg.var p.snd.snd.fst, ()))
    (Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_zpoly_sgn" (Arg.var poolPtr, Arg.var rwPtr,
    Arg.var sturmPtr, Arg.var rw5, ()) fun p_6 =>
    Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_zpoly_sgn" (Arg.var poolPtr, Arg.var rwPtr,
    Arg.var sturmPtr, Arg.var rw6, ()) fun p_7 => Expr.let_
    { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 2, ()) } fun p_8 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.var p_8.fst, ()) } fun p_9 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_6.fst,
      Arg.var p_9.fst, ()) } fun p_10 =>
    Expr.jnz (Arg.var p_10.fst)
    (Expr.jump J16 (Arg.imm 1, Arg.var p.fst, Arg.var p.snd.fst, Arg.imm 0,
    Arg.var p.snd.snd.fst, ())) (Expr.let_
    { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 2, ()) } fun p_11 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.var p_11.fst, ()) } fun p_12 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_7.fst,
      Arg.var p_12.fst, ()) } fun p_13 =>
    Expr.jnz (Arg.var p_13.fst)
    (Expr.jump J16 (Arg.imm 1, Arg.var p.fst, Arg.var p.snd.fst, Arg.imm 0,
    Arg.var p.snd.snd.fst,
    ())) (dfsTriesCheckExpr poolPtr sturmPtr scnt rwPtr rw4 rw5 rw6 rw7 err p.fst p.snd.fst
    p.snd.snd.fst p_6.fst p_7.fst J16 Js_1.fst)))))
    (Expr.jump J16 (Arg.var err, Arg.var p.fst, Arg.var p.snd.fst, Arg.imm 0,
    Arg.var p.snd.snd.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())

set_option maxHeartbeats 600000 in
private theorem dfs_tries_loop_wp {rs : List Ty} {Γ : Env}
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr rwPtr scnt found err : BitVec 64}
    {scrCap deg stCap : Nat} {st stD3 : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {S : List FmpzPoly} {B : Int}
    {rest : List DfsItem} {top : DfsItem} {ivals : List (Rat × Rat)}
    {encs : List AcbVal} {wsV : List (BitVec 64)}
    {dSturm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mD3 : Mem 64}
    {Q : Post rs} {X : XPost} {J16 : Cont [i64, i64, i64, i64, i64]}
    (hPge2 : 2 ≤ P.length) (hPlenLt : P.length < 2 ^ 54) (hPnorm : zPolyIsNormal P)
    (hPne : P ≠ []) (hSimp : ZPolySimpleRoots P)
    (hSturm : IsSturmChain S P) (hSlenLt : S.length < 2 ^ 54) (hscntEq : scnt.toNat = S.length)
    (hdegEq : deg = P.length - 1) (hstCapEq : stCap = 2 * deg + 8)
    (hTopWf : DfsItemWf P S B top) (hRestLen : rest.length < stCap)
    (hfLe : found.toNat ≤ deg) (hivL : ivals.length = found.toNat) (henL : encs.length =
      found.toNat)
    (hwsLen : wsV.length = 2 * stCap)
    (hMidZero : evalZPoly P ((top.lo + top.hi) / 2) = 0)
    (herrZ : err = 0#64) (hwfD3 : stD3.Wf) (hExt0D3 : st.Extends stD3)
    (hD3g : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD3 ar2
      (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
      QqbarIsoIntervalArrayAt stD3 tmpIvPtr ivals ⋆
      QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
      AcbArrayAt stD3 tmpEncPtr encs ⋆
      AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      QqbarIsoIntervalArrayAt stD3 ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
      array64 vStPtr wsV ⋆
      BigRat.Slot rwPtr ⋆ BigRat.AtRat stD3 (rwPtr + 16#64) top.lo ⋆
      BigRat.AtRat stD3 (rwPtr + 32#64) top.hi ⋆
      BigRat.AtRat stD3 (rwPtr + 48#64) ((top.lo + top.hi) / 2) ⋆
      BigRat.AtRat stD3 (rwPtr + 64#64) (((top.hi - top.lo) * (1 / 2)) * (1 / 2)) ⋆
      BigRat.Slot (rwPtr + 80#64) ⋆ BigRat.Slot (rwPtr + 96#64) ⋆
      BigRat.AtRat stD3 (rwPtr + 112#64) (1 / 2) ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stD3 sturmPtr S) dSturm ⋆ R) mD3)
    (hJ16_5 : ∀ eT v1 v2 bT tT mT,
      DfsTriesExitInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
        tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr found
        scrCap deg stCap st ar ar2 P S dSturm R rest top ivals encs wsV
        (eT, v1, v2, bT, tT, ()) mT → J16 (eT, v1, v2, bT, tT, ()) mT) :
    wp Γ Q X (dfsTriesLoopExpr poolPtr sturmPtr scnt rwPtr
      (rwPtr + 48#64) (rwPtr + 64#64) (rwPtr + 80#64) (rwPtr + 96#64) (rwPtr + 112#64)
      err J16) mD3 := by
  let mid : Rat := (top.lo + top.hi) / 2
  have hS0 : S[0]? = some P := hSturm.2.1
  have hstCapLt : stCap < 2 ^ 56 := by omega
  unfold dfsTriesLoopExpr
  refine wp_loop_vars3 (fun _ _ tr => 64 - tr.toNat)
    (fun _ _ tr mTr =>
      ∃ (stTr : PoolState) (del : Rat),
        tr.toNat ≤ 64 ∧ stTr.Wf ∧ st.Extends stTr ∧
        0 < del ∧ del ≤ (top.hi - top.lo) / 4 ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stTr ar2
          (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
         QqbarIsoIntervalArrayAt stTr tmpIvPtr ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
           found.toNat) ⋆
         AcbArrayAt stTr tmpEncPtr encs ⋆
         AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
         QqbarIsoIntervalArrayAt stTr ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
         QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap -
           rest.length) ⋆
         array64 vStPtr wsV ⋆
         BigRat.Slot rwPtr ⋆ BigRat.AtRat stTr (rwPtr + 16#64) top.lo ⋆
         BigRat.AtRat stTr (rwPtr + 32#64) top.hi ⋆ BigRat.AtRat stTr (rwPtr + 48#64) mid ⋆
         BigRat.AtRat stTr (rwPtr + 64#64) del ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
         BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.AtRat stTr (rwPtr + 112#64) (1 / 2) ⋆
         MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stTr sturmPtr S) dSturm ⋆ R) mTr) ?_ ?_
  · rintro _ vmlT vmrT tr mTr hBackTr ⟨stTr, del, htrLe, hwfTr, hExt0Tr, hdelPos, hdelLe, hmTr⟩
    have hFailTr : ∀ (stX : PoolState) (mX : Mem 64) (eX v1X v2X bX : BitVec 64),
        stX.Wf → st.Extends stX → (eX ≠ 0#64 ∨ bX = 0#64) → (bX = 0#64 ∨ bX = 1#64) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
          (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
         QqbarIsoIntervalArrayAt stX tmpIvPtr ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
           found.toNat) ⋆
         AcbArrayAt stX tmpEncPtr encs ⋆
         AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
         QqbarIsoIntervalArrayAt stX ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
         QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap -
           rest.length) ⋆
         array64 vStPtr wsV ⋆
         BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
         BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
         BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
         MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX →
        J16 (eX, v1X, v2X, bX, tr, ()) mX := fun stX mX eX v1X v2X bX hwfX hExtX hOr hb01 hmX =>
      hJ16_5 eX v1X v2X bX tr mX ⟨stX, hwfX, hExtX,
        fun ⟨he0, hb1⟩ => by
          rcases hOr with h | h; exact absurd he0 h; exact absurd (h.symm.trans hb1) (by decide),
        fun _ => by
          have hCol := dfs_collapse_to_err (ivals := ivals) (encs := encs)
            (stk := rest) (deg := deg) (m := mX) (by omega) (by omega) (by omega) hstCapLt hwsLen
            (by rw [hivL, henL]; framecalc using hmX)
          framecalc using hCol, hb01⟩
    fbranch htrLt htrGe
    · have htr64 : tr.toNat < 64 := by
        rw [show (64 : BitVec 64).toNat = 64 from rfl] at htrLt; exact htrLt
      refine dfs_br_bin_disj_call hBrSub hwfTr (by framecalc using hmTr)
        (fun rcMl stMl mMl _ hwfMl hExtTrMl => ⟨?_, ?_⟩)
      · rintro rfl hmMl
        have hExt0Ml := PoolState.Extends.trans hExt0Tr hExtTrMl
        have hMl1 := sep_mono (P' := QqbarIsoIntervalArrayAt stMl tmpIvPtr ivals)
          (fun _ h => QqbarIsoIntervalArrayAt.mono hExtTrMl h)
          (by framecalc using hmMl : (QqbarIsoIntervalArrayAt stTr tmpIvPtr ivals ⋆ _) mMl)
        have hMl2 := sep_mono (P' := AcbArrayAt stMl tmpEncPtr encs)
          (fun _ h => AcbArrayAt.mono hExtTrMl h)
          (by framecalc using hMl1 : (AcbArrayAt stTr tmpEncPtr encs ⋆ _) mMl)
        have hMl3 :=
          sep_mono (P' := QqbarIsoIntervalArrayAt stMl ivStPtr (rest.map fun e => (e.lo, e.hi)))
          (fun _ h => QqbarIsoIntervalArrayAt.mono hExtTrMl h)
          (by
            framecalc using hMl2 : (QqbarIsoIntervalArrayAt stTr ivStPtr (rest.map fun e => (e.lo,
            e.hi)) ⋆ _) mMl)
        have hMl4 := sep_mono (P' := BigRat.AtRat stMl (rwPtr + 16#64) top.lo)
          (fun _ h => BigRat.AtRat.mono hExtTrMl h)
          (by framecalc using hMl3 : (BigRat.AtRat stTr (rwPtr + 16#64) top.lo ⋆ _) mMl)
        have hMl5 := sep_mono (P' := BigRat.AtRat stMl (rwPtr + 32#64) top.hi)
          (fun _ h => BigRat.AtRat.mono hExtTrMl h)
          (by framecalc using hMl4 : (BigRat.AtRat stTr (rwPtr + 32#64) top.hi ⋆ _) mMl)
        have hMl6 := sep_mono (P' := BigRat.AtRat stMl (rwPtr + 112#64) (1 / 2))
          (fun _ h => BigRat.AtRat.mono hExtTrMl h)
          (by framecalc using hMl5 : (BigRat.AtRat stTr (rwPtr + 112#64) (1 / 2) ⋆ _) mMl)
        have hMl7 := sep_mono (P' := WithDom (FmpzPolyArrayAt stMl sturmPtr S) dSturm)
          (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtTrMl ha, hb⟩)
          (by framecalc using hMl6 : (WithDom (FmpzPolyArrayAt stTr sturmPtr S) dSturm ⋆ _) mMl)
        fbranch hmlZ hmlNz
        · exact absurd hmlZ (by decide)
        · refine dfs_br_bin_disj_call hBrAdd hwfMl (by framecalc using hMl7)
            (fun rcMr stMr mMr _ hwfMr hExtMlMr => ⟨?_, ?_⟩)
          · rintro rfl hmMr
            have hExt0Mr := PoolState.Extends.trans hExt0Ml hExtMlMr
            have hMr1 := sep_mono (P' := QqbarIsoIntervalArrayAt stMr tmpIvPtr ivals)
              (fun _ h => QqbarIsoIntervalArrayAt.mono hExtMlMr h)
              (by framecalc using hmMr : (QqbarIsoIntervalArrayAt stMl tmpIvPtr ivals ⋆ _) mMr)
            have hMr2 := sep_mono (P' := AcbArrayAt stMr tmpEncPtr encs)
              (fun _ h => AcbArrayAt.mono hExtMlMr h)
              (by framecalc using hMr1 : (AcbArrayAt stMl tmpEncPtr encs ⋆ _) mMr)
            have hMr3 :=
              sep_mono (P' := QqbarIsoIntervalArrayAt stMr ivStPtr (rest.map fun e => (e.lo, e.hi)))
              (fun _ h => QqbarIsoIntervalArrayAt.mono hExtMlMr h)
              (by
                framecalc using hMr2 : (QqbarIsoIntervalArrayAt stMl ivStPtr (rest.map fun e =>
                (e.lo, e.hi)) ⋆ _) mMr)
            have hMr4 := sep_mono (P' := BigRat.AtRat stMr (rwPtr + 16#64) top.lo)
              (fun _ h => BigRat.AtRat.mono hExtMlMr h)
              (by framecalc using hMr3 : (BigRat.AtRat stMl (rwPtr + 16#64) top.lo ⋆ _) mMr)
            have hMr5 := sep_mono (P' := BigRat.AtRat stMr (rwPtr + 32#64) top.hi)
              (fun _ h => BigRat.AtRat.mono hExtMlMr h)
              (by framecalc using hMr4 : (BigRat.AtRat stMl (rwPtr + 32#64) top.hi ⋆ _) mMr)
            have hMr6 := sep_mono (P' := BigRat.AtRat stMr (rwPtr + 80#64) (mid - del))
              (fun _ h => BigRat.AtRat.mono hExtMlMr h)
              (by framecalc using hMr5 : (BigRat.AtRat stMl (rwPtr + 80#64) (mid - del) ⋆ _) mMr)
            have hMr7 := sep_mono (P' := BigRat.AtRat stMr (rwPtr + 112#64) (1 / 2))
              (fun _ h => BigRat.AtRat.mono hExtMlMr h)
              (by framecalc using hMr6 : (BigRat.AtRat stMl (rwPtr + 112#64) (1 / 2) ⋆ _) mMr)
            have hMr8 := sep_mono (P' := WithDom (FmpzPolyArrayAt stMr sturmPtr S) dSturm)
              (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtMlMr ha, hb⟩)
              (by framecalc using hMr7 : (WithDom (FmpzPolyArrayAt stMl sturmPtr S) dSturm ⋆ _) mMr)
            fbranch hmrZ hmrNz
            · exact absurd hmrZ (by decide)
            · refine dfs_eval_sgn_ctx_call hEvalSgn hwfMr hS0 (by framecalc using hMr8)
                (fun sl stSl mSl hwfSl hExtMrSl hslRes hmSl => ?_)
              have hExt0Sl := PoolState.Extends.trans hExt0Mr hExtMrSl
              have hSl1 := sep_mono (P' := QqbarIsoIntervalArrayAt stSl tmpIvPtr ivals)
                (fun _ h => QqbarIsoIntervalArrayAt.mono hExtMrSl h)
                (by framecalc using hmSl : (QqbarIsoIntervalArrayAt stMr tmpIvPtr ivals ⋆ _) mSl)
              have hSl2 := sep_mono (P' := AcbArrayAt stSl tmpEncPtr encs)
                (fun _ h => AcbArrayAt.mono hExtMrSl h)
                (by framecalc using hSl1 : (AcbArrayAt stMr tmpEncPtr encs ⋆ _) mSl)
              have hSl3 :=
                sep_mono (P' := QqbarIsoIntervalArrayAt stSl ivStPtr (rest.map fun e => (e.lo,
                e.hi)))
                (fun _ h => QqbarIsoIntervalArrayAt.mono hExtMrSl h)
                (by
                  framecalc using hSl2 : (QqbarIsoIntervalArrayAt stMr ivStPtr (rest.map fun e =>
                  (e.lo, e.hi)) ⋆ _) mSl)
              have hSl4 := sep_mono (P' := BigRat.AtRat stSl (rwPtr + 16#64) top.lo)
                (fun _ h => BigRat.AtRat.mono hExtMrSl h)
                (by framecalc using hSl3 : (BigRat.AtRat stMr (rwPtr + 16#64) top.lo ⋆ _) mSl)
              have hSl5 := sep_mono (P' := BigRat.AtRat stSl (rwPtr + 32#64) top.hi)
                (fun _ h => BigRat.AtRat.mono hExtMrSl h)
                (by framecalc using hSl4 : (BigRat.AtRat stMr (rwPtr + 32#64) top.hi ⋆ _) mSl)
              have hSl6 := sep_mono (P' := BigRat.AtRat stSl (rwPtr + 48#64) mid)
                (fun _ h => BigRat.AtRat.mono hExtMrSl h)
                (by framecalc using hSl5 : (BigRat.AtRat stMr (rwPtr + 48#64) mid ⋆ _) mSl)
              have hSl7 := sep_mono (P' := BigRat.AtRat stSl (rwPtr + 64#64) del)
                (fun _ h => BigRat.AtRat.mono hExtMrSl h)
                (by framecalc using hSl6 : (BigRat.AtRat stMr (rwPtr + 64#64) del ⋆ _) mSl)
              have hSl8 := sep_mono (P' := BigRat.AtRat stSl (rwPtr + 96#64) (mid + del))
                (fun _ h => BigRat.AtRat.mono hExtMrSl h)
                (by framecalc using hSl7 : (BigRat.AtRat stMr (rwPtr + 96#64) (mid + del) ⋆ _) mSl)
              have hSl9 := sep_mono (P' := BigRat.AtRat stSl (rwPtr + 112#64) (1 / 2))
                (fun _ h => BigRat.AtRat.mono hExtMrSl h)
                (by framecalc using hSl8 : (BigRat.AtRat stMr (rwPtr + 112#64) (1 / 2) ⋆ _) mSl)
              refine dfs_eval_sgn_ctx_call hEvalSgn hwfSl hS0 (by framecalc using hSl9)
                (fun sr stSr mSr hwfSr hExtSlSr hsrRes hmSr => ?_)
              have hExt0Sr := PoolState.Extends.trans hExt0Sl hExtSlSr
              have hSr1 := sep_mono (P' := QqbarIsoIntervalArrayAt stSr tmpIvPtr ivals)
                (fun _ h => QqbarIsoIntervalArrayAt.mono hExtSlSr h)
                (by framecalc using hmSr : (QqbarIsoIntervalArrayAt stSl tmpIvPtr ivals ⋆ _) mSr)
              have hSr2 := sep_mono (P' := AcbArrayAt stSr tmpEncPtr encs)
                (fun _ h => AcbArrayAt.mono hExtSlSr h)
                (by framecalc using hSr1 : (AcbArrayAt stSl tmpEncPtr encs ⋆ _) mSr)
              have hSr3 :=
                sep_mono (P' := QqbarIsoIntervalArrayAt stSr ivStPtr (rest.map fun e => (e.lo,
                e.hi)))
                (fun _ h => QqbarIsoIntervalArrayAt.mono hExtSlSr h)
                (by
                  framecalc using hSr2 : (QqbarIsoIntervalArrayAt stSl ivStPtr (rest.map fun e =>
                  (e.lo, e.hi)) ⋆ _) mSr)
              have hSr4 := sep_mono (P' := BigRat.AtRat stSr (rwPtr + 16#64) top.lo)
                (fun _ h => BigRat.AtRat.mono hExtSlSr h)
                (by framecalc using hSr3 : (BigRat.AtRat stSl (rwPtr + 16#64) top.lo ⋆ _) mSr)
              have hSr5 := sep_mono (P' := BigRat.AtRat stSr (rwPtr + 32#64) top.hi)
                (fun _ h => BigRat.AtRat.mono hExtSlSr h)
                (by framecalc using hSr4 : (BigRat.AtRat stSl (rwPtr + 32#64) top.hi ⋆ _) mSr)
              have hSr6 := sep_mono (P' := BigRat.AtRat stSr (rwPtr + 48#64) mid)
                (fun _ h => BigRat.AtRat.mono hExtSlSr h)
                (by framecalc using hSr5 : (BigRat.AtRat stSl (rwPtr + 48#64) mid ⋆ _) mSr)
              have hSr7 := sep_mono (P' := BigRat.AtRat stSr (rwPtr + 64#64) del)
                (fun _ h => BigRat.AtRat.mono hExtSlSr h)
                (by framecalc using hSr6 : (BigRat.AtRat stSl (rwPtr + 64#64) del ⋆ _) mSr)
              have hSr8 := sep_mono (P' := BigRat.AtRat stSr (rwPtr + 80#64) (mid - del))
                (fun _ h => BigRat.AtRat.mono hExtSlSr h)
                (by framecalc using hSr7 : (BigRat.AtRat stSl (rwPtr + 80#64) (mid - del) ⋆ _) mSr)
              have hSr9 := sep_mono (P' := BigRat.AtRat stSr (rwPtr + 112#64) (1 / 2))
                (fun _ h => BigRat.AtRat.mono hExtSlSr h)
                (by framecalc using hSr8 : (BigRat.AtRat stSl (rwPtr + 112#64) (1 / 2) ⋆ _) mSr)
              have hColSr : ∀ (stX : PoolState) (mX : Mem 64),
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
                    (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
                   QqbarIsoIntervalArrayAt stX tmpIvPtr ivals ⋆
                   QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
                     found.toNat) ⋆
                   AcbArrayAt stX tmpEncPtr encs ⋆
                   AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
                   QqbarIsoIntervalArrayAt stX ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
                   QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap -
                     rest.length) ⋆
                   array64 vStPtr wsV ⋆
                   BigRat.Slot rwPtr ⋆ BigRat.AtRat stX (rwPtr + 16#64) top.lo ⋆
                   BigRat.AtRat stX (rwPtr + 32#64) top.hi ⋆ BigRat.AtRat stX (rwPtr + 48#64) mid ⋆
                   BigRat.AtRat stX (rwPtr + 64#64) del ⋆
                     BigRat.AtRat stX (rwPtr + 80#64) (mid - del) ⋆
                   BigRat.AtRat stX (rwPtr + 96#64) (mid + del) ⋆
                     BigRat.AtRat stX (rwPtr + 112#64) (1 / 2) ⋆
                   MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX →
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
                    (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
                   QqbarIsoIntervalArrayAt stX tmpIvPtr ivals ⋆
                   QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
                     found.toNat) ⋆
                   AcbArrayAt stX tmpEncPtr encs ⋆
                   AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
                   QqbarIsoIntervalArrayAt stX ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
                   QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap -
                     rest.length) ⋆
                   array64 vStPtr wsV ⋆
                   BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
                   BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆
                     BigRat.Slot (rwPtr + 80#64) ⋆
                   BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
                   MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX :=
                     fun stX mX h => by
                have a1 :=
                  sep_mono (P := BigRat.AtRat stX (rwPtr + 16#64) top.lo) (P' :=
                  BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using h : (BigRat.AtRat stX (rwPtr + 16#64) top.lo ⋆ _) mX)
                have a2 :=
                  sep_mono (P := BigRat.AtRat stX (rwPtr + 32#64) top.hi) (P' :=
                  BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using a1 : (BigRat.AtRat stX (rwPtr + 32#64) top.hi ⋆ _) mX)
                have a3 :=
                  sep_mono (P := BigRat.AtRat stX (rwPtr + 48#64) mid) (P' :=
                  BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using a2 : (BigRat.AtRat stX (rwPtr + 48#64) mid ⋆ _) mX)
                have a4 :=
                  sep_mono (P := BigRat.AtRat stX (rwPtr + 64#64) del) (P' :=
                  BigRat.Slot (rwPtr + 64#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using a3 : (BigRat.AtRat stX (rwPtr + 64#64) del ⋆ _) mX)
                have a5 :=
                  sep_mono (P := BigRat.AtRat stX (rwPtr + 80#64) (mid - del)) (P' :=
                  BigRat.Slot (rwPtr + 80#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using a4 : (BigRat.AtRat stX (rwPtr + 80#64) (mid - del) ⋆ _) mX)
                have a6 :=
                  sep_mono (P := BigRat.AtRat stX (rwPtr + 96#64) (mid + del)) (P' :=
                  BigRat.Slot (rwPtr + 96#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using a5 : (BigRat.AtRat stX (rwPtr + 96#64) (mid + del) ⋆ _) mX)
                have a7 :=
                  sep_mono (P := BigRat.AtRat stX (rwPtr + 112#64) (1 / 2)) (P' :=
                  BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
                  framecalc using a6 : (BigRat.AtRat stX (rwPtr + 112#64) (1 / 2) ⋆ _) mX)
                framecalc using a7
              fbranch hslErr hslOk
              · exact hFailTr stSr mSr 1#64 vmlT vmrT 0#64 hwfSr hExt0Sr (Or.inl (by
                  decide)) (Or.inl rfl) (hColSr stSr mSr (by framecalc using hSr9))
              · fbranch hsrErr hsrOk
                · exact hFailTr stSr mSr 1#64 vmlT vmrT 0#64 hwfSr hExt0Sr (Or.inl (by
                    decide)) (Or.inl rfl) (hColSr stSr mSr (by framecalc using hSr9))
                · -- `G[4]` (`J22(4)` `(errC, vmlC, vmrC, brkC)`): `delta *= half; tries += 1`
                  have hslEq : sl = BitVec.ofInt 64 (zPolySgnRat P ((top.lo + top.hi) / 2 - del)) :=
                    by rcases hslRes with h | h; exact absurd h hslOk; exact h
                  have hsrEq : sr = BitVec.ofInt 64 (zPolySgnRat P ((top.lo + top.hi) / 2 + del)) :=
                    by rcases hsrRes with h | h; exact absurd h hsrOk; exact h
                  exact dfs_tries_check_wp hSturmVar hBrMul hPge2 hPlenLt hPnorm hPne hSimp hSturm
                    hSlenLt hscntEq hdegEq hstCapEq hTopWf hRestLen hfLe hivL henL hwsLen hMidZero
                    htr64 hdelPos hdelLe herrZ hslEq hsrEq hwfSr hExt0Sr
                    (by framecalc using hSr9) hFailTr hJ16_5 hBackTr
          · rintro rfl hmMr
            have hExt0Mr := PoolState.Extends.trans hExt0Ml hExtMlMr
            have hMr1 :=
              sep_mono (P' := QqbarIsoIntervalArrayAt stMr tmpIvPtr ivals) (fun _ h =>
              QqbarIsoIntervalArrayAt.mono hExtMlMr h) (by
              framecalc using hmMr : (QqbarIsoIntervalArrayAt stMl tmpIvPtr ivals ⋆ _) mMr)
            have hMr2 :=
              sep_mono (P' := AcbArrayAt stMr tmpEncPtr encs) (fun _ h =>
              AcbArrayAt.mono hExtMlMr h) (by
              framecalc using hMr1 : (AcbArrayAt stMl tmpEncPtr encs ⋆ _) mMr)
            have hMr3 :=
              sep_mono (P' := QqbarIsoIntervalArrayAt stMr ivStPtr (rest.map fun e => (e.lo,
              e.hi))) (fun _ h => QqbarIsoIntervalArrayAt.mono hExtMlMr h) (by
              framecalc using hMr2 : (QqbarIsoIntervalArrayAt stMl ivStPtr (rest.map fun e => (e.lo,
              e.hi)) ⋆ _) mMr)
            have hMr4 :=
              sep_mono (P' := WithDom (FmpzPolyArrayAt stMr sturmPtr S) dSturm) (fun _ ⟨ha,
              hb⟩ => ⟨FmpzPolyArrayAt.mono hExtMlMr ha, hb⟩) (by
              framecalc using hMr3 : (WithDom (FmpzPolyArrayAt stMl sturmPtr S) dSturm ⋆ _) mMr)
            have a1 :=
              sep_mono (P := BigRat.AtRat stMl (rwPtr + 16#64) top.lo) (P' :=
              BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using hMr4 : (BigRat.AtRat stMl (rwPtr + 16#64) top.lo ⋆ _) mMr)
            have a2 :=
              sep_mono (P := BigRat.AtRat stMl (rwPtr + 32#64) top.hi) (P' :=
              BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a1 : (BigRat.AtRat stMl (rwPtr + 32#64) top.hi ⋆ _) mMr)
            have a3 :=
              sep_mono (P := BigRat.AtRat stMr (rwPtr + 48#64) mid) (P' :=
              BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a2 : (BigRat.AtRat stMr (rwPtr + 48#64) mid ⋆ _) mMr)
            have a4 :=
              sep_mono (P := BigRat.AtRat stMr (rwPtr + 64#64) del) (P' :=
              BigRat.Slot (rwPtr + 64#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a3 : (BigRat.AtRat stMr (rwPtr + 64#64) del ⋆ _) mMr)
            have a5 :=
              sep_mono (P := BigRat.AtRat stMl (rwPtr + 80#64) (mid - del)) (P' :=
              BigRat.Slot (rwPtr + 80#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a4 : (BigRat.AtRat stMl (rwPtr + 80#64) (mid - del) ⋆ _) mMr)
            have a6 :=
              sep_mono (P := BigRat.AtRat stMl (rwPtr + 112#64) (1 / 2)) (P' :=
              BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a5 : (BigRat.AtRat stMl (rwPtr + 112#64) (1 / 2) ⋆ _) mMr)
            fbranch hmrZ hmrNz
            · exact hFailTr stMr mMr 1#64 vmlT vmrT 0#64 hwfMr hExt0Mr (Or.inl (by
                decide)) (Or.inl rfl) (by framecalc using a6)
            · exact absurd rfl hmrNz
      · rintro rfl hmMl
        have hExt0Ml := PoolState.Extends.trans hExt0Tr hExtTrMl
        have hMl1 :=
          sep_mono (P' := QqbarIsoIntervalArrayAt stMl tmpIvPtr ivals) (fun _ h =>
          QqbarIsoIntervalArrayAt.mono hExtTrMl h) (by
          framecalc using hmMl : (QqbarIsoIntervalArrayAt stTr tmpIvPtr ivals ⋆ _) mMl)
        have hMl2 :=
          sep_mono (P' := AcbArrayAt stMl tmpEncPtr encs) (fun _ h =>
            AcbArrayAt.mono hExtTrMl h) (by
          framecalc using hMl1 : (AcbArrayAt stTr tmpEncPtr encs ⋆ _) mMl)
        have hMl3 :=
          sep_mono (P' := QqbarIsoIntervalArrayAt stMl ivStPtr (rest.map fun e => (e.lo,
          e.hi))) (fun _ h => QqbarIsoIntervalArrayAt.mono hExtTrMl h) (by
          framecalc using hMl2 : (QqbarIsoIntervalArrayAt stTr ivStPtr (rest.map fun e => (e.lo,
          e.hi)) ⋆ _) mMl)
        have hMl4 :=
          sep_mono (P' := WithDom (FmpzPolyArrayAt stMl sturmPtr S) dSturm) (fun _ ⟨ha,
          hb⟩ => ⟨FmpzPolyArrayAt.mono hExtTrMl ha, hb⟩) (by
          framecalc using hMl3 : (WithDom (FmpzPolyArrayAt stTr sturmPtr S) dSturm ⋆ _) mMl)
        have a1 :=
          sep_mono (P := BigRat.AtRat stTr (rwPtr + 16#64) top.lo) (P' :=
          BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using hMl4 : (BigRat.AtRat stTr (rwPtr + 16#64) top.lo ⋆ _) mMl)
        have a2 :=
          sep_mono (P := BigRat.AtRat stTr (rwPtr + 32#64) top.hi) (P' :=
          BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using a1 : (BigRat.AtRat stTr (rwPtr + 32#64) top.hi ⋆ _) mMl)
        have a3 :=
          sep_mono (P := BigRat.AtRat stMl (rwPtr + 48#64) mid) (P' :=
          BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using a2 : (BigRat.AtRat stMl (rwPtr + 48#64) mid ⋆ _) mMl)
        have a4 :=
          sep_mono (P := BigRat.AtRat stMl (rwPtr + 64#64) del) (P' :=
          BigRat.Slot (rwPtr + 64#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using a3 : (BigRat.AtRat stMl (rwPtr + 64#64) del ⋆ _) mMl)
        have a5 :=
          sep_mono (P := BigRat.AtRat stTr (rwPtr + 112#64) (1 / 2)) (P' :=
          BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using a4 : (BigRat.AtRat stTr (rwPtr + 112#64) (1 / 2) ⋆ _) mMl)
        fbranch hmlZ hmlNz
        · exact hFailTr stMl mMl 1#64 vmlT vmrT 0#64 hwfMl hExt0Ml (Or.inl (by
            decide)) (Or.inl rfl) (by framecalc using a5)
        · exact absurd rfl hmlNz
    · -- `tries >= 64`: exit `tries` loop with `bracketed = 0`!
      have a1 :=
        sep_mono (P := BigRat.AtRat stTr (rwPtr + 16#64) top.lo) (P' :=
        BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using hmTr : (BigRat.AtRat stTr (rwPtr + 16#64) top.lo ⋆ _) mTr)
      have a2 :=
        sep_mono (P := BigRat.AtRat stTr (rwPtr + 32#64) top.hi) (P' :=
        BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using a1 : (BigRat.AtRat stTr (rwPtr + 32#64) top.hi ⋆ _) mTr)
      have a3 :=
        sep_mono (P := BigRat.AtRat stTr (rwPtr + 48#64) mid) (P' :=
        BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using a2 : (BigRat.AtRat stTr (rwPtr + 48#64) mid ⋆ _) mTr)
      have a4 :=
        sep_mono (P := BigRat.AtRat stTr (rwPtr + 64#64) del) (P' :=
        BigRat.Slot (rwPtr + 64#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using a3 : (BigRat.AtRat stTr (rwPtr + 64#64) del ⋆ _) mTr)
      have a5 :=
        sep_mono (P := BigRat.AtRat stTr (rwPtr + 112#64) (1 / 2)) (P' :=
        BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
        framecalc using a4 : (BigRat.AtRat stTr (rwPtr + 112#64) (1 / 2) ⋆ _) mTr)
      exact hFailTr stTr mTr err vmlT vmrT 0#64 hwfTr hExt0Tr (Or.inr rfl) (Or.inl rfl) (by
        framecalc using a5)
  · intro _ hJ18
    exact hJ18 0#64 0#64 0#64 mD3 ⟨stD3, ((top.hi - top.lo) * (1 / 2)) * (1 / 2),
      Nat.zero_le _, hwfD3, hExt0D3,
      by have := hTopWf.2.1; grind, by grind, by framecalc using hD3g⟩

@[expose] def dfsTriesExitPushExpr {rs : List Ty}
    (ivStPtr vStPtr rw1 rw2 rw5 rw6 spm1 found vloBv vhiBv stCapBv
      errT vml vmr brk : BitVec 64)
    (J8 : Cont [i64, i64, i64]) (J14 : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var errT,
      Arg.imm 0, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
    (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var brk,
      Arg.imm 0, ()) } fun p_2 =>
    Expr.jnz (Arg.var p_2.fst)
    (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var spm1, Arg.imm biOne,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
      args := (Arg.var p_3.fst, Arg.var stCapBv, ()) } fun p_4 =>
    Expr.jnz (Arg.var p_4.fst)
    (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ()))
    (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p_5 =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := []) "qqbar_sturm_push" (Arg.var ivStPtr, Arg.var vStPtr, Arg.var p_5.fst,
    Arg.var rw5, Arg.var rw6, ()) fun _p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var p_5.fst,
      ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 8,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.store (t := i64) (Arg.var vml) (Arg.var p_9.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var p_5.fst,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_10.fst, Arg.imm 1,
      ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_11.fst, Arg.imm 8,
      ()) } fun p_12 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_12.fst,
      ()) } fun p_13 => Expr.store (t := i64) (Arg.var vmr) (Arg.var p_13.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_5.fst, Arg.imm 1,
      ()) } fun p_14 => Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p_15 =>
    Expr.jump J14 (Arg.var p_15.fst, Arg.var errT, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args := (Arg.var vloBv,
      Arg.var vml, ()) } fun p_15 =>
    Expr.jnz (Arg.var p_15.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := []) "qqbar_sturm_push" (Arg.var ivStPtr, Arg.var vStPtr, Arg.var p_14.fst,
    Arg.var rw1, Arg.var rw5, ()) fun _p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var p_14.fst,
      ()) } fun p_17 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_17.fst, Arg.imm 8,
      ()) } fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_18.fst,
      ()) } fun p_19 => Expr.store (t := i64) (Arg.var vloBv) (Arg.var p_19.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var p_14.fst,
      ()) } fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_20.fst, Arg.imm 1,
      ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_21.fst, Arg.imm 8,
      ()) } fun p_22 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_22.fst,
      ()) } fun p_23 => Expr.store (t := i64) (Arg.var vml) (Arg.var p_23.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_14.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))))
    (Expr.jump Js.fst (Arg.var p_14.fst, ()))))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args := (Arg.var vmr,
      Arg.var vhiBv, ()) } fun p_5 =>
    Expr.jnz (Arg.var p_5.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := []) "qqbar_sturm_push" (Arg.var ivStPtr, Arg.var vStPtr, Arg.var spm1,
    Arg.var rw6, Arg.var rw2, ()) fun _p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var spm1,
      ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 8,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.store (t := i64) (Arg.var vmr) (Arg.var p_9.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var spm1,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p.fst,
      ()) } fun p => Expr.store (t := i64) (Arg.var vhiBv) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var spm1, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ())))) (Expr.jump Js.fst (Arg.var spm1, ())))))

private theorem dfs_tries_exit_push_wp {rs : List Ty} {Γ : Env}
    (hPush : Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr rwPtr sp found err errT vml vmr brk : BitVec 64}
    {scrCap deg stCap total meas : Nat} {st stT : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {S : List FmpzPoly} {B : Int} {δ : Rat} {hδ : 0 < δ}
    {rest : List DfsItem} {top : DfsItem} {ivals : List (Rat × Rat)}
    {encs : List AcbVal} {rs0 : List CReal} {wsV : List (BitVec 64)}
    {dSturm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mT : Mem 64}
    {Q : Post rs} {X : XPost}
    {J8 : Cont [i64, i64, i64]} {J14 : Cont [i64, i64]}
    (hPge2 : 2 ≤ P.length) (hPlenLt : P.length < 2 ^ 54) (hSimp : ZPolySimpleRoots P)
    (hSturm : IsSturmChain S P) (hSlenLt : S.length < 2 ^ 54)
    (hdegEq : deg = P.length - 1) (hstCapEq : stCap = 2 * deg + 8)
    (_hGap : ∀ (a b : Rat), a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
      2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a)
    (hMeasEq : meas = dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) (rest ++ [top]))
    (hsp1 : (sp - 1).toNat = rest.length) (hstkLen : rest.length + 1 = sp.toNat)
    (hspLe : sp.toNat ≤ stCap) (hfLe : found.toNat ≤ deg)
    (hivL : ivals.length = found.toNat) (henL : encs.length = found.toNat) (hrsL : rs0.length =
      found.toNat)
    (hwsLen : wsV.length = 2 * stCap)
    (hVWf : DfsVStackWf (rest ++ [top]) wsV)
    (hStkWf : DfsStackWf P S B (rest ++ [top]))
    (hOutWf : DfsOutWf P ivals encs rs0)
    (hLeft : DfsOutLeftOfStack ivals (rest ++ [top]))
    (hTotL : found.toNat + dfsSumVar (rest ++ [top]) = total)
    (hTopWf : DfsItemWf P S B top)
    (hGe2 : 2 ≤ top.vlo - top.vhi) (_herrZ : err = 0#64)
    (hwfT : stT.Wf) (hExt0T : st.Extends stT) (hbrk01 : brk = 0#64 ∨ brk = 1#64)
    (hTOk : errT = 0#64 ∧ brk = 1#64 →
      ∃ ml mr : Rat,
        top.lo < ml ∧ ml < mr ∧ mr < top.hi ∧
        evalZPoly P ml ≠ 0 ∧ evalZPoly P mr ≠ 0 ∧
        vml = BitVec.ofNat 64 (sturmVarList S ml) ∧
        vmr = BitVec.ofNat 64 (sturmVarList S mr) ∧
        sturmVarList S ml - sturmVarList S mr = 1 ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stT ar2
          (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
         QqbarIsoIntervalArrayAt stT tmpIvPtr ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
           found.toNat) ⋆
         AcbArrayAt stT tmpEncPtr encs ⋆
         AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
         QqbarIsoIntervalArrayAt stT ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
         QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap -
           rest.length) ⋆
         array64 vStPtr wsV ⋆
         BigRat.Slot rwPtr ⋆ BigRat.AtRat stT (rwPtr + 16#64) top.lo ⋆
         BigRat.AtRat stT (rwPtr + 32#64) top.hi ⋆ BigRat.Slot (rwPtr + 48#64) ⋆
         BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.AtRat stT (rwPtr + 80#64) ml ⋆
         BigRat.AtRat stT (rwPtr + 96#64) mr ⋆ BigRat.AtRat stT (rwPtr + 112#64) (1 / 2) ⋆
         MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stT sturmPtr S) dSturm ⋆ R) mT)
    (hTErr : errT ≠ 0#64 ∨ brk = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stT ar2
        (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
       QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
       MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
       BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
       BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
       BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stT sturmPtr S) dSturm ⋆ R) mT)
    (hToErr : ∀ (stX : PoolState) (mX : Mem 64), stX.Wf → st.Extends stX →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
        (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
       QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
       MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
       BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
       BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
       BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX →
      J8 (sp - 1, found, 1#64, ()) mX)
    (hJ14 : ∀ spN errN mN,
      (∃ measN : Nat, measN < meas ∧
        DfsLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
          tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr scrCap deg stCap total
          st ar ar2 P S B δ hδ dSturm R measN (spN, found, errN, ()) mN) →
      J14 (spN, errN, ()) mN) :
    wp Γ Q X (dfsTriesExitPushExpr ivStPtr vStPtr
      (rwPtr + 16#64) (rwPtr + 32#64) (rwPtr + 80#64) (rwPtr + 96#64)
      (sp - 1) found (BitVec.ofNat 64 top.vlo) (BitVec.ofNat 64 top.vhi)
      (BitVec.ofNat 64 stCap) errT vml vmr brk J8 J14) mT := by
  have hstCapLt : stCap < 2 ^ 56 := by omega
  have hVWfRest : DfsVStackWf rest wsV := fun k hk h2 => by
    have h1 := hVWf k (by simp; omega) h2
    simpa [List.getElem_append_left hk] using h1
  have hVloLt : top.vlo ≤ S.length := by
    rw [hTopWf.2.2.2.2.2.1]; exact dfs_sturm_var_lt_bound
  have hsp16 : 2 * (sp - 1) * 8 = BitVec.ofNat 64 (16 * rest.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hsp1, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hsp16_8 : (2 * (sp - 1) + 1) * 8 = BitVec.ofNat 64 (16 * rest.length + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, hsp1, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold dfsTriesExitPushExpr
  fbranch hErrTNz hErrTZ
  · exact hToErr stT mT hwfT hExt0T (hTErr (Or.inl hErrTNz))
  · fbranch hBrk0 hBrkNz
    · exact hToErr stT mT hwfT hExt0T (hTErr (Or.inr hBrk0))
    · have hBrk1 : brk = 1#64 := by
        rcases hbrk01 with h | h; exact absurd h hBrkNz; exact h
      obtain ⟨ml, mr, hLoMl, hMlMr, hMrHi, hMlNe, hMrNe, hvmlEq, hvmrEq, hD1, hmT⟩ :=
        hTOk ⟨hErrTZ, hBrk1⟩
      fbranch hspOv3 hspFit3
      · have hSl1 := sep_mono (P := BigRat.AtRat stT (rwPtr + 16#64) top.lo)
          (P' := BigRat.Slot (rwPtr + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h)
          (by framecalc using hmT : (BigRat.AtRat stT (rwPtr + 16#64) top.lo ⋆ _) mT)
        have hSl2 := sep_mono (P := BigRat.AtRat stT (rwPtr + 32#64) top.hi)
          (P' := BigRat.Slot (rwPtr + 32#64)) (fun _ h => q_bigRatAtRat_to_slot h)
          (by framecalc using hSl1 : (BigRat.AtRat stT (rwPtr + 32#64) top.hi ⋆ _) mT)
        have hSl3 := sep_mono (P := BigRat.AtRat stT (rwPtr + 80#64) ml)
          (P' := BigRat.Slot (rwPtr + 80#64)) (fun _ h => q_bigRatAtRat_to_slot h)
          (by framecalc using hSl2 : (BigRat.AtRat stT (rwPtr + 80#64) ml ⋆ _) mT)
        have hSl4 := sep_mono (P := BigRat.AtRat stT (rwPtr + 96#64) mr)
          (P' := BigRat.Slot (rwPtr + 96#64)) (fun _ h => q_bigRatAtRat_to_slot h)
          (by framecalc using hSl3 : (BigRat.AtRat stT (rwPtr + 96#64) mr ⋆ _) mT)
        have hSl5 := sep_mono (P := BigRat.AtRat stT (rwPtr + 112#64) (1 / 2))
          (P' := BigRat.Slot (rwPtr + 112#64)) (fun _ h => q_bigRatAtRat_to_slot h)
          (by framecalc using hSl4 : (BigRat.AtRat stT (rwPtr + 112#64) (1 / 2) ⋆ _) mT)
        have hCol := dfs_collapse_to_err (ivals := ivals) (encs := encs)
          (stk := rest) (deg := deg) (m := mT) (by omega) (by omega) (by omega) hstCapLt hwsLen
          (by rw [hivL, henL]; framecalc using hSl5)
        exact hToErr stT mT hwfT hExt0T (by framecalc using hCol)
      · -- Push `(mr, cur_hi)` if `vmr > vhi`, `(ml, mr)`, `(cur_lo, ml)` if `vlo > vml`!
        let vmlN := sturmVarList S ml
        let vmrN := sturmVarList S mr
        have hvmlLtS : sturmVarList S ml ≤ S.length := dfs_sturm_var_lt_bound
        have hvmrLtS : sturmVarList S mr ≤ S.length := dfs_sturm_var_lt_bound
        let rIt : DfsItem := ⟨mr, top.hi, vmrN, top.vhi⟩
        let mIt : DfsItem := ⟨ml, mr, vmlN, vmrN⟩
        let lIt : DfsItem := ⟨top.lo, ml, top.vlo, vmlN⟩
        let addR : List DfsItem := if top.vhi < vmrN then [rIt] else []
        let addL : List DfsItem := if vmlN < top.vlo then [lIt] else []
        obtain ⟨hvmrGe, hvmrLt, hvmlLe, hStk', hLeft', hSum', hMeas'⟩ :=
          dfs_sm_zero_push_math hδ hSturm hSimp hStkWf hLeft hGe2 hLoMl hMlMr hMrHi hMlNe hMrNe hD1
        have hsp3Le : rest.length + 3 ≤ stCap := by
          have h3 : (sp - 1 + biOne).toNat = rest.length + 3 := by
            rw [BitVec.toNat_add, hsp1, show biOne.toNat = 3 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hspFit3; omega
        -- `G[1]` (`J20(1)` `sp1`) after `if (vmr > vhi)`
        refine wp_join_vars1 (fun sp1 m1 =>
          ∃ wsV1 : List (BitVec 64),
            sp1.toNat = (rest ++ addR).length ∧ wsV1.length = 2 * stCap ∧
            DfsVStackWf (rest ++ addR) wsV1 ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stT ar2
              (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
             QqbarIsoIntervalArrayAt stT tmpIvPtr ivals ⋆
             QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
               found.toNat) ⋆
             AcbArrayAt stT tmpEncPtr encs ⋆
             AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
             QqbarIsoIntervalArrayAt stT ivStPtr ((rest ++ addR).map fun e => (e.lo, e.hi)) ⋆
             QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * sp1.toNat)) (stCap -
               sp1.toNat) ⋆
             array64 vStPtr wsV1 ⋆
             BigRat.Slot rwPtr ⋆ BigRat.AtRat stT (rwPtr + 16#64) top.lo ⋆
             BigRat.AtRat stT (rwPtr + 32#64) top.hi ⋆ BigRat.Slot (rwPtr + 48#64) ⋆
             BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.AtRat stT (rwPtr + 80#64) ml ⋆
             BigRat.AtRat stT (rwPtr + 96#64) mr ⋆ BigRat.AtRat stT (rwPtr + 112#64) (1 / 2) ⋆
             MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stT sturmPtr S) dSturm ⋆ R) m1) ?_ ?_
        · rintro _ sp1 m1 ⟨wsV1, hsp1Len, hws1Len, hVWf1, hm1⟩
          have hsp1Lt : sp1.toNat < stCap := by
            rw [hsp1Len, List.length_append]; simp only [addR]; split <;> simp <;> omega
          -- Push `(ml, mr)` unconditionally!
          refine dfs_push_call hPush hwfT hsp1Len.symm hsp1Lt hstCapLt hws1Len
            (by framecalc using hm1) (fun m1' hm1' => ?_)
          obtain ⟨hsM1, hsM2, hwsM, hVWfM, hmM'⟩ :=
            dfs_push_step_mem (e := mIt) (m := m1') (by omega) hws1Len hVWf1
              (by rw [hsp1Len] at hm1'; framecalc using hm1')
          have h16a : 2 * sp1 * 8 = BitVec.ofNat 64 (16 * (rest ++ addR).length) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_mul, hsp1Len, BitVec.toNat_ofNat,
              show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
          have h16b : (2 * sp1 + 1) * 8 = BitVec.ofNat 64 (16 * (rest ++ addR).length + 8) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, hsp1Len, BitVec.toNat_ofNat,
              show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
              show (8 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          wp_unfold; rw [h16a, h16b, hvmlEq, hvmrEq]
          refine ⟨hsM1, hsM2, ?_⟩
          generalize storeMem (storeMem m1' i64
            (vStPtr + BitVec.ofNat 64 (16 * (rest ++ addR).length)) (BitVec.ofNat 64 vmlN))
            i64 (vStPtr +
              BitVec.ofNat 64 (16 * (rest ++ addR).length + 8)) (BitVec.ofNat 64 vmrN) =
              mM at hmM' ⊢
          have hspMLen : (sp1 + 1).toNat = (rest ++ addR ++ [mIt]).length := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), hsp1Len]; simp; omega
          -- `G[1]` (`J24(1)` `sp3`) after `if (vlo > vml)`
          refine wp_join_vars1 (fun sp3 m3 =>
            ∃ wsV3 : List (BitVec 64),
              sp3.toNat = (rest ++ addR ++ [mIt] ++ addL).length ∧
              wsV3.length = 2 * stCap ∧
              DfsVStackWf (rest ++ addR ++ [mIt] ++ addL) wsV3 ∧
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stT ar2
                (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
               QqbarIsoIntervalArrayAt stT tmpIvPtr ivals ⋆
               QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
                 found.toNat) ⋆
               AcbArrayAt stT tmpEncPtr encs ⋆
               AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
               QqbarIsoIntervalArrayAt stT ivStPtr ((rest ++ addR ++ [mIt] ++ addL).map fun e =>
                 (e.lo, e.hi)) ⋆
               QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * sp3.toNat)) (stCap -
                 sp3.toNat) ⋆
               array64 vStPtr wsV3 ⋆
               BigRat.Slot rwPtr ⋆ BigRat.AtRat stT (rwPtr + 16#64) top.lo ⋆
               BigRat.AtRat stT (rwPtr + 32#64) top.hi ⋆ BigRat.Slot (rwPtr + 48#64) ⋆
               BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.AtRat stT (rwPtr + 80#64) ml ⋆
               BigRat.AtRat stT (rwPtr + 96#64) mr ⋆ BigRat.AtRat stT (rwPtr + 112#64) (1 / 2) ⋆
               MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stT sturmPtr S) dSturm ⋆ R) m3) ?_ ?_
          · rintro _ sp3 m3 ⟨wsV3, hsp3Len, hws3Len, hVWf3, hm3⟩
            have hSl1 := sep_mono (P := BigRat.AtRat stT (rwPtr + 16#64) top.lo)
              (P' := BigRat.Slot (rwPtr + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hm3 : (BigRat.AtRat stT (rwPtr + 16#64) top.lo ⋆ _) m3)
            have hSl2 := sep_mono (P := BigRat.AtRat stT (rwPtr + 32#64) top.hi)
              (P' := BigRat.Slot (rwPtr + 32#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hSl1 : (BigRat.AtRat stT (rwPtr + 32#64) top.hi ⋆ _) m3)
            have hSl3 := sep_mono (P := BigRat.AtRat stT (rwPtr + 80#64) ml)
              (P' := BigRat.Slot (rwPtr + 80#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hSl2 : (BigRat.AtRat stT (rwPtr + 80#64) ml ⋆ _) m3)
            have hSl4 := sep_mono (P := BigRat.AtRat stT (rwPtr + 96#64) mr)
              (P' := BigRat.Slot (rwPtr + 96#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hSl3 : (BigRat.AtRat stT (rwPtr + 96#64) mr ⋆ _) m3)
            have hAddLe : (rest ++ addR ++ [mIt] ++ addL).length ≤ stCap := by
              simp only [List.length_append, List.length_singleton, addR, addL]
              split <;> split <;> simp <;> omega
            exact hJ14 sp3 errT m3 ⟨_, hMeasEq.symm ▸ hMeas',
              stT, Or.inl hErrTZ, hwfT, hExt0T, fun _ =>
                ⟨rest ++ addR ++ [mIt] ++ addL, ivals, encs, rs0, wsV3, rfl, hsp3Len.symm,
                 by dsimp only; omega, hfLe, hivL, henL, hrsL, hws3Len, hVWf3, hStk', hOutWf,
                   hLeft',
                 by dsimp only [addR, addL, rIt, mIt, lIt, vmlN, vmrN] at *; omega, by
                   framecalc using hSl4⟩,
              fun h => absurd (hErrTZ.symm.trans h) (by decide)⟩
          · intro _ hJ24
            fbranch hvloGtL hvloLeL
            · have hltL : vmlN < top.vlo := by
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
                    omega)] at hvloGtL; exact hvloGtL
              have hAddL : addL = [lIt] := by simp [addL, hltL]
              have hspMLt : (sp1 + 1).toNat < stCap := by
                rw [hspMLen]; simp only [List.length_append, List.length_singleton, addR]
                split <;> simp <;> omega
              refine dfs_push_call hPush hwfT hspMLen.symm hspMLt hstCapLt hwsM
                (by rw [hspMLen]; framecalc using hmM') (fun m2' hm2' => ?_)
              obtain ⟨hsL1, hsL2, hws3Len, hVWf3, hm3'⟩ :=
                dfs_push_step_mem (e := lIt) (m := m2') (by omega) hwsM hVWfM
                  (by rw [hspMLen] at hm2'; framecalc using hm2')
              have h16c : 2 * (sp1 + 1) * 8 =
                BitVec.ofNat 64 (16 * (rest ++ addR ++ [mIt]).length) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_mul, hspMLen, BitVec.toNat_ofNat,
                  show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]; omega
              have h16d : (2 * (sp1 + 1) + 1) * 8 =
                BitVec.ofNat 64 (16 * (rest ++ addR ++ [mIt]).length + 8) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, hspMLen,
                  BitVec.toNat_ofNat,
                  show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
                  show (8 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              wp_unfold; rw [h16c, h16d]
              refine ⟨hsL1, hsL2, ?_⟩
              have hsp3Nat : (sp1 + 1 + 1).toNat = (rest ++ addR ++ [mIt] ++ addL).length := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega), hspMLen, hAddL]; simp; omega
              exact hJ24 (sp1 + 1 + 1) _ ⟨_, hsp3Nat, hws3Len,
                by rw [hAddL]; exact hVWf3,
                by rw [hsp3Nat, hAddL]; framecalc using hm3'⟩
            · have hgeL : ¬ vmlN < top.vlo := by
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvloLeL; omega
              have hAddL : addL = [] := by simp [addL, hgeL]
              exact hJ24 (sp1 + 1) mM ⟨_, by rw [hAddL, List.append_nil]; exact hspMLen,
                hwsM, by rw [hAddL, List.append_nil]; exact hVWfM,
                by rw [hAddL, List.append_nil, hspMLen]; framecalc using hmM'⟩
        · intro _ hJ20
          fbranch hvmrGtH hvmrLeH
          · have hltR : top.vhi < vmrN := by
              rw [hvmrEq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvmrGtH; exact hvmrGtH
            have hAddR : addR = [rIt] := by simp [addR, hltR]
            refine dfs_push_call hPush hwfT hsp1.symm (by omega) hstCapLt hwsLen
              (by rw [hsp1]; framecalc using hmT) (fun m1' hm1' => ?_)
            obtain ⟨hs1, hs2, hws1Len, hVWf1, hm1''⟩ :=
              dfs_push_step_mem (e := rIt) (m := m1') (by omega) hwsLen hVWfRest
                (by rw [hsp1] at hm1'; framecalc using hm1')
            wp_unfold; rw [hsp16, hsp16_8, hvmrEq]
            refine ⟨hs1, hs2, ?_⟩
            have hsp1Nat : (sp - 1 + 1).toNat = (rest ++ addR).length := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega), hsp1, hAddR]; simp
            exact hJ20 (sp - 1 + 1) _ ⟨_, hsp1Nat, hws1Len,
              by rw [hAddR]; exact hVWf1,
              by rw [hsp1Nat, hAddR]; framecalc using hm1''⟩
          · have hgeR : ¬ top.vhi < vmrN := by
              rw [hvmrEq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvmrLeH; omega
            have hAddR : addR = [] := by simp [addR, hgeR]
            exact hJ20 (sp - 1) mT ⟨wsV, by rw [hAddR, List.append_nil]; exact hsp1,
              hwsLen, by rw [hAddR, List.append_nil]; exact hVWfRest,
              by rw [hAddR, List.append_nil, hsp1]; framecalc using hmT⟩

@[expose] def dfsSmZeroExpr {rs : List Ty}
    (poolPtr sturmPtr ivStPtr vStPtr scnt rwPtr rw1 rw2 rw3 rw4 rw5 rw6 rw7
      spm1 found err vloBv vhiBv stCapBv : BitVec 64)
    (J8 : Cont [i64, i64, i64]) (J14 : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub" (Arg.var poolPtr, Arg.var rw4,
    Arg.var rw2, Arg.var rw1, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ()))
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul" (Arg.var poolPtr,
    Arg.var rw4, Arg.var rw4, Arg.var rw7, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ()))
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul" (Arg.var poolPtr,
    Arg.var rw4, Arg.var rw4, Arg.var rw7, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ()))
    (Expr.group (sig := [[i64, i64, i64, i64, i64]]) (fun _Js => Blocks.cons (fun p =>
    dfsTriesExitPushExpr ivStPtr vStPtr rw1 rw2 rw5 rw6 spm1 found vloBv vhiBv stCapBv p.fst
    p.snd.fst p.snd.snd.fst p.snd.snd.snd.fst J8 J14) Blocks.nil) fun Js =>
    dfsTriesLoopExpr poolPtr sturmPtr scnt rwPtr rw3 rw4 rw5 rw6 rw7 err Js.fst)))

theorem dfs_sm_zero_branch_wp {rs : List Ty} {Γ : Env}
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hPush : Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr rwPtr scnt sp found err : BitVec 64}
    {scrCap deg stCap total meas : Nat} {st stS : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {S : List FmpzPoly} {B : Int} {δ : Rat} {hδ : 0 < δ}
    {rest : List DfsItem} {top : DfsItem} {ivals : List (Rat × Rat)}
    {encs : List AcbVal} {rs0 : List CReal} {wsV : List (BitVec 64)}
    {dSturm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS : Mem 64}
    {Q : Post rs} {X : XPost}
    {J8 : Cont [i64, i64, i64]} {J14 : Cont [i64, i64]}
    (hPge2 : 2 ≤ P.length) (hPlenLt : P.length < 2 ^ 54) (hPnorm : zPolyIsNormal P)
    (hPne : P ≠ []) (hSimp : ZPolySimpleRoots P)
    (hSturm : IsSturmChain S P) (hSlenLt : S.length < 2 ^ 54) (hscntEq : scnt.toNat = S.length)
    (hdegEq : deg = P.length - 1) (hstCapEq : stCap = 2 * deg + 8)
    (hGap : ∀ (a b : Rat), a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
      2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a)
    (hMeasEq : meas = dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) (rest ++ [top]))
    (hsp1 : (sp - 1).toNat = rest.length) (hstkLen : rest.length + 1 = sp.toNat)
    (hspLe : sp.toNat ≤ stCap) (hfLe : found.toNat ≤ deg)
    (hivL : ivals.length = found.toNat) (henL : encs.length = found.toNat) (hrsL : rs0.length =
      found.toNat)
    (hwsLen : wsV.length = 2 * stCap)
    (hVWf : DfsVStackWf (rest ++ [top]) wsV)
    (hStkWf : DfsStackWf P S B (rest ++ [top]))
    (hOutWf : DfsOutWf P ivals encs rs0)
    (hLeft : DfsOutLeftOfStack ivals (rest ++ [top]))
    (hTotL : found.toNat + dfsSumVar (rest ++ [top]) = total)
    (hTopWf : DfsItemWf P S B top)
    (hGe2 : 2 ≤ top.vlo - top.vhi) (herrZ : err = 0#64)
    (hMidZero : evalZPoly P ((top.lo + top.hi) / 2) = 0)
    (hwfS : stS.Wf) (hExt0S : st.Extends stS)
    (hS6 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS ar2
      (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
      QqbarIsoIntervalArrayAt stS tmpIvPtr ivals ⋆
      QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
      AcbArrayAt stS tmpEncPtr encs ⋆
      AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      QqbarIsoIntervalArrayAt stS ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
      array64 vStPtr wsV ⋆
      BigRat.Slot rwPtr ⋆ BigRat.AtRat stS (rwPtr + 16#64) top.lo ⋆
      BigRat.AtRat stS (rwPtr + 32#64) top.hi ⋆
      BigRat.AtRat stS (rwPtr + 48#64) ((top.lo + top.hi) / 2) ⋆
      BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
      BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.AtRat stS (rwPtr + 112#64) (1 / 2) ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stS sturmPtr S) dSturm ⋆ R) mS)
    (hToErr : ∀ (stX : PoolState) (mX : Mem 64), stX.Wf → st.Extends stX →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
        (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
       QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
       MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
       BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
       BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
       BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX →
      J8 (sp - 1, found, 1#64, ()) mX)
    (hJ14 : ∀ spN errN mN,
      (∃ measN : Nat, measN < meas ∧
        DfsLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
          tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr scrCap deg stCap total
          st ar ar2 P S B δ hδ dSturm R measN (spN, found, errN, ()) mN) →
      J14 (spN, errN, ()) mN) :
    wp Γ Q X (dfsSmZeroExpr poolPtr sturmPtr ivStPtr vStPtr scnt rwPtr
      (rwPtr + 16#64) (rwPtr + 32#64) (rwPtr + 48#64) (rwPtr + 64#64)
      (rwPtr + 80#64) (rwPtr + 96#64) (rwPtr + 112#64)
      (sp - 1) found err (BitVec.ofNat 64 top.vlo) (BitVec.ofNat 64 top.vhi)
      (BitVec.ofNat 64 stCap) J8 J14) mS := by
  have hstCapLt : stCap < 2 ^ 56 := by omega
  unfold dfsSmZeroExpr
  let mid := (top.lo + top.hi) / 2
  refine dfs_br_bin_disj_call hBrSub hwfS (by framecalc using hS6)
    (fun rcD1 stD1 mD1 _ hwfD1 hExtSD1 => ⟨?_, ?_⟩)
  · rintro rfl hmD1
    have hExt0D1 := PoolState.Extends.trans hExt0S hExtSD1
    have hD1a := sep_mono (P' := QqbarIsoIntervalArrayAt stD1 tmpIvPtr ivals)
      (fun _ h => QqbarIsoIntervalArrayAt.mono hExtSD1 h)
      (by framecalc using hmD1 : (QqbarIsoIntervalArrayAt stS tmpIvPtr ivals ⋆ _) mD1)
    have hD1b := sep_mono (P' := AcbArrayAt stD1 tmpEncPtr encs)
      (fun _ h => AcbArrayAt.mono hExtSD1 h)
      (by framecalc using hD1a : (AcbArrayAt stS tmpEncPtr encs ⋆ _) mD1)
    have hD1c :=
      sep_mono (P' := QqbarIsoIntervalArrayAt stD1 ivStPtr (rest.map fun e => (e.lo, e.hi)))
      (fun _ h => QqbarIsoIntervalArrayAt.mono hExtSD1 h)
      (by
        framecalc using hD1b : (QqbarIsoIntervalArrayAt stS ivStPtr (rest.map fun e => (e.lo,
        e.hi)) ⋆ _) mD1)
    have hD1d := sep_mono (P' := BigRat.AtRat stD1 (rwPtr + 48#64) mid)
      (fun _ h => BigRat.AtRat.mono hExtSD1 h)
      (by framecalc using hD1c : (BigRat.AtRat stS (rwPtr + 48#64) mid ⋆ _) mD1)
    have hD1e := sep_mono (P' := BigRat.AtRat stD1 (rwPtr + 112#64) (1 / 2))
      (fun _ h => BigRat.AtRat.mono hExtSD1 h)
      (by framecalc using hD1d : (BigRat.AtRat stS (rwPtr + 112#64) (1 / 2) ⋆ _) mD1)
    have hD1f := sep_mono (P' := WithDom (FmpzPolyArrayAt stD1 sturmPtr S) dSturm)
      (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtSD1 ha, hb⟩)
      (by framecalc using hD1e : (WithDom (FmpzPolyArrayAt stS sturmPtr S) dSturm ⋆ _) mD1)
    fbranch hd1Z hd1Nz
    · exact absurd hd1Z (by decide)
    · refine dfs_br_bin_inplaceL_call hBrMul hwfD1 (by framecalc using hD1f)
        (fun rcD2 stD2 mD2 _ hwfD2 hExtD12 => ⟨?_, ?_⟩)
      · rintro rfl hmD2
        have hExt0D2 := PoolState.Extends.trans hExt0D1 hExtD12
        have hD2a := sep_mono (P' := QqbarIsoIntervalArrayAt stD2 tmpIvPtr ivals)
          (fun _ h => QqbarIsoIntervalArrayAt.mono hExtD12 h)
          (by framecalc using hmD2 : (QqbarIsoIntervalArrayAt stD1 tmpIvPtr ivals ⋆ _) mD2)
        have hD2b := sep_mono (P' := AcbArrayAt stD2 tmpEncPtr encs)
          (fun _ h => AcbArrayAt.mono hExtD12 h)
          (by framecalc using hD2a : (AcbArrayAt stD1 tmpEncPtr encs ⋆ _) mD2)
        have hD2c :=
          sep_mono (P' := QqbarIsoIntervalArrayAt stD2 ivStPtr (rest.map fun e => (e.lo, e.hi)))
          (fun _ h => QqbarIsoIntervalArrayAt.mono hExtD12 h)
          (by
            framecalc using hD2b : (QqbarIsoIntervalArrayAt stD1 ivStPtr (rest.map fun e => (e.lo,
            e.hi)) ⋆ _) mD2)
        have hD2d := sep_mono (P' := BigRat.AtRat stD2 (rwPtr + 16#64) top.lo)
          (fun _ h => BigRat.AtRat.mono hExtD12 h)
          (by framecalc using hD2c : (BigRat.AtRat stD1 (rwPtr + 16#64) top.lo ⋆ _) mD2)
        have hD2e := sep_mono (P' := BigRat.AtRat stD2 (rwPtr + 32#64) top.hi)
          (fun _ h => BigRat.AtRat.mono hExtD12 h)
          (by framecalc using hD2d : (BigRat.AtRat stD1 (rwPtr + 32#64) top.hi ⋆ _) mD2)
        have hD2f := sep_mono (P' := BigRat.AtRat stD2 (rwPtr + 48#64) mid)
          (fun _ h => BigRat.AtRat.mono hExtD12 h)
          (by framecalc using hD2e : (BigRat.AtRat stD1 (rwPtr + 48#64) mid ⋆ _) mD2)
        have hD2g := sep_mono (P' := WithDom (FmpzPolyArrayAt stD2 sturmPtr S) dSturm)
          (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtD12 ha, hb⟩)
          (by framecalc using hD2f : (WithDom (FmpzPolyArrayAt stD1 sturmPtr S) dSturm ⋆ _) mD2)
        fbranch hd2Z hd2Nz
        · exact absurd hd2Z (by decide)
        · refine dfs_br_bin_inplaceL_call hBrMul hwfD2 (by framecalc using hD2g)
            (fun rcD3 stD3 mD3 _ hwfD3 hExtD23 => ⟨?_, ?_⟩)
          · rintro rfl hmD3
            have hExt0D3 := PoolState.Extends.trans hExt0D2 hExtD23
            have hD3a := sep_mono (P' := QqbarIsoIntervalArrayAt stD3 tmpIvPtr ivals)
              (fun _ h => QqbarIsoIntervalArrayAt.mono hExtD23 h)
              (by framecalc using hmD3 : (QqbarIsoIntervalArrayAt stD2 tmpIvPtr ivals ⋆ _) mD3)
            have hD3b := sep_mono (P' := AcbArrayAt stD3 tmpEncPtr encs)
              (fun _ h => AcbArrayAt.mono hExtD23 h)
              (by framecalc using hD3a : (AcbArrayAt stD2 tmpEncPtr encs ⋆ _) mD3)
            have hD3c :=
              sep_mono (P' := QqbarIsoIntervalArrayAt stD3 ivStPtr (rest.map fun e => (e.lo, e.hi)))
              (fun _ h => QqbarIsoIntervalArrayAt.mono hExtD23 h)
              (by
                framecalc using hD3b : (QqbarIsoIntervalArrayAt stD2 ivStPtr (rest.map fun e =>
                (e.lo, e.hi)) ⋆ _) mD3)
            have hD3d := sep_mono (P' := BigRat.AtRat stD3 (rwPtr + 16#64) top.lo)
              (fun _ h => BigRat.AtRat.mono hExtD23 h)
              (by framecalc using hD3c : (BigRat.AtRat stD2 (rwPtr + 16#64) top.lo ⋆ _) mD3)
            have hD3e := sep_mono (P' := BigRat.AtRat stD3 (rwPtr + 32#64) top.hi)
              (fun _ h => BigRat.AtRat.mono hExtD23 h)
              (by framecalc using hD3d : (BigRat.AtRat stD2 (rwPtr + 32#64) top.hi ⋆ _) mD3)
            have hD3f := sep_mono (P' := BigRat.AtRat stD3 (rwPtr + 48#64) mid)
              (fun _ h => BigRat.AtRat.mono hExtD23 h)
              (by framecalc using hD3e : (BigRat.AtRat stD2 (rwPtr + 48#64) mid ⋆ _) mD3)
            have hD3g := sep_mono (P' := WithDom (FmpzPolyArrayAt stD3 sturmPtr S) dSturm)
              (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtD23 ha, hb⟩)
              (by framecalc using hD3f : (WithDom (FmpzPolyArrayAt stD2 sturmPtr S) dSturm ⋆ _) mD3)
            fbranch hd3Z hd3Nz
            · exact absurd hd3Z (by decide)
            · -- `G[5]` (`J16(5)` `(errT, vml, vmr, brk, tries)`) exit of `tries` loop!
              refine wp_join_group (DfsTriesExitInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
                tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr found scrCap deg stCap
                st ar ar2 P S dSturm R rest top ivals encs wsV) ?_ ?_
              · rintro _ ⟨errT, vml, vmr, brk, _, ⟨⟩⟩ mT ⟨stT, hwfT, hExt0T, hTOk, hTErr, hbrk01⟩
                exact dfs_tries_exit_push_wp hPush hPge2 hPlenLt hSimp hSturm hSlenLt hdegEq
                  hstCapEq hGap hMeasEq hsp1
                  hstkLen hspLe hfLe hivL henL hrsL hwsLen hVWf hStkWf hOutWf hLeft hTotL
                  hTopWf hGe2 herrZ hwfT hExt0T hbrk01 hTOk hTErr hToErr hJ14
              · intro J16 hJ16
                have hJ16_5 : ∀ eT v1 v2 bT tT mT,
                    DfsTriesExitInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr
                      sturmPtr ivStPtr vStPtr rwPtr found scrCap deg stCap st ar ar2 P S dSturm R
                      rest top ivals encs wsV (eT, v1, v2, bT, tT, ()) mT →
                    J16 (eT, v1, v2, bT, tT, ()) mT :=
                  fun eT v1 v2 bT tT mT h => hJ16 (eT, v1, v2, bT, tT, ()) mT h
                -- `G[3]` (`J18(3)` `(vml, vmr, tries)`) `while (tries < 64)`!
                exact dfs_tries_loop_wp hSturmVar hEvalSgn hBrSub hBrAdd hBrMul hPge2 hPlenLt
                  hPnorm hPne hSimp hSturm hSlenLt hscntEq hdegEq hstCapEq hTopWf (by
                    omega) hfLe hivL henL
                  hwsLen hMidZero herrZ hwfD3 hExt0D3 (by framecalc using hD3g) hJ16_5
          · rintro rfl hmD3
            have hExt0D3 := PoolState.Extends.trans hExt0D2 hExtD23
            have hD3a :=
              sep_mono (P' := WithDom (FmpzPolyArrayAt stD3 sturmPtr S) dSturm) (fun _ ⟨ha,
              hb⟩ => ⟨FmpzPolyArrayAt.mono hExtD23 ha, hb⟩) (by
              framecalc using hmD3 : (WithDom (FmpzPolyArrayAt stD2 sturmPtr S) dSturm ⋆ _) mD3)
            have a1 :=
              sep_mono (P := BigRat.AtRat stD2 (rwPtr + 16#64) top.lo) (P' :=
              BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using hD3a : (BigRat.AtRat stD2 (rwPtr + 16#64) top.lo ⋆ _) mD3)
            have a2 :=
              sep_mono (P := BigRat.AtRat stD2 (rwPtr + 32#64) top.hi) (P' :=
              BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a1 : (BigRat.AtRat stD2 (rwPtr + 32#64) top.hi ⋆ _) mD3)
            have a3 :=
              sep_mono (P := BigRat.AtRat stD2 (rwPtr + 48#64) mid) (P' :=
              BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a2 : (BigRat.AtRat stD2 (rwPtr + 48#64) mid ⋆ _) mD3)
            have a4 :=
              sep_mono (P := BigRat.AtRat stD3 (rwPtr + 112#64) (1 / 2)) (P' :=
              BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a3 : (BigRat.AtRat stD3 (rwPtr + 112#64) (1 / 2) ⋆ _) mD3)
            have hCol :=
              dfs_collapse_to_err (ivals := ivals) (encs := encs) (stk := rest) (deg := deg) (m :=
              mD3) (by omega) (by omega) (by omega) hstCapLt hwsLen (by
              rw [hivL, henL]; framecalc using a4)
            fbranch hd3Z hd3Nz
            · exact hToErr stD3 mD3 hwfD3 hExt0D3 (by framecalc using hCol)
            · exact absurd rfl hd3Nz
      · rintro rfl hmD2
        have hExt0D2 := PoolState.Extends.trans hExt0D1 hExtD12
        have hD2a :=
          sep_mono (P' := WithDom (FmpzPolyArrayAt stD2 sturmPtr S) dSturm) (fun _ ⟨ha,
          hb⟩ => ⟨FmpzPolyArrayAt.mono hExtD12 ha, hb⟩) (by
          framecalc using hmD2 : (WithDom (FmpzPolyArrayAt stD1 sturmPtr S) dSturm ⋆ _) mD2)
        have a1 :=
          sep_mono (P := BigRat.AtRat stD1 (rwPtr + 16#64) top.lo) (P' :=
          BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using hD2a : (BigRat.AtRat stD1 (rwPtr + 16#64) top.lo ⋆ _) mD2)
        have a2 :=
          sep_mono (P := BigRat.AtRat stD1 (rwPtr + 32#64) top.hi) (P' :=
          BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using a1 : (BigRat.AtRat stD1 (rwPtr + 32#64) top.hi ⋆ _) mD2)
        have a3 :=
          sep_mono (P := BigRat.AtRat stD1 (rwPtr + 48#64) mid) (P' :=
          BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using a2 : (BigRat.AtRat stD1 (rwPtr + 48#64) mid ⋆ _) mD2)
        have a4 :=
          sep_mono (P := BigRat.AtRat stD2 (rwPtr + 112#64) (1 / 2)) (P' :=
          BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
          framecalc using a3 : (BigRat.AtRat stD2 (rwPtr + 112#64) (1 / 2) ⋆ _) mD2)
        have hCol :=
          dfs_collapse_to_err (ivals := ivals) (encs := encs) (stk := rest) (deg := deg) (m :=
          mD2) (by omega) (by omega) (by omega) hstCapLt hwsLen (by
          rw [hivL, henL]; framecalc using a4)
        fbranch hd2Z hd2Nz
        · exact hToErr stD2 mD2 hwfD2 hExt0D2 (by framecalc using hCol)
        · exact absurd rfl hd2Nz
  · rintro rfl hmD1
    have hExt0D1 := PoolState.Extends.trans hExt0S hExtSD1
    have hD1a :=
      sep_mono (P' := WithDom (FmpzPolyArrayAt stD1 sturmPtr S) dSturm) (fun _ ⟨ha,
      hb⟩ => ⟨FmpzPolyArrayAt.mono hExtSD1 ha, hb⟩) (by
      framecalc using hmD1 : (WithDom (FmpzPolyArrayAt stS sturmPtr S) dSturm ⋆ _) mD1)
    have a1 :=
      sep_mono (P := BigRat.AtRat stD1 (rwPtr + 16#64) top.lo) (P' :=
      BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
      framecalc using hD1a : (BigRat.AtRat stD1 (rwPtr + 16#64) top.lo ⋆ _) mD1)
    have a2 :=
      sep_mono (P := BigRat.AtRat stD1 (rwPtr + 32#64) top.hi) (P' :=
      BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
      framecalc using a1 : (BigRat.AtRat stD1 (rwPtr + 32#64) top.hi ⋆ _) mD1)
    have a3 :=
      sep_mono (P := BigRat.AtRat stS (rwPtr + 48#64) mid) (P' :=
      BigRat.Slot (rwPtr + 48#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
      framecalc using a2 : (BigRat.AtRat stS (rwPtr + 48#64) mid ⋆ _) mD1)
    have a4 :=
      sep_mono (P := BigRat.AtRat stS (rwPtr + 112#64) (1 / 2)) (P' :=
      BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
      framecalc using a3 : (BigRat.AtRat stS (rwPtr + 112#64) (1 / 2) ⋆ _) mD1)
    have hCol :=
      dfs_collapse_to_err (ivals := ivals) (encs := encs) (stk := rest) (deg := deg) (m := mD1) (by
      omega) (by omega) (by omega) hstCapLt hwsLen (by rw [hivL, henL]; framecalc using a4)
    fbranch hd1Z hd1Nz
    · exact hToErr stD1 mD1 hwfD1 hExt0D1 (by framecalc using hCol)
    · exact absurd rfl hd1Nz

@[expose] def dfsSmNonzeroExpr {rs : List Ty}
    (poolPtr sturmPtr ivStPtr vStPtr scnt rwPtr rw1 rw2 rw3
      spm1 found err vloBv vhiBv stCapBv : BitVec 64)
    (J8 : Cont [i64, i64, i64]) (J14 : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_sturm_var" (Arg.var poolPtr,
    Arg.var rwPtr, Arg.var sturmPtr, Arg.var scnt, Arg.var rw3, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 18446744073709551615, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
    (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var vloBv, ()) } fun p_2 =>
    Expr.jnz (Arg.var p_2.fst)
    (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var vhiBv, ()) } fun p_3 =>
    Expr.jnz (Arg.var p_3.fst)
    (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var spm1, Arg.imm 2,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
      args := (Arg.var p_4.fst, Arg.var stCapBv, ()) } fun p_5 =>
    Expr.jnz (Arg.var p_5.fst)
    (Expr.jump J8 (Arg.var spm1, Arg.var found, Arg.imm 1, ()))
    (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p_6 =>
    Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.jump J14 (Arg.var p.fst, Arg.var err, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args := (Arg.var vloBv,
      Arg.var p.fst, ()) } fun p_7 =>
    Expr.jnz (Arg.var p_7.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := []) "qqbar_sturm_push" (Arg.var ivStPtr, Arg.var vStPtr, Arg.var p_6.fst,
    Arg.var rw1, Arg.var rw3, ()) fun _p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var p_6.fst,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_9.fst, Arg.imm 8,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_10.fst,
      ()) } fun p_11 => Expr.store (t := i64) (Arg.var vloBv) (Arg.var p_11.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var p_6.fst,
      ()) } fun p_12 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_12.fst, Arg.imm 1,
      ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_13.fst, Arg.imm 8,
      ()) } fun p_14 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_14.fst,
      ()) } fun p_15 => Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_15.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_6.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))))
    (Expr.jump Js.fst (Arg.var p_6.fst, ()))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var vhiBv, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := []) "qqbar_sturm_push" (Arg.var ivStPtr, Arg.var vStPtr, Arg.var spm1,
    Arg.var rw3, Arg.var rw2, ()) fun _p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var spm1,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_8.fst, Arg.imm 8,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_9.fst,
      ()) } fun p_10 => Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_10.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var spm1,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p.fst,
      ()) } fun p => Expr.store (t := i64) (Arg.var vhiBv) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var spm1, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ())))) (Expr.jump Js.fst (Arg.var spm1, ()))))))

theorem dfs_sm_nonzero_branch_wp {rs : List Ty} {Γ : Env}
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    (hPush : Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr rwPtr scnt sp found err : BitVec 64}
    {scrCap deg stCap total meas : Nat} {st stS : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {S : List FmpzPoly} {B : Int} {δ : Rat} {hδ : 0 < δ}
    {rest : List DfsItem} {top : DfsItem} {ivals : List (Rat × Rat)}
    {encs : List AcbVal} {rs0 : List CReal} {wsV : List (BitVec 64)}
    {dSturm : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS : Mem 64}
    {Q : Post rs} {X : XPost}
    {J8 : Cont [i64, i64, i64]} {J14 : Cont [i64, i64]}
    (hPge2 : 2 ≤ P.length) (hPlenLt : P.length < 2 ^ 54) (hSimp : ZPolySimpleRoots P)
    (hSturm : IsSturmChain S P)
    (hSlenLt : S.length < 2 ^ 54) (hscntEq : scnt.toNat = S.length)
    (hdegEq : deg = P.length - 1) (hstCapEq : stCap = 2 * deg + 8)
    (hGap : ∀ (a b : Rat), a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
      2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a)
    (hMeasEq : meas = dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) (rest ++ [top]))
    (hsp1 : (sp - 1).toNat = rest.length) (hstkLen : rest.length + 1 = sp.toNat)
    (hspLe : sp.toNat ≤ stCap) (hfLe : found.toNat ≤ deg)
    (hivL : ivals.length = found.toNat) (henL : encs.length = found.toNat) (hrsL : rs0.length =
      found.toNat)
    (hwsLen : wsV.length = 2 * stCap)
    (hVWf : DfsVStackWf (rest ++ [top]) wsV)
    (hStkWf : DfsStackWf P S B (rest ++ [top]))
    (hOutWf : DfsOutWf P ivals encs rs0)
    (hLeft : DfsOutLeftOfStack ivals (rest ++ [top]))
    (hTotL : found.toNat + dfsSumVar (rest ++ [top]) = total)
    (hTopWf : DfsItemWf P S B top)
    (hGe2 : 2 ≤ top.vlo - top.vhi) (herrZ : err = 0#64)
    (hMidNe : evalZPoly P ((top.lo + top.hi) / 2) ≠ 0)
    (hwfS : stS.Wf) (hExt0S : st.Extends stS)
    (hS6 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stS ar2
      (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
      QqbarIsoIntervalArrayAt stS tmpIvPtr ivals ⋆
      QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
      AcbArrayAt stS tmpEncPtr encs ⋆
      AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      QqbarIsoIntervalArrayAt stS ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * rest.length)) (stCap - rest.length) ⋆
      array64 vStPtr wsV ⋆
      BigRat.Slot rwPtr ⋆ BigRat.AtRat stS (rwPtr + 16#64) top.lo ⋆
      BigRat.AtRat stS (rwPtr + 32#64) top.hi ⋆
      BigRat.AtRat stS (rwPtr + 48#64) ((top.lo + top.hi) / 2) ⋆
      BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
      BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.AtRat stS (rwPtr + 112#64) (1 / 2) ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stS sturmPtr S) dSturm ⋆ R) mS)
    (hToErr : ∀ (stX : PoolState) (mX : Mem 64), stX.Wf → st.Extends stX →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
        (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
       QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
       MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
       BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
       BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
       BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
       MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX →
      J8 (sp - 1, found, 1#64, ()) mX)
    (hJ14 : ∀ spN errN mN,
      (∃ measN : Nat, measN < meas ∧
        DfsLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
          tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr scrCap deg stCap total
          st ar ar2 P S B δ hδ dSturm R measN (spN, found, errN, ()) mN) →
      J14 (spN, errN, ()) mN) :
    wp Γ Q X (dfsSmNonzeroExpr poolPtr sturmPtr ivStPtr vStPtr scnt rwPtr
      (rwPtr + 16#64) (rwPtr + 32#64) (rwPtr + 48#64)
      (sp - 1) found err (BitVec.ofNat 64 top.vlo) (BitVec.ofNat 64 top.vhi)
      (BitVec.ofNat 64 stCap) J8 J14) mS := by
  have hstCapLt : stCap < 2 ^ 56 := by omega
  have hVWfRest : DfsVStackWf rest wsV := fun k hk h2 => by
    have h1 := hVWf k (by simp; omega) h2
    simpa [List.getElem_append_left hk] using h1
  have hVloLt : top.vlo ≤ S.length := by
    rw [hTopWf.2.2.2.2.2.1]; exact dfs_sturm_var_lt_bound
  have hsp16 : 2 * (sp - 1) * 8 = BitVec.ofNat 64 (16 * rest.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hsp1, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hsp16_8 : (2 * (sp - 1) + 1) * 8 = BitVec.ofNat 64 (16 * rest.length + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, hsp1, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold dfsSmNonzeroExpr
  refine dfs_sturm_var_ctx_call hSturmVar hwfS hscntEq hSlenLt
    (by framecalc using hS6) (fun vm stV mV hwfV hExtSV hvmRes hmV => ?_)
  have hExt0V := PoolState.Extends.trans hExt0S hExtSV
  have hV1 := sep_mono (P' := QqbarIsoIntervalArrayAt stV tmpIvPtr ivals)
    (fun _ h => QqbarIsoIntervalArrayAt.mono hExtSV h)
    (by framecalc using hmV : (QqbarIsoIntervalArrayAt stS tmpIvPtr ivals ⋆ _) mV)
  have hV2 := sep_mono (P' := AcbArrayAt stV tmpEncPtr encs)
    (fun _ h => AcbArrayAt.mono hExtSV h)
    (by framecalc using hV1 : (AcbArrayAt stS tmpEncPtr encs ⋆ _) mV)
  have hV3 := sep_mono (P' := QqbarIsoIntervalArrayAt stV ivStPtr (rest.map fun e => (e.lo, e.hi)))
    (fun _ h => QqbarIsoIntervalArrayAt.mono hExtSV h)
    (by
      framecalc using hV2 : (QqbarIsoIntervalArrayAt stS ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆
      _) mV)
  have hV4 := sep_mono (P' := BigRat.AtRat stV (rwPtr + 16#64) top.lo)
    (fun _ h => BigRat.AtRat.mono hExtSV h)
    (by framecalc using hV3 : (BigRat.AtRat stS (rwPtr + 16#64) top.lo ⋆ _) mV)
  have hV5 := sep_mono (P' := BigRat.AtRat stV (rwPtr + 32#64) top.hi)
    (fun _ h => BigRat.AtRat.mono hExtSV h)
    (by framecalc using hV4 : (BigRat.AtRat stS (rwPtr + 32#64) top.hi ⋆ _) mV)
  have hV6 := sep_mono (P' := BigRat.AtRat stV (rwPtr + 112#64) (1 / 2))
    (fun _ h => BigRat.AtRat.mono hExtSV h)
    (by framecalc using hV5 : (BigRat.AtRat stS (rwPtr + 112#64) (1 / 2) ⋆ _) mV)
  have hFailV : J8 (sp - 1, found, 1#64, ()) mV :=
    hToErr stV mV hwfV hExt0V (by
      have hCol := dfs_sm_nz_fail_cleanup (ivals := ivals) (encs := encs)
        (rest := rest) (deg := deg) (m := mV) (by omega) (by omega) (by omega) hstCapLt hwsLen
        (by rw [hivL, henL]; framecalc using hV6)
      framecalc using hCol)
  fbranch hvmErr hvmOk
  · exact hFailV
  · fbranch hvmGt hvmLe
    · exact hFailV
    · fbranch hvmLt hvmGe
      · exact hFailV
      · fbranch hspOv hspFit
        · exact hFailV
        · have hvmEq : vm = BitVec.ofNat 64 (sturmVarList S ((top.lo + top.hi) / 2)) := by
            rcases hvmRes with h | h; exact absurd h hvmOk; exact h
          have hvmLtS : sturmVarList S ((top.lo + top.hi) / 2) ≤ S.length := dfs_sturm_var_lt_bound
          let mid := (top.lo + top.hi) / 2
          let vmN := sturmVarList S mid
          have hvmN_eq : vmN = sturmVarList S ((top.lo + top.hi) / 2) := rfl
          let rItem : DfsItem := ⟨mid, top.hi, vmN, top.vhi⟩
          let lItem : DfsItem := ⟨top.lo, mid, top.vlo, vmN⟩
          let addR : List DfsItem := if top.vhi < vmN then [rItem] else []
          let addL : List DfsItem := if vmN < top.vlo then [lItem] else []
          obtain ⟨hvmGeN, hvmLeN, hStk', hLeft', hSum', hMeas'⟩ :=
            dfs_sm_nz_push_math hδ hSturm hSimp hGap hStkWf hLeft hGe2 hMidNe
          have hsp2Le : rest.length + 2 ≤ stCap := by
            have h2 : (sp - 1 + 2).toNat = rest.length + 2 := by
              rw [BitVec.toNat_add, hsp1, show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hspFit; omega
          -- `G[1]` (`J16(1)` `sp1`) after `if (vm > vhi)`
          refine wp_join_vars1 (fun sp1 m1 =>
            ∃ wsV1 : List (BitVec 64),
              sp1.toNat = (rest ++ addR).length ∧ wsV1.length = 2 * stCap ∧
              DfsVStackWf (rest ++ addR) wsV1 ∧
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stV ar2
                (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
               QqbarIsoIntervalArrayAt stV tmpIvPtr ivals ⋆
               QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
                 found.toNat) ⋆
               AcbArrayAt stV tmpEncPtr encs ⋆
               AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
               QqbarIsoIntervalArrayAt stV ivStPtr ((rest ++ addR).map fun e => (e.lo, e.hi)) ⋆
               QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * sp1.toNat)) (stCap -
                 sp1.toNat) ⋆
               array64 vStPtr wsV1 ⋆
               BigRat.Slot rwPtr ⋆ BigRat.AtRat stV (rwPtr + 16#64) top.lo ⋆
               BigRat.AtRat stV (rwPtr + 32#64) top.hi ⋆ BigRat.AtRat stV (rwPtr + 48#64) mid ⋆
               BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
                 BigRat.Slot (rwPtr + 96#64) ⋆
               BigRat.AtRat stV (rwPtr + 112#64) (1 / 2) ⋆
               MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stV sturmPtr S) dSturm ⋆ R) m1) ?_ ?_
          · rintro _ sp1 m1 ⟨wsV1, hsp1Len, hws1Len, hVWf1, hm1⟩
            -- `G[1]` (`J20(1)` `sp2`) after `if (vlo > vm)`
            refine wp_join_vars1 (fun sp2 m2 =>
              ∃ wsV2 : List (BitVec 64),
                sp2.toNat = (rest ++ addR ++ addL).length ∧ wsV2.length = 2 * stCap ∧
                DfsVStackWf (rest ++ addR ++ addL) wsV2 ∧
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stV ar2
                  (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
                 QqbarIsoIntervalArrayAt stV tmpIvPtr ivals ⋆
                 QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * found.toNat)) (deg -
                   found.toNat) ⋆
                 AcbArrayAt stV tmpEncPtr encs ⋆
                 AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
                 QqbarIsoIntervalArrayAt stV ivStPtr ((rest ++ addR ++ addL).map fun e => (e.lo,
                   e.hi)) ⋆
                 QqbarIsoIntervalSlotsAt (ivStPtr + BitVec.ofNat 64 (32 * sp2.toNat)) (stCap -
                   sp2.toNat) ⋆
                 array64 vStPtr wsV2 ⋆
                 BigRat.Slot rwPtr ⋆ BigRat.AtRat stV (rwPtr + 16#64) top.lo ⋆
                 BigRat.AtRat stV (rwPtr + 32#64) top.hi ⋆ BigRat.AtRat stV (rwPtr + 48#64) mid ⋆
                 BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
                   BigRat.Slot (rwPtr + 96#64) ⋆
                 BigRat.AtRat stV (rwPtr + 112#64) (1 / 2) ⋆
                 MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stV sturmPtr S) dSturm ⋆ R) m2) ?_ ?_
            · rintro _ sp2 m2 ⟨wsV2, hsp2Len, hws2Len, hVWf2, hm2⟩
              have hSl1 := sep_mono (P := BigRat.AtRat stV (rwPtr + 16#64) top.lo)
                (P' := BigRat.Slot (rwPtr + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h)
                (by framecalc using hm2 : (BigRat.AtRat stV (rwPtr + 16#64) top.lo ⋆ _) m2)
              have hSl2 := sep_mono (P := BigRat.AtRat stV (rwPtr + 32#64) top.hi)
                (P' := BigRat.Slot (rwPtr + 32#64)) (fun _ h => q_bigRatAtRat_to_slot h)
                (by framecalc using hSl1 : (BigRat.AtRat stV (rwPtr + 32#64) top.hi ⋆ _) m2)
              have hSl3 := sep_mono (P := BigRat.AtRat stV (rwPtr + 48#64) mid)
                (P' := BigRat.Slot (rwPtr + 48#64)) (fun _ h => q_bigRatAtRat_to_slot h)
                (by framecalc using hSl2 : (BigRat.AtRat stV (rwPtr + 48#64) mid ⋆ _) m2)
              have hAddLe : (rest ++ addR ++ addL).length ≤ stCap := by
                simp only [List.length_append, addR, addL]; split <;> split <;> simp <;> omega
              exact hJ14 sp2 err m2 ⟨_, hMeasEq.symm ▸ hMeas',
                stV, Or.inl herrZ, hwfV, hExt0V, fun _ =>
                  ⟨rest ++ addR ++ addL, ivals, encs, rs0, wsV2, rfl, hsp2Len.symm,
                   by dsimp only; omega, hfLe, hivL, henL, hrsL, hws2Len, hVWf2, hStk', hOutWf,
                     hLeft',
                   by dsimp only [addR, addL, rItem, lItem, vmN, mid] at *; omega, by
                     framecalc using hSl3⟩,
                fun h => absurd (herrZ.symm.trans h) (by decide)⟩
            · intro _ hJ20
              fbranch hvloGt hvloLe
              · have hltL : vmN < top.vlo := by
                  rw [hvmEq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
                      omega)] at hvloGt; exact hvloGt
                have hAddL : addL = [lItem] := by simp [addL, hltL]
                have hsp1Lt : sp1.toNat < stCap := by
                  rw [hsp1Len, List.length_append]; simp only [addR]; split <;> simp <;> omega
                refine dfs_push_call hPush hwfV hsp1Len.symm hsp1Lt hstCapLt hws1Len
                  (by framecalc using hm1) (fun m1' hm1' => ?_)
                obtain ⟨hs1, hs2, hws2Len, hVWf2, hm2'⟩ :=
                  dfs_push_step_mem (e := lItem) (m := m1') (by omega) hws1Len hVWf1
                    (by rw [hsp1Len] at hm1'; framecalc using hm1')
                have h16a : 2 * sp1 * 8 = BitVec.ofNat 64 (16 * (rest ++ addR).length) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_mul, hsp1Len, BitVec.toNat_ofNat,
                    show (2 : BitVec 64).toNat = 2 from rfl,
                      show (8 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)]; omega
                have h16b : (2 * sp1 + 1) * 8 = BitVec.ofNat 64 (16 * (rest ++ addR).length + 8) :=
                  by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, hsp1Len,
                    BitVec.toNat_ofNat,
                    show (2 : BitVec 64).toNat = 2 from rfl,
                      show (1 : BitVec 64).toNat = 1 from rfl,
                    show (8 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                wp_unfold; rw [h16a, h16b, hvmEq]
                refine ⟨hs1, hs2, ?_⟩
                have hsp2Nat : (sp1 + 1).toNat = (rest ++ addR ++ addL).length := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega), hsp1Len, hAddL]; simp; omega
                exact hJ20 (sp1 + 1) _ ⟨_, hsp2Nat, hws2Len,
                  by rw [hAddL]; exact hVWf2,
                  by rw [hsp2Nat, hAddL]; framecalc using hm2'⟩
              · have hgeL : ¬ vmN < top.vlo := by
                  rw [hvmEq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvloLe; omega
                have hAddL : addL = [] := by simp [addL, hgeL]
                exact hJ20 sp1 m1 ⟨wsV1, by rw [hAddL, List.append_nil]; exact hsp1Len,
                  hws1Len, by rw [hAddL, List.append_nil]; exact hVWf1,
                  by rw [hAddL, List.append_nil]; framecalc using hm1⟩
          · intro _ hJ16
            fbranch hvmGtH hvmLeH
            · have hltR : top.vhi < vmN := by
                rw [hvmEq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvmGtH; exact hvmGtH
              have hAddR : addR = [rItem] := by simp [addR, hltR]
              refine dfs_push_call hPush hwfV hsp1.symm (by omega) hstCapLt hwsLen
                (by rw [hsp1]; framecalc using hV6) (fun m1' hm1' => ?_)
              obtain ⟨hs1, hs2, hws1Len, hVWf1, hm1''⟩ :=
                dfs_push_step_mem (e := rItem) (m := m1') (by omega) hwsLen hVWfRest
                  (by rw [hsp1] at hm1'; framecalc using hm1')
              wp_unfold; rw [hsp16, hsp16_8, hvmEq]
              refine ⟨hs1, hs2, ?_⟩
              have hsp1Nat : (sp - 1 + 1).toNat = (rest ++ addR).length := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega), hsp1, hAddR]; simp
              exact hJ16 (sp - 1 + 1) _ ⟨_, hsp1Nat, hws1Len,
                by rw [hAddR]; exact hVWf1,
                by rw [hsp1Nat, hAddR]; framecalc using hm1''⟩
            · have hgeR : ¬ top.vhi < vmN := by
                rw [hvmEq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hvmLeH; omega
              have hAddR : addR = [] := by simp [addR, hgeR]
              exact hJ16 (sp - 1) mV ⟨wsV, by rw [hAddR, List.append_nil]; exact hsp1,
                hwsLen, by rw [hAddR, List.append_nil]; exact hVWfRest,
                by rw [hAddR, List.append_nil, hsp1]; framecalc using hV6⟩


end

end LeanQbe.T.Examples.Flint.Proofs
