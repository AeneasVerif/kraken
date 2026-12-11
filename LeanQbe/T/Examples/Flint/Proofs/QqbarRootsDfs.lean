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
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsDfsHelpers
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsDfsBody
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
# FrameCalc WP Proof for `qqbar_sturm_isolate_dfs` (Fn 11) (`Proofs/QqbarRootsDfs.lean`)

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

local macro "dfs_let_step" : tactic =>
  `(tactic| (
    try refine dfs_unbeta ?_
    repeat (first
      | rw [wp_let_sext64] | rw [wp_let_mul64] | rw [wp_let_add64]
      | rw [wp_let_sub64] | rw [Arg.val_var] | rw [Arg.val_imm] | rw [dfs_prod_fst])))

private def dfsMainLoopExpr {rs : List Ty}
    (ctxPtr poolPtr tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr scnt
      rwPtr rw1 rw2 rw3 rw4 rw5 rw6 rw7 degBv stCapBv : BitVec 64)
    (J8 : Cont [i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p.snd.snd.fst, Arg.imm 0, ()) } fun p_2 =>
    Expr.jnz (Arg.var p_2.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_3.fst, Arg.imm 32,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p_4.fst,
      ()) } fun p_5 => Expr.load i64 (Arg.var p_5.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var rw1) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_3.fst, Arg.imm 32,
      ()) } fun p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p_6.fst,
      ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.imm 8,
      ()) } fun p_8 => Expr.load i64 (Arg.var p_8.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw1, Arg.imm 8,
      ()) } fun p_9 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_9.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_3.fst, Arg.imm 32,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p_10.fst,
      ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_11.fst, Arg.imm 16,
      ()) } fun p_12 => Expr.load i64 (Arg.var p_12.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var rw2) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_3.fst, Arg.imm 32,
      ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p_13.fst,
      ()) } fun p_14 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_14.fst, Arg.imm 24,
      ()) } fun p_15 => Expr.load i64 (Arg.var p_15.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw2, Arg.imm 8,
      ()) } fun p_16 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_16.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var p_3.fst,
      ()) } fun p_17 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_17.fst, Arg.imm 8,
      ()) } fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_18.fst,
      ()) } fun p_19 => Expr.load i64 (Arg.var p_19.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var p_3.fst,
      ()) } fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_20.fst, Arg.imm 1,
      ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_21.fst, Arg.imm 8,
      ()) } fun p_22 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_22.fst,
      ()) } fun p_23 => Expr.load i64 (Arg.var p_23.fst) fun ld_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var ld, Arg.var ld_1,
      ()) } fun p_24 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_24.fst, Arg.imm 1, ()) } fun p_25 =>
    Expr.jnz (Arg.var p_25.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
      args := (Arg.var p.snd.fst, Arg.var degBv, ()) } fun p_26 =>
    Expr.jnz (Arg.var p_26.fst)
    (Expr.jump J8 (Arg.var p_3.fst, Arg.var p.snd.fst, Arg.imm 1, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 80,
      ()) } fun p_27 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpEncPtr, Arg.var p_27.fst,
      ()) } fun p_28 =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_bisect_refine_real" (Arg.var ctxPtr, Arg.var p_28.fst,
    Arg.var rw1, Arg.var rw2, Arg.var sturmPtr, ()) fun p_29 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_29.fst, Arg.imm 0, ()) } fun p_30 =>
    Expr.jnz (Arg.var p_30.fst)
    (Expr.jump J8 (Arg.var p_3.fst, Arg.var p.snd.fst, Arg.imm 1, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 32,
      ()) } fun p_31 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpIvPtr, Arg.var p_31.fst,
      ()) } fun p_32 => Expr.load i64 (Arg.var rw1) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_32.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 32,
      ()) } fun p_33 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpIvPtr, Arg.var p_33.fst,
      ()) } fun p_34 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw1, Arg.imm 8,
      ()) } fun p_35 => Expr.load i64 (Arg.var p_35.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_34.fst, Arg.imm 8,
      ()) } fun p_36 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_36.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 32,
      ()) } fun p_37 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpIvPtr, Arg.var p_37.fst,
      ()) } fun p_38 => Expr.load i64 (Arg.var rw2) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_38.fst, Arg.imm 16,
      ()) } fun p_39 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_39.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.snd.fst, Arg.imm 32,
      ()) } fun p_40 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpIvPtr, Arg.var p_40.fst,
      ()) } fun p_41 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw2, Arg.imm 8,
      ()) } fun p_42 => Expr.load i64 (Arg.var p_42.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_41.fst, Arg.imm 24,
      ()) } fun p_43 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_43.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.snd.fst, Arg.imm 1,
      ()) } fun p_44 =>
    Expr.jump Js.fst (Arg.var p_3.fst, Arg.var p_44.fst, Arg.var p.snd.snd.fst,
    ()))))))))
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_br_mid" (Arg.var poolPtr,
    Arg.var rw3, Arg.var rw1, Arg.var rw2, ()) fun p_26 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_26.fst, Arg.imm 0, ()) } fun p_27 =>
    Expr.jnz (Arg.var p_27.fst)
    (Expr.jump J8 (Arg.var p_3.fst, Arg.var p.snd.fst, Arg.imm 1, ()))
    (Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_zpoly_sgn" (Arg.var poolPtr, Arg.var rwPtr,
    Arg.var sturmPtr, Arg.var rw3, ()) fun p_28 => Expr.let_
    { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 2, ()) } fun p_29 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.var p_29.fst, ()) } fun p_30 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_28.fst, Arg.var p_30.fst, ()) } fun p_31 =>
    Expr.jnz (Arg.var p_31.fst)
    (Expr.jump J8 (Arg.var p_3.fst, Arg.var p.snd.fst, Arg.imm 1, ()))
    (Expr.group (sig := [[i64, i64]]) (fun _Js_1 => Blocks.cons (fun p_32 =>
    Expr.jump Js.fst (Arg.var p_32.fst, Arg.var p.snd.fst, Arg.var p_32.snd.fst,
    ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_32 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_28.fst, Arg.var p_32.fst, ()) } fun p_33 =>
    Expr.jnz (Arg.var p_33.fst) (dfsSmNonzeroExpr poolPtr sturmPtr ivStPtr vStPtr scnt rwPtr
    rw1 rw2 rw3 p_3.fst p.snd.fst p.snd.snd.fst ld ld_1 stCapBv J8 Js.fst) (dfsSmZeroExpr
    poolPtr sturmPtr ivStPtr vStPtr scnt rwPtr rw1 rw2 rw3 rw4 rw5 rw6 rw7 p_3.fst p.snd.fst
    p.snd.snd.fst ld ld_1 stCapBv J8 Js.fst)))))))))
    (Expr.jump J8 (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ())))
    (Expr.jump J8 (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst,
    ()))) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 1, Arg.imm 0, Arg.imm 0, ())

set_option maxHeartbeats 600000 in
private theorem dfs_main_loop_wp {rs : List Ty} {Γ : Env}
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    (hBisect : Γ.Has "qqbar_bisect_refine_real" qqbarBisectRefineRealSpec)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hPush : Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr rwPtr scnt : BitVec 64}
    {scrCap deg stCap total : Nat} {st st5 : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {S : List FmpzPoly} {B : Int} {δ : Rat} {hδ : 0 < δ}
    {initItem : DfsItem} {wsV1 : List (BitVec 64)}
    {dSturm : BitVec 64 → Prop} {R : Mem 64 → Prop} {m8 : Mem 64}
    {Q : Post rs} {X : XPost} {J8 : Cont [i64, i64, i64]}
    (hPge2 : 2 ≤ P.length) (hPnorm : zPolyIsNormal P) (hPne : P ≠ []) (hSimp : ZPolySimpleRoots P)
    (hSturm : IsSturmChain S P) (hSlenLt : S.length < 2 ^ 54) (hscntEq : scnt.toNat = S.length)
    (hdegEq : deg = P.length - 1) (hstCapEq : stCap = 2 * deg + 8)
    (hPlenLt : P.length < 2 ^ 54)
    (hGap : ∀ (a b : Rat), a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
      2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a)
    (hInitWf : DfsItemWf P S B initItem)
    (hInitTot : initItem.vlo - initItem.vhi = total)
    (hwsV1Len : wsV1.length = 2 * stCap)
    (hInitVWf : DfsVStackWf [initItem] wsV1)
    (hwf5 : st5.Wf) (hExt05 : st.Extends st5) (har2 : ar2.Wf)
    (hIvInit : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar2
      (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
      QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
      QqbarIsoIntervalArrayAt st5 ivStPtr [(initItem.lo, initItem.hi)] ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + 32#64) (stCap - 1) ⋆
      array64 vStPtr wsV1 ⋆
      BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
      BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
      BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.AtRat st5 (rwPtr + 112#64) (1 / 2) ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt st5 sturmPtr S) dSturm ⋆ R) m8)
    (hJ8 : ∀ spE foundE errE mE,
      ((errE = 0#64 → spE = 0#64) ∧
       ∃ measE : Nat, DfsLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
         tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr scrCap deg stCap total
         st ar ar2 P S B δ hδ dSturm R measE (spE, foundE, errE, ()) mE) →
      J8 (spE, foundE, errE, ()) mE) :
    wp Γ Q X (dfsMainLoopExpr ctxPtr poolPtr tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr scnt
      rwPtr (rwPtr + 16#64) (rwPtr + 32#64) (rwPtr + 48#64) (rwPtr + 64#64)
      (rwPtr + 80#64) (rwPtr + 96#64) (rwPtr + 112#64)
      (BitVec.ofNat 64 deg) (BitVec.ofNat 64 stCap) J8) m8 := by
  have hS0 : S[0]? = some P := hSturm.2.1
  have hstCapLt : stCap < 2 ^ 56 := by omega
  unfold dfsMainLoopExpr
  refine wp_loop_group (DfsLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
    tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr scrCap deg stCap total
    st ar ar2 P S B δ hδ dSturm R) ?_ ?_
  · intro J10 meas ⟨sp, found, err, ⟨⟩⟩ mL hBack
      ⟨stL, herr01, hwfL, hExt0L, hL0, hL1⟩
    dsimp only at herr01 hL0 hL1
    have hBack3 : ∀ meas' sp' found' err' m', meas' < meas →
        DfsLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
          tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr scrCap deg stCap total
          st ar ar2 P S B δ hδ dSturm R meas' (sp', found', err', ()) m' →
        J10 (sp', found', err', ()) m' :=
      fun meas' sp' found' err' m' hlt hI => hBack meas' (sp', found', err', ()) m' hlt hI
    fbranch hspGt hspZ
    · fbranch herrZ herrNz
      · obtain ⟨stk, ivals, encs, rs, wsV, hMeasEq, hstkLen, hspLe, hfLe,
          hivL, henL, hrsL, hwsLen, hVWf, hStkWf, hOutWf, hLeft, hTotL, hmL0⟩ := hL0 herrZ
        have hspPos : 0 < sp.toNat := by
          rw [show (0 : BitVec 64).toNat = 0 from rfl] at hspGt; exact hspGt
        have hstkNe : stk ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨rest, top, hstkEq⟩ := dfs_list_snoc hstkNe
        subst hstkEq
        simp only [List.length_append, List.length_singleton] at hstkLen
        have hsp1 : (sp - 1).toNat = rest.length := by
          have h1 : (1 : BitVec 64) ≤ sp := by rw [BitVec.le_def]; show 1 ≤ sp.toNat; omega
          rw [BitVec.toNat_sub_of_le h1, show (1 : BitVec 64).toNat = 1 from rfl]; omega
        have hsp32 : (sp - 1) * 32 = BitVec.ofNat 64 (32 * rest.length) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, hsp1, BitVec.toNat_ofNat,
            show (32 : BitVec 64).toNat = 32 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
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
        rw [← hstkLen] at hmL0
        obtain ⟨hnL, hdL, hnH, hdH, hld1, hs1, hld2, hs2, hld3, hs3, hld4, hs4,
          hldV0, hldV1, hVWfRest, hmPop⟩ :=
          dfs_stack_pop_mem (curLoPtr := rwPtr + 16#64) (curHiPtr := rwPtr + 32#64)
            (m := mL) (by omega) hwsLen hVWf (by framecalc using hmL0)
        wp_unfold
        rw [hsp32, hsp16, hsp16_8,
            show rwPtr + 16#64 + 8 = rwPtr + 16#64 + 8#64 from rfl,
            show rwPtr + 32#64 + 8 = rwPtr + 32#64 + 8#64 from rfl]
        refine ⟨hnL, hld1, hs1, hdL, hld2, hs2, hnH, hld3, hs3, hdH, hld4, hs4,
          BitVec.ofNat 64 top.vlo, hldV0, BitVec.ofNat 64 top.vhi, hldV1, ?_⟩
        generalize storeMem (storeMem (storeMem (storeMem mL i64 (rwPtr + 16#64) hnL)
          i64 (rwPtr + 16#64 + 8#64) hdL) i64 (rwPtr + 32#64) hnH)
          i64 (rwPtr + 32#64 + 8#64) hdH = mPop at hmPop ⊢
        have hTopWf := hStkWf.1 top (by simp)
        have hvloLt : top.vlo ≤ S.length := hTopWf.2.2.2.2.2.1 ▸ dfs_sturm_var_lt_bound
        have hvhiLt : top.vhi < top.vlo := hTopWf.2.2.2.2.2.2.2
        have hvDiff : BitVec.ofNat 64 top.vlo - BitVec.ofNat 64 top.vhi =
            BitVec.ofNat 64 (top.vlo - top.vhi) := by
          apply BitVec.eq_of_toNat_eq
          have hle : BitVec.ofNat 64 top.vhi ≤ BitVec.ofNat 64 top.vlo := by
            rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hvDiff]
        -- Helper to jump to `J8` with `err = 1` from collapsed state
        have hToErr : ∀ (stX : PoolState) (mX : Mem 64), stX.Wf → st.Extends stX →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar2
              (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
             QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
             MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
             BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
             BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆
               BigRat.Slot (rwPtr + 80#64) ⋆
             BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.Slot (rwPtr + 112#64) ⋆
             MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt stX sturmPtr S) dSturm ⋆ R) mX →
            J8 (sp - 1, found, 1#64, ()) mX := fun stX mX hwfX hExtX hmX =>
          hJ8 (sp - 1) found 1#64 mX ⟨fun h => absurd h (by decide), 0,
            stX, Or.inr rfl, hwfX, hExtX,
            fun h => by dsimp only at h; exact absurd h (by decide), fun _ => hmX⟩
        fbranch hLeaf hSplit
        · -- Leaf case: `vlo - vhi == 1`
          have hDiff1 : top.vlo - top.vhi = 1 := by
            have := congrArg BitVec.toNat hLeaf
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              show (1 : BitVec 64).toNat = 1 from rfl] at this; exact this
          fbranch hfGeDeg hfLtDeg
          · have hSl1 := sep_mono (P := BigRat.AtRat stL (rwPtr + 16#64) top.lo)
              (P' := BigRat.Slot (rwPtr + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hmPop : (BigRat.AtRat stL (rwPtr + 16#64) top.lo ⋆ _) mPop)
            have hSl2 := sep_mono (P := BigRat.AtRat stL (rwPtr + 32#64) top.hi)
              (P' := BigRat.Slot (rwPtr + 32#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hSl1 : (BigRat.AtRat stL (rwPtr + 32#64) top.hi ⋆ _) mPop)
            have hSl3 := sep_mono (P := BigRat.AtRat stL (rwPtr + 112#64) (1 / 2))
              (P' := BigRat.Slot (rwPtr + 112#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hSl2 : (BigRat.AtRat stL (rwPtr + 112#64) (1 / 2) ⋆ _) mPop)
            have hCol := dfs_collapse_to_err (ivals := ivals) (encs := encs)
              (stk := rest) (deg := deg) (m := mPop) (by omega) (by omega) (by
                omega) hstCapLt hwsLen
              (by rw [hivL, henL]; framecalc using hSl3)
            exact hToErr stL mPop hwfL hExt0L (by framecalc using hCol)
          · have hfLt : found.toNat < deg := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hfLtDeg; exact hfLtDeg
            have hf80 : found * 80 = BitVec.ofNat 64 (80 * found.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                show (80 : BitVec 64).toNat = 80 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hEncSp : AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) (deg -
              found.toNat) =
                (AcbSlot (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) ⋆
                 AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * (found.toNat + 1)))
                   (deg - (found.toNat + 1))) := by
              have hn : deg - found.toNat = (deg - (found.toNat + 1)) + 1 := by omega
              conv => lhs; rw [hn]
              change AcbSlot (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat)) ⋆
                AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * found.toNat) + 80#64)
                  (deg - (found.toNat + 1)) = _
              rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
                ← BitVec.ofNat_add, show 80 * found.toNat + 80 = 80 * (found.toNat + 1) by omega]
            rw [hEncSp] at hmPop
            obtain ⟨allocB, dPB, dRestB, hdEqB, hmBSp⟩ := dfs_sturm_head_unpack hS0
              (by
                framecalc using hmPop : (WithDom (FmpzPolyArrayAt stL sturmPtr S) dSturm ⋆ _) mPop)
            rw [hf80]
            refine wp_call_spec hBisect ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr,
              scrPtr + BitVec.ofNat 64 128, scrCap - 128, stL, ar2,
              top.lo, top.hi, P, allocB, dPB, _, hwfL, har2, hTopWf.2.1,
              by framecalc using hmBSp,
              fun rcB stB lo' hi' encB mB _ hwfB hExtLB => ⟨?_, ?_⟩⟩
            · rintro rfl _ hLoLt hLHLt hHiLt hIvt ⟨r, hr⟩ hmB
              have hExt0B := PoolState.Extends.trans hExt0L hExtLB
              have hB1 := sep_mono (P' := QqbarIsoIntervalArrayAt stB tmpIvPtr ivals)
                (fun _ h => QqbarIsoIntervalArrayAt.mono hExtLB h)
                (by framecalc using hmB : (QqbarIsoIntervalArrayAt stL tmpIvPtr ivals ⋆ _) mB)
              have hB2 := sep_mono (P' := AcbArrayAt stB tmpEncPtr encs)
                (fun _ h => AcbArrayAt.mono hExtLB h)
                (by framecalc using hB1 : (AcbArrayAt stL tmpEncPtr encs ⋆ _) mB)
              have hB3 :=
                sep_mono (P' := QqbarIsoIntervalArrayAt stB ivStPtr (rest.map fun e => (e.lo,
                e.hi)))
                (fun _ h => QqbarIsoIntervalArrayAt.mono hExtLB h)
                (by framecalc using hB2 :
                  (QqbarIsoIntervalArrayAt stL ivStPtr (rest.map fun e => (e.lo, e.hi)) ⋆ _) mB)
              have hB4 := sep_mono (P' := BigRat.AtRat stB (rwPtr + 112#64) (1 / 2))
                (fun _ h => BigRat.AtRat.mono hExtLB h)
                (by framecalc using hB3 : (BigRat.AtRat stL (rwPtr + 112#64) (1 / 2) ⋆ _) mB)
              have hB5 :=
                sep_mono (P' := WithDom (FmpzPolyArrayAt stB (sturmPtr + 24#64) S.tail) dRestB)
                (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtLB ha, hb⟩)
                (by framecalc using hB4 :
                  (WithDom (FmpzPolyArrayAt stL (sturmPtr + 24#64) S.tail) dRestB ⋆ _) mB)
              have hB6 := dfs_sturm_head_pack (m := mB) hS0 hdEqB (by framecalc using hB5)
              have hEncApp := (acbArrayAt_append_one (st := stB) (vs := encs) (v := encB)
                (p := tmpEncPtr) (m := mB)).mp (by rw [henL]; framecalc using hB6)
              fbranch hb0 hb1
              · exact absurd hb0 (by decide)
              · obtain ⟨hnL', hdL', hnH', hdH', hl1, hs1', hl2, hs2', hl3, hs3', hl4, hs4', hmIv⟩ :=
                  dfs_copy_iv_to_tmp (curLoPtr := rwPtr + 16#64) (curHiPtr := rwPtr + 32#64)
                    (ivals := ivals) (deg := deg) (m := mB) (by omega) (by
                      rw [hivL]; framecalc using hEncApp)
                have hf32 : found * 32 = BitVec.ofNat 64 (32 * found.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                    show (32 : BitVec 64).toNat = 32 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                wp_unfold; rw [hf32, ← hivL]
                refine ⟨hnL', hl1, hs1', hdL', hl2, hs2', hnH', hl3, hs3', hdH', hl4, hs4', ?_⟩
                have hf1 : (found + 1#64).toNat = found.toNat + 1 := q_bv64_add1_toNat (by omega)
                obtain ⟨hOut', hStk', hLeft'⟩ :=
                  dfs_leaf_post hOutWf hStkWf hLeft hLoLt hLHLt hHiLt hIvt hr
                have hMeasLt :=
                  dfs_measure_pop_leaf (W := ratHalvingSteps δ hδ ((2 * B : Int) : Rat))
                  (rest := rest) (top := top) hδ
                  (fun e he => hStkWf.1 e (List.mem_append_left _ he)) hDiff1
                rw [← hMeasEq] at hMeasLt
                refine hBack3 _ (sp - 1) (found + 1#64) err _ hMeasLt
                  ⟨stB, Or.inl herrZ, hwfB, hExt0B, fun _ =>
                    ⟨rest, ivals ++ [(lo', hi')], encs ++ [encB], rs ++ [r], wsV,
                     rfl, hsp1.symm, by rw [hsp1]; omega, by rw [hf1]; omega,
                     by simp [hivL, hf1], by simp [henL, hf1], by simp [hrsL, hf1],
                     hwsLen, hVWfRest, hStk', hOut', hLeft',
                     by rw [dfsSumVar_append, show dfsSumVar [top] = 1 by
                       simp [dfsSumVar, hDiff1]] at hTotL
                        rw [hf1]; omega,
                     by rw [hsp1, hf1, ← hivL]; framecalc using hmIv⟩,
                    fun h => absurd (herrZ.symm.trans h) (by decide)⟩
            · rintro rfl hmB
              have hExt0B := PoolState.Extends.trans hExt0L hExtLB
              have hB1 :=
                sep_mono (P' := WithDom (FmpzPolyArrayAt stB (sturmPtr + 24#64) S.tail) dRestB)
                (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtLB ha, hb⟩)
                (by framecalc using hmB :
                  (WithDom (FmpzPolyArrayAt stL (sturmPtr + 24#64) S.tail) dRestB ⋆ _) mB)
              have hB2 := dfs_sturm_head_pack (m := mB) hS0 hdEqB (by framecalc using hB1)
              have hSlH := sep_mono (P := BigRat.AtRat stL (rwPtr + 112#64) (1 / 2))
                (P' := BigRat.Slot (rwPtr + 112#64)) (fun _ h => q_bigRatAtRat_to_slot h)
                (by framecalc using hB2 : (BigRat.AtRat stL (rwPtr + 112#64) (1 / 2) ⋆ _) mB)
              have hCol := dfs_collapse_to_err (ivals := ivals) (encs := encs)
                (stk := rest) (deg := deg) (m := mB) (by omega) (by omega) (by
                  omega) hstCapLt hwsLen
                (by rw [hivL, henL, hEncSp]; framecalc using hSlH)
              fbranch hb0 hb1
              · exact hToErr stB mB hwfB hExt0B (by framecalc using hCol)
              · exact absurd rfl hb1
        · -- Split case: `2 ≤ top.vlo - top.vhi`
          have hGe2 : 2 ≤ top.vlo - top.vhi := by
            apply Classical.byContradiction; intro h
            have h1 : top.vlo - top.vhi = 1 := by omega
            rw [h1] at hSplit; exact hSplit rfl
          refine dfs_br_mid_ctx_call hBrMid hwfL (by framecalc using hmPop)
            (fun rcM stM mM _ hwfM hExtLM => ⟨?_, ?_⟩)
          · rintro rfl hmM
            have hExt0M := PoolState.Extends.trans hExt0L hExtLM
            have hM1 := sep_mono (P' := QqbarIsoIntervalArrayAt stM tmpIvPtr ivals)
              (fun _ h => QqbarIsoIntervalArrayAt.mono hExtLM h)
              (by framecalc using hmM : (QqbarIsoIntervalArrayAt stL tmpIvPtr ivals ⋆ _) mM)
            have hM2 := sep_mono (P' := AcbArrayAt stM tmpEncPtr encs)
              (fun _ h => AcbArrayAt.mono hExtLM h)
              (by framecalc using hM1 : (AcbArrayAt stL tmpEncPtr encs ⋆ _) mM)
            have hM3 :=
              sep_mono (P' := QqbarIsoIntervalArrayAt stM ivStPtr (rest.map fun e => (e.lo, e.hi)))
              (fun _ h => QqbarIsoIntervalArrayAt.mono hExtLM h)
              (by
                framecalc using hM2 : (QqbarIsoIntervalArrayAt stL ivStPtr (rest.map fun e =>
                (e.lo, e.hi)) ⋆ _) mM)
            have hM4 := sep_mono (P' := BigRat.AtRat stM (rwPtr + 112#64) (1 / 2))
              (fun _ h => BigRat.AtRat.mono hExtLM h)
              (by framecalc using hM3 : (BigRat.AtRat stL (rwPtr + 112#64) (1 / 2) ⋆ _) mM)
            have hM5 := sep_mono (P' := WithDom (FmpzPolyArrayAt stM sturmPtr S) dSturm)
              (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExtLM ha, hb⟩)
              (by framecalc using hM4 : (WithDom (FmpzPolyArrayAt stL sturmPtr S) dSturm ⋆ _) mM)
            fbranch hm0 hm1
            · exact absurd hm0 (by decide)
            · refine dfs_eval_sgn_ctx_call hEvalSgn hwfM hS0 (by framecalc using hM5)
                (fun sm stS mS hwfS hExtMS hsmRes hmS => ?_)
              have hExt0S := PoolState.Extends.trans hExt0M hExtMS
              have hS1 := sep_mono (P' := QqbarIsoIntervalArrayAt stS tmpIvPtr ivals)
                (fun _ h => QqbarIsoIntervalArrayAt.mono hExtMS h)
                (by framecalc using hmS : (QqbarIsoIntervalArrayAt stM tmpIvPtr ivals ⋆ _) mS)
              have hS2 := sep_mono (P' := AcbArrayAt stS tmpEncPtr encs)
                (fun _ h => AcbArrayAt.mono hExtMS h)
                (by framecalc using hS1 : (AcbArrayAt stM tmpEncPtr encs ⋆ _) mS)
              have hS3 :=
                sep_mono (P' := QqbarIsoIntervalArrayAt stS ivStPtr (rest.map fun e => (e.lo,
                e.hi)))
                (fun _ h => QqbarIsoIntervalArrayAt.mono hExtMS h)
                (by
                  framecalc using hS2 : (QqbarIsoIntervalArrayAt stM ivStPtr (rest.map fun e =>
                  (e.lo, e.hi)) ⋆ _) mS)
              have hS4 := sep_mono (P' := BigRat.AtRat stS (rwPtr + 16#64) top.lo)
                (fun _ h => BigRat.AtRat.mono hExtMS h)
                (by framecalc using hS3 : (BigRat.AtRat stM (rwPtr + 16#64) top.lo ⋆ _) mS)
              have hS5 := sep_mono (P' := BigRat.AtRat stS (rwPtr + 32#64) top.hi)
                (fun _ h => BigRat.AtRat.mono hExtMS h)
                (by framecalc using hS4 : (BigRat.AtRat stM (rwPtr + 32#64) top.hi ⋆ _) mS)
              have hS6 := sep_mono (P' := BigRat.AtRat stS (rwPtr + 112#64) (1 / 2))
                (fun _ h => BigRat.AtRat.mono hExtMS h)
                (by framecalc using hS5 : (BigRat.AtRat stM (rwPtr + 112#64) (1 / 2) ⋆ _) mS)
              fbranch hsmErr hsmOk
              · have hCol := dfs_sm_nz_fail_cleanup (ivals := ivals) (encs := encs)
                  (rest := rest) (deg := deg) (m := mS) (by omega) (by omega) (by
                    omega) hstCapLt hwsLen
                  (by rw [hivL, henL]; framecalc using hS6)
                exact hToErr stS mS hwfS hExt0S (by framecalc using hCol)
              · have hsmEq : sm = BitVec.ofInt 64 (zPolySgnRat P ((top.lo + top.hi) / 2)) := by
                  rcases hsmRes with h | h; exact absurd h hsmOk; exact h
                -- Join `J14(2)` `(spNext, errNext)` -> back-edge `J10(spNext, found, errNext)`!
                refine wp_join_vars2 (fun spN errN mN =>
                  ∃ measN : Nat, measN < meas ∧
                    DfsLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
                      tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr scrCap deg stCap total
                      st ar ar2 P S B δ hδ dSturm R measN (spN, found, errN, ()) mN) ?_ ?_
                · rintro _ spN errN mN ⟨measN, hLtN, hInvN⟩
                  exact hBack3 measN spN found errN mN hLtN hInvN
                · intro _ hJ14
                  fbranch hsmNz hsmZ
                  · have hMidNe : evalZPoly P ((top.lo + top.hi) / 2) ≠ 0 := fun h0 => by
                      rw [hsmEq] at hsmNz; unfold zPolySgnRat at hsmNz; simp [h0] at hsmNz
                    exact dfs_sm_nonzero_branch_wp hSturmVar hPush hPge2 hPlenLt hSimp hSturm
                      hSlenLt hscntEq hdegEq hstCapEq hGap hMeasEq hsp1 hstkLen hspLe hfLe hivL
                      henL hrsL hwsLen hVWf hStkWf hOutWf hLeft hTotL hTopWf hGe2 herrZ hMidNe
                      hwfS hExt0S (by framecalc using hS6) hToErr hJ14
                  · have hMidZero : evalZPoly P ((top.lo + top.hi) / 2) = 0 := by
                      rw [hsmEq] at hsmZ
                      unfold zPolySgnRat at hsmZ; dsimp only at hsmZ
                      split at hsmZ
                      · exact absurd hsmZ (by decide)
                      · split at hsmZ
                        · exact absurd hsmZ (by decide)
                        · grind
                    exact dfs_sm_zero_branch_wp hSturmVar hEvalSgn hPush hBrSub hBrAdd hBrMul
                      hPge2 hPlenLt hPnorm hPne hSimp hSturm hSlenLt hscntEq hdegEq hstCapEq
                      hGap hMeasEq hsp1 hstkLen hspLe hfLe hivL henL hrsL hwsLen hVWf hStkWf
                      hOutWf hLeft hTotL hTopWf hGe2 herrZ hMidZero hwfS hExt0S
                      (by framecalc using hS6) hToErr hJ14
          · rintro rfl hmM
            have hExt0M := PoolState.Extends.trans hExt0L hExtLM
            have hM1 :=
              sep_mono (P' := WithDom (FmpzPolyArrayAt stM sturmPtr S) dSturm) (fun _ ⟨ha,
              hb⟩ => ⟨FmpzPolyArrayAt.mono hExtLM ha, hb⟩) (by
              framecalc using hmM : (WithDom (FmpzPolyArrayAt stL sturmPtr S) dSturm ⋆ _) mM)
            have a1 :=
              sep_mono (P := BigRat.AtRat stM (rwPtr + 16#64) top.lo) (P' :=
              BigRat.Slot (rwPtr + 16#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using hM1 : (BigRat.AtRat stM (rwPtr + 16#64) top.lo ⋆ _) mM)
            have a2 :=
              sep_mono (P := BigRat.AtRat stM (rwPtr + 32#64) top.hi) (P' :=
              BigRat.Slot (rwPtr + 32#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a1 : (BigRat.AtRat stM (rwPtr + 32#64) top.hi ⋆ _) mM)
            have a3 :=
              sep_mono (P := BigRat.AtRat stL (rwPtr + 112#64) (1 / 2)) (P' :=
              BigRat.Slot (rwPtr + 112#64)) (fun _ x => q_bigRatAtRat_to_slot x) (by
              framecalc using a2 : (BigRat.AtRat stL (rwPtr + 112#64) (1 / 2) ⋆ _) mM)
            have hCol :=
              dfs_collapse_to_err (ivals := ivals) (encs := encs) (stk := rest) (deg := deg) (m :=
              mM) (by omega) (by omega) (by omega) hstCapLt hwsLen (by
              rw [hivL, henL]; framecalc using a3)
            fbranch hm0 hm1
            · exact hToErr stM mM hwfM hExt0M (by framecalc using hCol)
            · exact absurd rfl hm1
      · exact hJ8 sp found err mL ⟨fun h => absurd h herrNz, meas, stL, herr01, hwfL, hExt0L, hL0,
          hL1⟩
    · have hsp0 : sp = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at hspZ
        rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
      exact hJ8 sp found err mL ⟨fun _ => hsp0, meas, stL, herr01, hwfL, hExt0L, hL0, hL1⟩
  · intro J10 hJ10
    rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJ10 (dfsMeasure δ hδ (ratHalvingSteps δ hδ ((2 * B : Int) : Rat)) [initItem])
      (1#64, 0#64, 0#64, ()) m8
      ⟨st5, Or.inl rfl, hwf5, hExt05, fun _ =>
        ⟨[initItem], [], [], [], wsV1, rfl, rfl,
         by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
         Nat.zero_le _, rfl, rfl, rfl,
         hwsV1Len,
         hInitVWf,
         ⟨fun e he => by simp at he; subst he; exact hInitWf,
          fun i j hi hj hij => by simp at hi hj; omega⟩,
         ⟨rfl, rfl, fun _ h => absurd h (by simp), fun _ _ h => absurd h (by simp)⟩,
         fun _ h => absurd h (by simp),
         by dsimp only; simp [dfsSumVar, hInitTot],
         by dsimp only
            simp only [List.map_singleton, QqbarIsoIntervalArrayAt, AcbArrayAt, Nat.mul_zero,
              Nat.sub_zero,
              show (0#64 : BitVec 64).toNat = 0 from rfl,
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              show BitVec.ofNat 64 (32 * 1) = 32#64 from rfl, BitVec.add_zero]
            simp only [QqbarIsoIntervalArrayAt] at hIvInit
            framecalc using hIvInit⟩,
        fun h => absurd h (by decide)⟩


private def dfsPostSturmInitExpr (ctxPtr arbPtr poolPtr arenaPtr tmpIvPtr tmpEncPtr sturmPtr
    ivStPtr vStPtr scnt rwPtr rw1 rw2 rw3 rw4 rw5 rw6 rw7 scrPtr scrCapBv vNeg vPos
    arTopBv degBv stCapBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p => Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p => Expr.store (t := i64) (Arg.var scrCapBv) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p.fst)
    (Expr.ret (Arg.imm 18446744073709551615, ()))))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var vNeg,
      Arg.imm 18446744073709551615, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var vPos,
      Arg.imm 18446744073709551615, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var vNeg,
      Arg.var vPos, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.sub i64, args := (Arg.var vNeg, Arg.var vPos,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p => Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p => Expr.store (t := i64) (Arg.var scrCapBv) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())))))
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 8,
                 ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_2.fst,
      ()) } fun p_3 => Expr.store (t := i64) (Arg.var vNeg) (Arg.var p_3.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var vStPtr, Arg.var p_4.fst,
      ()) } fun p_5 =>
    Expr.store (t := i64) (Arg.var vPos) (Arg.var p_5.fst)
    (Expr.group (sig := [[i64, i64, i64]]) (fun _Js => Blocks.cons (fun p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p_7 => Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p_7.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p_8 => Expr.store (t := i64) (Arg.var scrCapBv) (Arg.var p_8.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p_9 =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p_9.fst)
    (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.ret (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_6.snd.snd.fst, Arg.imm 0, ()) } fun p_10 =>
    Expr.jnz (Arg.var p_10.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_6.snd.fst, Arg.var p.fst, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var p_6.snd.fst, ()))
    (Expr.jump Js.fst (Arg.imm 18446744073709551615, ())))
    (Expr.jump Js.fst (Arg.imm 18446744073709551615, ())))))) Blocks.nil) fun Js =>
    dfsMainLoopExpr ctxPtr poolPtr tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr scnt rwPtr rw1
    rw2 rw3 rw4 rw5 rw6 rw7 degBv stCapBv Js.fst))))))

private theorem dfs_post_sturm_init_wp {Γ : Env}
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    (hBisect : Γ.Has "qqbar_bisect_refine_real" qqbarBisectRefineRealSpec)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hPush : Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr rwPtr scnt vNeg vPos : BitVec 64}
    {scrCap deg stCap : Nat} {st st5 : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {S : List FmpzPoly} {B : Int} {δ : Rat} {hδ : 0 < δ}
    {wsV0 : List (BitVec 64)}
    {dSturm : BitVec 64 → Prop} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h128le : 128 ≤ scrCap) (hrwEq : rwPtr = scrPtr)
    (hPge2 : 2 ≤ P.length) (hPnorm : zPolyIsNormal P) (hPne : P ≠ []) (hSimp : ZPolySimpleRoots P)
    (hPlenLt : P.length < 2 ^ 54) (hSturm : IsSturmChain S P)
    (hSlenLt : S.length < 2 ^ 54) (hscntEq : scnt.toNat = S.length)
    (hdegEq : deg = P.length - 1) (hstCapEq : stCap = 2 * deg + 8)
    (hGap : ∀ (a b : Rat), a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
      2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a)
    (hCauchyB : IsCauchyBound P B)
    (hvNegRes : vNeg = qqbarErrCount ∨ vNeg = BitVec.ofNat 64 (sturmVarList S ((-B : Int) : Rat)))
    (hvPosRes : vPos = qqbarErrCount ∨ vPos = BitVec.ofNat 64 (sturmVarList S (B : Rat)))
    (hwsV0Len : wsV0.length = 2 * stCap)
    (hwf5 : st5.Wf) (hExt05 : st.Extends st5)
    (har2 : ar2.Wf) (hExtAr02 : ar.clearRetired.Extends ar2)
    (hConsIvV : ar.clearRetired.Conserves ar2 (fun _ => False)
      (fun k => inRange ivStPtr (32 * stCap) k ∨ inRange vStPtr (16 * stCap) k))
    (hm7b : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st5 ar2
      (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆
      QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
      BigRat.AtRat st5 ivStPtr ((-B : Int) : Rat) ⋆ BigRat.AtRat st5 (ivStPtr + 16#64) (B : Rat) ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + 32#64) (stCap - 1) ⋆
      array64 vStPtr wsV0 ⋆
      BigRat.Slot rwPtr ⋆ BigRat.Slot (rwPtr + 16#64) ⋆ BigRat.Slot (rwPtr + 32#64) ⋆
      BigRat.Slot (rwPtr + 48#64) ⋆ BigRat.Slot (rwPtr + 64#64) ⋆ BigRat.Slot (rwPtr + 80#64) ⋆
      BigRat.Slot (rwPtr + 96#64) ⋆ BigRat.AtRat st5 (rwPtr + 112#64) (1 / 2) ⋆
      MemDom ar.retired ⋆ WithDom (FmpzPolyArrayAt st5 sturmPtr S) dSturm ⋆ R) m7)
    (hQ : DfsSpecPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      scrCap st ar P S dSturm R Q) :
    wp Γ Q X (dfsPostSturmInitExpr ctxPtr arbPtr poolPtr arenaPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr scnt rwPtr
      (rwPtr + 16#64) (rwPtr + 32#64) (rwPtr + 48#64) (rwPtr + 64#64)
      (rwPtr + 80#64) (rwPtr + 96#64) (rwPtr + 112#64)
      scrPtr (BitVec.ofNat 64 scrCap) vNeg vPos (BitVec.ofNat 64 ar.top)
      (BitVec.ofNat 64 deg) (BitVec.ofNat 64 stCap)) m7 := by
  have hstCapLt : stCap < 2 ^ 56 := by omega
  have hIv0Sp : QqbarIsoIntervalSlotsAt ivStPtr stCap =
      (BigRat.Slot ivStPtr ⋆ BigRat.Slot (ivStPtr + 16#64) ⋆
       QqbarIsoIntervalSlotsAt (ivStPtr + 32#64) (stCap - 1)) := by
    have hn : stCap = (stCap - 1) + 1 := by omega
    conv => lhs; rw [hn]
    change QqbarIsoIntervalSlot ivStPtr ⋆
      QqbarIsoIntervalSlotsAt (ivStPtr + 32#64) (stCap - 1) = _
    unfold QqbarIsoIntervalSlot; rfl
  unfold dfsPostSturmInitExpr
  refine wp_join0 (fun mF => m7 = mF) ?_ ?_
  · rintro _ mF rfl
    have hSlH := sep_mono (P := BigRat.AtRat st5 (rwPtr + 112#64) (1 / 2))
      (P' := BigRat.Slot (rwPtr + 112#64)) (fun _ h => q_bigRatAtRat_to_slot h)
      (by framecalc using hm7b : (BigRat.AtRat st5 (rwPtr + 112#64) (1 / 2) ⋆ _) m7)
    have hSlI0 := sep_mono (P := BigRat.AtRat st5 ivStPtr ((-B : Int) : Rat))
      (P' := BigRat.Slot ivStPtr) (fun _ h => q_bigRatAtRat_to_slot h)
      (by framecalc using hSlH : (BigRat.AtRat st5 ivStPtr ((-B : Int) : Rat) ⋆ _) m7)
    have hSlI1 := sep_mono (P := BigRat.AtRat st5 (ivStPtr + 16#64) (B : Rat))
      (P' := BigRat.Slot (ivStPtr + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h)
      (by framecalc using hSlI0 : (BigRat.AtRat st5 (ivStPtr + 16#64) (B : Rat) ⋆ _) m7)
    have hd1M := dfs_ivSlots_to_memDom (p := ivStPtr) (n := stCap) (m := m7) (by omega)
      (by rw [hIv0Sp]; framecalc using hSlI1)
    have hd2M := sep_mono (P := array64 vStPtr wsV0)
      (P' := MemDom (inRange vStPtr (16 * stCap)))
      (fun _ h => by
        have hr := array64_to_region (by omega) h
        rw [hwsV0Len, show 8 * (2 * stCap) = 16 * stCap by omega] at hr
        exact region_to_memDom (by omega) hr)
      (by framecalc using hd1M : (array64 vStPtr wsV0 ⋆ _) m7)
    have hM := memDom_merge (by framecalc using hd2M :
      (MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆ _) m7)
    obtain ⟨hs1, hs2, hs3, hmClean⟩ := dfs_cleanup_arena_scr hcap58 hscrPos hscrFit
      h128le hrwEq har2 hExtAr02 hConsIvV (m := m7) (by framecalc using hM)
    wp_unfold; refine ⟨hs1, hs2, hs3, ?_⟩
    exact (hQ qqbarErrCount st5 _ hwf5 hExt05).1 rfl (by framecalc using hmClean)
  · intro _ hJ6
    fbranch hvnErr hvnOk
    · exact hJ6 m7 rfl
    · fbranch hvpErr hvpOk
      · exact hJ6 m7 rfl
      · fbranch hvnLt hvnGe
        · exact hJ6 m7 rfl
        · have hvnEq : vNeg = BitVec.ofNat 64 (sturmVarList S ((-B : Int) : Rat)) := by
            rcases hvNegRes with h | h; exact absurd h hvnOk; exact h
          have hvpEq : vPos = BitVec.ofNat 64 (sturmVarList S (B : Rat)) := by
            rcases hvPosRes with h | h; exact absurd h hvpOk; exact h
          have hvnLtS : sturmVarList S ((-B : Int) : Rat) ≤ S.length := dfs_sturm_var_lt_bound
          have hvpLtS : sturmVarList S (B : Rat) ≤ S.length := dfs_sturm_var_lt_bound
          have hvnNat : vNeg.toNat = sturmVarList S ((-B : Int) : Rat) := by
            rw [hvnEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hvpNat : vPos.toNat = sturmVarList S (B : Rat) := by
            rw [hvpEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hvpLeVn : sturmVarList S (B : Rat) ≤ sturmVarList S ((-B : Int) : Rat) := by
            rw [← hvnNat, ← hvpNat]; exact hvnGe
          let total : Nat := sturmVarList S ((-B : Int) : Rat) - sturmVarList S (B : Rat)
          have htotBv : vNeg - vPos = BitVec.ofNat 64 total := by
            apply BitVec.eq_of_toNat_eq
            have hle : vPos ≤ vNeg := by rw [BitVec.le_def]; omega
            rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, hvnNat, hvpNat,
              Nat.mod_eq_of_lt (by omega)]
          have htotNat : (vNeg - vPos).toNat = total := by
            rw [htotBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          fbranch htot0 htotNz
          · -- `total == 0`: 0 real roots, restore scratch + arena, return `0`!
            have htotEq0 : total = 0 := by
              have := congrArg BitVec.toNat htot0; rw [htotNat] at this; exact this
            have hSlH := sep_mono (P := BigRat.AtRat st5 (rwPtr + 112#64) (1 / 2))
              (P' := BigRat.Slot (rwPtr + 112#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hm7b : (BigRat.AtRat st5 (rwPtr + 112#64) (1 / 2) ⋆ _) m7)
            have hSlI0 := sep_mono (P := BigRat.AtRat st5 ivStPtr ((-B : Int) : Rat))
              (P' := BigRat.Slot ivStPtr) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hSlH : (BigRat.AtRat st5 ivStPtr ((-B : Int) : Rat) ⋆ _) m7)
            have hSlI1 := sep_mono (P := BigRat.AtRat st5 (ivStPtr + 16#64) (B : Rat))
              (P' := BigRat.Slot (ivStPtr + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h)
              (by framecalc using hSlI0 : (BigRat.AtRat st5 (ivStPtr + 16#64) (B : Rat) ⋆ _) m7)
            have hd1M := dfs_ivSlots_to_memDom (p := ivStPtr) (n := stCap) (m := m7) (by omega)
              (by rw [hIv0Sp]; framecalc using hSlI1)
            have hd2M := sep_mono (P := array64 vStPtr wsV0)
              (P' := MemDom (inRange vStPtr (16 * stCap)))
              (fun _ h => by
                have hr := array64_to_region (by omega) h
                rw [hwsV0Len, show 8 * (2 * stCap) = 16 * stCap by omega] at hr
                exact region_to_memDom (by omega) hr)
              (by framecalc using hd1M : (array64 vStPtr wsV0 ⋆ _) m7)
            have hM := memDom_merge (by framecalc using hd2M :
              (MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆ _) m7)
            obtain ⟨hs1, hs2, hs3, hmClean⟩ := dfs_cleanup_arena_scr hcap58 hscrPos hscrFit
              h128le hrwEq har2 hExtAr02 hConsIvV (m := m7) (by framecalc using hM)
            wp_unfold; refine ⟨hs1, hs2, hs3, ?_⟩
            refine (hQ 0#64 st5 _ hwf5 hExt05).2 (by decide) [] [] [] rfl rfl rfl
              (Nat.zero_le _) (fun _ h => absurd h (by simp))
              (fun _ _ h => absurd h (by simp)) (fun r hr => ?_) (by
                simp only [QqbarIsoIntervalArrayAt, AcbArrayAt, Nat.mul_zero, Nat.sub_zero,
                  show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero]
                framecalc using hmClean)
            have hmem := sturm_roots_complete hSturm hSimp hCauchyB List.nodup_nil
              (fun _ h => absurd h (by simp)) (by simp [total] at htotEq0 ⊢; omega) r hr
            simp at hmem
          · -- `total > 0`: initialize `v_st[0] = v_neg; v_st[1] = v_pos;`, run DFS loop!
            have htotPos : 0 < total := by
              apply Classical.byContradiction; intro h
              have h0 : total = 0 := by omega
              rw [h0] at htotBv; exact htotNz htotBv
            have hVsp0 := dfs_v_st_split2 (k := 0) (by omega : 2 * 0 + 1 < wsV0.length)
              (by framecalc using hm7b : (array64 vStPtr wsV0 ⋆ _) m7)
            simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at hVsp0
            obtain ⟨hsV0, m7a⟩ := store_cell64 vNeg
              (by framecalc using hVsp0 : (cell64 vStPtr (wsV0[0]'(by omega)) ⋆ _) m7)
            dfs_let_step
            rw [show vStPtr + (0 : BitVec 64) * 8 = vStPtr from by simp,
                wp_store64, Arg.val_var, Arg.val_var]
            refine ⟨hsV0, ?_⟩
            generalize storeMem m7 i64 vStPtr vNeg = m7s at m7a ⊢
            obtain ⟨hsV1, m7b⟩ := store_cell64 vPos
              (by framecalc using m7a : (cell64 (vStPtr + 8#64) (wsV0[1]'(by omega)) ⋆ _) m7s)
            dfs_let_step
            rw [show vStPtr + (1 : BitVec 64) * 8 = vStPtr + 8#64 from by simp,
                wp_store64, Arg.val_var, Arg.val_var]
            refine ⟨hsV1, ?_⟩
            generalize storeMem m7s i64 (vStPtr + 8#64) vPos = m8 at m7b ⊢
            obtain ⟨hwsV1Len, hm8V⟩ := dfs_v_st_merge2 (wsV := wsV0) (k := 0)
              (v0 := vNeg) (v1 := vPos) (m := m8) (by omega)
              (by simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero]; framecalc using m7b)
            let wsV1 := (wsV0.set 0 vNeg).set 1 vPos
            let initItem : DfsItem :=
              ⟨((-B : Int) : Rat), (B : Rat),
               sturmVarList S ((-B : Int) : Rat), sturmVarList S (B : Rat)⟩
            have hInitNeNeg : evalZPoly P ((-B : Int) : Rat) ≠ 0 := fun h0 => by
              have hC : evalZPolyC P (CReal.ofRat ((-B : Int) : Rat), 0) = (0, 0) := by
                rw [evalZPolyC_ofRat, h0]; rfl
              have := (hCauchyB.2 _ hC).1; grind
            have hInitNePos : evalZPoly P (B : Rat) ≠ 0 := fun h0 => by
              have hC : evalZPolyC P (CReal.ofRat (B : Rat), 0) = (0, 0) := by
                rw [evalZPolyC_ofRat, h0]; rfl
              have := (hCauchyB.2 _ hC).2; grind
            have hInitWf : DfsItemWf P S B initItem :=
              ⟨Rat.le_refl, Rat.intCast_lt_intCast.mpr (by have := hCauchyB.1; omega),
                Rat.le_refl, hInitNeNeg, hInitNePos, rfl, rfl, by dsimp only [initItem]; omega⟩
            have hIvInit := sep_mono
              (P := BigRat.AtRat st5 ivStPtr ((-B : Int) : Rat) ⋆
                BigRat.AtRat st5 (ivStPtr + 16#64) (B : Rat))
              (P' := QqbarIsoIntervalArrayAt st5 ivStPtr ([initItem].map fun e => (e.lo, e.hi)))
              (fun _ h => by
                simp only [List.map_singleton, QqbarIsoIntervalArrayAt,
                QqbarIsoIntervalAt]; framecalc using h)
              (by framecalc using hm8V :
                ((BigRat.AtRat st5 ivStPtr ((-B : Int) : Rat) ⋆
                  BigRat.AtRat st5 (ivStPtr + 16#64) (B : Rat)) ⋆ _) m8)
            -- Exit join `J8(3)` `(sp, found, err)`: cleanup + completeness + `hQ`!
            refine wp_join_vars3 (fun spE foundE errE mE =>
              (errE = 0#64 → spE = 0#64) ∧
              ∃ measE : Nat, DfsLoopInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr
                tmpIvPtr tmpEncPtr sturmPtr ivStPtr vStPtr rwPtr scrCap deg stCap total
                st ar ar2 P S B δ hδ dSturm R measE (spE, foundE, errE, ()) mE) ?_ ?_
            · rintro _ spE foundE errE mE ⟨hSpZ, _, stE, herr01, hwfE, hExt0E, hE0, hE1⟩
              -- Clean up scratch + arena in both `errE = 0` and `errE = 1`
              have hCleanStep :
                  let mC1 := storeMem mE i64 (arbPtr + 8#64) scrPtr
                  let mC2 := storeMem mC1 i64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap)
                  let mC3 := storeMem mC2 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)
                  storeOk mE i64 (arbPtr + 8#64) ∧ storeOk mC1 i64 (arbPtr + 16#64) ∧
                  storeOk mC2 i64 (arenaPtr + 8#64) ∧
                  (errE = 0#64 → foundE = vNeg - vPos →
                    ∃ (ivals : List (Rat × Rat)) (encs : List AcbVal) (rs : List CReal),
                      ivals.length = foundE.toNat ∧ encs.length = foundE.toNat ∧
                      rs.length = foundE.toNat ∧ foundE.toNat ≤ deg ∧
                      DfsOutWf P ivals encs rs ∧
                      (∀ r : CReal, evalZPolyC P (r, 0) = (0, 0) →
                        ∃ (i : Nat) (hi : i < rs.length), rs[i]'hi = r) ∧
                      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar scrPtr scrCap ⋆
                       QqbarIsoIntervalArrayAt stE tmpIvPtr ivals ⋆
                       QqbarIsoIntervalSlotsAt (tmpIvPtr + BitVec.ofNat 64 (32 * foundE.toNat))
                         (deg - foundE.toNat) ⋆
                       AcbArrayAt stE tmpEncPtr encs ⋆
                       AcbSlotsAt (tmpEncPtr + BitVec.ofNat 64 (80 * foundE.toNat))
                         (deg - foundE.toNat) ⋆
                       WithDom (FmpzPolyArrayAt stE sturmPtr S) dSturm ⋆ R) mC3) ∧
                  ((errE ≠ 0#64 ∨ foundE ≠ vNeg - vPos) →
                    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar scrPtr scrCap ⋆
                     QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
                     WithDom (FmpzPolyArrayAt stE sturmPtr S) dSturm ⋆ R) mC3) := by
                rcases herr01 with rfl | rfl
                · obtain ⟨stkE, ivalsE, encsE, rsE, wsVE, _, hstkL, hspLe, hfLe,
                    hivL, henL, hrsL, hwsL, _, _, hOutE, _, hTotE, hmE0⟩ := hE0 rfl
                  have hSp0 := hSpZ rfl; subst hSp0
                  have hstkNil : stkE = [] := List.eq_nil_of_length_eq_zero hstkL
                  subst hstkNil
                  have hfTot : foundE.toNat = total := by
                    simp [dfsSumVar] at hTotE; exact hTotE
                  have hfEq : foundE = vNeg - vPos := by
                    apply BitVec.eq_of_toNat_eq; rw [hfTot, htotNat]
                  have hSlH := sep_mono (P := BigRat.AtRat stE (rwPtr + 112#64) (1 / 2))
                    (P' := BigRat.Slot (rwPtr + 112#64)) (fun _ h => q_bigRatAtRat_to_slot h)
                    (by framecalc using hmE0 : (BigRat.AtRat stE (rwPtr + 112#64) (1 / 2) ⋆ _) mE)
                  simp only [List.map_nil, QqbarIsoIntervalArrayAt, Nat.mul_zero,
                    Nat.sub_zero, show (0#64 : BitVec 64).toNat = 0 from rfl,
                    BitVec.add_zero] at hSlH
                  have hd1M :=
                    dfs_ivSlots_to_memDom (p := ivStPtr) (n := stCap) (m := mE) (by omega)
                    (by framecalc using hSlH)
                  have hd2M := sep_mono (P := array64 vStPtr wsVE)
                    (P' := MemDom (inRange vStPtr (16 * stCap)))
                    (fun _ h => by
                      have hr := array64_to_region (by omega) h
                      rw [hwsL, show 8 * (2 * stCap) = 16 * stCap by omega] at hr
                      exact region_to_memDom (by omega) hr)
                    (by framecalc using hd1M : (array64 vStPtr wsVE ⋆ _) mE)
                  have hM := memDom_merge (by framecalc using hd2M :
                    (MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
                      _) mE)
                  obtain ⟨hs1, hs2, hs3, hmClean⟩ := dfs_cleanup_arena_scr hcap58 hscrPos hscrFit
                    h128le hrwEq har2 hExtAr02 hConsIvV (m := mE) (by framecalc using hM)
                  refine ⟨hs1, hs2, hs3, fun _ _ => ⟨ivalsE, encsE, rsE, hivL, henL, hrsL, hfLe,
                    hOutE, fun r hr => ?_, by framecalc using hmClean⟩,
                    fun h => by rcases h with h1 | h2; exact absurd rfl h1; exact absurd hfEq h2⟩
                  have hmem := sturm_roots_complete hSturm hSimp hCauchyB (dfs_out_nodup hOutE)
                    (fun r0 hr0 => by
                      obtain ⟨k0, hk0, rfl⟩ := List.getElem_of_mem hr0
                      exact (hOutE.2.2.1 k0 hk0).2.2.2.2.1)
                    (by rw [hrsL, hfTot]) r hr
                  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
                  exact ⟨i, hi, heq⟩
                · have hmE1 := hE1 rfl
                  have hM := memDom_merge (by framecalc using hmE1 :
                    (MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
                      _) mE)
                  obtain ⟨hs1, hs2, hs3, hmClean⟩ := dfs_cleanup_arena_scr hcap58 hscrPos hscrFit
                    h128le hrwEq har2 hExtAr02 hConsIvV (m := mE) (by framecalc using hM)
                  exact ⟨hs1, hs2, hs3, fun h => absurd h (by decide),
                    fun _ => by framecalc using hmClean⟩
              obtain ⟨hs1, hs2, hs3, hOkC, hErrC⟩ := hCleanStep
              wp_unfold; refine ⟨hs1, hs2, hs3, ?_⟩
              generalize storeMem (storeMem (storeMem mE i64 (arbPtr + 8#64) scrPtr)
                i64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap))
                i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mFin at hOkC hErrC ⊢
              refine wp_join_vars1 (fun ret mR => mFin = mR ∧
                (ret = qqbarErrCount →
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar scrPtr scrCap ⋆
                  QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
                  WithDom (FmpzPolyArrayAt stE sturmPtr S) dSturm ⋆ R) mFin) ∧
                (ret ≠ qqbarErrCount → foundE = ret ∧ errE = 0#64 ∧ foundE = vNeg - vPos)) ?_ ?_
              · rintro _ ret mR ⟨rfl, hRErr, hROk⟩
                by_cases hr : ret = qqbarErrCount
                · subst hr
                  exact (hQ qqbarErrCount stE mFin hwfE hExt0E).1 rfl
                    (by rw [← hdegEq]; exact hRErr rfl)
                · obtain ⟨rfl, he0, hfEq⟩ := hROk hr
                  obtain ⟨ivals, encs, rs, hivL, henL, hrsL, hfLe, hOutE, hComp, hmC⟩ :=
                    hOkC he0 hfEq
                  exact (hQ foundE stE mFin hwfE hExt0E).2 hr ivals encs rs hivL henL hrsL
                    (by omega) (fun i hi => hOutE.2.2.1 i (by omega)) hOutE.2.2.2 hComp
                    (by rw [← hdegEq]; exact hmC)
              · intro _ hJ12
                fbranch herrZ herrNz
                · fbranch hfEq hfNe
                  · have hneErr : foundE ≠ qqbarErrCount := by
                      intro h0; have := congrArg BitVec.toNat (hfEq.symm.trans h0)
                      rw [htotNat] at this
                      have hmax : qqbarErrCount.toNat = 2 ^ 64 - 1 := by decide
                      omega
                    exact hJ12 foundE mFin ⟨rfl, fun h => absurd h hneErr,
                      fun _ => ⟨rfl, herrZ, hfEq⟩⟩
                  · exact hJ12 qqbarErrCount mFin ⟨rfl, fun _ => hErrC (Or.inr hfNe),
                      fun h => absurd rfl h⟩
                · exact hJ12 qqbarErrCount mFin ⟨rfl, fun _ => hErrC (Or.inl herrNz),
                    fun h => absurd rfl h⟩
            · intro J8 hJ8
              have hInitVWf : DfsVStackWf [initItem] wsV1 := fun k hk _ => by
                simp only [List.length_singleton] at hk; have hk0 : k = 0 := by omega
                subst hk0; simp [wsV1, hvnEq, hvpEq, initItem]
              exact dfs_main_loop_wp hSturmVar hBisect hBrMid hEvalSgn hPush hBrSub hBrAdd
                hBrMul hPge2 hPnorm hPne hSimp hSturm hSlenLt hscntEq hdegEq hstCapEq
                hPlenLt hGap hInitWf rfl (by dsimp only [wsV1]; simp [hwsV0Len])
                hInitVWf hwf5 hExt05 har2
                (by simp only [List.map_singleton] at hIvInit; framecalc using hIvInit) hJ8

private def dfsAllocInitExpr (ctxPtr arbPtr poolPtr arenaPtr tmpIvPtr tmpEncPtr sturmPtr
    ivStPtr vStPtr scnt bnd nbnd arTopBv degBv stCapBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p.fst)
    (Expr.ret (Arg.imm 18446744073709551615, ()))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var ivStPtr,
      Arg.imm 0, ()) } fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var vStPtr,
      Arg.imm 0, ()) } fun p_2 => Expr.jnz (Arg.var p_2.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var nbnd,
      Arg.imm 0, ()) } fun p_3 => Expr.jnz (Arg.var p_3.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p_4 => Expr.load i64 (Arg.var p_4.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p_5 => Expr.load i64 (Arg.var p_5.fst) fun ld_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 8, Arg.imm 16,
      ()) } fun p_6 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc" (Arg.var arbPtr,
    Arg.var p_6.fst, ()) fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_7.fst,
      Arg.imm 0, ()) } fun p_8 => Expr.jnz (Arg.var p_8.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p.fst)
    (Expr.ret (Arg.imm 18446744073709551615, ()))) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_9.fst, Arg.imm 16,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.var p_10.fst,
      ()) } fun p_11 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_12 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_12.fst, Arg.imm 16,
      ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.var p_13.fst,
      ()) } fun p_14 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_15.fst, Arg.imm 16,
      ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.var p_16.fst,
      ()) } fun p_17 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_18.fst, Arg.imm 16,
      ()) } fun p_19 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.var p_19.fst,
      ()) } fun p_20 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 5, ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_21.fst, Arg.imm 16,
      ()) } fun p_22 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.var p_22.fst,
      ()) } fun p_23 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 6, ()) } fun p_24 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_24.fst, Arg.imm 16,
      ()) } fun p_25 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.var p_25.fst,
      ()) } fun p_26 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 7, ()) } fun p_27 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_27.fst, Arg.imm 16,
      ()) } fun p_28 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.var p_28.fst,
      ()) } fun p_29 => Expr.store (t := i64) (Arg.imm 3) (Arg.var p_29.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 2, ()) } fun p_30 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "bi_from_i64" (Arg.var poolPtr,
    Arg.var p_30.fst, ()) fun p_31 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_29.fst, Arg.imm 8,
      ()) } fun p_32 => Expr.store (t := i64) (Arg.var p_31.fst) (Arg.var p_32.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_33 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p_33.fst,
      ()) } fun p_34 => Expr.store (t := i64) (Arg.var nbnd) (Arg.var p_34.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.store (t := i64) (Arg.imm 3) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.store (t := i64) (Arg.var bnd) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 24,
      ()) } fun p => Expr.store (t := i64) (Arg.imm 3) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_sturm_var" (Arg.var poolPtr, Arg.var p_7.fst, Arg.var sturmPtr,
    Arg.var scnt, Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 32,
      ()) } fun p_35 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivStPtr, Arg.var p_35.fst,
      ()) } fun p_36 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_36.fst, Arg.imm 16,
      ()) } fun p_37 =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_sturm_var" (Arg.var poolPtr, Arg.var p_7.fst, Arg.var sturmPtr,
    Arg.var scnt, Arg.var p_37.fst, ()) fun p_38 =>
    dfsPostSturmInitExpr ctxPtr arbPtr poolPtr arenaPtr tmpIvPtr tmpEncPtr sturmPtr ivStPtr
    vStPtr scnt p_7.fst p_11.fst p_14.fst p_17.fst p_20.fst p_23.fst p_26.fst p_29.fst ld ld_1
    p.fst p_38.fst arTopBv degBv stCapBv))))))))))

private theorem dfs_alloc_init_wp {Γ : Env}
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBiFromI64 : Γ.Has "bi_from_i64" biFromI64InlineOomSpec)
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    (hBisect : Γ.Has "qqbar_bisect_refine_real" qqbarBisectRefineRealSpec)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hPush : Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr scnt bnd nbnd : BitVec 64}
    {scrCap deg stCap : Nat} {st st2 : PoolState} {ar ar2 : ArenaState}
    {P : FmpzPoly} {S : List FmpzPoly} {δ : Rat} {hδ : 0 < δ}
    {d1 d2 dSturm : BitVec 64 → Prop} {Piv Pv R : Mem 64 → Prop} {m4 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPge2 : 2 ≤ P.length) (hPnorm : zPolyIsNormal P) (hPne : P ≠ []) (hSimp : ZPolySimpleRoots P)
    (hPlenLt : P.length < 2 ^ 54) (hSturm : IsSturmChain S P)
    (hSlenLt : S.length < 2 ^ 54) (hscntEq : scnt.toNat = S.length)
    (hdegEq : deg = P.length - 1) (hstCapEq : stCap = 2 * deg + 8)
    (hGap : ∀ (a b : Rat), a < b → evalZPoly P a ≠ 0 → evalZPoly P b ≠ 0 →
      2 ≤ sturmVarList S a - sturmVarList S b → δ < b - a)
    (hPivDom : ∀ m0, Piv m0 → MemDom d1 m0) (hPvDom : ∀ m0, Pv m0 → MemDom d2 m0)
    (hPivT : ivStPtr ≠ 0#64 → Piv = region ivStPtr (32 * stCap) ∧ d1 = inRange ivStPtr (32 * stCap))
    (hPvT : vStPtr ≠ 0#64 → Pv = region vStPtr (16 * stCap) ∧ d2 = inRange vStPtr (16 * stCap))
    (hwf2 : st2.Wf) (hExt02 : st.Extends st2)
    (har2 : ar2.Wf) (hExtAr02 : ar.clearRetired.Extends ar2)
    (hCons02 : ar.clearRetired.Conserves ar2 (fun _ => False) (fun k => d1 k ∨ d2 k))
    (hNbnd : nbnd ≠ 0#64 → ∃ B : Int, IsCauchyBound P B ∧
      BigInt.Denotes st2 bnd B ∧ BigInt.Denotes st2 nbnd (-B))
    (hm4 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 scrPtr scrCap ⋆
      Pv ⋆ Piv ⋆ MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
      AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st2 sturmPtr S) dSturm ⋆ R) m4)
    (hQ : DfsSpecPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpIvPtr tmpEncPtr sturmPtr
      scrCap st ar P S dSturm R Q) :
    wp Γ Q X (dfsAllocInitExpr ctxPtr arbPtr poolPtr arenaPtr tmpIvPtr tmpEncPtr sturmPtr
      ivStPtr vStPtr scnt bnd nbnd (BitVec.ofNat 64 ar.top)
      (BitVec.ofNat 64 deg) (BitVec.ofNat 64 stCap)) m4 := by
  have hstCapLt : stCap < 2 ^ 56 := by omega
  unfold dfsAllocInitExpr
  refine wp_join0 (fun mF =>
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 scrPtr scrCap ⋆
     Pv ⋆ Piv ⋆ MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
     AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st2 sturmPtr S) dSturm ⋆ R) mF) ?_ ?_
  · intro _ mF hmF
    have hd1M :=
      sep_mono (P := Piv) (P' := MemDom d1) hPivDom (by framecalc using hmF : (Piv ⋆ _) mF)
    have hd2M := sep_mono (P := Pv) (P' := MemDom d2) hPvDom (by framecalc using hd1M : (Pv ⋆ _) mF)
    have hM := memDom_merge (by framecalc using hd2M : (MemDom d1 ⋆ MemDom d2 ⋆ _) mF)
    obtain ⟨hsRel, hmRel⟩ :=
      dfs_qqbarCtx_release_frame har2 hExtAr02 hCons02 (by framecalc using hM :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 scrPtr scrCap ⋆
       MemDom (fun k => d1 k ∨ d2 k) ⋆ MemDom ar.retired ⋆
       (QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
        WithDom (FmpzPolyArrayAt st2 sturmPtr S) dSturm ⋆ R)) mF)
    wp_unfold; refine ⟨hsRel, ?_⟩
    exact (hQ qqbarErrCount st2 _ hwf2 hExt02).1 rfl (by framecalc using hmRel)
  · intro _ hJ4
    fbranch hiv0 hivNz
    · exact hJ4 m4 hm4
    · fbranch hv0 hvNz
      · exact hJ4 m4 hm4
      · fbranch hnb0 hnbNz
        · exact hJ4 m4 hm4
        · obtain ⟨B, hCauchyB, hBden, hNBden⟩ := hNbnd hnbNz
          have hd1Eq : d1 = inRange ivStPtr (32 * stCap) := (hPivT hivNz).2
          have hd2Eq : d2 = inRange vStPtr (16 * stCap) := (hPvT hvNz).2
          have hConsIvV : ar.clearRetired.Conserves ar2 (fun _ => False)
              (fun k => inRange ivStPtr (32 * stCap) k ∨ inRange vStPtr (16 * stCap) k) := by
            rw [← hd1Eq, ← hd2Eq]; exact hCons02
          have hm4R : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 scrPtr scrCap ⋆
              region ivStPtr (32 * stCap) ⋆ region vStPtr (16 * stCap) ⋆ MemDom ar.retired ⋆
              QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
              WithDom (FmpzPolyArrayAt st2 sturmPtr S) dSturm ⋆ R) m4 := by
            rw [(hPivT hivNz).1, (hPvT hvNz).1] at hm4
            framecalc using hm4
          obtain ⟨_, _, _, hu4⟩ := qqbarCtxPtrs_unpack (by framecalc using hm4R :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 scrPtr scrCap ⋆ _) m4)
          have hldS0 : loadVal m4 i64 (arbPtr + 8#64) = some scrPtr :=
            loadVal_cell64 (by framecalc using hu4)
          have hldC0 : loadVal m4 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
            loadVal_cell64 (by framecalc using hu4)
          wp_unfold; refine ⟨scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
          refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hu4,
            fun rwPtr m5 hRwRes => ?_⟩
          fbranch hrw0 hrwNz
          · rcases hRwRes with ⟨_, hm5⟩ | ⟨_, hne, _⟩
            · have hctx5 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm5 :
                (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                 cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                   cell64 (arbPtr + 8#64) scrPtr ⋆
                 cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
                 FlintArenaAt arenaPtr ar2 ⋆ region scrPtr scrCap ⋆ _) m5)
              have hd1M := sep_mono (P := region ivStPtr (32 * stCap))
                (P' := MemDom (inRange ivStPtr (32 * stCap)))
                (fun _ h => region_to_memDom (by omega) h)
                (by framecalc using hctx5 : (region ivStPtr (32 * stCap) ⋆ _) m5)
              have hd2M := sep_mono (P := region vStPtr (16 * stCap))
                (P' := MemDom (inRange vStPtr (16 * stCap)))
                (fun _ h => region_to_memDom (by omega) h)
                (by framecalc using hd1M : (region vStPtr (16 * stCap) ⋆ _) m5)
              have hM := memDom_merge (by framecalc using hd2M :
                (MemDom (inRange ivStPtr (32 * stCap)) ⋆ MemDom (inRange vStPtr (16 * stCap)) ⋆
                  _) m5)
              obtain ⟨hsRel, hmRel⟩ := dfs_qqbarCtx_release_frame har2 hExtAr02 hConsIvV
                (by framecalc using hM :
                  (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 scrPtr scrCap ⋆
                   MemDom (fun k => inRange ivStPtr (32 * stCap) k ∨
                     inRange vStPtr (16 * stCap) k) ⋆
                   MemDom ar.retired ⋆
                   (QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
                    WithDom (FmpzPolyArrayAt st2 sturmPtr S) dSturm ⋆ R)) m5)
              wp_unfold; refine ⟨hsRel, ?_⟩
              exact (hQ qqbarErrCount st2 _ hwf2 hExt02).1 rfl (by framecalc using hmRel)
            · exact absurd hrw0 hne
          · rcases hRwRes with ⟨h0, _⟩ | ⟨hrwEq, _, h128le, hm5⟩
            · exact absurd h0 hrwNz
            · have h128eq : (((if (8 * 16 : BitVec 64).toNat = 0 then 8
                  else (8 * 16 : BitVec 64).toNat) + 7) / 8) * 8 = 128 := by decide
              rw [h128eq] at h128le hm5
              have hsub128 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h128le
              have hctx5 :=
                qqbarCtxPtrs_pack hsub128.1 hsub128.2.1 hsub128.2.2 (by framecalc using hm5 :
                (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                 cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                 cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 128) ⋆
                 cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 128)) ⋆ BiPool.At poolPtr st2 ⋆
                 FlintArenaAt arenaPtr ar2 ⋆
                 region (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆ _) m5)
              have hRwSl := dfs_region128_to_bigRatSlots8
                (by rw [← hrwEq] at hctx5; framecalc using hctx5 : (region rwPtr 128 ⋆ _) m5)
              have hIvSl := region_to_qqbarIsoIntervalSlotsAt stCap ivStPtr (by omega)
                (by framecalc using hRwSl : (region ivStPtr (32 * stCap) ⋆ _) m5)
              obtain ⟨wsV0, hwsV0Len, hmV0⟩ :=
                dfs_region_to_array64_sep (2 * stCap) vStPtr (by omega)
                (m := m5) (by
                  rw [show 8 * (2 * stCap) = 16 * stCap by omega]; framecalc using hIvSl)
              -- `half->num = BI_ONE; half->den = bi_from_i64(pool, 2);`
              obtain ⟨wh0, wh1, hmHalf⟩ := bigRatSlot_unpack
                (by framecalc using hmV0 : (BigRat.Slot (rwPtr + 112#64) ⋆ _) m5)
              obtain ⟨hsH0, m5a⟩ := store_cell64 biOne
                (by framecalc using hmHalf : (cell64 (rwPtr + 112#64) wh0 ⋆ _) m5)
              dfs_let_step
              rw [show BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 from by decide,
                  show BitVec.signExtend 64 (2 : BitVec 32) * 16 = 32#64 from by decide,
                  show BitVec.signExtend 64 (3 : BitVec 32) * 16 = 48#64 from by decide,
                  show BitVec.signExtend 64 (4 : BitVec 32) * 16 = 64#64 from by decide,
                  show BitVec.signExtend 64 (5 : BitVec 32) * 16 = 80#64 from by decide,
                  show BitVec.signExtend 64 (6 : BitVec 32) * 16 = 96#64 from by decide,
                  show BitVec.signExtend 64 (7 : BitVec 32) * 16 = 112#64 from by decide]
              rw [wp_store64, Arg.val_var, Arg.val_imm, show (3 : BitVec 64) = biOne from rfl]
              refine ⟨hsH0, ?_⟩
              generalize storeMem m5 i64 (rwPtr + 112#64) biOne = mem5a at m5a ⊢
              dfs_let_step
              obtain ⟨_, _, _, hu5a⟩ := qqbarCtxPtrs_unpack (by framecalc using m5a :
                (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2
                  (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆ _) mem5a)
              refine wp_call_spec hBiFromI64 ?_; dsimp only [vals, Arg.val]
              refine ⟨st2, _, hwf2, by framecalc using hu5a,
                fun twoH st3 m5b hwf3 hExt23 hInl _ hm5b => ?_⟩
              have hExt03 := PoolState.Extends.trans hExt02 hExt23
              have hTwoDen : BigInt.Denotes st3 twoH 2 :=
                (hInl (by unfold isInlineInt; decide)).2
              have hctx5b :=
                qqbarCtxPtrs_pack hsub128.1 hsub128.2.1 hsub128.2.2 (by framecalc using hm5b :
                (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                 cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                 cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 128) ⋆
                 cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 128)) ⋆ BiPool.At poolPtr st3 ⋆
                 FlintArenaAt arenaPtr ar2 ⋆
                 region (scrPtr + BitVec.ofNat 64 128) (scrCap - 128) ⋆ _) m5b)
              have hSt3 := sep_mono (P' := WithDom (FmpzPolyArrayAt st3 sturmPtr S) dSturm)
                (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExt23 ha, hb⟩)
                (by
                  framecalc using hctx5b : (WithDom (FmpzPolyArrayAt st2 sturmPtr S) dSturm ⋆
                  _) m5b)
              -- Store `half->den = twoH` and `iv_st[0] = ((-B, 1), (B, 1))`
              obtain ⟨hsH1, m5c⟩ := store_cell64 twoH
                (by
                  rw [show rwPtr + 112#64 + 8#64 = rwPtr + 120#64 by
                    rw [BitVec.add_assoc]; rfl] at hSt3
                  framecalc using hSt3 : (cell64 (rwPtr + 120#64) wh1 ⋆ _) m5b)
              have hIv0Sp : QqbarIsoIntervalSlotsAt ivStPtr stCap =
                  (BigRat.Slot ivStPtr ⋆ BigRat.Slot (ivStPtr + 16#64) ⋆
                   QqbarIsoIntervalSlotsAt (ivStPtr + 32#64) (stCap - 1)) := by
                have hn : stCap = (stCap - 1) + 1 := by omega
                conv => lhs; rw [hn]
                change QqbarIsoIntervalSlot ivStPtr ⋆
                  QqbarIsoIntervalSlotsAt (ivStPtr + 32#64) (stCap - 1) = _
                unfold QqbarIsoIntervalSlot; rfl
              rw [hIv0Sp] at m5c
              dfs_let_step
              rw [show rwPtr + 112#64 + 8 = rwPtr + 120#64 from by rw [BitVec.add_assoc]; rfl]
              rw [wp_store64, Arg.val_var, Arg.val_var]
              refine ⟨hsH1, ?_⟩
              generalize storeMem m5b i64 (rwPtr + 120#64) twoH = mem5c at m5c ⊢
              obtain ⟨wi0, wi1, m5c1⟩ :=
                bigRatSlot_unpack (by framecalc using m5c : (BigRat.Slot ivStPtr ⋆ _) mem5c)
              obtain ⟨wi2, wi3, m5c2⟩ := bigRatSlot_unpack
                (by framecalc using m5c1 : (BigRat.Slot (ivStPtr + 16#64) ⋆ _) mem5c)
              dfs_let_step
              rw [show ivStPtr + (0 : BitVec 64) * 32 = ivStPtr from by simp]
              rw [wp_store64, Arg.val_var, Arg.val_var]
              obtain ⟨hsI0, m5d⟩ :=
                store_cell64 nbnd (by framecalc using m5c2 : (cell64 ivStPtr wi0 ⋆ _) mem5c)
              refine ⟨hsI0, ?_⟩
              generalize storeMem mem5c i64 ivStPtr nbnd = mem5d at m5d ⊢
              dfs_let_step
              rw [show ivStPtr + (0 : BitVec 64) * 32 = ivStPtr from by simp]
              rw [wp_store64, Arg.val_var, Arg.val_imm]
              obtain ⟨hsI1, m5e⟩ :=
                store_cell64 biOne (by
                framecalc using m5d : (cell64 (ivStPtr + 8#64) wi1 ⋆ _) mem5d)
              refine ⟨hsI1, ?_⟩
              generalize storeMem mem5d i64 (ivStPtr + 8#64) biOne = mem5e at m5e ⊢
              dfs_let_step
              rw [show ivStPtr + (0 : BitVec 64) * 32 = ivStPtr from by simp]
              rw [wp_store64, Arg.val_var, Arg.val_var]
              obtain ⟨hsI2, m5f⟩ :=
                store_cell64 bnd (by framecalc using m5e : (cell64 (ivStPtr + 16#64) wi2 ⋆ _) mem5e)
              refine ⟨hsI2, ?_⟩
              generalize storeMem mem5e i64 (ivStPtr + 16#64) bnd = mem5f at m5f ⊢
              dfs_let_step
              rw [show ivStPtr + (0 : BitVec 64) * 32 = ivStPtr from by simp]
              rw [wp_store64, Arg.val_var, Arg.val_imm]
              obtain ⟨hsI3, m5g⟩ := store_cell64 biOne
                (by
                  rw [show ivStPtr + 16#64 + 8#64 = ivStPtr + 24#64 by
                    rw [BitVec.add_assoc]; rfl] at m5f
                  framecalc using m5f : (cell64 (ivStPtr + 24#64) wi3 ⋆ _) mem5f)
              refine ⟨hsI3, ?_⟩
              generalize storeMem mem5f i64 (ivStPtr + 24#64) biOne = mem5g at m5g ⊢
              dfs_let_step
              rw [show ivStPtr + (0 : BitVec 64) * 32 = ivStPtr from by simp]
              have hHalfAt := dfs_half_bigRatAtRat (p := rwPtr + 112#64) (m := mem5g) hTwoDen
                (by
                  rw [show rwPtr + 112#64 + 8#64 = rwPtr + 120#64 from by
                    rw [BitVec.add_assoc]; rfl]
                  framecalc using m5g)
              have hIvLoAt :=
                bigRatAtRat_of_int (z := -B) (m := mem5g) (BigInt.Denotes.mono hExt23 hNBden)
                (by rw [show (3#64 : BitVec 64) = biOne from rfl]; framecalc using hHalfAt)
              have hIvHiAt :=
                bigRatAtRat_of_int (z := B) (m := mem5g) (BigInt.Denotes.mono hExt23 hBden)
                (by
                  rw [show ivStPtr + 16#64 + 8#64 = ivStPtr + 24#64 from by
                    rw [BitVec.add_assoc]; rfl,
                    show (3#64 : BitVec 64) = biOne from rfl]
                  framecalc using hIvLoAt)
              -- `v_neg = qqbar_sturm_var(pool, eval_t, sturm, scnt, &iv_st[0].lo)`
              -- `v_pos = qqbar_sturm_var(pool, eval_t, sturm, scnt, &iv_st[0].hi)`
              refine dfs_sturm_var_ctx_call hSturmVar hwf3 hscntEq hSlenLt
                (by framecalc using hIvHiAt) (fun vNeg st4 m6 hwf4 hExt34 hvNegRes hm6 => ?_)
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              have hm6a := sep_mono (P' := BigRat.AtRat st4 (rwPtr + 112#64) (1 / 2))
                (fun _ h => BigRat.AtRat.mono hExt34 h)
                (by framecalc using hm6 : (BigRat.AtRat st3 (rwPtr + 112#64) (1 / 2) ⋆ _) m6)
              have hm6b := sep_mono (P' := BigRat.AtRat st4 (ivStPtr + 16#64) (B : Rat))
                (fun _ h => BigRat.AtRat.mono hExt34 h)
                (by framecalc using hm6a : (BigRat.AtRat st3 (ivStPtr + 16#64) (B : Rat) ⋆ _) m6)
              dfs_let_step
              rw [show ivStPtr + (0 : BitVec 64) * 32 = ivStPtr from by simp]
              refine dfs_sturm_var_ctx_call hSturmVar hwf4 hscntEq hSlenLt
                (by framecalc using hm6b) (fun vPos st5 m7 hwf5 hExt45 hvPosRes hm7 => ?_)
              have hExt05 := PoolState.Extends.trans hExt04 hExt45
              have hm7a := sep_mono (P' := BigRat.AtRat st5 (rwPtr + 112#64) (1 / 2))
                (fun _ h => BigRat.AtRat.mono hExt45 h)
                (by framecalc using hm7 : (BigRat.AtRat st4 (rwPtr + 112#64) (1 / 2) ⋆ _) m7)
              have hm7b := sep_mono (P' := BigRat.AtRat st5 ivStPtr ((-B : Int) : Rat))
                (fun _ h => BigRat.AtRat.mono hExt45 h)
                (by framecalc using hm7a : (BigRat.AtRat st4 ivStPtr ((-B : Int) : Rat) ⋆ _) m7)
              -- `G[0]` (`J6(0)`): restore scratch + arena, return `QQBAR_ERR_COUNT`
              exact dfs_post_sturm_init_wp (hδ := hδ) hSturmVar hBisect hBrMid hEvalSgn hPush
                hBrSub hBrAdd hBrMul hcap58 hscrPos hscrFit h128le hrwEq hPge2 hPnorm hPne
                hSimp hPlenLt hSturm hSlenLt hscntEq hdegEq hstCapEq hGap hCauchyB hvNegRes
                hvPosRes hwsV0Len hwf5 hExt05 har2 hExtAr02 hConsIvV
                (by framecalc using hm7b) hQ


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
theorem qqbar_sturm_isolate_dfs_wp (Γ : Env)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hCauchy : Γ.Has "qqbar_cauchy_bound_pow2" qqbarCauchyBoundPow2Spec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hBiFromI64 : Γ.Has "bi_from_i64" biFromI64InlineOomSpec)
    (hSturmVar : Γ.Has "qqbar_sturm_var" qqbarSturmVarSpec)
    (hBisect : Γ.Has "qqbar_bisect_refine_real" qqbarBisectRefineRealSpec)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hPush : Γ.Has "qqbar_sturm_push" qqbarSturmPushSpec)
    (hBrSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec) :
    ∀ xs m Q X, qqbarSturmIsolateDfsSpec xs m Q X →
      Func.wp Γ qqbar_sturm_isolate_dfs.body xs m Q X := by
  rintro ⟨ctxPtr, tmpIvPtr, tmpEncPtr, sturmPtr, scnt, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, S, dSturm, R,
      hwf, har, hPge2, hPlenLt, hPlead, hSimp, hscntEq, hSlenLt, hSturm, hm, hQ⟩
  dsimp only [Func.wp, qqbar_sturm_isolate_dfs, qqbar_sturm_isolate_dfs_body]
  have hS0 : S[0]? = some P := hSturm.2.1
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  let deg : Nat := P.length - 1
  let stCap : Nat := 2 * deg + 8
  have hstCapLt : stCap < 2 ^ 56 := by omega
  obtain ⟨δ, hδ, hGap⟩ := sturm_var_diff_ge_two_gap hSturm hSimp
  obtain ⟨alloc0, dP0, dRest, hdSturmEq, hmSp0⟩ := dfs_sturm_head_unpack hS0
    (by framecalc using hm : (WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ _) m)
  obtain ⟨cP0, hsP0, tailP0, hPnorm, hhsP0, _, _, hdenP0, hFlatP0⟩ :=
    fmpzPolyAtCap_unpack (withDom_elim (by framecalc using hmSp0 :
      (WithDom (FmpzPolyAtCap st sturmPtr P alloc0) dP0 ⋆ _) m))
  have hldPlen : loadVal m i64 (sturmPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (by framecalc using hFlatP0)
  have hldPoly : loadVal m i64 ctxPtr = some polyPtr :=
    qqbarCtxPtrs_load_poly (by framecalc using hm)
  have hldPool : loadVal m i64 polyPtr = some poolPtr :=
    (qqbarCtxPtrs_load_pool (by framecalc using hm :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       (QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
        WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R)) m)).1
  have hldAr : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
    qqbarCtxPtrs_load_arena (by framecalc using hm)
  have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
    qqbarCtxPtrs_load_arb (by framecalc using hm)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    qqbarCtxPtrs_load_arena_top (by framecalc using hm)
  have hEnt := dfs_qqbarCtx_enter_frame (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
     (QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
      WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R)) m)
  obtain ⟨hcap58, hscrPos, hscrFit, _⟩ := qqbarCtxPtrs_unpack (by framecalc using hEnt :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
     (MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆ AcbSlotsAt tmpEncPtr deg ⋆
      WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R)) m)
  have hdegBv : BitVec.ofNat 64 P.length - 1 = BitVec.ofNat 64 deg := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; show 1 ≤ P.length; omega
    rw [BitVec.toNat_sub_of_le h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
        omega)]
  have hstCapBv : 2 * BitVec.ofNat 64 deg + 8 = BitVec.ofNat 64 stCap := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hivSzBv : BitVec.ofNat 64 stCap * 32 = BitVec.ofNat 64 (32 * stCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hvSzBv : 2 * BitVec.ofNat 64 stCap * 8 = BitVec.ofNat 64 (16 * stCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [wp_let_mul_eq, wp_let_add_eq, wp_let_add_eq, wp_load]
  simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte,
    show (0 : BitVec 64) * 24 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨BitVec.ofNat 64 P.length, hldPlen, ?_⟩
  rw [wp_let_sub_eq, wp_load]
  simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, hdegBv]
  refine ⟨polyPtr, hldPoly, ?_⟩
  rw [wp_load]
  simp only [Arg.val]
  refine ⟨poolPtr, hldPool, ?_⟩
  rw [wp_load]
  simp only [Arg.val]
  refine ⟨polyPtr, hldPoly, ?_⟩
  rw [wp_let_add_eq, wp_load]
  simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  refine ⟨arenaPtr, hldAr, ?_⟩
  rw [wp_let_add_eq, wp_load]
  simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  refine ⟨arbPtr, hldArb, ?_⟩
  rw [wp_let_add_eq, wp_load]
  simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  rw [wp_let_mul_eq, wp_let_add_eq, wp_let_mul_eq]
  simp only [Arg.val, lift2, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, hstCapBv, hivSzBv]
  refine dfs_alloc_arena_call hArenaAlloc (by exact har : ar.clearRetired.Wf) (by omega) (by
    omega) (by omega)
    (by framecalc using hEnt) (fun ivStPtr ar1 m1 har1 hExtAr01 hivRes => ?_)
  have hAr1 : (∃ d1 : BitVec 64 → Prop, ar.clearRetired.Conserves ar1 (fun _ => False) d1 ∧
      (ivStPtr = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
        MemDom d1 ⋆ MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
        AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R) m1) ∧
      (ivStPtr ≠ 0#64 → d1 = inRange ivStPtr (32 * stCap) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
         region ivStPtr (32 * stCap) ⋆ MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
         AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R) m1)) := by
    rcases hivRes with ⟨h0, hc, hm1⟩ | ⟨hne, _, _, hc, hm1⟩
    · exact ⟨fun _ => False, hc, fun _ => by rw [memDom_empty]; framecalc using hm1,
        fun h => absurd h0 h⟩
    · exact ⟨inRange ivStPtr (32 * stCap), hc, fun h => absurd h hne, fun _ => ⟨rfl, by
        framecalc using hm1⟩⟩
  obtain ⟨d1, hCons01, hIv0, hIvNz⟩ := hAr1
  -- Pack `m1` uniformly with `Piv` so we can allocate `v_st` once
  let Piv : Mem 64 → Prop := if ivStPtr = 0#64 then MemDom d1 else region ivStPtr (32 * stCap)
  have hm1P : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
      Piv ⋆ MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
      AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R) m1 := by
    by_cases h0 : ivStPtr = 0#64
    · dsimp only [Piv]; simp only [h0, ↓reduceIte]; exact hIv0 h0
    · dsimp only [Piv]; simp only [h0, ↓reduceIte]; exact (hIvNz h0).2
  have hPivDom : ∀ mX, Piv mX → MemDom d1 mX := fun mX h => by
    by_cases h0 : ivStPtr = 0#64
    · dsimp only [Piv] at h; simp only [h0, ↓reduceIte] at h; exact h
    · dsimp only [Piv] at h; simp only [h0, ↓reduceIte] at h; rw [(hIvNz h0).1]
      exact region_to_memDom (by omega) h
  wp_unfold; rw [hvSzBv]
  refine dfs_alloc_arena_call hArenaAlloc har1 (by omega) (by omega) (by omega)
    (by framecalc using hm1P) (fun vStPtr ar2 m2 har2 hExtAr12 hvRes => ?_)
  have hExtAr02 := ArenaState.Extends.trans hExtAr01 hExtAr12
  have hAr2 : ∃ d2 : BitVec 64 → Prop, ar1.Conserves ar2 (fun _ => False) d2 ∧
      (vStPtr = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar2 scrPtr scrCap ⋆
        MemDom d2 ⋆ Piv ⋆ MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
        AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R) m2) ∧
      (vStPtr ≠ 0#64 → d2 = inRange vStPtr (16 * stCap) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar2 scrPtr scrCap ⋆
         region vStPtr (16 * stCap) ⋆ Piv ⋆ MemDom ar.retired ⋆
           QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
         AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R) m2) := by
    rcases hvRes with ⟨h0, hc, hm2⟩ | ⟨hne, _, _, hc, hm2⟩
    · exact ⟨fun _ => False, hc, fun _ => by
        dsimp only [Piv]; rw [memDom_empty]; framecalc using hm2,
        fun h => absurd h0 h⟩
    · exact ⟨inRange vStPtr (16 * stCap), hc, fun h => absurd h hne, fun _ => ⟨rfl, by
        dsimp only [Piv]; framecalc using hm2⟩⟩
  obtain ⟨d2, hCons12, hV0, hVNz⟩ := hAr2
  have hCons02 : ar.clearRetired.Conserves ar2 (fun _ => False) (fun k => d1 k ∨ d2 k) :=
    dfs_conserves_merge har2 hExtAr01 hExtAr12 hCons01 hCons12
  let Pv : Mem 64 → Prop := if vStPtr = 0#64 then MemDom d2 else region vStPtr (16 * stCap)
  have hm2P : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar2 scrPtr scrCap ⋆
      Pv ⋆ Piv ⋆ MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
      AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ R) m2 := by
    by_cases h0 : vStPtr = 0#64
    · dsimp only [Pv]; simp only [h0, ↓reduceIte]; exact hV0 h0
    · dsimp only [Pv]; simp only [h0, ↓reduceIte]; exact (hVNz h0).2
  have hPvDom : ∀ mX, Pv mX → MemDom d2 mX := fun mX h => by
    by_cases h0 : vStPtr = 0#64
    · dsimp only [Pv] at h; simp only [h0, ↓reduceIte] at h; exact h
    · dsimp only [Pv] at h; simp only [h0, ↓reduceIte] at h; rw [(hVNz h0).1]
      exact region_to_memDom (by omega) h
  -- `bnd = qqbar_cauchy_bound_pow2(pool, p_sf)`
  obtain ⟨alloc1, dP1, dRest1, hdEq1, hm2Sp⟩ := dfs_sturm_head_unpack hS0
    (by framecalc using hm2P : (WithDom (FmpzPolyArrayAt st sturmPtr S) dSturm ⋆ _) m2)
  obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack (by framecalc using hm2Sp :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar2 scrPtr scrCap ⋆ _) m2)
  wp_unfold; refine wp_call_spec hCauchy ?_; dsimp only [vals, Arg.val]
  refine ⟨st, P, alloc1, dP1, _, hwf, hPne, by framecalc using hu2,
    fun bnd st1 m3 hwf1 hExt01 hbndRes hm3 => ?_⟩
  have hctx3 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm3 :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
     FlintArenaAt arenaPtr ar2 ⋆ region scrPtr scrCap ⋆ _) m3)
  have hRest3 := sep_mono (P' := WithDom (FmpzPolyArrayAt st1 (sturmPtr + 24#64) S.tail) dRest1)
    (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExt01 ha, hb⟩)
    (by
      framecalc using hctx3 : (WithDom (FmpzPolyArrayAt st (sturmPtr + 24#64) S.tail) dRest1 ⋆
      _) m3)
  have hm3' := dfs_sturm_head_pack (m := m3) hS0 hdEq1 (by framecalc using hRest3)
  -- `G[1]` (`J0(1)` `nbnd`): `(bnd == BI_OOM) ? BI_OOM : bi_neg(pool, bnd)`
  refine wp_join_vars1 (fun nbnd m4 =>
    ∃ st2 : PoolState, st2.Wf ∧ st.Extends st2 ∧
      (nbnd ≠ 0#64 → ∃ B : Int, IsCauchyBound P B ∧
        BigInt.Denotes st2 bnd B ∧ BigInt.Denotes st2 nbnd (-B)) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar2 scrPtr scrCap ⋆
       Pv ⋆ Piv ⋆ MemDom ar.retired ⋆ QqbarIsoIntervalSlotsAt tmpIvPtr deg ⋆
       AcbSlotsAt tmpEncPtr deg ⋆ WithDom (FmpzPolyArrayAt st2 sturmPtr S) dSturm ⋆ R) m4) ?_ ?_
  · rintro _ nbnd m4 ⟨st2, hwf2, hExt02, hNbnd, hm4⟩
    -- `G[0]` (`J4(0)`): release arena + return `QQBAR_ERR_COUNT`
    exact dfs_alloc_init_wp (hδ := hδ) hScrAlloc hBiFromI64 hSturmVar hBisect hBrMid hEvalSgn hPush
      hBrSub hBrAdd hBrMul hcap58 hscrPos hscrFit hPge2 hPnorm hPne hSimp hPlenLt hSturm
      hSlenLt hscntEq rfl rfl hGap hPivDom hPvDom
      (fun h => ⟨by simp [Piv, h], (hIvNz h).1⟩)
      (fun h => ⟨by simp [Pv, h], (hVNz h).1⟩)
      hwf2 hExt02 har2 hExtAr02 hCons02 hNbnd (by framecalc using hm4) hQ
  · -- Body of `G[1]` (`J0(1)` `nbnd`): `(bnd == BI_OOM) ? BI_OOM : bi_neg(pool, bnd)`
    intro _ hJ0
    fbranch hbndZ hbndNz
    · exact hJ0 0#64 m3 ⟨st1, hwf1, hExt01, fun h => absurd rfl h, by
        dsimp only [Pv, Piv]; framecalc using hm3'⟩
    · rcases hbndRes with h0 | ⟨B, hBpos, hBden, hBCauchy⟩
      · exact absurd h0 hbndNz
      · obtain ⟨_, _, _, hu3⟩ := qqbarCtxPtrs_unpack (by framecalc using hm3' :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar2 scrPtr scrCap ⋆ _) m3)
        refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, B, _, hwf1, hBden, by framecalc using hu3,
          fun nbnd st2 m4 hwf2 hExt12 hnbRes hm4 => ?_⟩
        have hExt02 := PoolState.Extends.trans hExt01 hExt12
        have hctx4 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm4 :
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
             cell64 (arbPtr + 8#64) scrPtr ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
           FlintArenaAt arenaPtr ar2 ⋆ region scrPtr scrCap ⋆ _) m4)
        have hSt4 := sep_mono (P' := WithDom (FmpzPolyArrayAt st2 sturmPtr S) dSturm)
          (fun _ ⟨ha, hb⟩ => ⟨FmpzPolyArrayAt.mono hExt12 ha, hb⟩)
          (by framecalc using hctx4 : (WithDom (FmpzPolyArrayAt st1 sturmPtr S) dSturm ⋆ _) m4)
        exact hJ0 nbnd m4 ⟨st2, hwf2, hExt02, fun hnz => by
            rcases hnbRes with h0 | hden
            · exact absurd h0 hnz
            · exact ⟨B, hBCauchy hPge2 hPlead, BigInt.Denotes.mono hExt12 hBden, hden⟩,
          by dsimp only [Pv, Piv]; framecalc using hSt4⟩

end

end LeanQbe.T.Examples.Flint.Proofs
