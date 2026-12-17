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

private theorem db_wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
private theorem db_stCap_lt56 {plen deg stCap : Nat}
    (hp : plen < 2 ^ 54) (hd : deg = plen - 1) (hs : stCap = 2 * deg + 8) :
    stCap < 2 ^ 56 := by
  have hdeg : deg < 2 ^ 54 := hd ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp
  rw [hs]; exact Nat.lt_trans
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hdeg (by decide)) 8) (by decide)
private theorem db_bv64_lt56 {n : Nat} (h : n < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
private theorem db_add1_toNat {x : BitVec 64} {n stCap : Nat}
    (hx : x.toNat = n) (hn : n < stCap) (hs : stCap < 2 ^ 56) :
    (x + 1).toNat = n + 1 := by
  have hnc : n + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.succ_lt_succ (Nat.lt_trans hn hs)) (by decide)
  rw [BitVec.toNat_add, hx, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hnc]
private theorem db_idx16_pair {x : BitVec 64} {n stCap : Nat}
    (hx : x.toNat = n) (hn : n < stCap) (hs : stCap < 2 ^ 56) :
    2 * x * 8 = BitVec.ofNat 64 (16 * n) ∧
    (2 * x + 1) * 8 = BitVec.ofNat 64 (16 * n + 8) := by
  have hn56 : n < 2 ^ 56 := Nat.lt_trans hn hs
  have h2 : 2 * n < 2 ^ 64 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn56 (by decide)) (by decide)
  have h2p1 : 2 * n + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hn56 (by decide)) 1) (by decide)
  have h16 : 16 * n < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hn56 (by decide)) (by decide)
  have h16p8 : 16 * n + 8 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hn56 (by decide)) 8) (by decide)
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_mul, BitVec.toNat_mul, hx, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt (by rw [Nat.mul_right_comm, Nat.mul_comm 2 8]; exact h16),
      Nat.mod_eq_of_lt h16, Nat.mul_right_comm, Nat.mul_comm 2 8]
  · rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, hx, BitVec.toNat_ofNat,
      show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2p1,
      Nat.mod_eq_of_lt (by rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm 2 8]; exact h16p8),
      Nat.mod_eq_of_lt h16p8, Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm 2 8, Nat.one_mul]
private theorem db_ite_len_le1 {α : Type _} (c : Prop) [Decidable c] (x : α) :
    (if c then [x] else []).length ≤ 1 := by
  by_cases h : c <;> simp [h]

public section

private theorem dfs_withDom_sturm_mono {st1 st2 : PoolState} (hExt : st1.Extends st2)
    {p : BitVec 64} {S : List FmpzPoly} {d : BitVec 64 → Prop} {m : Mem 64}
    (h : WithDom (FmpzPolyArrayAt st1 p S) d m) :
    WithDom (FmpzPolyArrayAt st2 p S) d m :=
  ⟨FmpzPolyArrayAt.mono hExt h.1, h.2⟩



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
    refine dfs_br_bin_inplaceL_call hBrMul hwfC (fperm% hmC)
      (fun rcH stH mH _ hwfH hExtCH => ⟨?_, ?_⟩)
    · rintro rfl hmH
      have hExt0H := PoolState.Extends.trans hExt0C hExtCH
      have hH7 := hmH
      fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtCH, AcbArrayAt.mono hExtCH,
        BigRat.AtRat.mono hExtCH, dfs_withDom_sturm_mono hExtCH] at hH7
      fbranch hh0 hh1
      · exact absurd hh0 (by decide)
      · have htr1 : (tr + 1#64).toNat = tr.toNat + 1 :=
          q_bv64_add1_toNat (Nat.lt_trans (Nat.succ_lt_succ htr64) (by decide))
        fsteps_straight
        exact hBackTr v1C v2C (tr + 1#64) mH
          (by rw [htr1]; exact Nat.sub_lt_sub_left htr64 (Nat.lt_succ_self _))
          ⟨stH, del * (1 / 2), by rw [htr1]; exact htr64, hwfH, hExt0H,
           by grind, by grind, by unfold DfsTriesStepMem; fperm hH7⟩
    · rintro rfl hmH
      have hExt0H := PoolState.Extends.trans hExt0C hExtCH
      have a4 := hmH
      fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtCH, AcbArrayAt.mono hExtCH,
        dfs_withDom_sturm_mono hExtCH, q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
        q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)), q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
        q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a4
      fbranch hh0 hh1
      · exact hFailTr stH mH 1#64 v1C v2C brkC hwfH hExt0H (Or.inl (by
          decide)) hbrkC (by unfold DfsTriesFailMem; fperm a4)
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
      have a2 := h
      fsep_apply! [q_bigRatAtRat_to_slot (p := (rwPtr + 80#64)),
        q_bigRatAtRat_to_slot (p := (rwPtr + 96#64))] at a2
      fperm a2
    fbranch hslNz hslZ
    · fbranch hsrNz hsrZ
      · have hMlNe : evalZPoly P (mid - del) ≠ 0 := fun h0 => by
          dsimp only [mid] at h0
          rw [hslEq] at hslNz; unfold zPolySgnRat at hslNz; simp [h0] at hslNz
        have hMrNe : evalZPoly P (mid + del) ≠ 0 := fun h0 => by
          dsimp only [mid] at h0
          rw [hsrEq] at hsrNz; unfold zPolySgnRat at hsrNz; simp [h0] at hsrNz
        refine dfs_sturm_var_ctx_call hSturmVar hwfSr hscntEq hSlenLt (fperm% hSr9)
          (fun vml' stVl mVl hwfVl hExtSrVl hvmlRes hmVl => ?_)
        have hExt0Vl := PoolState.Extends.trans hExt0Sr hExtSrVl
        have hVl9 := hmVl
        fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtSrVl, AcbArrayAt.mono hExtSrVl,
          BigRat.AtRat.mono hExtSrVl] at hVl9
        refine dfs_sturm_var_ctx_call hSturmVar hwfVl hscntEq hSlenLt (fperm% hVl9)
          (fun vmr' stVr mVr hwfVr hExtVlVr hvmrRes hmVr => ?_)
        have hExt0Vr := PoolState.Extends.trans hExt0Vl hExtVlVr
        have hVr9 := hmVr
        fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtVlVr, AcbArrayAt.mono hExtVlVr,
          BigRat.AtRat.mono hExtVlVr] at hVr9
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
          have a7 := hmX
          fsep_apply! [q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
            q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
            q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
            q_bigRatAtRat_to_slot (p := (rwPtr + 64#64)),
            q_bigRatAtRat_to_slot (p := (rwPtr + 80#64)),
            q_bigRatAtRat_to_slot (p := (rwPtr + 96#64)),
            q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a7
          unfold DfsTriesFailMem; fperm a7
        fbranch hvmlErr hvmlOk
        · exact hFailTr stVr mVr 1#64 vml' vmr' 0#64 hwfVr hExt0Vr (Or.inl (by
            decide)) (Or.inl rfl) (hColSr stVr mVr (fperm% hVr9))
        · fbranch hvmrErr hvmrOk
          · exact hFailTr stVr mVr 1#64 vml' vmr' 0#64 hwfVr hExt0Vr (Or.inl (by
              decide)) (Or.inl rfl) (hColSr stVr mVr (fperm% hVr9))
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
                  have hS56 : S.length < 2 ^ 56 := Nat.lt_trans hSlenLt (by decide)
                  rw [BitVec.toNat_sub_of_le hleBv, hvmlE, hvmrE,
                    db_bv64_lt56 (Nat.lt_of_le_of_lt hleL hS56),
                    db_bv64_lt56 (Nat.lt_of_le_of_lt hleR hS56),
                    show (1 : BitVec 64).toNat = 1 from rfl] at h1; exact h1
                have a2 := hVr9
                fsep_apply! [q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
                  q_bigRatAtRat_to_slot (p := (rwPtr + 64#64))] at a2
                exact hJ16_5 err vml' vmr' 1#64 tr mVr ⟨stVr, hwfVr, hExt0Vr,
                  fun _ => ⟨mid - del, mid + del,
                    by dsimp [mid]; have := hTopWf.2.1; grind,
                    by grind, by dsimp [mid]; have := hTopWf.2.1; grind,
                    hMlNe, hMrNe, hvmlE, hvmrE, hD1', fperm% a2⟩,
                  fun h => by
                    rcases h with h1 | h2; exact absurd herrZ h1; exact absurd h2 (by
                    decide),
                  Or.inr rfl⟩
              · exact hJ22 err vml' vmr' 0#64 mVr ⟨stVr, hwfVr, hExt0Vr, Or.inl rfl,
                  by unfold DfsTriesStepMem; exact hDropMlMr stVr mVr (fperm% hVr9)⟩
            · exact hJ22 err vml' vmr' 0#64 mVr ⟨stVr, hwfVr, hExt0Vr, Or.inl rfl,
                by unfold DfsTriesStepMem; exact hDropMlMr stVr mVr (fperm% hVr9)⟩
      · exact hJ22 err vmlT vmrT 0#64 mSr ⟨stSr, hwfSr, hExt0Sr, Or.inl rfl,
          by unfold DfsTriesStepMem; exact hDropMlMr stSr mSr (fperm% hSr9)⟩
    · exact hJ22 err vmlT vmrT 0#64 mSr ⟨stSr, hwfSr, hExt0Sr, Or.inl rfl,
        by unfold DfsTriesStepMem; exact hDropMlMr stSr mSr (fperm% hSr9)⟩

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
  have hstCapLt : stCap < 2 ^ 56 := db_stCap_lt56 hPlenLt hdegEq hstCapEq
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
            (stk := rest) (deg := deg) (m := mX) (hivL ▸ hfLe) (henL ▸ hfLe)
            (Nat.le_of_lt hRestLen) hstCapLt hwsLen
            (by rw [hivL, henL]; fperm hmX)
          fperm hCol, hb01⟩
    fbranch htrLt htrGe
    · have htr64 : tr.toNat < 64 := by
        rw [show (64 : BitVec 64).toNat = 64 from rfl] at htrLt; exact htrLt
      refine dfs_br_bin_disj_call hBrSub hwfTr (fperm% hmTr)
        (fun rcMl stMl mMl _ hwfMl hExtTrMl => ⟨?_, ?_⟩)
      · rintro rfl hmMl
        have hExt0Ml := PoolState.Extends.trans hExt0Tr hExtTrMl
        have hMl7 := hmMl
        fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtTrMl, AcbArrayAt.mono hExtTrMl,
          BigRat.AtRat.mono hExtTrMl, dfs_withDom_sturm_mono hExtTrMl] at hMl7
        fbranch hmlZ hmlNz
        · exact absurd hmlZ (by decide)
        · refine dfs_br_bin_disj_call hBrAdd hwfMl (fperm% hMl7)
            (fun rcMr stMr mMr _ hwfMr hExtMlMr => ⟨?_, ?_⟩)
          · rintro rfl hmMr
            have hExt0Mr := PoolState.Extends.trans hExt0Ml hExtMlMr
            have hMr8 := hmMr
            fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtMlMr, AcbArrayAt.mono hExtMlMr,
              BigRat.AtRat.mono hExtMlMr, dfs_withDom_sturm_mono hExtMlMr] at hMr8
            fbranch hmrZ hmrNz
            · exact absurd hmrZ (by decide)
            · refine dfs_eval_sgn_ctx_call hEvalSgn hwfMr hS0 (fperm% hMr8)
                (fun sl stSl mSl hwfSl hExtMrSl hslRes hmSl => ?_)
              have hExt0Sl := PoolState.Extends.trans hExt0Mr hExtMrSl
              have hSl9 := hmSl
              fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtMrSl, AcbArrayAt.mono hExtMrSl,
                BigRat.AtRat.mono hExtMrSl] at hSl9
              refine dfs_eval_sgn_ctx_call hEvalSgn hwfSl hS0 (fperm% hSl9)
                (fun sr stSr mSr hwfSr hExtSlSr hsrRes hmSr => ?_)
              have hExt0Sr := PoolState.Extends.trans hExt0Sl hExtSlSr
              have hSr9 := hmSr
              fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtSlSr, AcbArrayAt.mono hExtSlSr,
                BigRat.AtRat.mono hExtSlSr] at hSr9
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
                have a7 := h
                fsep_apply! [q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
                  q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
                  q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
                  q_bigRatAtRat_to_slot (p := (rwPtr + 64#64)),
                  q_bigRatAtRat_to_slot (p := (rwPtr + 80#64)),
                  q_bigRatAtRat_to_slot (p := (rwPtr + 96#64)),
                  q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a7
                fperm a7
              fbranch hslErr hslOk
              · exact hFailTr stSr mSr 1#64 vmlT vmrT 0#64 hwfSr hExt0Sr (Or.inl (by
                  decide)) (Or.inl rfl) (hColSr stSr mSr (fperm% hSr9))
              · fbranch hsrErr hsrOk
                · exact hFailTr stSr mSr 1#64 vmlT vmrT 0#64 hwfSr hExt0Sr (Or.inl (by
                    decide)) (Or.inl rfl) (hColSr stSr mSr (fperm% hSr9))
                · -- `G[4]` (`J22(4)` `(errC, vmlC, vmrC, brkC)`): `delta *= half; tries += 1`
                  have hslEq : sl = BitVec.ofInt 64 (zPolySgnRat P ((top.lo + top.hi) / 2 - del)) :=
                    by rcases hslRes with h | h; exact absurd h hslOk; exact h
                  have hsrEq : sr = BitVec.ofInt 64 (zPolySgnRat P ((top.lo + top.hi) / 2 + del)) :=
                    by rcases hsrRes with h | h; exact absurd h hsrOk; exact h
                  exact dfs_tries_check_wp hSturmVar hBrMul hPge2 hPlenLt hPnorm hPne hSimp hSturm
                    hSlenLt hscntEq hdegEq hstCapEq hTopWf hRestLen hfLe hivL henL hwsLen hMidZero
                    htr64 hdelPos hdelLe herrZ hslEq hsrEq hwfSr hExt0Sr
                    (fperm% hSr9) hFailTr hJ16_5 hBackTr
          · rintro rfl hmMr
            have hExt0Mr := PoolState.Extends.trans hExt0Ml hExtMlMr
            have a6 := hmMr
            fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtMlMr, AcbArrayAt.mono hExtMlMr,
              dfs_withDom_sturm_mono hExtMlMr, q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 64#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 80#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a6
            fbranch hmrZ hmrNz
            · exact hFailTr stMr mMr 1#64 vmlT vmrT 0#64 hwfMr hExt0Mr (Or.inl (by
                decide)) (Or.inl rfl) (fperm% a6)
            · exact absurd rfl hmrNz
      · rintro rfl hmMl
        have hExt0Ml := PoolState.Extends.trans hExt0Tr hExtTrMl
        have a5 := hmMl
        fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtTrMl, AcbArrayAt.mono hExtTrMl,
          dfs_withDom_sturm_mono hExtTrMl, q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 64#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a5
        fbranch hmlZ hmlNz
        · exact hFailTr stMl mMl 1#64 vmlT vmrT 0#64 hwfMl hExt0Ml (Or.inl (by
            decide)) (Or.inl rfl) (fperm% a5)
        · exact absurd rfl hmlNz
    · -- `tries >= 64`: exit `tries` loop with `bracketed = 0`!
      have a5 := hmTr
      fsep_apply! [q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
        q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)), q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
        q_bigRatAtRat_to_slot (p := (rwPtr + 64#64)),
        q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a5
      exact hFailTr stTr mTr err vmlT vmrT 0#64 hwfTr hExt0Tr (Or.inr rfl) (Or.inl rfl) (fperm% a5)
  · intro _ hJ18
    exact hJ18 0#64 0#64 0#64 mD3 ⟨stD3, ((top.hi - top.lo) * (1 / 2)) * (1 / 2),
      Nat.zero_le _, hwfD3, hExt0D3,
      by have := hTopWf.2.1; grind, by grind, fperm% hD3g⟩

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
    (_hPge2 : 2 ≤ P.length) (hPlenLt : P.length < 2 ^ 54) (hSimp : ZPolySimpleRoots P)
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
  have hstCapLt : stCap < 2 ^ 56 := db_stCap_lt56 hPlenLt hdegEq hstCapEq
  have hS56 : S.length < 2 ^ 56 := Nat.lt_trans hSlenLt (by decide)
  have hRestLt : rest.length < stCap := by
    have h := hspLe; rw [← hstkLen] at h; exact Nat.lt_of_succ_le h
  have hVWfRest : DfsVStackWf rest wsV := fun k hk h2 => by
    have h1 := hVWf k (List.length_append ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) h2
    simpa [List.getElem_append_left hk] using h1
  have hVloLt : top.vlo ≤ S.length := by
    rw [hTopWf.2.2.2.2.2.1]; exact dfs_sturm_var_lt_bound
  have hVhiLt : top.vhi ≤ S.length := by
    rw [hTopWf.2.2.2.2.2.2.1]; exact dfs_sturm_var_lt_bound
  have ⟨hsp16, hsp16_8⟩ := db_idx16_pair hsp1 hRestLt hstCapLt
  unfold dfsTriesExitPushExpr
  fbranch hErrTNz hErrTZ
  · exact hToErr stT mT hwfT hExt0T (hTErr (Or.inl hErrTNz))
  · fbranch hBrk0 hBrkNz
    · exact hToErr stT mT hwfT hExt0T (hTErr (Or.inr hBrk0))
    · have hBrk1 : brk = 1#64 := hbrk01.resolve_left hBrkNz
      obtain ⟨ml, mr, hLoMl, hMlMr, hMrHi, hMlNe, hMrNe, hvmlEq, hvmrEq, hD1, hmT⟩ :=
        hTOk ⟨hErrTZ, hBrk1⟩
      fbranch hspOv3 hspFit3
      · have hSl1 := sep_mono (P := BigRat.AtRat stT (rwPtr + 16#64) top.lo)
          (P' := BigRat.Slot (rwPtr + 16#64)) (fun _ h => q_bigRatAtRat_to_slot h)
          (fperm% hmT : (BigRat.AtRat stT (rwPtr + 16#64) top.lo ⋆ _) mT)
        have hSl5 := hSl1
        fsep_apply! [q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 80#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 96#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at hSl5
        have hCol := dfs_collapse_to_err (ivals := ivals) (encs := encs)
          (stk := rest) (deg := deg) (m := mT) (hivL ▸ hfLe) (henL ▸ hfLe)
          (Nat.le_of_lt hRestLt) hstCapLt hwsLen
          (by rw [hivL, henL]; fperm hSl5)
        exact hToErr stT mT hwfT hExt0T (fperm% hCol)
      · -- Push `(mr, cur_hi)` if `vmr > vhi`, `(ml, mr)`, `(cur_lo, ml)` if `vlo > vml`!
        let vmlN := sturmVarList S ml
        let vmrN := sturmVarList S mr
        have hvml56 : vmlN < 2 ^ 56 := Nat.lt_of_le_of_lt dfs_sturm_var_lt_bound hS56
        have hvmr56 : vmrN < 2 ^ 56 := Nat.lt_of_le_of_lt dfs_sturm_var_lt_bound hS56
        have hvlo56 : top.vlo < 2 ^ 56 := Nat.lt_of_le_of_lt hVloLt hS56
        have hvhi56 : top.vhi < 2 ^ 56 := Nat.lt_of_le_of_lt hVhiLt hS56
        let rIt : DfsItem := ⟨mr, top.hi, vmrN, top.vhi⟩
        let mIt : DfsItem := ⟨ml, mr, vmlN, vmrN⟩
        let lIt : DfsItem := ⟨top.lo, ml, top.vlo, vmlN⟩
        let addR : List DfsItem := if top.vhi < vmrN then [rIt] else []
        let addL : List DfsItem := if vmlN < top.vlo then [lIt] else []
        have hAddRLen : addR.length ≤ 1 := db_ite_len_le1 _ _
        have hAddLLen : addL.length ≤ 1 := db_ite_len_le1 _ _
        obtain ⟨hvmrGe, hvmrLt, hvmlLe, hStk', hLeft', hSum', hMeas'⟩ :=
          dfs_sm_zero_push_math hδ hSturm hSimp hStkWf hLeft hGe2 hLoMl hMlMr hMrHi hMlNe hMrNe hD1
        have hsp3Le : rest.length + 3 ≤ stCap := by
          have hnc : rest.length + 3 < 2 ^ 64 :=
            Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hRestLt hstCapLt) 3) (by decide)
          have h3 : (sp - 1 + biOne).toNat = rest.length + 3 := by
            rw [BitVec.toNat_add, hsp1, show biOne.toNat = 3 from rfl, Nat.mod_eq_of_lt hnc]
          rw [h3, db_bv64_lt56 hstCapLt] at hspFit3; exact hspFit3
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
            rw [hsp1Len, List.length_append]
            exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hAddRLen _)
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) hsp3Le)
          have hsp1Lt' : (rest ++ addR).length < stCap := hsp1Len ▸ hsp1Lt
          -- Push `(ml, mr)` unconditionally!
          refine dfs_push_call hPush hwfT hsp1Len.symm hsp1Lt hstCapLt hws1Len
            (fperm% hm1) (fun m1' hm1' => ?_)
          obtain ⟨hsM1, hsM2, hwsM, hVWfM, hmM'⟩ :=
            dfs_push_step_mem (e := mIt) (m := m1') hsp1Lt' hws1Len hVWf1
              (by rw [hsp1Len] at hm1'; fperm hm1')
          have ⟨h16a, h16b⟩ := db_idx16_pair hsp1Len hsp1Lt' hstCapLt
          fsteps_straight; rw [h16a, hvmlEq]; refine db_wp_st hsM1 ?_
          fsteps_straight; rw [h16b, hvmrEq]; refine db_wp_st hsM2 ?_
          fsteps_straight
          generalize storeMem (storeMem m1' i64
            (vStPtr + BitVec.ofNat 64 (16 * (rest ++ addR).length)) (BitVec.ofNat 64 vmlN))
            i64 (vStPtr +
              BitVec.ofNat 64 (16 * (rest ++ addR).length + 8)) (BitVec.ofNat 64 vmrN) =
              mM at hmM' ⊢
          have hspMLen : (sp1 + 1).toNat = (rest ++ addR ++ [mIt]).length := by
            rw [db_add1_toNat hsp1Len hsp1Lt' hstCapLt]; simp [Nat.add_assoc]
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
            have hSl4 := hm3
            fsep_apply! [q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 80#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 96#64))] at hSl4
            have hAddLe : (rest ++ addR ++ [mIt] ++ addL).length ≤ stCap := by
              simp only [List.length_append, List.length_singleton]
              exact Nat.le_trans
                (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hAddRLen _) 1) hAddLLen)
                (by rwa [Nat.add_assoc, Nat.add_assoc])
            fsteps_straight
            exact hJ14 sp3 errT m3 ⟨_, hMeasEq.symm ▸ hMeas',
              stT, Or.inl hErrTZ, hwfT, hExt0T, fun _ =>
                ⟨rest ++ addR ++ [mIt] ++ addL, ivals, encs, rs0, wsV3, rfl, hsp3Len.symm,
                 hsp3Len.symm ▸ hAddLe, hfLe, hivL, henL, hrsL, hws3Len, hVWf3, hStk', hOutWf,
                 hLeft', by rw [hSum', hTotL], fperm% hSl4⟩,
              fun h => absurd (hErrTZ.symm.trans h) (by decide)⟩
          · intro _ hJ24
            fbranch hvloGtL hvloLeL
            · have hltL : vmlN < top.vlo := by
                rw [db_bv64_lt56 hvml56, db_bv64_lt56 hvlo56] at hvloGtL; exact hvloGtL
              have hAddL : addL = [lIt] := by simp [addL, hltL]
              have hspMLt : (sp1 + 1).toNat < stCap := by
                rw [hspMLen, List.length_append, List.length_append, List.length_singleton,
                  Nat.add_assoc]
                exact Nat.lt_of_le_of_lt
                  (Nat.add_le_add_left (Nat.add_le_add_right hAddRLen 1) _)
                  (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hsp3Le)
              have hspMLt' : (rest ++ addR ++ [mIt]).length < stCap := hspMLen ▸ hspMLt
              refine dfs_push_call hPush hwfT hspMLen.symm hspMLt hstCapLt hwsM
                (by rw [hspMLen]; fperm hmM') (fun m2' hm2' => ?_)
              obtain ⟨hsL1, hsL2, hws3Len, hVWf3, hm3'⟩ :=
                dfs_push_step_mem (e := lIt) (m := m2') hspMLt' hwsM hVWfM
                  (by rw [hspMLen] at hm2'; fperm hm2')
              have ⟨h16c, h16d⟩ := db_idx16_pair hspMLen hspMLt' hstCapLt
              fsteps_straight; rw [h16c]; refine db_wp_st hsL1 ?_
              fsteps_straight; rw [h16d]; refine db_wp_st hsL2 ?_
              fsteps_straight
              have hsp3Nat : (sp1 + 1 + 1).toNat = (rest ++ addR ++ [mIt] ++ addL).length := by
                rw [db_add1_toNat hspMLen hspMLt' hstCapLt, hAddL]; simp [Nat.add_assoc]
              exact hJ24 (sp1 + 1 + 1) _ ⟨_, hsp3Nat, hws3Len,
                by rw [hAddL]; exact hVWf3,
                by rw [hsp3Nat, hAddL]; fperm hm3'⟩
            · have hgeL : ¬ vmlN < top.vlo := by
                rw [db_bv64_lt56 hvlo56, db_bv64_lt56 hvml56] at hvloLeL
                exact Nat.not_lt.mpr hvloLeL
              have hAddL : addL = [] := by simp [addL, hgeL]
              fsteps_straight
              exact hJ24 (sp1 + 1) mM ⟨_, by rw [hAddL, List.append_nil]; exact hspMLen,
                hwsM, by rw [hAddL, List.append_nil]; exact hVWfM,
                by rw [hAddL, List.append_nil, hspMLen]; fperm hmM'⟩
        · intro _ hJ20
          fbranch hvmrGtH hvmrLeH
          · have hltR : top.vhi < vmrN := by
              rw [hvmrEq, db_bv64_lt56 hvhi56, db_bv64_lt56 hvmr56] at hvmrGtH; exact hvmrGtH
            have hAddR : addR = [rIt] := by simp [addR, hltR]
            refine dfs_push_call hPush hwfT hsp1.symm (hsp1.symm ▸ hRestLt) hstCapLt hwsLen
              (by rw [hsp1]; fperm hmT) (fun m1' hm1' => ?_)
            obtain ⟨hs1, hs2, hws1Len, hVWf1, hm1''⟩ :=
              dfs_push_step_mem (e := rIt) (m := m1') hRestLt hwsLen hVWfRest
                (by rw [hsp1] at hm1'; fperm hm1')
            fsteps_straight; rw [hsp16, hvmrEq]; refine db_wp_st hs1 ?_
            fsteps_straight; rw [hsp16_8]; refine db_wp_st hs2 ?_
            fsteps_straight
            have hsp1Nat : (sp - 1 + 1).toNat = (rest ++ addR).length := by
              rw [db_add1_toNat hsp1 hRestLt hstCapLt, hAddR]; simp
            exact hJ20 (sp - 1 + 1) _ ⟨_, hsp1Nat, hws1Len,
              by rw [hAddR]; exact hVWf1,
              by rw [hsp1Nat, hAddR]; fperm hm1''⟩
          · have hgeR : ¬ top.vhi < vmrN := by
              rw [hvmrEq, db_bv64_lt56 hvmr56, db_bv64_lt56 hvhi56] at hvmrLeH
              exact Nat.not_lt.mpr hvmrLeH
            have hAddR : addR = [] := by simp [addR, hgeR]
            fsteps_straight
            exact hJ20 (sp - 1) mT ⟨wsV, by rw [hAddR, List.append_nil]; exact hsp1,
              hwsLen, by rw [hAddR, List.append_nil]; exact hVWfRest,
              by rw [hAddR, List.append_nil, hsp1]; fperm hmT⟩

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
  have hstCapLt : stCap < 2 ^ 56 := db_stCap_lt56 hPlenLt hdegEq hstCapEq
  have hRestLt : rest.length < stCap := by
    have h := hspLe; rw [← hstkLen] at h; exact Nat.lt_of_succ_le h
  unfold dfsSmZeroExpr
  let mid := (top.lo + top.hi) / 2
  refine dfs_br_bin_disj_call hBrSub hwfS (fperm% hS6)
    (fun rcD1 stD1 mD1 _ hwfD1 hExtSD1 => ⟨?_, ?_⟩)
  · rintro rfl hmD1
    have hExt0D1 := PoolState.Extends.trans hExt0S hExtSD1
    have hD1f := hmD1
    fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtSD1, AcbArrayAt.mono hExtSD1,
      BigRat.AtRat.mono hExtSD1, dfs_withDom_sturm_mono hExtSD1] at hD1f
    fbranch hd1Z hd1Nz
    · exact absurd hd1Z (by decide)
    · refine dfs_br_bin_inplaceL_call hBrMul hwfD1 (fperm% hD1f)
        (fun rcD2 stD2 mD2 _ hwfD2 hExtD12 => ⟨?_, ?_⟩)
      · rintro rfl hmD2
        have hExt0D2 := PoolState.Extends.trans hExt0D1 hExtD12
        have hD2g := hmD2
        fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtD12, AcbArrayAt.mono hExtD12,
          BigRat.AtRat.mono hExtD12, dfs_withDom_sturm_mono hExtD12] at hD2g
        fbranch hd2Z hd2Nz
        · exact absurd hd2Z (by decide)
        · refine dfs_br_bin_inplaceL_call hBrMul hwfD2 (fperm% hD2g)
            (fun rcD3 stD3 mD3 _ hwfD3 hExtD23 => ⟨?_, ?_⟩)
          · rintro rfl hmD3
            have hExt0D3 := PoolState.Extends.trans hExt0D2 hExtD23
            have hD3g := hmD3
            fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtD23, AcbArrayAt.mono hExtD23,
              BigRat.AtRat.mono hExtD23, dfs_withDom_sturm_mono hExtD23] at hD3g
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
                  hPnorm hPne hSimp hSturm hSlenLt hscntEq hdegEq hstCapEq hTopWf hRestLt
                  hfLe hivL henL
                  hwsLen hMidZero herrZ hwfD3 hExt0D3 (fperm% hD3g) hJ16_5
          · rintro rfl hmD3
            have hExt0D3 := PoolState.Extends.trans hExt0D2 hExtD23
            have a4 := hmD3
            fsep_apply! [dfs_withDom_sturm_mono hExtD23,
              q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
              q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a4
            have hCol :=
              dfs_collapse_to_err (ivals := ivals) (encs := encs) (stk := rest) (deg := deg)
                (m := mD3) (hivL ▸ hfLe) (henL ▸ hfLe) (Nat.le_of_lt hRestLt) hstCapLt hwsLen
                (by rw [hivL, henL]; fperm a4)
            fbranch hd3Z hd3Nz
            · exact hToErr stD3 mD3 hwfD3 hExt0D3 (fperm% hCol)
            · exact absurd rfl hd3Nz
      · rintro rfl hmD2
        have hExt0D2 := PoolState.Extends.trans hExt0D1 hExtD12
        have a4 := hmD2
        fsep_apply! [dfs_withDom_sturm_mono hExtD12, q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
          q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a4
        have hCol :=
          dfs_collapse_to_err (ivals := ivals) (encs := encs) (stk := rest) (deg := deg)
            (m := mD2) (hivL ▸ hfLe) (henL ▸ hfLe) (Nat.le_of_lt hRestLt) hstCapLt hwsLen
            (by rw [hivL, henL]; fperm a4)
        fbranch hd2Z hd2Nz
        · exact hToErr stD2 mD2 hwfD2 hExt0D2 (fperm% hCol)
        · exact absurd rfl hd2Nz
  · rintro rfl hmD1
    have hExt0D1 := PoolState.Extends.trans hExt0S hExtSD1
    have a4 := hmD1
    fsep_apply! [dfs_withDom_sturm_mono hExtSD1, q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
      q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)), q_bigRatAtRat_to_slot (p := (rwPtr + 48#64)),
      q_bigRatAtRat_to_slot (p := (rwPtr + 112#64))] at a4
    have hCol :=
      dfs_collapse_to_err (ivals := ivals) (encs := encs) (stk := rest) (deg := deg)
        (m := mD1) (hivL ▸ hfLe) (henL ▸ hfLe) (Nat.le_of_lt hRestLt) hstCapLt hwsLen
        (by rw [hivL, henL]; fperm a4)
    fbranch hd1Z hd1Nz
    · exact hToErr stD1 mD1 hwfD1 hExt0D1 (fperm% hCol)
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
    (_hPge2 : 2 ≤ P.length) (hPlenLt : P.length < 2 ^ 54) (hSimp : ZPolySimpleRoots P)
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
  have hstCapLt : stCap < 2 ^ 56 := db_stCap_lt56 hPlenLt hdegEq hstCapEq
  have hS56 : S.length < 2 ^ 56 := Nat.lt_trans hSlenLt (by decide)
  have hRestLt : rest.length < stCap := by
    have h := hspLe; rw [← hstkLen] at h; exact Nat.lt_of_succ_le h
  have hVWfRest : DfsVStackWf rest wsV := fun k hk h2 => by
    have h1 := hVWf k (List.length_append ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) h2
    simpa [List.getElem_append_left hk] using h1
  have hVloLt : top.vlo ≤ S.length := by
    rw [hTopWf.2.2.2.2.2.1]; exact dfs_sturm_var_lt_bound
  have hVhiLt : top.vhi ≤ S.length := by
    rw [hTopWf.2.2.2.2.2.2.1]; exact dfs_sturm_var_lt_bound
  have ⟨hsp16, hsp16_8⟩ := db_idx16_pair hsp1 hRestLt hstCapLt
  unfold dfsSmNonzeroExpr
  refine dfs_sturm_var_ctx_call hSturmVar hwfS hscntEq hSlenLt
    (fperm% hS6) (fun vm stV mV hwfV hExtSV hvmRes hmV => ?_)
  have hExt0V := PoolState.Extends.trans hExt0S hExtSV
  have hV6 := hmV
  fsep_apply! [QqbarIsoIntervalArrayAt.mono hExtSV, AcbArrayAt.mono hExtSV,
    BigRat.AtRat.mono hExtSV] at hV6
  have hFailV : J8 (sp - 1, found, 1#64, ()) mV :=
    hToErr stV mV hwfV hExt0V (by
      have hCol := dfs_sm_nz_fail_cleanup (ivals := ivals) (encs := encs)
        (rest := rest) (deg := deg) (m := mV) (hivL ▸ hfLe) (henL ▸ hfLe)
        (Nat.le_of_lt hRestLt) hstCapLt hwsLen
        (by rw [hivL, henL]; fperm hV6)
      fperm hCol)
  fbranch hvmErr hvmOk
  · exact hFailV
  · fbranch hvmGt hvmLe
    · exact hFailV
    · fbranch hvmLt hvmGe
      · exact hFailV
      · fbranch hspOv hspFit
        · exact hFailV
        · have hvmEq : vm = BitVec.ofNat 64 (sturmVarList S ((top.lo + top.hi) / 2)) :=
            hvmRes.resolve_left hvmOk
          let mid := (top.lo + top.hi) / 2
          let vmN := sturmVarList S mid
          have hvm56 : vmN < 2 ^ 56 := Nat.lt_of_le_of_lt dfs_sturm_var_lt_bound hS56
          have hvlo56 : top.vlo < 2 ^ 56 := Nat.lt_of_le_of_lt hVloLt hS56
          have hvhi56 : top.vhi < 2 ^ 56 := Nat.lt_of_le_of_lt hVhiLt hS56
          let rItem : DfsItem := ⟨mid, top.hi, vmN, top.vhi⟩
          let lItem : DfsItem := ⟨top.lo, mid, top.vlo, vmN⟩
          let addR : List DfsItem := if top.vhi < vmN then [rItem] else []
          let addL : List DfsItem := if vmN < top.vlo then [lItem] else []
          have hAddRLen : addR.length ≤ 1 := db_ite_len_le1 _ _
          have hAddLLen : addL.length ≤ 1 := db_ite_len_le1 _ _
          obtain ⟨hvmGeN, hvmLeN, hStk', hLeft', hSum', hMeas'⟩ :=
            dfs_sm_nz_push_math hδ hSturm hSimp hGap hStkWf hLeft hGe2 hMidNe
          have hsp2Le : rest.length + 2 ≤ stCap := by
            have hnc : rest.length + 2 < 2 ^ 64 :=
              Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_trans hRestLt hstCapLt) 2) (by decide)
            have h2 : (sp - 1 + 2).toNat = rest.length + 2 := by
              rw [BitVec.toNat_add, hsp1, show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt hnc]
            rw [h2, db_bv64_lt56 hstCapLt] at hspFit; exact hspFit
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
              have hSl3 := hm2
              fsep_apply! [q_bigRatAtRat_to_slot (p := (rwPtr + 16#64)),
                q_bigRatAtRat_to_slot (p := (rwPtr + 32#64)),
                q_bigRatAtRat_to_slot (p := (rwPtr + 48#64))] at hSl3
              have hAddLe : (rest ++ addR ++ addL).length ≤ stCap := by
                simp only [List.length_append]
                exact Nat.le_trans
                  (Nat.add_le_add (Nat.add_le_add_left hAddRLen _) hAddLLen)
                  (by rwa [Nat.add_assoc])
              fsteps_straight
              exact hJ14 sp2 err m2 ⟨_, hMeasEq.symm ▸ hMeas',
                stV, Or.inl herrZ, hwfV, hExt0V, fun _ =>
                  ⟨rest ++ addR ++ addL, ivals, encs, rs0, wsV2, rfl, hsp2Len.symm,
                   hsp2Len.symm ▸ hAddLe, hfLe, hivL, henL, hrsL, hws2Len, hVWf2, hStk', hOutWf,
                   hLeft', by rw [hSum', hTotL], fperm% hSl3⟩,
                fun h => absurd (herrZ.symm.trans h) (by decide)⟩
            · intro _ hJ20
              fbranch hvloGt hvloLe
              · have hltL : vmN < top.vlo := by
                  rw [hvmEq, db_bv64_lt56 hvm56, db_bv64_lt56 hvlo56] at hvloGt; exact hvloGt
                have hAddL : addL = [lItem] := by simp [addL, hltL]
                have hsp1Lt : sp1.toNat < stCap := by
                  rw [hsp1Len, List.length_append]
                  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hAddRLen _)
                    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) hsp2Le)
                have hsp1Lt' : (rest ++ addR).length < stCap := hsp1Len ▸ hsp1Lt
                refine dfs_push_call hPush hwfV hsp1Len.symm hsp1Lt hstCapLt hws1Len
                  (fperm% hm1) (fun m1' hm1' => ?_)
                obtain ⟨hs1, hs2, hws2Len, hVWf2, hm2'⟩ :=
                  dfs_push_step_mem (e := lItem) (m := m1') hsp1Lt' hws1Len hVWf1
                    (by rw [hsp1Len] at hm1'; fperm hm1')
                have ⟨h16a, h16b⟩ := db_idx16_pair hsp1Len hsp1Lt' hstCapLt
                fsteps_straight; rw [h16a]; refine db_wp_st hs1 ?_
                fsteps_straight; rw [h16b, hvmEq]; refine db_wp_st hs2 ?_
                fsteps_straight
                have hsp2Nat : (sp1 + 1).toNat = (rest ++ addR ++ addL).length := by
                  rw [db_add1_toNat hsp1Len hsp1Lt' hstCapLt, hAddL]; simp [Nat.add_assoc]
                exact hJ20 (sp1 + 1) _ ⟨_, hsp2Nat, hws2Len,
                  by rw [hAddL]; exact hVWf2,
                  by rw [hsp2Nat, hAddL]; fperm hm2'⟩
              · have hgeL : ¬ vmN < top.vlo := by
                  rw [hvmEq, db_bv64_lt56 hvlo56, db_bv64_lt56 hvm56] at hvloLe
                  exact Nat.not_lt.mpr hvloLe
                have hAddL : addL = [] := by simp [addL, hgeL]
                fsteps_straight
                exact hJ20 sp1 m1 ⟨wsV1, by rw [hAddL, List.append_nil]; exact hsp1Len,
                  hws1Len, by rw [hAddL, List.append_nil]; exact hVWf1,
                  by rw [hAddL, List.append_nil]; fperm hm1⟩
          · intro _ hJ16
            fbranch hvmGtH hvmLeH
            · have hltR : top.vhi < vmN := by
                rw [hvmEq, db_bv64_lt56 hvhi56, db_bv64_lt56 hvm56] at hvmGtH; exact hvmGtH
              have hAddR : addR = [rItem] := by simp [addR, hltR]
              refine dfs_push_call hPush hwfV hsp1.symm (hsp1.symm ▸ hRestLt) hstCapLt hwsLen
                (by rw [hsp1]; fperm hV6) (fun m1' hm1' => ?_)
              obtain ⟨hs1, hs2, hws1Len, hVWf1, hm1''⟩ :=
                dfs_push_step_mem (e := rItem) (m := m1') hRestLt hwsLen hVWfRest
                  (by rw [hsp1] at hm1'; fperm hm1')
              fsteps_straight; rw [hsp16, hvmEq]; refine db_wp_st hs1 ?_
              fsteps_straight; rw [hsp16_8]; refine db_wp_st hs2 ?_
              fsteps_straight
              have hsp1Nat : (sp - 1 + 1).toNat = (rest ++ addR).length := by
                rw [db_add1_toNat hsp1 hRestLt hstCapLt, hAddR]; simp
              exact hJ16 (sp - 1 + 1) _ ⟨_, hsp1Nat, hws1Len,
                by rw [hAddR]; exact hVWf1,
                by rw [hsp1Nat, hAddR]; fperm hm1''⟩
            · have hgeR : ¬ top.vhi < vmN := by
                rw [hvmEq, db_bv64_lt56 hvm56, db_bv64_lt56 hvhi56] at hvmLeH
                exact Nat.not_lt.mpr hvmLeH
              have hAddR : addR = [] := by simp [addR, hgeR]
              fsteps_straight
              exact hJ16 (sp - 1) mV ⟨wsV, by rw [hAddR, List.append_nil]; exact hsp1,
                hwsLen, by rw [hAddR, List.append_nil]; exact hVWfRest,
                by rw [hAddR, List.append_nil, hsp1]; fperm hV6⟩


end

end LeanQbe.T.Examples.Flint.Proofs
