/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.DfsCore`: Verified In-Place DFS BnB Core (`bwen_l0_vsolv_dfs_core_wp`)

Proves global exact `ℓ₀`-optimality directly on the in-place C0 DFS Branch-and-Bound loop
`bwen_l0_vsolv_dfs_core` (`<= std3`, zero `sorry`) via `c0_subexpr!`-sliced phases sharing
`UnifiedL0OpenStackInv`:
1. `dfs_branch_wp`: `if (!pruned)` best-coordinate selection & two-child push.
2. `dfs_dual_wp`: verified `bwen_l0_vsolv_node_dual_lower` pruning & simultaneous screening.
3. `dfs_inc_wp`: verified `bwen_l0_vsolv_primal_upper` incumbent update.
4. `dfs_loop_wp`: outer `wp_loop_group` over `sp > 0 && nodes_explored < max_nodes`.
5. `bwen_l0_vsolv_dfs_core_wp`: zero-init, root push, initial primal upper bound, and loop entry.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DfsCore

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure Stack-Slot & `BwenL0VsolvState` Splitting Helpers -/

private def DfsPtEq (st st0 : BwenL0VsolvStateStruct) : Prop :=
  st.pBetaBest = st0.pBetaBest ∧ st.pBetaCand = st0.pBetaCand ∧
  st.pThetaCand = st0.pThetaCand ∧ st.pRCand = st0.pRCand ∧
  st.pWork2n = st0.pWork2n ∧ st.pCurAssign = st0.pCurAssign ∧
  st.pStackBuf = st0.pStackBuf

private theorem dfsPtEq_refl (st0 : BwenL0VsolvStateStruct) : DfsPtEq st0 st0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def DfsProbTail (lam0Ptr : BitVec 64) (ps : BwenProbStruct) (pb : ProbBufs)
    (lam0Ws : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
  array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
  array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
  (if ps.nGroups = 0#64 then emp
   else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
        array (t := i32) ps.pGroupKind pb.gKindWs ⋆
        array64 ps.pGroupW pb.gWws) ⋆
  array64 lam0Ptr lam0Ws ⋆ R

private noncomputable def probWords (ps : BwenProbStruct) : List (BitVec 64) :=
  [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
   ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW]

private noncomputable def stWords (st0 st : BwenL0VsolvStateStruct) : List (BitVec 64) :=
  [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
   st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
   st.cert.errCode, st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
   st0.pWork2n, st0.pCurAssign, st0.pStackBuf, st.bestPHi, st.minDLo,
   st.maxGapHi, st.nodesExplored]

private noncomputable def stTailWords (st0 st : BwenL0VsolvStateStruct) : List (BitVec 64) :=
  [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand, st0.pWork2n,
   st0.pCurAssign, st0.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi, st.nodesExplored]

private theorem probWords_lt (ps : BwenProbStruct) (i : Nat) (hi : i < 13) :
    i < (probWords ps).length := hi

private theorem stWords_lt (st0 st : BwenL0VsolvStateStruct) (i : Nat) (hi : i < 20) :
    i < (stWords st0 st).length := hi

private def DfsExpMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st0 st : BwenL0VsolvStateStruct) (sb : L0VsolvBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr (probWords ps) ⋆
    array64 stPtr (stWords st0 st) ⋆
    array64 st0.pBetaBest sb.betaBestWs ⋆
    array64 st0.pBetaCand sb.betaCandWs ⋆
    array64 st0.pThetaCand sb.thetaCandWs ⋆
    array64 st0.pRCand sb.rCandWs ⋆
    array64 st0.pWork2n sb.w2nWs ⋆
    array (t := i8) st0.pCurAssign sb.curAssignBs ⋆
    array (t := i8) st0.pStackBuf sb.stackBs ⋆
    DfsProbTail lam0Ptr ps pb lam0Ws R

private theorem dfsFullMem_iff_expMem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0VsolvStateStruct} (st : BwenL0VsolvStateStruct) (hPt : DfsPtEq st st0)
    (sb : L0VsolvBufs) {R : Mem 64 → Prop} (m0 : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st sb ⋆ R) m0 ↔
    DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 st sb R m0 := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords
    L0VsolvStateMem BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords
    DfsExpMem DfsProbTail probWords stWords
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2]
  constructor <;> exact fun h => fperm% h

private theorem l0StateMem_split_cert (stPtr : BitVec 64) (st : BwenL0VsolvStateStruct) :
    BwenL0VsolvStateMem stPtr st =
      (BwenCertOutMem stPtr st.cert ⋆
        array64 (stPtr + 72#64)
          [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand, st.pWork2n,
           st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
           st.nodesExplored]) := by
  unfold BwenL0VsolvStateMem BwenL0VsolvStateStruct.toWords BwenCertOutMem
  rw [array64_split_at stPtr _ 9 (by simp)]
  have h1 : (st.cert.toWords ++ [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored]).take 9 = st.cert.toWords := by
    rw [List.take_left' (by rfl)]
  have h2 : (st.cert.toWords ++ [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored]).drop 9 = [st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo, st.maxGapHi,
      st.nodesExplored] := by
    rw [List.drop_left' (by rfl)]
  rw [h1, h2]

private theorem dfsFullMem_iff_certSplit {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0VsolvStateStruct} (st : BwenL0VsolvStateStruct) (hPt : DfsPtEq st st0)
    (sb : L0VsolvBufs) {R : Mem 64 → Prop} (m0 : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st sb ⋆ R) m0 ↔
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenCertOutMem stPtr st.cert ⋆
      array64 (stPtr + 72#64) (stTailWords st0 st) ⋆
      array64 st0.pBetaBest sb.betaBestWs ⋆ array64 st0.pBetaCand sb.betaCandWs ⋆
      array64 st0.pThetaCand sb.thetaCandWs ⋆ array64 st0.pRCand sb.rCandWs ⋆
      array64 st0.pWork2n sb.w2nWs ⋆ array (t := i8) st0.pCurAssign sb.curAssignBs ⋆
      array (t := i8) st0.pStackBuf sb.stackBs ⋆ R) m0 := by
  unfold L0VsolvStateMem stTailWords
  rw [l0StateMem_split_cert, hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1,
    hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2]
  constructor <;> exact fun h => fperm% h

private theorem dfsFullMem_iff_stateSplit {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0VsolvStateStruct} (st : BwenL0VsolvStateStruct) (hPt : DfsPtEq st st0)
    (sb : L0VsolvBufs) {R : Mem 64 → Prop} (m0 : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st sb ⋆ R) m0 ↔
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ BwenL0VsolvStateMem stPtr st ⋆
      array64 st0.pBetaBest sb.betaBestWs ⋆ array64 st0.pBetaCand sb.betaCandWs ⋆
      array64 st0.pThetaCand sb.thetaCandWs ⋆ array64 st0.pRCand sb.rCandWs ⋆
      array64 st0.pWork2n sb.w2nWs ⋆ array (t := i8) st0.pCurAssign sb.curAssignBs ⋆
      array (t := i8) st0.pStackBuf sb.stackBs ⋆ R) m0 := by
  unfold L0VsolvStateMem
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2]
  constructor <;> exact fun h => fperm% h

private theorem wp_ld_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩

private theorem wp_ld_i8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 8)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i8 → Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (1 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load i8 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array (t := i8) (by decide) hi hm, hk⟩

private theorem wp_st_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs xs' : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hxs : xs.set i v.val = xs')
    (hk : ∀ m', (array64 base xs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (hxs ▸ ha ▸ hst)⟩

private theorem wp_st_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs xs' : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hxs : xs.set i v.val = xs')
    (hk : ∀ m', (array64 base xs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (hxs ▸ ha ▸ hst)⟩

private theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_st_i8 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 8)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val i8} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array (t := i8) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (1 * i))
    (hi : i < xs.length)
    (hk : ∀ m', (array (t := i8) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := i8) v a cont) m :=
  let ⟨hok, hst⟩ := store_array (t := i8) v.val (by decide) hi hm
  ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩

private theorem wp_blocks_get_here {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ts : List Ty} {ss : List (List Ty)} {b : Tup Val ts → Expr Val Cont rs}
    {bs : Blocks Val Cont rs ss} {xs : Tup Val ts} (h : wp Γ Q X (b xs) m) :
    wp Γ Q X ((Blocks.cons b bs).get Member.here xs) m := h

private theorem bv64_mul8_eq (j : BitVec 64) : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]

private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) := congrArg (base + ·) (bv64_mul8_eq j)

private theorem bv64_addr_i8 (base j : BitVec 64) :
    base + j = base + BitVec.ofNat 64 (1 * j.toNat) := by
  rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bv64_addr_zero (base : BitVec 64) : base = base + BitVec.ofNat 64 (8 * 0) := by
  simp

private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true)
    (ht : wp Γ Q X t m) : wp Γ Q X (.jnz c t e) m :=
  ⟨fun _ => ht, fun h => nomatch hc.symm.trans h⟩

private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false)
    (he : wp Γ Q X e m) : wp Γ Q X (.jnz c t e) m :=
  ⟨(fun h => Bool.noConfusion (hc.symm.trans h)), fun _ => he⟩

private theorem array_i8_split_at (a : BitVec 64) (xs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i8) a xs =
      (array (t := i8) a (xs.take k) ⋆
        array (t := i8) (a + BitVec.ofNat 64 k) (xs.drop k)) := by
  have hlen : (xs.take k).length = k := List.length_take_of_le hk
  have happ : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  conv => lhs; rw [happ]
  rw [array_append, hlen]
  have h1 : i8.bytes = 1 := rfl
  simp only [h1, Nat.one_mul]

private theorem decodeStack_congr {p stride : Nat} (hp : p ≤ stride) {s1 s2 : List (BitVec 8)} :
    ∀ sp : Nat,
      (∀ idx < sp * stride, s1.getD idx 0#8 = s2.getD idx 0#8) →
      decodeStack p stride s1 sp = decodeStack p stride s2 sp
  | 0, _ => rfl
  | sp + 1, h => by
    unfold decodeStack
    have hsp : sp * stride ≤ (sp + 1) * stride := Nat.mul_le_mul_right stride (Nat.le_succ sp)
    have htail := decodeStack_congr hp sp (fun idx hlt => h idx (by omega))
    have hhead : decodeStackSlot p stride s1 sp = decodeStackSlot p stride s2 sp := by
      funext j; unfold decodeStackSlot
      have hsucc : (sp + 1) * stride = sp * stride + stride := Nat.succ_mul sp stride
      rw [h (sp * stride + j.val) (by omega)]
    rw [hhead, htail]

private theorem decodeStack_root {p stride : Nat} (sbs : List (BitVec 8))
    (h0 : ∀ j : Fin p, sbs.getD j.val 0#8 = 0#8) :
    decodeStack p stride sbs 1 = [fun _ => .undec] := by
  unfold decodeStack decodeStackSlot
  congr 1; funext j; simp only [Nat.zero_mul, Nat.zero_add, h0 j]; rfl

private theorem array_i8_slot_split {base : BitVec 64} {sbs : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hsp : sp < p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0VsolvMaxP)
    {spBV strBV : BitVec 64} (hspBV : spBV.toNat = sp) (hstrBV : strBV.toNat = stride) :
    array (t := i8) base sbs =
      (array (t := i8) (base + spBV * strBV) ((sbs.drop (sp * stride)).take stride) ⋆
        (array (t := i8) base (sbs.take (sp * stride)) ⋆
          array (t := i8) (base + spBV * strBV + BitVec.ofNat 64 stride)
            ((sbs.drop (sp * stride)).drop stride))) := by
  have h1 : sp * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (Nat.le_of_lt hsp)
  have h2 : sp * stride + stride ≤ sbs.length := by
    rw [hlen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right stride hsp
  have haddr : base + BitVec.ofNat 64 (sp * stride) = base + spBV * strBV := by
    congr 1; apply BitVec.eq_of_toNat_eq
    unfold l0VsolvMaxP at hpMax; unfold bwenAlign8 at hstr
    have hlt : sp * stride < 2 ^ 30 := by
      have : sp * stride ≤ 4098 * 4104 := Nat.mul_le_mul (by omega) (by omega)
      omega
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
  rw [array_i8_split_at base sbs (sp * stride) h1,
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride))
      (sbs.drop (sp * stride)) stride (by simp; omega), haddr]
  ac_rfl

private theorem array_i8_two_slots_split {base : BitVec 64} {sbs : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hsp2 : sp + 2 ≤ p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0VsolvMaxP)
    {spBV strBV : BitVec 64} (hspBV : spBV.toNat = sp) (hstrBV : strBV.toNat = stride) :
    array (t := i8) base sbs =
      (array (t := i8) (base + spBV * strBV) ((sbs.drop (sp * stride)).take stride) ⋆
        array (t := i8) (base + (spBV + 1#64) * strBV)
          ((sbs.drop ((sp + 1) * stride)).take stride) ⋆
        (array (t := i8) base (sbs.take (sp * stride)) ⋆
          array (t := i8) (base + (spBV + 1#64) * strBV + BitVec.ofNat 64 stride)
            (sbs.drop ((sp + 2) * stride)))) := by
  have h1 : sp * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (by omega)
  have h2 : (sp + 1) * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (by omega)
  have h3 : (sp + 2) * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride hsp2
  have hsucc1 : sp * stride + stride = (sp + 1) * stride := (Nat.succ_mul sp stride).symm
  have hsucc2 : (sp + 1) * stride + stride = (sp + 2) * stride :=
    (Nat.succ_mul (sp + 1) stride).symm
  have hlt1 : (sp + 2) * stride < 2 ^ 30 := by
    unfold l0VsolvMaxP at hpMax; unfold bwenAlign8 at hstr
    have : (sp + 2) * stride ≤ 4098 * 4104 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have haddr0 : base + BitVec.ofNat 64 (sp * stride) = base + spBV * strBV := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
  have haddr1 : base + BitVec.ofNat 64 (sp * stride) + BitVec.ofNat 64 stride =
      base + (spBV + 1#64) * strBV := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hsp1 : (spBV + 1#64).toNat = sp + 1 := by
      unfold l0VsolvMaxP at hpMax; bv_omega
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsp1, hstrBV]
    omega
  rw [array_i8_split_at base sbs (sp * stride) h1,
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride))
      (sbs.drop (sp * stride)) stride (by simp; omega),
    array_i8_split_at (base + BitVec.ofNat 64 (sp * stride) + BitVec.ofNat 64 stride)
      ((sbs.drop (sp * stride)).drop stride) stride (by simp [List.drop_drop]; omega)]
  simp only [List.drop_drop, hsucc1, hsucc2]
  rw [haddr1, haddr0]; ac_rfl

private theorem array_i8_two_slots_rejoin {base : BitVec 64} {sbs c1 c0 : List (BitVec 8)}
    {p stride sp : Nat} (hlen : sbs.length = (p + 2) * stride)
    (hc1 : c1.length = stride) (hc0 : c0.length = stride)
    (hsp2 : sp + 2 ≤ p + 2) (hstr : stride = bwenAlign8 p) (hpMax : p ≤ l0VsolvMaxP)
    {spBV strBV : BitVec 64} (hspBV : spBV.toNat = sp) (hstrBV : strBV.toNat = stride) :
    let sbs' := sbs.take (sp * stride) ++ c1 ++ c0 ++ sbs.drop ((sp + 2) * stride)
    sbs'.length = (p + 2) * stride ∧
    (∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8) ∧
    (∀ j : Fin p, sbs'.getD (sp * stride + j.val) 0#8 = c1.getD j.val 0#8) ∧
    (∀ j : Fin p, sbs'.getD ((sp + 1) * stride + j.val) 0#8 = c0.getD j.val 0#8) ∧
    array (t := i8) base sbs' =
      (array (t := i8) (base + spBV * strBV) c1 ⋆
        array (t := i8) (base + (spBV + 1#64) * strBV) c0 ⋆
        (array (t := i8) base (sbs.take (sp * stride)) ⋆
          array (t := i8) (base + (spBV + 1#64) * strBV + BitVec.ofNat 64 stride)
            (sbs.drop ((sp + 2) * stride)))) := by
  intro sbs'
  have hpLeStr : p ≤ stride := by rw [hstr]; unfold bwenAlign8; omega
  have h1 : sp * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride (by omega)
  have h3 : (sp + 2) * stride ≤ sbs.length := by
    rw [hlen]; exact Nat.mul_le_mul_right stride hsp2
  have hsucc1 : sp * stride + stride = (sp + 1) * stride := (Nat.succ_mul sp stride).symm
  have hsucc2 : (sp + 1) * stride + stride = (sp + 2) * stride :=
    (Nat.succ_mul (sp + 1) stride).symm
  have htakeL : (sbs.take (sp * stride)).length = sp * stride := List.length_take_of_le h1
  have hlen' : sbs'.length = (p + 2) * stride := by
    dsimp only [sbs']
    simp only [List.length_append, htakeL, hc1, hc0, List.length_drop, hlen]; omega
  refine ⟨hlen', ?_, ?_, ?_, ?_⟩
  · intro idx hlt; dsimp only [sbs']
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · intro j; dsimp only [sbs']
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), htakeL, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · intro j; dsimp only [sbs']
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_right (by omega), htakeL,
      show (sp + 1) * stride + j.val - sp * stride = stride + j.val by omega,
      List.getElem?_append_right (by omega), hc1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
  · have hsp1 : (spBV + 1#64).toNat = sp + 1 := by
      unfold l0VsolvMaxP at hpMax; bv_omega
    have hlt1 : (sp + 2) * stride < 2 ^ 30 := by
      unfold l0VsolvMaxP at hpMax; unfold bwenAlign8 at hstr
      have : (sp + 2) * stride ≤ 4098 * 4104 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have haddr0 : base + BitVec.ofNat 64 (sp * stride) = base + spBV * strBV := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hspBV, hstrBV]
    have haddr1 : base + BitVec.ofNat 64 (sp * stride) + BitVec.ofNat 64 stride =
        base + (spBV + 1#64) * strBV := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hsp1, hstrBV]; omega
    dsimp only [sbs']
    rw [array_append, array_append, array_append]
    have hs0 : i8.bytes = 1 := rfl
    simp only [htakeL, hc1, hc0, List.length_append, hs0, Nat.one_mul]
    have h1a : base + BitVec.ofNat 64 (sp * stride + stride) =
        base + (spBV + 1#64) * strBV := by
      rw [← haddr1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2a : base + BitVec.ofNat 64 (sp * stride + stride + stride) =
        base + (spBV + 1#64) * strBV + BitVec.ofNat 64 stride := by
      rw [← h1a, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [haddr0, h1a, h2a]; ac_rfl

private theorem decodeStack_push2 {p stride sp : Nat} (hp : p ≤ stride)
    {sbs sbs' c1 c0 : List (BitVec 8)} {a : Fin p → NodeState} {jB : Fin p}
    (hpre : ∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8)
    (hc1s : ∀ k : Fin p, sbs'.getD (sp * stride + k.val) 0#8 = c1.getD k.val 0#8)
    (hc0s : ∀ k : Fin p, sbs'.getD ((sp + 1) * stride + k.val) 0#8 = c0.getD k.val 0#8)
    (hc1 : ∀ k : Fin p, decodeNodeState (c1.getD k.val 0#8) = setAssign a jB .fixed1 k)
    (hc0 : ∀ k : Fin p, decodeNodeState (c0.getD k.val 0#8) = setAssign a jB .fixed0 k) :
    decodeStack p stride sbs' (sp + 2) =
      setAssign a jB .fixed0 :: setAssign a jB .fixed1 :: decodeStack p stride sbs sp := by
  change decodeStackSlot p stride sbs' (sp + 1) ::
    decodeStackSlot p stride sbs' sp :: decodeStack p stride sbs' sp = _
  rw [decodeStack_congr hp sp hpre]
  congr 1
  · funext k; unfold decodeStackSlot; rw [hc0s k, hc0 k]
  · congr 1; funext k; unfold decodeStackSlot; rw [hc1s k, hc1 k]

private def DfsCompPre (P : UnifiedProb) (lam0 : RVec P.p)
    (tol maxNodes leafIters : BitVec 64) : Prop :=
  ∃ hl0 : L0ValidProb P lam0,
    2 ^ (P.p + 1) - 1 ≤ maxNodes.toNat ∧
    L0LeafAnyCompletePre P lam0 hl0 (f64ValRat tol) leafIters.toNat

private def ValidNodeByte (b : BitVec 8) : Prop := b = 0#8 ∨ b = 1#8 ∨ b = 2#8

private def AssignBytesValid (p : Nat) (bs : List (BitVec 8)) : Prop :=
  ∀ j : Fin p, ValidNodeByte (bs.getD j.val 0#8)

private def StackBytesValid (p stride : Nat) (sbs : List (BitVec 8)) (sp : Nat) : Prop :=
  ∀ k, k < sp → ∀ j : Fin p, ValidNodeByte (sbs.getD (k * stride + j.val) 0#8)

private theorem validNodeByte_eq_zero_iff {b : BitVec 8} (hv : ValidNodeByte b) :
    b = 0#8 ↔ decodeNodeState b = .undec := by
  rcases hv with rfl | rfl | rfl <;> decide

private theorem decodeStack_ne_nil_of_pos {p stride : Nat} (sbs : List (BitVec 8))
    {sp : Nat} (h : 0 < sp) : decodeStack p stride sbs sp ≠ [] := by
  cases sp with
  | zero => omega
  | succ k => simp [decodeStack]

private theorem decodeStackSlot_root {p stride : Nat} (sbs : List (BitVec 8))
    (h0 : ∀ j : Fin p, sbs.getD j.val 0#8 = 0#8) :
    decodeStackSlot p stride sbs 0 = fun _ => .undec := by
  funext j; unfold decodeStackSlot; simp only [Nat.zero_mul, Nat.zero_add, h0 j]; rfl

private theorem stackBytesValid_init {p stride : Nat} (sbs : List (BitVec 8))
    (h0 : ∀ j : Fin p, sbs.getD j.val 0#8 = 0#8) : StackBytesValid p stride sbs 1 := by
  intro k hk j
  have hk0 : k = 0 := by omega
  subst hk0; simp only [Nat.zero_mul, Nat.zero_add, h0 j]; exact Or.inl rfl

private theorem stackBytesValid_pop {p stride : Nat} {sbs : List (BitVec 8)} {sp : Nat}
    (h : StackBytesValid p stride sbs sp) : StackBytesValid p stride sbs (sp - 1) :=
  fun k hk => h k (by omega)

private theorem stackBytesValid_push2 {p stride sp : Nat}
    {sbs sbs' c1 c0 : List (BitVec 8)}
    (hPrev : StackBytesValid p stride sbs sp)
    (hpre : ∀ idx < sp * stride, sbs'.getD idx 0#8 = sbs.getD idx 0#8)
    (hpLe : p ≤ stride)
    (hc1s : ∀ k : Fin p, sbs'.getD (sp * stride + k.val) 0#8 = c1.getD k.val 0#8)
    (hc0s : ∀ k : Fin p, sbs'.getD ((sp + 1) * stride + k.val) 0#8 = c0.getD k.val 0#8)
    (hc1V : AssignBytesValid p c1) (hc0V : AssignBytesValid p c0) :
    StackBytesValid p stride sbs' (sp + 2) := by
  intro k hk j
  by_cases hk1 : k < sp
  · have hlt : k * stride + j.val < sp * stride := by
      have h1 : (k + 1) * stride ≤ sp * stride := Nat.mul_le_mul_right stride hk1
      rw [Nat.succ_mul] at h1; omega
    rw [hpre _ hlt]; exact hPrev k hk1 j
  · by_cases hk2 : k = sp
    · subst hk2; rw [hc1s j]; exact hc1V j
    · have hk3 : k = sp + 1 := by omega
      subst hk3; rw [hc0s j]; exact hc0V j

private theorem dfs_leaf_iters_eq (flags : BitVec 64) :
    let li1 : BitVec 64 := if (flags >>> 16#64) = 0#64 then 256#64 else flags >>> 16#64
    (if (4294967296#64 : BitVec 64).ult li1 then 4294967296#64 else li1).toNat =
      l0VsolvEffLeafIters flags := by
  unfold l0VsolvEffLeafIters l0VsolvDefLeafIters l0VsolvMaxLeafIters
  have hsh : (flags >>> 16#64) = (flags >>> 16) := rfl
  dsimp only
  rw [hsh]
  by_cases h0 : (flags >>> 16) = 0#64
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hgt : (4294967296#64 : BitVec 64).ult (flags >>> 16)
    · simp only [hgt, ↓reduceIte]
      have hlt : 4294967296 < (flags >>> 16).toNat := by simpa [BitVec.ult] using hgt
      change 4294967296 = min (flags >>> 16).toNat 4294967296
      omega
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      have hle : (flags >>> 16).toNat ≤ 4294967296 := by
        have : ¬(4294967296 < (flags >>> 16).toNat) := by simpa [BitVec.ult] using hgt
        omega
      omega

/-! ## 2. Structural Sub-ASTs (`c0_subexpr!`) for the DFS Phases -/

private def DfsStackState (probPtr lam0Ptr stPtr tol : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
    (lam0Ws : List (BitVec 64)) (st0 : BwenL0VsolvStateStruct) (R : Mem 64 → Prop)
    (sp : BitVec 64) (st : BwenL0VsolvStateStruct) (sb : L0VsolvBufs) (m : Mem 64) : Prop :=
  sp.toNat ≤ P.p + 2 ∧ L0VsolvBufsWf P.n P.p sb ∧ DfsPtEq st st0 ∧
  StackBytesValid P.p (bwenAlign8 P.p) sb.stackBs sp.toNat ∧
  StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sb.stackBs) sp.toNat ∧
  st.nodesExplored.toNat +
    stackPotential (decodeStack P.p (bwenAlign8 P.p) sb.stackBs sp.toNat) ≤ 2 ^ (P.p + 1) - 1 ∧
  f64IsFinite st.bestPHi = true ∧
  (∀ q : Fin P.p, f64IsFinite (sb.betaBestWs.getD q.val 0#64) = true) ∧
  UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sb.betaBestWs.getD q.val 0#64))
    (f64ValRat st.bestPHi) (f64ValRat tol)
    (decodeStack P.p (bwenAlign8 P.p) sb.stackBs sp.toNat) ∧
  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st sb ⋆ R) m

private def DfsLoopBack (probPtr lam0Ptr stPtr tol : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
    (lam0Ws : List (BitVec 64)) (st0 : BwenL0VsolvStateStruct) (R : Mem 64 → Prop)
    (nodes : BitVec 64) (J : Cont [i64, i64]) : Prop :=
  ∀ jN spN stN' sbN' mN', stN'.nodesExplored = nodes →
    DfsStackState probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 R spN stN' sbN' mN' →
    J (jN, spN, ()) mN'

private def DfsQFail (probPtr lam0Ptr stPtr tol maxNodes leafIters : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
    (lam0Ws : List (BitVec 64)) (st0 : BwenL0VsolvStateStruct) (R : Mem 64 → Prop)
    (Q : Post [.bool]) : Prop :=
  ∀ stE sbE mE, L0VsolvBufsWf P.n P.p sbE → DfsPtEq stE st0 →
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr stE sbE ⋆ R) mE →
    ¬DfsCompPre P lam0 tol maxNodes leafIters → Q (false, ()) mE

private def DfsDualOut (probPtr lam0Ptr stPtr tol : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
    (lam0Ws : List (BitVec 64)) (st0 : BwenL0VsolvStateStruct) (sbL : L0VsolvBufs)
    (R : Mem 64 → Prop) (nodes sp1 : BitVec 64)
    (pruned : Bool) (stA : BwenL0VsolvStateStruct) (sbA : L0VsolvBufs) (mA : Mem 64) : Prop :=
  L0VsolvBufsWf P.n P.p sbA ∧ stA.nodesExplored = nodes ∧ DfsPtEq stA st0 ∧
  sbA.stackBs = sbL.stackBs ∧ AssignBytesValid P.p sbA.curAssignBs ∧
  (∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k = .undec →
    decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec) ∧
  f64IsFinite stA.bestPHi = true ∧
  (∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true) ∧
  (pruned = true →
    UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
      (f64ValRat stA.bestPHi) (f64ValRat tol)
      (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat)) ∧
  (pruned = false →
    UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
      (f64ValRat stA.bestPHi) (f64ValRat tol)
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat)) ∧
  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr stA sbA ⋆ R) mA

private def DfsIncOut (probPtr lam0Ptr stPtr tol : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (P : UnifiedProb) (lam0 : RVec P.p)
    (lam0Ws : List (BitVec 64)) (curBs : List (BitVec 8))
    (st0 : BwenL0VsolvStateStruct) (sbL : L0VsolvBufs) (R : Mem 64 → Prop)
    (nodes sp1 : BitVec 64) (stI : BwenL0VsolvStateStruct) (sbI : L0VsolvBufs) (mI : Mem 64) :
    Prop :=
  L0VsolvBufsWf P.n P.p sbI ∧ stI.nodesExplored = nodes ∧ DfsPtEq stI st0 ∧
  sbI.curAssignBs = curBs ∧ sbI.stackBs = sbL.stackBs ∧ f64IsFinite stI.bestPHi = true ∧
  (∀ q : Fin P.p, f64IsFinite (sbI.betaBestWs.getD q.val 0#64) = true) ∧
  UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbI.betaBestWs.getD q.val 0#64))
    (f64ValRat stI.bestPHi) (f64ValRat tol)
    (decodeAssign P.p curBs :: decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ∧
  (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr stI sbI ⋆ R) mI

private c0_subexpr! dfsLoopSub from bwen_l0_vsolv_dfs_core_body at
  [to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_jnz 1, jnzF,
   to_call "bwen_l0_vsolv_leaf_primal_upper", callSkip 1, to_jnz 1, jnzT]

private c0_subexpr! dfsIncSub from dfsLoopSub at
  [to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   to_group 1, body 0, to_jnz 1, jnzF, to_call "bwen_l0_vsolv_node_propose", callSkip 1]

private c0_subexpr! dfsDualSub from dfsIncSub at
  [to_group 1, body 0]

private c0_subexpr! dfsBranchSub from dfsDualSub at
  [to_group 1, body 0]

private c0_subexpr! dfsPushSub from dfsBranchSub at
  [to_group 1, entry, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1]

/-! ## 3. Phase 4b: `dfs_push_wp` (Copy `cur_assign` to Two Child Slots & Push) -/

private theorem dfs_push_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol pBV sp sp1 bestJ child1Ptr child0Ptr : BitVec 64}
    {Jif : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0VsolvStateStruct}
    {sbL sbA : L0VsolvBufs} {R : Mem 64 → Prop} {mA : Mem 64}
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hpBV : pBV = ps.p) (hsp1Def : sp1 = sp - 1#64)
    (hc1Def : child1Ptr = st0.pStackBuf + sp1 * ((ps.p + 7#64) &&& ~~~7#64))
    (hc0Def : child0Ptr = st0.pStackBuf + (sp1 + 1#64) * ((ps.p + 7#64) &&& ~~~7#64))
    (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hbjLt : bestJ.toNat < P.p) (hsp2Le : sp1.toNat + 2 ≤ P.p + 2)
    (hWfA : L0VsolvBufsWf P.n P.p sbA) (hPtA : DfsPtEq stA st0)
    (hStkA : sbA.stackBs = sbL.stackBs)
    (hCurV : AssignBytesValid P.p sbA.curAssignBs)
    (hStkV : StackBytesValid P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hNodPos : 1 ≤ stA.nodesExplored.toNat)
    (hPot : stA.nodesExplored.toNat - 1 +
      stackPotential (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1)
    (hScr : ∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k = .undec →
      decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec)
    (hBjUndec : decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbjLt⟩ = .undec)
    (hBestFA : f64IsFinite stA.bestPHi = true)
    (hBetaFA : ∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true)
    (hInvOpen : UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
      (f64ValRat stA.bestPHi) (f64ValRat tol)
      (decodeAssign P.p sbA.curAssignBs ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hmAExp : DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stA sbA R mA)
    (hJback : DfsLoopBack probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 R
      stA.nodesExplored Jif) :
    wp Γ Q X (dfsPushSub stPtr pBV sp1 bestJ (Jif, ()) child1Ptr child0Ptr) mA := by
  subst hpBV hsp1Def hc1Def hc0Def
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0VsolvMaxP at hPpMax; omega), hPp]
  let sp1 : BitVec 64 := sp - 1#64
  have hsp1ToNat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
  have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.1
  have hTwo := array_i8_two_slots_split (base := st0.pStackBuf)
    hWfA.2.2.2.2.2.2 hsp2Le rfl hPpMax rfl hStrBv
  let c1Init := (sbA.stackBs.drop (sp1.toNat * stride)).take stride
  let c0Init := (sbA.stackBs.drop ((sp1.toNat + 1) * stride)).take stride
  have hc1L0 : c1Init.length = stride := by
    dsimp only [c1Init]
    simp only [List.length_take, List.length_drop, hWfA.2.2.2.2.2.2]
    have h1 : (sp1.toNat + 1) * stride = sp1.toNat * stride + stride :=
      Nat.succ_mul sp1.toNat stride
    have h2 : (sp1.toNat + 1) * stride ≤ (P.p + 2) * stride :=
      Nat.mul_le_mul_right stride (by omega)
    have h3 : (P.p + 2) * bwenAlign8 P.p = (P.p + 2) * stride := rfl
    omega
  have hc0L0 : c0Init.length = stride := by
    dsimp only [c0Init]
    simp only [List.length_take, List.length_drop, hWfA.2.2.2.2.2.2]
    have h1 : (sp1.toNat + 2) * stride = (sp1.toNat + 1) * stride + stride :=
      Nat.succ_mul (sp1.toNat + 1) stride
    have h2 : (sp1.toNat + 2) * stride ≤ (P.p + 2) * stride :=
      Nat.mul_le_mul_right stride hsp2Le
    have h3 : (P.p + 2) * bwenAlign8 P.p = (P.p + 2) * stride := rfl
    omega
  unfold DfsExpMem at hmAExp
  have hmATwo :
      (array64 probPtr (probWords ps) ⋆ array64 stPtr (stWords st0 stA) ⋆
        array64 st0.pBetaBest sbA.betaBestWs ⋆ array64 st0.pBetaCand sbA.betaCandWs ⋆
        array64 st0.pThetaCand sbA.thetaCandWs ⋆ array64 st0.pRCand sbA.rCandWs ⋆
        array64 st0.pWork2n sbA.w2nWs ⋆ array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
        array (t := i8) (st0.pStackBuf + sp1 * strideBV) c1Init ⋆
        array (t := i8) (st0.pStackBuf + (sp1 + 1#64) * strideBV) c0Init ⋆
        ((array (t := i8) st0.pStackBuf (sbA.stackBs.take (sp1.toNat * stride)) ⋆
          array (t := i8) (st0.pStackBuf + (sp1 + 1#64) * strideBV + BitVec.ofNat 64 stride)
            (sbA.stackBs.drop ((sp1.toNat + 2) * stride))) ⋆
         DfsProbTail lam0Ptr ps pb lam0Ws R)) mA := by
    dsimp only [c1Init, c0Init, stride, strideBV, sp1] at hTwo hmAExp ⊢
    rw [hTwo] at hmAExp; exact fperm% hmAExp
  clear hmAExp
  unfold dfsPushSub
  refine wp_loop_inv (ts := [i64])
    (fun (j2, ()) mP2 =>
      j2.toNat ≤ P.p ∧
      ∃ (c1 c0 : List (BitVec 8)),
        c1.length = stride ∧ c0.length = stride ∧
        (∀ q : Fin P.p, q.val < j2.toNat →
          c1.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8 ∧
          c0.getD q.val 0#8 = sbA.curAssignBs.getD q.val 0#8) ∧
        (array64 probPtr (probWords ps) ⋆ array64 stPtr (stWords st0 stA) ⋆
          array64 st0.pBetaBest sbA.betaBestWs ⋆ array64 st0.pBetaCand sbA.betaCandWs ⋆
          array64 st0.pThetaCand sbA.thetaCandWs ⋆ array64 st0.pRCand sbA.rCandWs ⋆
          array64 st0.pWork2n sbA.w2nWs ⋆ array (t := i8) st0.pCurAssign sbA.curAssignBs ⋆
          array (t := i8) (st0.pStackBuf + sp1 * strideBV) c1 ⋆
          array (t := i8) (st0.pStackBuf + (sp1 + 1#64) * strideBV) c0 ⋆
          ((array (t := i8) st0.pStackBuf (sbA.stackBs.take (sp1.toNat * stride)) ⋆
            array (t := i8) (st0.pStackBuf + (sp1 + 1#64) * strideBV + BitVec.ofNat 64 stride)
              (sbA.stackBs.drop ((sp1.toNat + 2) * stride))) ⋆
           DfsProbTail lam0Ptr ps pb lam0Ws R)) mP2)
    (fun (j2, ()) _ => P.p - j2.toNat)
    (fun Jp hJp => ?_) (fun Jp (j2, ()) mP2 hinvP2 ihP2 => ?_)
  · fsteps_straight
    exact hJp (0#64, ()) mA
      ⟨Nat.zero_le _, c1Init, c0Init, hc1L0, hc0L0, fun _ h => by simp at h, hmATwo⟩
  · rcases hinvP2 with ⟨hjLe2, c1, c0, hc1L, hc0L, hcEq, hmP2⟩
    refine wp_blocks_get_here ?_
    fsteps_straight
    fguard => hjLtBv hjGeBv
    · have hjLt : j2.toNat < P.p := by omega
      have hj1 := bv64_add1_toNat j2 (by unfold l0VsolvMaxP at hPpMax; omega)
      fsteps_straight
      refine wp_ld_i64_eq stPtr (stWords st0 stA) 14 st0.pCurAssign (fperm% hmP2) rfl
        (stWords_lt _ _ 14 (by decide)) rfl ?_
      fsteps_straight
      refine wp_ld_i8 st0.pCurAssign sbA.curAssignBs j2.toNat (fperm% hmP2)
        (bv64_addr_i8 _ _) (by omega) ?_
      fsteps_straight
      refine wp_st_i8 (st0.pStackBuf + sp1 * strideBV) c1 j2.toNat (fperm% hmP2)
        (bv64_addr_i8 _ _) (by omega) fun m1 hm1 => ?_
      fsteps_straight
      refine wp_st_i8 (st0.pStackBuf + (sp1 + 1#64) * strideBV) c0 j2.toNat (fperm% hm1)
        (bv64_addr_i8 _ _) (by omega) fun m2 hm2 => ?_
      fsteps_straight
      refine ihP2 (j2 + 1, ()) m2 (by dsimp only; rw [hj1]; omega) ?_
      let v := sbA.curAssignBs[j2.toNat]'(by omega)
      refine ⟨by rw [hj1]; omega, c1.set j2.toNat v, c0.set j2.toNat v,
        by simp [hc1L], by simp [hc0L], fun q hq => ?_, fperm% hm2⟩
      rw [hj1] at hq
      by_cases hqj : q.val = j2.toNat
      · have hvE : v = sbA.curAssignBs.getD q.val 0#8 :=
          getElem_eq_getD sbA.curAssignBs 0#8 (by omega) hqj.symm
        rw [← hvE]
        simp [List.getD_eq_getElem?_getD, hqj,
          show j2.toNat < c1.length by omega, show j2.toNat < c0.length by omega]
      · have hne : j2.toNat ≠ q.val := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
        exact hcEq q (by omega)
    · fsteps_straight
      refine wp_st_i8 (st0.pStackBuf + sp1 * strideBV) c1 bestJ.toNat (fperm% hmP2)
        (bv64_addr_i8 _ _) (by omega) fun m1 hm1 => ?_
      fsteps_straight
      refine wp_st_i8 (st0.pStackBuf + (sp1 + 1#64) * strideBV) c0 bestJ.toNat (fperm% hm1)
        (bv64_addr_i8 _ _) (by omega) fun m2 hm2 => ?_
      fsteps_straight
      let c1' := c1.set bestJ.toNat 2#8
      let c0' := c0.set bestJ.toNat 1#8
      have hc1'L : c1'.length = stride := by simp [c1', hc1L]
      have hc0'L : c0'.length = stride := by simp [c0', hc0L]
      obtain ⟨hStk'L, hPre, hc1s, hc0s, hRej⟩ :=
        array_i8_two_slots_rejoin (base := st0.pStackBuf)
          hWfA.2.2.2.2.2.2 hc1'L hc0'L hsp2Le rfl hPpMax rfl hStrBv
      let sbs' := sbA.stackBs.take (sp1.toNat * stride) ++ c1' ++ c0' ++
        sbA.stackBs.drop ((sp1.toNat + 2) * stride)
      let sbNext : L0VsolvBufs := { sbA with stackBs := sbs' }
      have hspNext : (sp1 + 2#64).toNat = sp1.toNat + 2 := by
        have := bv64_add_toNat sp1 2#64
          (by simp only [BitVec.toNat_ofNat]; unfold l0VsolvMaxP at hPpMax; omega)
        simp only [BitVec.toNat_ofNat] at this; omega
      have hc1Dec : ∀ q : Fin P.p,
          decodeNodeState (c1'.getD q.val 0#8) =
            setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ .fixed1 q := by
        intro q; unfold setAssign
        by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
        · subst hq
          have hg : c1'.getD bestJ.toNat 0#8 = 2#8 := by
            simp [c1', List.getD_eq_getElem?_getD, show bestJ.toNat < c1.length by omega]
          rw [hg]; simp [decodeNodeState]
        · have hne : bestJ.toNat ≠ q.val := fun h => hq (Fin.ext h.symm)
          have hg : c1'.getD q.val 0#8 = c1.getD q.val 0#8 := by
            simp [c1', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
          rw [hg, (hcEq q (by omega)).1]; simp [hq, decodeAssign]
      have hc0Dec : ∀ q : Fin P.p,
          decodeNodeState (c0'.getD q.val 0#8) =
            setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ .fixed0 q := by
        intro q; unfold setAssign
        by_cases hq : q = ⟨bestJ.toNat, hbjLt⟩
        · subst hq
          have hg : c0'.getD bestJ.toNat 0#8 = 1#8 := by
            simp [c0', List.getD_eq_getElem?_getD, show bestJ.toNat < c0.length by omega]
          rw [hg]; simp [decodeNodeState]
        · have hne : bestJ.toNat ≠ q.val := fun h => hq (Fin.ext h.symm)
          have hg : c0'.getD q.val 0#8 = c0.getD q.val 0#8 := by
            simp [c0', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
          rw [hg, (hcEq q (by omega)).2]; simp [hq, decodeAssign]
      have hDecPush :
          decodeStack P.p stride sbs' (sp1 + 2#64).toNat =
            setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ .fixed0 ::
            setAssign (decodeAssign P.p sbA.curAssignBs) ⟨bestJ.toNat, hbjLt⟩ .fixed1 ::
            decodeStack P.p stride sbL.stackBs sp1.toNat := by
        rw [hspNext, ← hStkA]
        exact decodeStack_push2 hpLeStr hPre hc1s hc0s hc1Dec hc0Dec
      have hInvNext : UnifiedL0OpenStackInv P lam0
          (fun q => f64ValRat (sbNext.betaBestWs.getD q.val 0#64))
          (f64ValRat stA.bestPHi) (f64ValRat tol)
          (decodeStack P.p stride sbNext.stackBs (sp1 + 2#64).toNat) := by
        dsimp only [sbNext]; rw [hDecPush]
        exact unifiedL0_stack_branch hInvOpen ⟨bestJ.toNat, hbjLt⟩
      have hc1V : AssignBytesValid P.p c1' := fun q => by
        by_cases hq : q.val = bestJ.toNat
        · rw [hq]; simp only [c1', List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega : bestJ.toNat < c1.length)]
          exact Or.inr (Or.inr rfl)
        · have hne : bestJ.toNat ≠ q.val := by omega
          simp only [c1', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
          rw [← List.getD_eq_getElem?_getD, (hcEq q (by omega)).1]; exact hCurV q
      have hc0V : AssignBytesValid P.p c0' := fun q => by
        by_cases hq : q.val = bestJ.toNat
        · rw [hq]; simp only [c0', List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega : bestJ.toNat < c0.length)]
          exact Or.inr (Or.inl rfl)
        · have hne : bestJ.toNat ≠ q.val := by omega
          simp only [c0', List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
          rw [← List.getD_eq_getElem?_getD, (hcEq q (by omega)).2]; exact hCurV q
      have hStkVNext : StackBytesValid P.p stride sbNext.stackBs (sp1 + 2#64).toNat := by
        dsimp only [sbNext]; rw [hspNext]
        exact stackBytesValid_push2 (hStkA ▸ hsp1ToNat ▸ stackBytesValid_pop hStkV)
          hPre hpLeStr hc1s hc0s hc1V hc0V
      have hDepthNext :
          StackDepthInv (decodeStackSlot P.p stride sbNext.stackBs) (sp1 + 2#64).toNat := by
        dsimp only [sbNext]; rw [hspNext, hsp1ToNat]
        refine stackDepthInv_push2 hDepth hspPos (hsp1ToNat ▸ hScr) hBjUndec
          (fun k hk => by
            funext q; unfold decodeStackSlot
            have hlt : k * stride + q.val < sp1.toNat * stride := by
              have h1 : (k + 1) * stride ≤ sp1.toNat * stride :=
                Nat.mul_le_mul_right stride (by omega)
              rw [Nat.succ_mul] at h1; omega
            rw [hPre _ hlt, hStkA])
          (by funext q; unfold decodeStackSlot; rw [← hsp1ToNat, hc1s q]; exact hc1Dec q)
          (by funext q; unfold decodeStackSlot
              rw [show sp.toNat = sp1.toNat + 1 by omega, hc0s q]; exact hc0Dec q)
      have hPotNext : stA.nodesExplored.toNat +
          stackPotential (decodeStack P.p stride sbNext.stackBs (sp1 + 2#64).toNat) ≤
          2 ^ (P.p + 1) - 1 := by
        dsimp only [sbNext]; rw [hDecPush]
        have hstep := stackPotential_screen_branch_le
          (decodeStack P.p stride sbL.stackBs sp1.toNat) hScr hBjUndec
        dsimp only [sp1, stride] at hPot hstep ⊢; omega
      refine hJback j2 (sp1 + 2#64) stA sbNext m2 rfl
        ⟨by rw [hspNext]; exact hsp2Le,
         ⟨hWfA.1, hWfA.2.1, hWfA.2.2.1, hWfA.2.2.2.1, hWfA.2.2.2.2.1,
          hWfA.2.2.2.2.2.1, hStk'L⟩,
         hPtA, hStkVNext, hDepthNext, hPotNext, hBestFA, hBetaFA, hInvNext, ?_⟩
      refine (dfsFullMem_iff_expMem stA hPtA sbNext m2).mpr ?_
      unfold DfsExpMem; dsimp only [sbNext]; rw [hRej]; exact fperm% hm2

/-! ## 4. Phase 4a: `dfs_branch_wp` (`if (!pruned) { find best_j; push 2 children; }`) -/

private theorem dfs_branch_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol pBV strideBV stackCap leafIters maxNodes jVal sp sp1 : BitVec 64}
    {pruned : Bool} {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 stA : BwenL0VsolvStateStruct}
    {sbL sbA : L0VsolvBufs} {R : Mem 64 → Prop} {mA : Mem 64}
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hsp1Def : sp1 = sp - 1#64) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hWfA : L0VsolvBufsWf P.n P.p sbA) (hPtA : DfsPtEq stA st0)
    (hStkA : sbA.stackBs = sbL.stackBs)
    (hCurV : AssignBytesValid P.p sbA.curAssignBs)
    (hStkV : StackBytesValid P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hNodPos : 1 ≤ stA.nodesExplored.toNat)
    (hPot : stA.nodesExplored.toNat - 1 +
      stackPotential (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1)
    (hScr : ∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k = .undec →
      decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec)
    (hBestFA : f64IsFinite stA.bestPHi = true)
    (hBetaFA : ∀ q : Fin P.p, f64IsFinite (sbA.betaBestWs.getD q.val 0#64) = true)
    (hInvPr : pruned = true →
      UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
        (f64ValRat stA.bestPHi) (f64ValRat tol)
        (decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hInvUn : pruned = false →
      UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbA.betaBestWs.getD q.val 0#64))
        (f64ValRat stA.bestPHi) (f64ValRat tol)
        (decodeAssign P.p sbA.curAssignBs ::
          decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hmAFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stA sbA ⋆ R) mA)
    (hQfail : DfsQFail probPtr lam0Ptr stPtr tol maxNodes leafIters ps pb P lam0 lam0Ws st0 R Q)
    (hLoopBack : DfsLoopBack probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 R
      stA.nodesExplored Jtop) :
    wp Γ Q X (dfsBranchSub probPtr lam0Ptr stPtr tol pBV strideBV stackCap leafIters
      (Jtop, ()) sp1 jVal pruned) mA := by
  subst hpBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0VsolvMaxP at hPpMax; omega), hPp]
  have hsp1ToNat : sp1.toNat = sp.toNat - 1 := by rw [hsp1Def]; bv_omega
  have hPotPrune : stA.nodesExplored.toNat +
      stackPotential (decodeStack P.p stride sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1 := by
    have hstep := stackPotential_prune_le (decodeStackSlot P.p stride sbL.stackBs sp1.toNat)
      (decodeStack P.p stride sbL.stackBs sp1.toNat)
    dsimp only [stride] at hPot hstep ⊢; omega
  unfold dfsBranchSub
  c0_hstep
  have hJback : DfsLoopBack probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 R
      stA.nodesExplored J := fun jN spN stN' sbN' mN' hNodN' hSt => by
    apply hJ (jN, spN, ()) mN'; fsteps_straight; exact hLoopBack jN spN stN' sbN' mN' hNodN' hSt
  clear hJ
  cases pruned
  · refine wp_jnz_f rfl ?_
    have hmAExp := (dfsFullMem_iff_expMem stA hPtA sbA mA).mp hmAFull
    have hmASaved := hmAFull
    clear hmAFull
    unfold DfsExpMem at hmAExp
    have hInvOpen := hInvUn rfl
    have hcurLA : sbA.curAssignBs.length = stride := hWfA.2.2.2.2.2.1
    have hbCL : sbA.betaCandWs.length = ps.p.toNat := by have := hWfA.2.1; omega
    fsteps_straight
    refine wp_loop_inv_same (ts := [i64, i64, f64])
      (fun (j, bestJ, _, ()) => j.toNat ≤ P.p ∧
        ((bestJ.toNat = P.p ∧ ∀ k : Fin P.p, k.val < j.toNat →
            decodeAssign P.p sbA.curAssignBs k ≠ .undec) ∨
         (∃ hbj : bestJ.toNat < P.p,
            decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbj⟩ = .undec)))
      (fun (j, _, _, ()) => P.p - j.toNat)
      (fun Jb hJb => ?_) (fun Jb (j, bestJ, bestMag, ()) hinvB ihB => ?_)
    · fsteps_straight
      exact hJb (0#64, ps.p, _, ()) ⟨Nat.zero_le _, Or.inl ⟨hPp, fun _ h => by simp at h⟩⟩
    · rcases hinvB with ⟨hjB, hBestInv⟩
      refine wp_blocks_get_here ?_
      fsteps_straight
      fguard => hjLtBv hjGeBv
      · c0_hstep
        have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
        have hJbNext : ∀ (bJn bMn : BitVec 64),
            ((bJn.toNat = P.p ∧ ∀ k : Fin P.p, k.val < j.toNat + 1 →
                decodeAssign P.p sbA.curAssignBs k ≠ .undec) ∨
             (∃ hbj : bJn.toNat < P.p,
                decodeAssign P.p sbA.curAssignBs ⟨bJn.toNat, hbj⟩ = .undec)) →
            J (bJn, bMn, ()) mA := by
          intro bJn bMn hBInv'
          apply hJ (bJn, bMn, ()) mA
          fsteps_straight
          exact ihB (j + 1, bJn, bMn, ()) (by dsimp only; rw [hj1]; omega)
            ⟨by rw [hj1]; omega, by rw [hj1]; exact hBInv'⟩
        clear hJ
        fsteps_straight
        refine wp_ld_i64_eq stPtr (stWords st0 stA) 14 st0.pCurAssign (fperm% hmAExp) rfl
          (stWords_lt _ _ 14 (by decide)) rfl ?_
        fsteps_straight
        refine wp_ld_i8 st0.pCurAssign sbA.curAssignBs j.toNat (fperm% hmAExp)
          (bv64_addr_i8 _ _) (by omega) ?_
        fsteps_straight
        fguard => h032 hne32
        · -- `cur_assign[j] == 0#8` (`undec`)
          have h08 : sbA.curAssignBs[j.toNat]'(by omega) = 0#8 := by bv_omega
          have hUndecJ : decodeAssign P.p sbA.curAssignBs ⟨j.toNat, hjLt⟩ = .undec := by
            unfold decodeAssign decodeNodeState
            rw [← getElem_eq_getD sbA.curAssignBs 0#8 (by omega) rfl, h08]; rfl
          have hKeep : bestJ ≠ ps.p →
              (bestJ.toNat = P.p ∧ ∀ k : Fin P.p, k.val < j.toNat + 1 →
                  decodeAssign P.p sbA.curAssignBs k ≠ .undec) ∨
              (∃ hbj : bestJ.toNat < P.p,
                  decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbj⟩ = .undec) := by
            intro hneP
            rcases hBestInv with ⟨hEqP, _⟩ | hEx
            · exact False.elim (hneP (BitVec.eq_of_toNat_eq (by rw [hEqP, hPp])))
            · exact Or.inr hEx
          fsteps_straight
          refine wp_ld_i64_eq stPtr (stWords st0 stA) 10 st0.pBetaCand (fperm% hmAExp) rfl
            (stWords_lt _ _ 10 (by decide)) rfl ?_
          fsteps_straight
          refine wp_ld_f64 st0.pBetaCand sbA.betaCandWs j.toNat (fperm% hmAExp)
            (bv64_addr_idx _ _) (by omega) ?_
          fsteps_straight
          c0_hstep
          have hJinner : ∀ (bJn bMn : BitVec 64),
              ((bJn.toNat = P.p ∧ ∀ k : Fin P.p, k.val < j.toNat + 1 →
                  decodeAssign P.p sbA.curAssignBs k ≠ .undec) ∨
               (∃ hbj : bJn.toNat < P.p,
                  decodeAssign P.p sbA.curAssignBs ⟨bJn.toNat, hbj⟩ = .undec)) →
              J (bJn, bMn, ()) mA := by
            intro bJn bMn hB'
            apply hJ (bJn, bMn, ()) mA
            fsteps_straight
            exact hJbNext bJn bMn hB'
          clear hJ
          fsteps_straight
          fguard => _ hneP
          · fsteps_straight
            fguard => _ _
            · fsteps_straight; exact hJinner j _ (Or.inr ⟨hjLt, hUndecJ⟩)
            · fsteps_straight; exact hJinner j _ (Or.inr ⟨hjLt, hUndecJ⟩)
          · fsteps_straight
            fguard => _ _
            · fsteps_straight
              fguard => _ _
              · fsteps_straight
                fguard => _ _
                fsteps_straight; exact hJinner j _ (Or.inr ⟨hjLt, hUndecJ⟩)
              · fsteps_straight; exact hJinner bestJ bestMag (hKeep hneP)
            · fsteps_straight; exact hJinner bestJ bestMag (hKeep hneP)
        · -- `cur_assign[j] != 0#8` (not `undec` by `AssignBytesValid`)
          have hne0 : sbA.curAssignBs.getD j.toNat 0#8 ≠ 0#8 := by
            rw [← getElem_eq_getD sbA.curAssignBs 0#8 (by omega) rfl]
            intro h; apply hne32; rw [h]; decide
          have hNotU : decodeAssign P.p sbA.curAssignBs ⟨j.toNat, hjLt⟩ ≠ .undec := by
            unfold decodeAssign; intro hU
            exact hne0 ((validNodeByte_eq_zero_iff (hCurV ⟨j.toNat, hjLt⟩)).mpr hU)
          fsteps_straight
          refine hJbNext bestJ bestMag ?_
          rcases hBestInv with ⟨hEqP, hAll⟩ | hEx
          · refine Or.inl ⟨hEqP, fun k hk => ?_⟩
            by_cases hkj : k.val = j.toNat
            · have : k = ⟨j.toNat, hjLt⟩ := Fin.ext hkj; subst this; exact hNotU
            · exact hAll k (by omega)
          · exact Or.inr hEx
      · -- Exit `best_j` loop (`j = P.p`): `if (best_j >= p) leaf_certify else push2`
        c0_hstep
        have hJleaf : DfsLoopBack probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 R
            stA.nodesExplored J := fun jN spN stN' sbN' mN' hNodN' hSt => by
          apply hJ (jN, spN, ()) mN'; fsteps_straight
          exact hJback jN spN stN' sbN' mN' hNodN' hSt
        clear hJ
        have hjEq : j.toNat = P.p := by omega
        fsteps_straight
        fguard => hGeP hLtP
        · -- `best_j >= p`: LEAF! Call `bwen_l0_vsolv_leaf_certify`!
          fsteps_straight
          have hLeafAll : ∀ k : Fin P.p, decodeAssign P.p sbA.curAssignBs k ≠ .undec := by
            rcases hBestInv with ⟨_, hAll⟩ | ⟨hbj, _⟩
            · exact fun k => hAll k (by omega)
            · omega
          refine head_wp_call
            (vs := (probPtr, lam0Ptr, stPtr, tol, leafIters, ())) rfl
            (hLeafCert (probPtr, lam0Ptr, stPtr, tol, leafIters, ()) mA _ X
              ⟨ps, pb, P, lam0, lam0Ws, stA, sbA, R, hmASaved, hVal, hL0Val,
                hWfA, hlamLen, hlamVal, htolF, htolNN, hBestFA, hBetaFA,
                hInvOpen.1, hInvOpen.2.1,
                fun okL stL' sbL' mL' hWfL' hPtNodL' hArrEqL' hmL' hBestFL'
                  hBestLeL' hBetaFL' hIncL' hLeafSound hLeafComp => ?_⟩)
          have hPtL' : DfsPtEq stL' st0 :=
            ⟨hPtNodL'.1.trans hPtA.1, hPtNodL'.2.1.trans hPtA.2.1,
             hPtNodL'.2.2.1.trans hPtA.2.2.1, hPtNodL'.2.2.2.1.trans hPtA.2.2.2.1,
             hPtNodL'.2.2.2.2.1.trans hPtA.2.2.2.2.1,
             hPtNodL'.2.2.2.2.2.1.trans hPtA.2.2.2.2.2.1,
             hPtNodL'.2.2.2.2.2.2.1.trans hPtA.2.2.2.2.2.2⟩
          have hNodL' : stL'.nodesExplored = stA.nodesExplored := hPtNodL'.2.2.2.2.2.2.2
          have hStkL' : sbL'.stackBs = sbL.stackBs := hArrEqL'.2.trans hStkA
          cases okL
          · -- `okL = false`: write `errCode = bwenErrGapAboveTol`, return `false`
            refine wp_jnz_f rfl ?_
            have hmL'Exp := (dfsFullMem_iff_expMem stL' hPtL' sbL' mL').mp hmL'
            unfold DfsExpMem at hmL'Exp
            let stE : BwenL0VsolvStateStruct :=
              { stL' with cert := { stL'.cert with errCode := bwenErrGapAboveTol } }
            fsteps_straight
            refine wp_st_i64_eq stPtr (stWords st0 stL') (stWords st0 stE) 8 (fperm% hmL'Exp)
              rfl (stWords_lt _ _ 8 (by decide)) rfl fun mE hmE => ?_
            fsteps_straight
            refine hQfail stE sbL' mE hWfL' hPtL'
              ((dfsFullMem_iff_expMem stE hPtL' sbL' mE).mpr
                (by unfold DfsExpMem; exact fperm% hmE)) ?_
            rintro ⟨hl0, _, hAny⟩
            exact Bool.noConfusion (hLeafComp hl0 hLeafAll hAny)
          · -- `okL = true`: update incumbent + prune leaf!
            refine wp_jnz_t rfl ?_
            obtain ⟨θ, D_lo, hDualCert, hGapLe⟩ := hLeafSound rfl
            have hInvUp := unifiedL0_stack_incumbent_update hInvOpen hIncL'.1 hIncL'.2 hBestLeL'
            have hInvPruned := unifiedL0_stack_prune hInvUp θ hDualCert hGapLe
            fsteps_straight
            exact hJleaf j sp1 stL' sbL' mL' hNodL'
              ⟨by omega, hWfL', hPtL',
               by rw [hStkL', hsp1ToNat]; exact stackBytesValid_pop hStkV,
               by rw [hStkL', hsp1ToNat]; exact stackDepthInv_pop hDepth,
               by rw [hNodL', hStkL']; exact hPotPrune,
               hBestFL', hBetaFL', by rw [hStkL']; exact hInvPruned, hmL'⟩
        · -- `best_j < p`: check `sp1 + 2 > stack_cap`, then push 2 children!
          have hbjLt : bestJ.toNat < P.p := by omega
          have hBjUndec : decodeAssign P.p sbA.curAssignBs ⟨bestJ.toNat, hbjLt⟩ = .undec := by
            rcases hBestInv with ⟨hEqP, _⟩ | ⟨_, hU⟩
            · omega
            · exact hU
          have hsp2Eq : (sp1 + 2#64).toNat = sp1.toNat + 2 := by
            have := bv64_add_toNat sp1 2#64
              (by simp only [BitVec.toNat_ofNat]; unfold l0VsolvMaxP at hPpMax; omega)
            rw [this]; rfl
          have hcapEq : (ps.p + 2#64).toNat = P.p + 2 := by
            have := bv64_add_toNat ps.p 2#64
              (by simp only [BitVec.toNat_ofNat]; unfold l0VsolvMaxP at hPpMax; omega)
            rw [this, hPp]; rfl
          fsteps_straight
          fguard => hOv hNoOv
          · -- `sp1 + 2 > stack_cap`: IMPOSSIBLE by `StackDepthInv`!
            have hSpLe := (stackDepthInv_branch_sp_le hDepth hspPos
              (hsp1ToNat ▸ hScr) hBjUndec).2
            rw [hsp2Eq, hcapEq] at hOv; omega
          · -- `sp1 + 2 <= stack_cap`: push 2 children!
            have hsp2Le : sp1.toNat + 2 ≤ P.p + 2 := by rw [hsp2Eq, hcapEq] at hNoOv; omega
            fsteps_straight
            refine wp_ld_i64_eq stPtr (stWords st0 stA) 15 st0.pStackBuf (fperm% hmAExp) rfl
              (stWords_lt _ _ 15 (by decide)) rfl ?_
            fsteps_straight
            refine wp_ld_i64_eq stPtr (stWords st0 stA) 15 st0.pStackBuf (fperm% hmAExp) rfl
              (stWords_lt _ _ 15 (by decide)) rfl ?_
            fsteps_straight
            exact dfs_push_wp hVal hL0Val rfl hsp1Def rfl rfl hspPos hspLe hbjLt
              hsp2Le hWfA hPtA hStkA hCurV hStkV hDepth hNodPos hPot hScr hBjUndec
              hBestFA hBetaFA hInvOpen hmAExp hJleaf
  · refine wp_jnz_t rfl ?_
    fsteps_straight
    exact hJback jVal sp1 stA sbA mA rfl
      ⟨by omega, hWfA, hPtA,
       by rw [hStkA, hsp1ToNat]; exact stackBytesValid_pop hStkV,
       by rw [hStkA, hsp1ToNat]; exact stackDepthInv_pop hDepth,
       by rw [hStkA]; exact hPotPrune,
       hBestFA, hBetaFA, by rw [hStkA]; exact hInvPr rfl, hmAFull⟩

/-! ## 4. Phase 3: `dfs_dual_wp` (Verified Node Dual Pruning & Screening) -/

private theorem dfs_dual_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap leafIters maxNodes
      jVal sp sp1 : BitVec 64}
    {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 stI : BwenL0VsolvStateStruct} {sbL sbI : L0VsolvBufs} {R : Mem 64 → Prop} {mI : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec)
    (hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec)
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hsp1Def : sp1 = sp - 1#64) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hWfI : L0VsolvBufsWf P.n P.p sbI) (hPtI : DfsPtEq stI st0)
    (hCurI : sbI.curAssignBs = curBs) (hStkI : sbI.stackBs = sbL.stackBs)
    (hCurVI : AssignBytesValid P.p curBs)
    (hStkV : StackBytesValid P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hNodPos : 1 ≤ stI.nodesExplored.toNat)
    (hPot : stI.nodesExplored.toNat - 1 +
      stackPotential (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1)
    (hScrI : ∀ k : Fin P.p, decodeAssign P.p curBs k = .undec →
      decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec)
    (hBestFI : f64IsFinite stI.bestPHi = true)
    (hBetaFI : ∀ q : Fin P.p, f64IsFinite (sbI.betaBestWs.getD q.val 0#64) = true)
    (hInvI : UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbI.betaBestWs.getD q.val 0#64))
      (f64ValRat stI.bestPHi) (f64ValRat tol)
      (decodeAssign P.p curBs :: decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hmIFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stI sbI ⋆ R) mI)
    (hQfail : DfsQFail probPtr lam0Ptr stPtr tol maxNodes leafIters ps pb P lam0 lam0Ws st0 R Q)
    (hLoopBack : DfsLoopBack probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 R
      stI.nodesExplored Jtop) :
    wp Γ Q X (dfsDualSub probPtr lam0Ptr stPtr tol flags
      pBV strideBV stackCap leafIters (Jtop, ()) sp1 jVal) mI := by
  subst hpBV hStrDef hCapDef hsp1Def
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hmIExp := (dfsFullMem_iff_expMem stI hPtI sbI mI).mp hmIFull
  have hmICert := (dfsFullMem_iff_certSplit stI hPtI sbI mI).mp hmIFull
  clear hmIFull
  unfold DfsExpMem at hmIExp
  unfold dfsDualSub
  fsteps_straight
  c0_hstep
  have hJdual : ∀ pruned stA sbA mA,
      DfsDualOut probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 sbL R
        stI.nodesExplored (sp - 1#64) pruned stA sbA mA →
      J (pruned, ()) mA := by
    rintro pruned stA sbA mA
      ⟨hWfA, hNodA, hPtA, hStkA, hCurVA, hScrA, hBestFA, hBetaFA, hInvPr, hInvUn, hmAFull⟩
    apply hJ (pruned, ()) mA
    exact dfs_branch_wp (maxNodes := maxNodes) hLeafCert hVal hL0Val hlamLen hlamVal
      htolF htolNN rfl rfl rfl rfl hspPos hspLe hWfA hPtA hStkA hCurVA hStkV hDepth
      (hNodA ▸ hNodPos) (hNodA ▸ hPot) hScrA hBestFA hBetaFA hInvPr hInvUn hmAFull
      hQfail (fun jN spN stN' sbN' mN' hNodN' hSt =>
        hLoopBack jN spN stN' sbN' mN' (hNodN'.trans hNodA) hSt)
  clear hJ
  fsteps_straight
  refine wp_ld_i64_eq stPtr (stWords st0 stI) 14 st0.pCurAssign (fperm% hmIExp) rfl
    (stWords_lt _ _ 14 (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq stPtr (stWords st0 stI) 11 st0.pThetaCand (fperm% hmIExp) rfl
    (stWords_lt _ _ 11 (by decide)) rfl ?_
  fsteps_straight
  refine head_wp_call
    (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ())) rfl
    (hDualL0 (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ()) mI _ X
      ⟨ps, pb, P, lam0, lam0Ws, sbI.thetaCandWs, sbI.curAssignBs, stI.cert, _,
        fperm% hmICert, hVal, hL0Val, hlamLen,
        by rw [hWfI.2.2.2.2.2.1]; exact hpLeStr,
        by rw [hWfI.2.2.2.2.2.1]; unfold l0VsolvMaxP at hPpMax; unfold bwenAlign8; omega,
        hWfI.2.2.1, hlamVal, fun okD certD mD1 hmD1 hokD => ?_⟩)
  let stD : BwenL0VsolvStateStruct := { stI with cert := certD }
  have hmD1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stD sbI ⋆ R) mD1 :=
    (dfsFullMem_iff_certSplit stD hPtI sbI mD1).mpr (fperm% hmD1)
  have hmD1Exp := (dfsFullMem_iff_expMem stD hPtI sbI mD1).mp hmD1Full
  have hmD1Cert := (dfsFullMem_iff_certSplit stD hPtI sbI mD1).mp hmD1Full
  clear hmD1 hmD1Full
  cases okD
  · refine wp_jnz_f rfl ?_
    fsteps_straight
    exact hJdual false stD sbI mD1
      ⟨hWfI, rfl, hPtI, hStkI, hCurI ▸ hCurVI, hCurI ▸ hScrI, hBestFI, hBetaFI,
       (fun h => Bool.noConfusion h), fun _ => by rw [hCurI]; exact hInvI,
       (dfsFullMem_iff_expMem stD hPtI sbI mD1).mpr hmD1Exp⟩
  refine wp_jnz_t rfl ?_
  obtain ⟨hDloF, hThetaF, hDualCert⟩ := hokD rfl
  unfold DfsExpMem at hmD1Exp
  fsteps_straight
  refine wp_ld_f64_eq stPtr (stWords st0 stD) 16 stD.bestPHi (fperm% hmD1Exp) rfl
    (stWords_lt _ _ 16 (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_f64_eq stPtr (stWords st0 stD) 0 stD.cert.D_lo (fperm% hmD1Exp)
    (bv64_addr_zero stPtr) (stWords_lt _ _ 0 (by decide)) rfl ?_
  fsteps_straight
  refine head_wp_call (vs := (stD.bestPHi, stD.cert.D_lo, ())) rfl
    (hSubHi (stD.bestPHi, stD.cert.D_lo, ()) mD1 _ X fun gapHi hGapSub => ?_)
  c0_hstep
  have hJpr : ∀ stA sbA mA pr,
      DfsDualOut probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 sbL R
        stI.nodesExplored (sp - 1#64) pr stA sbA mA →
      J (pr, ()) mA := fun stA sbA mA pr hOut => by
    apply hJ (pr, ()) mA; fsteps_straight; exact hJdual pr stA sbA mA hOut
  clear hJ
  let Jpr := J
  c0_hstep
  have hJscr : J () mD1 := by
    apply hJ () mD1
    c0_hstep
    have hJskip : ∀ stA sbA mA,
        DfsDualOut probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 sbL R
          stI.nodesExplored (sp - 1#64) false stA sbA mA →
        J () mA := fun stA sbA mA hOut => by
      apply hJ () mA; fsteps_straight; exact hJpr stA sbA mA false hOut
    have hJskip0 : J () mD1 :=
      hJskip stD sbI mD1
        ⟨hWfI, rfl, hPtI, hStkI, hCurI ▸ hCurVI, hCurI ▸ hScrI, hBestFI, hBetaFI,
         (fun h => Bool.noConfusion h), fun _ => by rw [hCurI]; exact hInvI,
         (dfsFullMem_iff_expMem stD hPtI sbI mD1).mpr hmD1Exp⟩
    clear hJ
    fsteps_straight
    fguard => _ _
    · fsteps_straight
      fguard => hGapMask _
      · fsteps_straight
        fguard => _ _
        · have hGapF : f64IsFinite gapHi = true :=
            (f64IsFinite_iff_expMask _).mpr hGapMask
          obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
          fsteps_straight
          refine wp_ld_i64_eq stPtr (stWords st0 stD) 14 st0.pCurAssign (fperm% hmD1Exp) rfl
            (stWords_lt _ _ 14 (by decide)) rfl ?_
          fsteps_straight
          refine wp_ld_i64_eq stPtr (stWords st0 stD) 11 st0.pThetaCand (fperm% hmD1Exp) rfl
            (stWords_lt _ _ 11 (by decide)) rfl ?_
          fsteps_straight
          refine head_wp_call
            (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, gapHi, stPtr, ())) rfl
            (hScreenL0 (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, gapHi, stPtr, ()) mD1
              _ X
              ⟨ps, pb, P, lam0, lam0Ws, sbI.thetaCandWs, sbI.curAssignBs,
                stD.cert, _, fperm% hmD1Cert, hVal, hL0Val, hlamLen,
                by rw [hWfI.2.2.2.2.2.1]; exact hpLeStr,
                by rw [hWfI.2.2.2.2.2.1]; unfold l0VsolvMaxP at hPpMax; unfold bwenAlign8; omega,
                hWfI.2.2.1, hlamVal,
                fun _ curBsS certS mS hcurSL hmS hScrSound => ?_⟩)
          let stS : BwenL0VsolvStateStruct := { stD with cert := certS }
          let sbS : L0VsolvBufs := { sbI with curAssignBs := curBsS }
          have hInvS := unifiedL0_stack_screen_fix0
            (by rw [hCurI]; exact hInvI) htolNN _ hDualCert hGapLe (fun q => by
              rcases hScrSound.2 q with h1 | ⟨hu, hf0, _, _, cj, hcj, hlt⟩
              · exact Or.inl h1
              · exact Or.inr ⟨hu, hf0, cj, hcj, hlt⟩)
          have hCurVS : AssignBytesValid P.p curBsS := fun q => by
            rcases hScrSound.1 q with heq | h1
            · rw [heq, hCurI]; exact hCurVI q
            · rw [h1]; exact Or.inr (Or.inl rfl)
          have hScrS : ∀ k : Fin P.p, decodeAssign P.p curBsS k = .undec →
              decodeStackSlot P.p stride sbL.stackBs (sp - 1#64).toNat k = .undec := fun k hk => by
            rcases hScrSound.2 k with heq | ⟨_, hf0, _⟩
            · rw [heq, hCurI] at hk; exact hScrI k hk
            · rw [hf0] at hk; cases hk
          fsteps_straight
          exact hJskip stS sbS mS
            ⟨⟨hWfI.1, hWfI.2.1, hWfI.2.2.1, hWfI.2.2.2.1, hWfI.2.2.2.2.1,
              by rw [hcurSL]; exact hWfI.2.2.2.2.2.1, hWfI.2.2.2.2.2.2⟩,
             rfl, hPtI, hStkI, hCurVS, hScrS, hBestFI, hBetaFI,
             (fun h => Bool.noConfusion h), fun _ => hInvS,
             (dfsFullMem_iff_certSplit stS hPtI sbS mS).mpr (fperm% hmS)⟩
        · fsteps_straight; exact hJskip0
      · fsteps_straight; exact hJskip0
    · fsteps_straight; exact hJskip0
  clear hJ
  fsteps_straight
  fguard => hGapMask _
  · fsteps_straight
    fguard => hLeTolBv _
    · have hGapF : f64IsFinite gapHi = true := (f64IsFinite_iff_expMask _).mpr hGapMask
      obtain ⟨_, _, hGapLe⟩ := hGapSub hGapF
      have hLeTol : f64ValRat gapHi ≤ f64ValRat tol :=
        (fcmpLeaf_eq_rat_le hGapF htolF).mp hLeTolBv
      have hPruned := unifiedL0_stack_prune (by rw [hCurI]; exact hInvI) _ hDualCert
        (Rat.le_trans hGapLe hLeTol)
      have hFinishPrune : ∀ (minD maxG : BitVec 64) (mPr : Mem 64),
          DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
            { stD with minDLo := minD, maxGapHi := maxG } sbI R mPr →
          Jpr (true, ()) mPr := by
        intro minD maxG mPr hmPr
        let stPr : BwenL0VsolvStateStruct := { stD with minDLo := minD, maxGapHi := maxG }
        exact hJpr stPr sbI mPr true
          ⟨hWfI, rfl, hPtI, hStkI, hCurI ▸ hCurVI, hCurI ▸ hScrI, hBestFI, hBetaFI,
           fun _ => hPruned, (fun h => Bool.noConfusion h),
           (dfsFullMem_iff_expMem stPr hPtI sbI mPr).mpr hmPr⟩
      fsteps_straight
      c0_hstep
      have hJminD : ∀ (minD : BitVec 64) (m1 : Mem 64),
          DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
            { stD with minDLo := minD } sbI R m1 → J () m1 := by
        intro minD m1 hm1; unfold DfsExpMem at hm1
        apply hJ () m1
        c0_hstep
        have hJmaxG : ∀ (maxG : BitVec 64) (m2 : Mem 64),
            DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0
              { stD with minDLo := minD, maxGapHi := maxG } sbI R m2 → J () m2 := by
          intro maxG m2 hm2
          apply hJ () m2
          fsteps_straight
          exact hFinishPrune minD maxG m2 hm2
        clear hJ
        fsteps_straight
        refine wp_ld_f64_eq stPtr (stWords st0 { stD with minDLo := minD }) 18 stD.maxGapHi
          (fperm% hm1) rfl (stWords_lt _ _ 18 (by decide)) rfl ?_
        fsteps_straight
        fguard => _ _
        · fsteps_straight
          refine wp_st_f64_eq stPtr (stWords st0 { stD with minDLo := minD })
            (stWords st0 { stD with minDLo := minD, maxGapHi := gapHi }) 18 (fperm% hm1) rfl
            (stWords_lt _ _ 18 (by decide)) rfl fun m2 hm2 => ?_
          fsteps_straight
          exact hJmaxG gapHi m2 (by unfold DfsExpMem; exact fperm% hm2)
        · fsteps_straight
          exact hJmaxG stD.maxGapHi m1 hm1
      clear hJ
      fsteps_straight
      refine wp_ld_f64_eq stPtr (stWords st0 stD) 0 stD.cert.D_lo (fperm% hmD1Exp)
        (bv64_addr_zero stPtr) (stWords_lt _ _ 0 (by decide)) rfl ?_
      fsteps_straight
      refine wp_ld_f64_eq stPtr (stWords st0 stD) 17 stD.minDLo (fperm% hmD1Exp) rfl
        (stWords_lt _ _ 17 (by decide)) rfl ?_
      fsteps_straight
      fguard => _ _
      · fsteps_straight
        refine wp_ld_f64_eq stPtr (stWords st0 stD) 0 stD.cert.D_lo (fperm% hmD1Exp)
          (bv64_addr_zero stPtr) (stWords_lt _ _ 0 (by decide)) rfl ?_
        fsteps_straight
        refine wp_st_f64_eq stPtr (stWords st0 stD)
          (stWords st0 { stD with minDLo := stD.cert.D_lo }) 17 (fperm% hmD1Exp) rfl
          (stWords_lt _ _ 17 (by decide)) rfl fun m1 hm1 => ?_
        fsteps_straight
        exact hJminD stD.cert.D_lo m1 (by unfold DfsExpMem; exact fperm% hm1)
      · fsteps_straight
        exact hJminD stD.minDLo mD1 hmD1Exp
    · fsteps_straight; exact hJscr
  · fsteps_straight; exact hJscr

/-! ## 5. Phase 2: `dfs_inc_wp` (Verified Incumbent Update + Dual/Branch Dispatch) -/

private theorem dfs_inc_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol flags pBV strideBV stackCap leafIters maxNodes
      sp sp1 jVal : BitVec 64}
    {Jtop : Cont [i64, i64]}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {curBs : List (BitVec 8)}
    {st0 stN : BwenL0VsolvStateStruct} {sbL sbP : L0VsolvBufs} {R : Mem 64 → Prop} {mP : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimalL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec)
    (hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec)
    (hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec)
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hsp1Def : sp1 = sp - 1#64) (hspPos : 0 < sp.toNat) (hspLe : sp.toNat ≤ P.p + 2)
    (hWfP : L0VsolvBufsWf P.n P.p sbP) (hPtN : DfsPtEq stN st0)
    (hCurP : sbP.curAssignBs = curBs) (hStkP : sbP.stackBs = sbL.stackBs)
    (hCurVP : AssignBytesValid P.p curBs)
    (hStkV : StackBytesValid P.p (bwenAlign8 P.p) sbL.stackBs sp.toNat)
    (hDepth : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs) sp.toNat)
    (hNodPos : 1 ≤ stN.nodesExplored.toNat)
    (hPot : stN.nodesExplored.toNat - 1 +
      stackPotential (decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat ::
        decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1)
    (hScrP : ∀ k : Fin P.p, decodeAssign P.p curBs k = .undec →
      decodeStackSlot P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat k = .undec)
    (hBestF : f64IsFinite stN.bestPHi = true)
    (hBetaBestF : ∀ q : Fin P.p, f64IsFinite (sbP.betaBestWs.getD q.val 0#64) = true)
    (hStkInv : UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbP.betaBestWs.getD q.val 0#64))
      (f64ValRat stN.bestPHi) (f64ValRat tol)
      (decodeAssign P.p curBs :: decodeStack P.p (bwenAlign8 P.p) sbL.stackBs sp1.toNat))
    (hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stN sbP ⋆ R) mP)
    (hQfail : DfsQFail probPtr lam0Ptr stPtr tol maxNodes leafIters ps pb P lam0 lam0Ws st0 R Q)
    (hLoopBack : DfsLoopBack probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 R
      stN.nodesExplored Jtop) :
    wp Γ Q X (dfsIncSub probPtr lam0Ptr stPtr tol flags
      pBV strideBV stackCap leafIters (Jtop, ()) sp1 jVal) mP := by
  subst hpBV hStrDef hCapDef hsp1Def
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hmPExp := (dfsFullMem_iff_expMem stN hPtN sbP mP).mp hmPFull
  have hmPCert := (dfsFullMem_iff_certSplit stN hPtN sbP mP).mp hmPFull
  clear hmPFull
  unfold DfsExpMem at hmPExp
  unfold dfsIncSub
  fsteps_straight
  c0_hstep
  have hJinc : ∀ jVal stI sbI mI,
      DfsIncOut probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws curBs st0 sbL R
        stN.nodesExplored (sp - 1#64) stI sbI mI →
      J (jVal, ()) mI := by
    rintro jVal stI sbI mI ⟨hWfI, hNodI, hPtI, hCurI, hStkI, hBestFI, hBetaFI, hInvI, hmIFull⟩
    apply hJ (jVal, ()) mI
    exact dfs_dual_wp (maxNodes := maxNodes) hSubHi hDualL0 hScreenL0 hLeafCert
      hVal hL0Val hlamLen hlamVal htolF htolNN rfl rfl rfl rfl hspPos hspLe hWfI hPtI
      hCurI hStkI hCurVP hStkV hDepth (hNodI ▸ hNodPos) (hNodI ▸ hPot) hScrP
      hBestFI hBetaFI hInvI hmIFull hQfail (fun jN spN stN' sbN' mN' hNodN' hSt =>
        hLoopBack jN spN stN' sbN' mN' (hNodN'.trans hNodI) hSt)
  clear hJ
  fsteps_straight
  refine wp_ld_i64_eq stPtr (stWords st0 stN) 10 st0.pBetaCand (fperm% hmPExp) rfl
    (stWords_lt _ _ 10 (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq stPtr (stWords st0 stN) 13 st0.pWork2n (fperm% hmPExp) rfl
    (stWords_lt _ _ 13 (by decide)) rfl ?_
  fsteps_straight
  refine head_wp_call
    (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())) rfl
    (hPrimalL0 (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) mP _ X
      ⟨ps, pb, P, lam0, lam0Ws, sbP.betaCandWs, sbP.w2nWs, stN.cert, _, fperm% hmPCert,
        hVal, hL0Val, hlamLen, hWfP.2.1, hWfP.2.2.2.2.1, hlamVal,
        fun okC w2nC certC mC2 hw2nLC hmC2 hokC => ?_⟩)
  let stC : BwenL0VsolvStateStruct := { stN with cert := certC }
  let sbC2 : L0VsolvBufs := { sbP with w2nWs := w2nC }
  have hWfC2 : L0VsolvBufsWf P.n P.p sbC2 :=
    ⟨hWfP.1, hWfP.2.1, hWfP.2.2.1, hWfP.2.2.2.1, hw2nLC,
      hWfP.2.2.2.2.2.1, hWfP.2.2.2.2.2.2⟩
  have hmC2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr stC sbC2 ⋆ R) mC2 :=
    (dfsFullMem_iff_certSplit stC hPtN sbC2 mC2).mpr (fperm% hmC2)
  have hmC2Exp := (dfsFullMem_iff_expMem stC hPtN sbC2 mC2).mp hmC2Full
  clear hmC2 hmC2Full
  cases okC
  · refine wp_jnz_f rfl ?_
    fsteps_straight
    exact hJinc _ stC sbC2 mC2
      ⟨hWfC2, rfl, hPtN, hCurP, hStkP, hBestF, hBetaBestF, hStkInv,
       (dfsFullMem_iff_expMem stC hPtN sbC2 mC2).mpr hmC2Exp⟩
  refine wp_jnz_t rfl ?_
  obtain ⟨hCandPHiF, hCandBetaF, hCandBox, hCandObj⟩ := hokC rfl
  unfold DfsExpMem at hmC2Exp
  fsteps_straight
  c0_hstep
  have hJinc2 : ∀ jA stA sbA mA,
      DfsIncOut probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws curBs st0 sbL R
        stN.nodesExplored (sp - 1#64) stA sbA mA →
      J (jA, ()) mA := fun jA stA sbA mA hOut => by
    apply hJ (jA, ()) mA; fsteps_straight; exact hJinc jA stA sbA mA hOut
  clear hJ
  fsteps_straight
  refine wp_ld_f64_eq stPtr (stWords st0 stC) 1 certC.P_hi (fperm% hmC2Exp) rfl
    (stWords_lt _ _ 1 (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_f64_eq stPtr (stWords st0 stC) 16 stC.bestPHi (fperm% hmC2Exp) rfl
    (stWords_lt _ _ 16 (by decide)) rfl ?_
  fsteps_straight
  fguard => hLtBestBv _
  · have hLtBest : f64ValRat certC.P_hi < f64ValRat stC.bestPHi :=
      (fcmpLeaf_eq_rat_lt hCandPHiF hBestF).mp hLtBestBv
    let stU : BwenL0VsolvStateStruct := { stC with bestPHi := certC.P_hi }
    have hbBL : sbC2.betaBestWs.length = ps.p.toNat := by have := hWfC2.1; omega
    have hbCL : sbC2.betaCandWs.length = ps.p.toNat := by have := hWfC2.2.1; omega
    fsteps_straight
    refine wp_ld_f64_eq stPtr (stWords st0 stC) 1 certC.P_hi (fperm% hmC2Exp) rfl
      (stWords_lt _ _ 1 (by decide)) rfl ?_
    fsteps_straight
    refine wp_st_f64_eq stPtr (stWords st0 stC) (stWords st0 stU) 16 (fperm% hmC2Exp) rfl
      (stWords_lt _ _ 16 (by decide)) rfl fun mU0 hmU0 => ?_
    fsteps_straight
    refine wp_loop_inv (ts := [i64])
      (fun (jU, ()) mU =>
        jU.toNat ≤ P.p ∧
        ∃ bBW : List (BitVec 64),
          bBW.length = ps.p.toNat ∧
          (∀ q : Fin P.p, q.val < jU.toNat →
            bBW.getD q.val 0#64 = sbC2.betaCandWs.getD q.val 0#64) ∧
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0VsolvStateMem stPtr stU { sbC2 with betaBestWs := bBW } ⋆ R) mU)
      (fun (jU, ()) _ => P.p - jU.toNat)
      (fun Ju hJu => ?_) (fun Ju (jU, ()) mU hinvU ihU => ?_)
    · fsteps_straight
      exact hJu (0#64, ()) mU0
        ⟨Nat.zero_le _, sbC2.betaBestWs, hbBL, fun _ h => by simp at h,
          (dfsFullMem_iff_expMem stU hPtN sbC2 mU0).mpr (by unfold DfsExpMem; exact fperm% hmU0)⟩
    · rcases hinvU with ⟨hjLeU, bBW, hbBWL, hbEqU, hmUP⟩
      have hmU := (dfsFullMem_iff_expMem stU hPtN { sbC2 with betaBestWs := bBW } mU).mp hmUP
      clear hmUP; unfold DfsExpMem at hmU
      refine wp_blocks_get_here ?_
      fsteps_straight
      fguard => hjLtBv hjGeBv
      · have hjLt : jU.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat jU (by unfold l0VsolvMaxP at hPpMax; omega)
        fsteps_straight
        refine wp_ld_i64_eq stPtr (stWords st0 stU) 9 st0.pBetaBest (fperm% hmU) rfl
          (stWords_lt _ _ 9 (by decide)) rfl ?_
        fsteps_straight
        refine wp_ld_i64_eq stPtr (stWords st0 stU) 10 st0.pBetaCand (fperm% hmU) rfl
          (stWords_lt _ _ 10 (by decide)) rfl ?_
        fsteps_straight
        refine wp_ld_f64 st0.pBetaCand sbC2.betaCandWs jU.toNat (fperm% hmU)
          (bv64_addr_idx _ _) (by omega) ?_
        fsteps_straight
        refine wp_st_f64 st0.pBetaBest bBW jU.toNat (fperm% hmU)
          (bv64_addr_idx _ _) (by omega) fun mU' hmU' => ?_
        fsteps_straight
        refine ihU (jU + 1, ()) mU' (by dsimp only; rw [hj1]; omega) ?_
        let v := sbC2.betaCandWs[jU.toNat]'(by omega)
        refine ⟨by rw [hj1]; omega, bBW.set jU.toNat v, by simp [hbBWL], fun q hq => ?_,
          (dfsFullMem_iff_expMem stU hPtN _ mU').mpr
            (by unfold DfsExpMem; dsimp only [Arg.val] at hmU'; exact fperm% hmU')⟩
        rw [hj1] at hq
        by_cases hqj : q.val = jU.toNat
        · have hvE : v = sbC2.betaCandWs.getD q.val 0#64 :=
            getElem_eq_getD sbC2.betaCandWs 0#64 (by omega) hqj.symm
          rw [← hvE]
          simp [List.getD_eq_getElem?_getD, hqj, show jU.toNat < bBW.length by omega]
        · have hne : jU.toNat ≠ q.val := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
          exact hbEqU q (by omega)
      · fsteps_straight
        have hEqAll : ∀ q : Fin P.p, bBW.getD q.val 0#64 = sbC2.betaCandWs.getD q.val 0#64 :=
          fun q => hbEqU q (by omega)
        have hFunEq :
            (fun q : Fin P.p => f64ValRat (bBW.getD q.val 0#64)) =
            (fun q : Fin P.p => f64ValRat (sbC2.betaCandWs.getD q.val 0#64)) := by
          funext q; rw [hEqAll q]
        have hInvUp := unifiedL0_stack_incumbent_update hStkInv hCandBox hCandObj
          (Rat.le_of_lt hLtBest)
        rw [← hFunEq] at hInvUp
        exact hJinc2 jU stU { sbC2 with betaBestWs := bBW } mU
          ⟨⟨by dsimp; omega, hWfC2.2.1, hWfC2.2.2.1, hWfC2.2.2.2.1, hWfC2.2.2.2.2.1,
            hWfC2.2.2.2.2.2.1, hWfC2.2.2.2.2.2.2⟩,
           rfl, hPtN, hCurP, hStkP, hCandPHiF,
           fun q => by rw [hEqAll q]; exact hCandBetaF q, hInvUp,
           (dfsFullMem_iff_expMem stU hPtN _ mU).mpr hmU⟩
  · fsteps_straight
    exact hJinc2 jVal stC sbC2 mC2
      ⟨hWfC2, rfl, hPtN, hCurP, hStkP, hBestF, hBetaBestF, hStkInv,
       (dfsFullMem_iff_expMem stC hPtN sbC2 mC2).mpr hmC2Exp⟩

/-! ## 6. Phase 1: `dfs_loop_wp` (Main Open-Stack DFS Loop) -/

private theorem dfs_loop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {probPtr lam0Ptr stPtr tol maxNodes flags pBV strideBV stackCap leafIters jInit : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {P : UnifiedProb} {lam0 : RVec P.p}
    {lam0Ws : List (BitVec 64)} {st0 st1 : BwenL0VsolvStateStruct}
    {sb1 : L0VsolvBufs} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimalL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec)
    (hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec)
    (hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_vsolv_node_propose" bwenL0VsolvNodeProposeSpec)
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec)
    (hVal : ValidatedProb ps pb P) (hL0Val : L0ValidProb P lam0)
    (hlamLen : lam0Ws.length = P.p)
    (hlamVal : ∀ j : Fin P.p,
      f64IsFinite (lam0Ws.getD j.val 0#64) = true ∧ f64ValRat (lam0Ws.getD j.val 0#64) = lam0 j)
    (htolF : f64IsFinite tol = true) (htolNN : 0 ≤ f64ValRat tol)
    (hpBV : pBV = ps.p) (hStrDef : strideBV = (ps.p + 7#64) &&& ~~~7#64)
    (hCapDef : stackCap = ps.p + 2#64)
    (hWf1 : L0VsolvBufsWf P.n P.p sb1) (hPt1 : DfsPtEq st1 st0)
    (hStkV1 : StackBytesValid P.p (bwenAlign8 P.p) sb1.stackBs 1)
    (hDepth1 : StackDepthInv (decodeStackSlot P.p (bwenAlign8 P.p) sb1.stackBs) 1)
    (hPot1 : stackPotential (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1) ≤ 2 ^ (P.p + 1) - 1)
    (hBestPHiF : f64IsFinite st1.cert.P_hi = true)
    (hBeta0F : ∀ q : Fin P.p, f64IsFinite (sb1.betaBestWs.getD q.val 0#64) = true)
    (hInitInv : UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sb1.betaBestWs.getD q.val 0#64))
      (f64ValRat st1.cert.P_hi) (f64ValRat tol)
      (decodeStack P.p (bwenAlign8 P.p) sb1.stackBs 1))
    (hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr st1 sb1 ⋆ R) m1)
    (hQ : ∀ (ok : Bool) (st' : BwenL0VsolvStateStruct) (sb' : L0VsolvBufs) (m' : Mem 64),
      L0VsolvBufsWf P.n P.p sb' → DfsPtEq st' st0 →
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        f64IsFinite st'.bestPHi = true ∧
        (∀ j : Fin P.p, f64IsFinite (sb'.betaBestWs.getD j.val 0#64) = true) ∧
        let β_best : RVec P.p := fun j => f64ValRat (sb'.betaBestWs.getD j.val 0#64)
        P.BoxFeas β_best ∧ unifiedL0Obj P lam0 β_best ≤ f64ValRat st'.bestPHi ∧
        ∀ β : RVec P.p, P.BoxFeas β →
          unifiedL0Obj P lam0 β_best - unifiedL0Obj P lam0 β ≤ f64ValRat tol) →
      (DfsCompPre P lam0 tol maxNodes leafIters → ok = true) →
      Q (ok, ()) m') :
    wp Γ Q X (dfsLoopSub probPtr lam0Ptr stPtr tol maxNodes flags
      pBV strideBV stackCap leafIters jInit) m1 := by
  subst hpBV hStrDef hCapDef
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  let strideBV : BitVec 64 := (ps.p + 7#64) &&& ~~~7#64
  have hStrBv : strideBV.toNat = stride := by
    dsimp only [strideBV, stride]
    rw [bwenAlign8_bv_eq ps.p (by unfold l0VsolvMaxP at hPpMax; omega), hPp]
  let st1a : BwenL0VsolvStateStruct := { st1 with bestPHi := st1.cert.P_hi }
  let st1b : BwenL0VsolvStateStruct := { st1a with minDLo := ivPInfBits }
  let st1c : BwenL0VsolvStateStruct := { st1b with maxGapHi := 0#64 }
  let st2 : BwenL0VsolvStateStruct := { st1c with nodesExplored := 0#64 }
  have hm1Exp := (dfsFullMem_iff_expMem st1 hPt1 sb1 m1).mp hm1Full
  clear hm1Full; unfold DfsExpMem at hm1Exp
  unfold dfsLoopSub
  fsteps_straight
  refine wp_ld_f64_eq stPtr (stWords st0 st1) 1 st1.cert.P_hi (fperm% hm1Exp) rfl
    (stWords_lt _ _ 1 (by decide)) rfl ?_
  fsteps_straight
  refine wp_st_f64_eq stPtr (stWords st0 st1) (stWords st0 st1a) 16 (fperm% hm1Exp) rfl
    (stWords_lt _ _ 16 (by decide)) rfl fun m1a hm1a => ?_
  fsteps_straight
  refine wp_st_f64_eq stPtr (stWords st0 st1a) (stWords st0 st1b) 17 (fperm% hm1a) rfl
    (stWords_lt _ _ 17 (by decide)) rfl fun m1b hm1b => ?_
  fsteps_straight
  refine wp_st_f64_eq stPtr (stWords st0 st1b) (stWords st0 st1c) 18 (fperm% hm1b) rfl
    (stWords_lt _ _ 18 (by decide)) rfl fun m1c hm1c => ?_
  fsteps_straight
  refine wp_st_i64_eq stPtr (stWords st0 st1c) (stWords st0 st2) 19 (fperm% hm1c) rfl
    (stWords_lt _ _ 19 (by decide)) rfl fun m1d hm1d => ?_
  fsteps_straight
  refine wp_loop_group (ts := [i64, i64])
    (fun k (_, sp, ()) mD =>
      sp.toNat ≤ P.p + 2 ∧
      ∃ (stL : BwenL0VsolvStateStruct) (sbL : L0VsolvBufs),
        L0VsolvBufsWf P.n P.p sbL ∧
        stL.nodesExplored.toNat ≤ maxNodes.toNat ∧
        maxNodes.toNat - stL.nodesExplored.toNat = k ∧
        DfsPtEq stL st0 ∧
        StackBytesValid P.p stride sbL.stackBs sp.toNat ∧
        StackDepthInv (decodeStackSlot P.p stride sbL.stackBs) sp.toNat ∧
        stL.nodesExplored.toNat +
          stackPotential (decodeStack P.p stride sbL.stackBs sp.toNat) ≤ 2 ^ (P.p + 1) - 1 ∧
        f64IsFinite stL.bestPHi = true ∧
        (∀ q : Fin P.p, f64IsFinite (sbL.betaBestWs.getD q.val 0#64) = true) ∧
        UnifiedL0OpenStackInv P lam0 (fun q => f64ValRat (sbL.betaBestWs.getD q.val 0#64))
          (f64ValRat stL.bestPHi) (f64ValRat tol)
          (decodeStack P.p stride sbL.stackBs sp.toNat) ∧
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0VsolvStateMem stPtr stL sbL ⋆ R) mD)
    (fun Jt k (_, sp, ()) mD ihD hinvD => ?_) (fun Jt hJt => ?_)
  · rcases hinvD with ⟨hspLe, stL, sbL, hWfL, hNodesLe, hkEq, hPtL, hStkVL, hDepthL, hPotL,
      hBestF, hBetaBestF, hStkInv, hmDP⟩
    have hmD := (dfsFullMem_iff_expMem stL hPtL sbL mD).mp hmDP
    clear hmDP; unfold DfsExpMem at hmD
    c0_hstep
    have hJexit : (sp = 0#64 ∨ maxNodes.toNat ≤ stL.nodesExplored.toNat) → J () mD := by
      intro hExitCond
      apply hJ () mD
      fsteps_straight
      fguard => hsp0Eq hspNe0
      · have hsp0 : sp.toNat = 0 := by rw [hsp0Eq]; rfl
        rw [hsp0] at hStkInv
        have hGlob := unifiedL0_stack_empty_global_opt hStkInv
        let stOk1 : BwenL0VsolvStateStruct :=
          { stL with cert := { stL.cert with certified := 1#64 } }
        let stOk : BwenL0VsolvStateStruct :=
          { stOk1 with cert := { stOk1.cert with errCode := 0#64 } }
        fsteps_straight
        refine wp_st_i64_eq stPtr (stWords st0 stL) (stWords st0 stOk1) 6 (fperm% hmD) rfl
          (stWords_lt _ _ 6 (by decide)) rfl fun mOk1 hmOk1 => ?_
        fsteps_straight
        refine wp_st_i64_eq stPtr (stWords st0 stOk1) (stWords st0 stOk) 8 (fperm% hmOk1) rfl
          (stWords_lt _ _ 8 (by decide)) rfl fun mOk hmOk => ?_
        fsteps_straight
        exact hQ true stOk sbL mOk hWfL hPtL
          ((dfsFullMem_iff_expMem stOk hPtL sbL mOk).mpr (by unfold DfsExpMem; exact fperm% hmOk))
          (fun _ => ⟨hBestF, hBetaBestF, hGlob⟩) (fun _ => rfl)
      · let stFail : BwenL0VsolvStateStruct :=
          { stL with cert := { stL.cert with errCode := bwenErrGapAboveTol } }
        fsteps_straight
        refine wp_st_i64_eq stPtr (stWords st0 stL) (stWords st0 stFail) 8 (fperm% hmD) rfl
          (stWords_lt _ _ 8 (by decide)) rfl fun mFail hmFail => ?_
        fsteps_straight
        refine hQ false stFail sbL mFail hWfL hPtL
          ((dfsFullMem_iff_expMem stFail hPtL sbL mFail).mpr
            (by unfold DfsExpMem; exact fperm% hmFail))
          (fun h => nomatch h) ?_
        rintro ⟨_, hBud, _⟩
        have hspPos : 0 < sp.toNat := by
          by_cases h0 : sp.toNat = 0
          · exact absurd (BitVec.eq_of_toNat_eq h0) hspNe0
          · omega
        have hGe : maxNodes.toNat ≤ stL.nodesExplored.toNat := hExitCond.resolve_left hspNe0
        have hLt := bnb_nodes_lt_budget_of_open hPotL
          (decodeStack_ne_nil_of_pos sbL.stackBs hspPos) hBud
        omega
    clear hJ
    fsteps_straight
    fguard => hspPosBv hspLe0
    · fsteps_straight
      refine wp_ld_i64_eq stPtr (stWords st0 stL) 19 stL.nodesExplored (fperm% hmD) rfl
        (stWords_lt _ _ 19 (by decide)) rfl ?_
      fsteps_straight
      fguard => hNodesLt hNodesGe
      · have hspPos : 0 < sp.toNat := by simpa using hspPosBv
        let sp1 : BitVec 64 := sp - 1#64
        have hsp1ToNat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
        have hsp1Lt : sp1.toNat < P.p + 2 := by omega
        have hStkSplit := array_i8_slot_split (base := st0.pStackBuf)
          hWfL.2.2.2.2.2.2 hsp1Lt rfl hPpMax rfl hStrBv
        let slotBs := (sbL.stackBs.drop (sp1.toNat * stride)).take stride
        have hslotLen : slotBs.length = stride := by
          dsimp only [slotBs, stride]
          simp only [List.length_take, List.length_drop, hWfL.2.2.2.2.2.2]
          have h1 : (sp1.toNat + 1) * bwenAlign8 P.p ≤ (P.p + 2) * bwenAlign8 P.p :=
            Nat.mul_le_mul_right (bwenAlign8 P.p) hsp1Lt
          have h2 : sp1.toNat * bwenAlign8 P.p + bwenAlign8 P.p =
              (sp1.toNat + 1) * bwenAlign8 P.p := (Nat.succ_mul _ _).symm
          omega
        have hcurLen : sbL.curAssignBs.length = stride := hWfL.2.2.2.2.2.1
        have hmDSlot :
            (array64 probPtr (probWords ps) ⋆ array64 stPtr (stWords st0 stL) ⋆
              array64 st0.pBetaBest sbL.betaBestWs ⋆ array64 st0.pBetaCand sbL.betaCandWs ⋆
              array64 st0.pThetaCand sbL.thetaCandWs ⋆ array64 st0.pRCand sbL.rCandWs ⋆
              array64 st0.pWork2n sbL.w2nWs ⋆ array (t := i8) st0.pCurAssign sbL.curAssignBs ⋆
              array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
              ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                  ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
               DfsProbTail lam0Ptr ps pb lam0Ws R)) mD := by
          have hStkSplit' : array (t := i8) st0.pStackBuf sbL.stackBs =
              (array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
                (array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                  array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                    ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride))) := hStkSplit
          rw [hStkSplit'] at hmD; exact fperm% hmD
        clear hmD
        fsteps_straight
        refine wp_ld_i64_eq stPtr (stWords st0 stL) 15 st0.pStackBuf (fperm% hmDSlot) rfl
          (stWords_lt _ _ 15 (by decide)) rfl ?_
        fsteps_straight
        refine wp_loop_inv (ts := [i64])
          (fun (j, ()) mC =>
            j.toNat ≤ P.p ∧
            ∃ curBs : List (BitVec 8),
              curBs.length = stride ∧
              (∀ q : Fin P.p, q.val < j.toNat →
                curBs.getD q.val 0#8 = sbL.stackBs.getD (sp1.toNat * stride + q.val) 0#8) ∧
              (array64 probPtr (probWords ps) ⋆ array64 stPtr (stWords st0 stL) ⋆
                array64 st0.pBetaBest sbL.betaBestWs ⋆ array64 st0.pBetaCand sbL.betaCandWs ⋆
                array64 st0.pThetaCand sbL.thetaCandWs ⋆ array64 st0.pRCand sbL.rCandWs ⋆
                array64 st0.pWork2n sbL.w2nWs ⋆ array (t := i8) st0.pCurAssign curBs ⋆
                array (t := i8) (st0.pStackBuf + sp1 * strideBV) slotBs ⋆
                ((array (t := i8) st0.pStackBuf (sbL.stackBs.take (sp1.toNat * stride)) ⋆
                  array (t := i8) (st0.pStackBuf + sp1 * strideBV + BitVec.ofNat 64 stride)
                    ((sbL.stackBs.drop (sp1.toNat * stride)).drop stride)) ⋆
                 DfsProbTail lam0Ptr ps pb lam0Ws R)) mC)
          (fun (j, ()) _ => P.p - j.toNat)
          (fun Jc hJc => ?_) (fun Jc (j, ()) mC hinvC ihC => ?_)
        · fsteps_straight
          exact hJc (0#64, ()) mD
            ⟨Nat.zero_le _, sbL.curAssignBs, hcurLen, fun _ h => by simp at h, hmDSlot⟩
        · rcases hinvC with ⟨hjLeC, curBs, hcurLC, hcurEq, hmC⟩
          refine wp_blocks_get_here ?_
          fsteps_straight
          fguard => hjLtBv hjGeBv
          · have hjLt : j.toNat < P.p := by omega
            have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
            fsteps_straight
            refine wp_ld_i64_eq stPtr (stWords st0 stL) 14 st0.pCurAssign (fperm% hmC) rfl
              (stWords_lt _ _ 14 (by decide)) rfl ?_
            fsteps_straight
            refine wp_ld_i8 (st0.pStackBuf + sp1 * strideBV) slotBs j.toNat (fperm% hmC)
              (bv64_addr_i8 _ _) (by omega) ?_
            fsteps_straight
            refine wp_st_i8 st0.pCurAssign curBs j.toNat (fperm% hmC)
              (bv64_addr_i8 _ _) (by omega) fun mC' hmC' => ?_
            fsteps_straight
            refine ihC (j + 1, ()) mC' (by dsimp only; rw [hj1]; omega) ?_
            refine ⟨by rw [hj1]; omega, curBs.set j.toNat (slotBs[j.toNat]'(by omega)),
              by simp [hcurLC], fun q hq => ?_,
              by dsimp only [Arg.val] at hmC'; exact fperm% hmC'⟩
            rw [hj1] at hq
            by_cases hqj : q.val = j.toNat
            · have h1 : (curBs.set j.toNat (slotBs[j.toNat]'(by omega))).getD q.val 0#8 =
                  slotBs[j.toNat]'(by omega) := by
                simp [List.getD_eq_getElem?_getD, hqj, show j.toNat < curBs.length by omega]
              rw [h1, hqj, getElem_eq_getD slotBs 0#8 (by omega) rfl]
              dsimp only [slotBs]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
                List.getElem?_drop, show j.toNat < stride by omega, ↓reduceIte]
            · have hne : j.toNat ≠ q.val := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
              exact hcurEq q (by omega)
          · have hCurEqSlot : decodeAssign P.p curBs =
                decodeStackSlot P.p stride sbL.stackBs sp1.toNat := by
              funext q; unfold decodeAssign decodeStackSlot; rw [hcurEq q (by omega)]
            have hStkCons : decodeStack P.p stride sbL.stackBs sp.toNat =
                decodeAssign P.p curBs :: decodeStack P.p stride sbL.stackBs sp1.toNat := by
              have hspEq : sp.toNat = sp1.toNat + 1 := by omega
              rw [hspEq, hCurEqSlot]; rfl
            rw [hStkCons] at hStkInv
            let sbC : L0VsolvBufs := { sbL with curAssignBs := curBs }
            have hWfC : L0VsolvBufsWf P.n P.p sbC :=
              ⟨hWfL.1, hWfL.2.1, hWfL.2.2.1, hWfL.2.2.2.1,
                hWfL.2.2.2.2.1, hcurLC, hWfL.2.2.2.2.2.2⟩
            have hmCRejoin :
                DfsExpMem probPtr lam0Ptr stPtr ps pb lam0Ws st0 stL sbC R mC := by
              unfold DfsExpMem
              dsimp only [sbC, slotBs, stride, strideBV] at hmC hStkSplit ⊢
              rw [hStkSplit]; exact fperm% hmC
            clear hmC; unfold DfsExpMem at hmCRejoin
            let stN : BwenL0VsolvStateStruct :=
              { stL with nodesExplored := stL.nodesExplored + 1#64 }
            have hNodesN : stN.nodesExplored.toNat = stL.nodesExplored.toNat + 1 := by
              dsimp only [stN]
              have hlt64 : stL.nodesExplored.toNat + 1 < 2 ^ 64 := by
                have := maxNodes.isLt; omega
              exact bv64_add1_toNat stL.nodesExplored hlt64
            fsteps_straight
            refine wp_ld_i64_eq stPtr (stWords st0 stL) 19 stL.nodesExplored (fperm% hmCRejoin)
              rfl (stWords_lt _ _ 19 (by decide)) rfl ?_
            fsteps_straight
            refine wp_st_i64_eq stPtr (stWords st0 stL) (stWords st0 stN) 19 (fperm% hmCRejoin)
              rfl (stWords_lt _ _ 19 (by decide)) rfl fun mN hmN => ?_
            fsteps_straight
            refine wp_ld_i64_eq stPtr (stWords st0 stN) 14 st0.pCurAssign (fperm% hmN) rfl
              (stWords_lt _ _ 14 (by decide)) rfl ?_
            fsteps_straight
            refine wp_ld_i64_eq stPtr (stWords st0 stN) 10 st0.pBetaCand (fperm% hmN) rfl
              (stWords_lt _ _ 10 (by decide)) rfl ?_
            fsteps_straight
            refine wp_ld_i64_eq stPtr (stWords st0 stN) 11 st0.pThetaCand (fperm% hmN) rfl
              (stWords_lt _ _ 11 (by decide)) rfl ?_
            fsteps_straight
            refine wp_ld_i64_eq stPtr (stWords st0 stN) 12 st0.pRCand (fperm% hmN) rfl
              (stWords_lt _ _ 12 (by decide)) rfl ?_
            fsteps_straight
            have hmNState := (dfsFullMem_iff_stateSplit stN hPtL sbC mN).mp
              ((dfsFullMem_iff_expMem stN hPtL sbC mN).mpr (by unfold DfsExpMem; exact fperm% hmN))
            refine head_wp_call
              (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pBetaCand,
                st0.pThetaCand, st0.pRCand, ())) rfl
              (hPropose (probPtr, lam0Ptr, st0.pCurAssign, st0.pBetaCand,
                st0.pThetaCand, st0.pRCand, ()) mN _ X
                ⟨ps, pb, P, lam0, lam0Ws, sbC.betaCandWs, sbC.thetaCandWs,
                  sbC.rCandWs, sbC.curAssignBs, _, fperm% hmNState,
                  hVal, hL0Val, hlamLen, by rw [hcurLC]; exact hpLeStr,
                  by rw [hcurLC]; dsimp only [stride]; unfold l0VsolvMaxP at hPpMax
                     unfold bwenAlign8; omega,
                  hWfC.2.1, hWfC.2.2.1, hWfC.2.2.2.1,
                  fun bC1 tC1 rC1 mP hbC1L htC1L hrC1L hmP => ?_⟩)
            let sbP : L0VsolvBufs :=
              { sbC with betaCandWs := bC1, thetaCandWs := tC1, rCandWs := rC1 }
            have hWfP : L0VsolvBufsWf P.n P.p sbP :=
              ⟨hWfC.1, hbC1L, htC1L, hrC1L, hWfC.2.2.2.2.1,
                hWfC.2.2.2.2.2.1, hWfC.2.2.2.2.2.2⟩
            have hmPFull : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0VsolvStateMem stPtr stN sbP ⋆ R) mP :=
              (dfsFullMem_iff_stateSplit stN hPtL sbP mP).mpr (fperm% hmP)
            have hCurVC : AssignBytesValid P.p curBs := fun q => by
              rw [hcurEq q (by omega)]
              exact hStkVL sp1.toNat (by omega) q
            have hPotN : stN.nodesExplored.toNat - 1 +
                stackPotential (decodeStackSlot P.p stride sbL.stackBs sp1.toNat ::
                  decodeStack P.p stride sbL.stackBs sp1.toNat) ≤ 2 ^ (P.p + 1) - 1 := by
              have hspEq : sp.toNat = sp1.toNat + 1 := by omega
              have hDecEq : decodeStack P.p stride sbL.stackBs sp.toNat =
                  decodeStackSlot P.p stride sbL.stackBs sp1.toNat ::
                    decodeStack P.p stride sbL.stackBs sp1.toNat := by
                rw [hspEq]; rfl
              rw [hNodesN, ← hDecEq]; omega
            have hScrC : ∀ k : Fin P.p, decodeAssign P.p curBs k = .undec →
                decodeStackSlot P.p stride sbL.stackBs sp1.toNat k = .undec :=
              fun k hk => by rw [← hCurEqSlot]; exact hk
            have hLoopBack : DfsLoopBack probPtr lam0Ptr stPtr tol ps pb P lam0 lam0Ws st0 R
                stN.nodesExplored Jt := by
              rintro jN spN stN' sbN' mN' hNodN'
                ⟨hspN, hWfN', hPtN', hStkVN', hDepN', hPotN', hBestN', hBetaN', hInvN', hmN'⟩
              have hNodNat : stN'.nodesExplored.toNat = stL.nodesExplored.toNat + 1 := by
                rw [hNodN', hNodesN]
              exact ihD (maxNodes.toNat - stN'.nodesExplored.toNat)
                (jN, spN, ()) mN' (by omega)
                ⟨hspN, stN', sbN', hWfN', by omega, rfl,
                  hPtN', hStkVN', hDepN', hPotN', hBestN', hBetaN', hInvN', hmN'⟩
            exact dfs_inc_wp (X := X) (flags := flags) (stN := stN)
              (maxNodes := maxNodes) (jVal := j) hSubHi hPrimalL0 hDualL0
              hScreenL0 hLeafCert hVal hL0Val hlamLen hlamVal htolF htolNN rfl
              rfl rfl rfl hspPos hspLe hWfP hPtL rfl rfl
              hCurVC hStkVL hDepthL (by omega) hPotN hScrC hBestF hBetaBestF
              hStkInv hmPFull
              (fun stE sbE mE hWfE hPtE hmE hNoComp =>
                hQ false stE sbE mE hWfE hPtE hmE (fun h => nomatch h)
                  (fun hC => absurd hC hNoComp))
              hLoopBack
      · fsteps_straight; exact hJexit (Or.inr hNodesGe)
    · fsteps_straight
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      exact hJexit (Or.inl (BitVec.eq_of_toNat_eq (by omega)))
  · fsteps_straight
    exact hJt maxNodes.toNat (jInit, 1#64, ()) m1d
      ⟨by simp, st2, sb1, hWf1, Nat.zero_le _, by simp [st2], hPt1, hStkV1, hDepth1,
        by simpa [st2] using hPot1, hBestPHiF, hBeta0F, hInitInv,
        (dfsFullMem_iff_expMem st2 hPt1 sb1 m1d).mpr (by unfold DfsExpMem; exact fperm% hm1d)⟩

/-! ## 7. Main Entry: `bwen_l0_vsolv_dfs_core_wp` -/

public theorem bwen_l0_vsolv_dfs_core_wp (Γ : Env)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    (hPrimalL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec)
    (hDualL0 : Γ.Has "bwen_l0_vsolv_node_dual_lower" bwenL0VsolvNodeDualLowerSpec)
    (hScreenL0 : Γ.Has "bwen_l0_vsolv_screen_node" bwenL0VsolvScreenNodeSpec)
    (hPropose : Γ.Has "bwen_l0_vsolv_node_propose" bwenL0VsolvNodeProposeSpec)
    (hLeafPrimal : Γ.Has "bwen_l0_vsolv_leaf_primal_upper" bwenL0VsolvLeafPrimalUpperSpec)
    (hLeafCert : Γ.Has "bwen_l0_vsolv_leaf_certify" bwenL0VsolvLeafCertifySpec) :
    ∀ xs m Q X, bwenL0VsolvDfsCoreSpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_dfs_core_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, tol, maxNodes, flags, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, st0, sb0, R, hm, hVal, hL0Val, hWf0, hlamLen, hlamVal,
      htolF, htolNN, hQ⟩
  unfold Func.wp bwen_l0_vsolv_dfs_core_body
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  let stride := bwenAlign8 P.p
  have hpLeStr : P.p ≤ stride := by dsimp only [stride]; unfold bwenAlign8; omega
  have hm0 := (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb0 mem).mp hm
  clear hm; unfold DfsExpMem at hm0
  fsteps_straight
  refine wp_ld_i64_eq probPtr (probWords ps) 1 ps.p (fperm% hm0) rfl
    (probWords_lt _ 1 (by decide)) rfl ?_
  fsteps_straight
  refine wp_join_same (ts := [i64])
    (fun (li1, ()) => li1 = if (flags >>> 16#64) = 0#64 then 256#64 else flags >>> 16#64)
    ?_ ?_
  rotate_left 1
  · intro Jli1 hJli1
    fsteps_straight
    have hsh : (flags >>> 16#64) = (flags >>> 16) := rfl
    fguard => h0 hne
    · fsteps_straight; exact hJli1 (256#64, ()) (by dsimp only; rw [hsh, ite_eq_left h0])
    · fsteps_straight
      exact hJli1 (flags >>> 16#64, ()) (by dsimp only; rw [hsh, ite_eq_right hne])
  rintro Jli1 ⟨li1, ⟨⟩⟩ hLi1Eq
  refine wp_join_same (ts := [i64])
    (fun (leafIters, ()) => leafIters.toNat = l0VsolvEffLeafIters flags) ?_ ?_
  rotate_left 1
  · intro Jli hJli
    fsteps_straight
    fguard => hlt hle
    · fsteps_straight
      refine hJli (4294967296#64, ()) ?_
      have hgt : (4294967296#64 : BitVec 64).ult li1 = true := by
        simpa [BitVec.ult] using hlt
      have h := dfs_leaf_iters_eq flags
      dsimp only at h; rw [← hLi1Eq, hgt] at h; simpa using h
    · fsteps_straight
      refine hJli (li1, ()) ?_
      have hng : (4294967296#64 : BitVec 64).ult li1 = false := by
        cases h : (4294967296#64 : BitVec 64).ult li1
        · rfl
        · exfalso; have : 4294967296 < li1.toNat := by simpa [BitVec.ult] using h
          omega
      have h := dfs_leaf_iters_eq flags
      dsimp only at h; rw [← hLi1Eq, hng] at h; simpa using h
  · rintro Jli ⟨leafIters, ⟨⟩⟩ hLeafItersEq
    refine wp_loop_inv (ts := [i64])
      (fun (j, ()) m1 =>
        j.toNat ≤ P.p ∧
        ∃ sb1 : L0VsolvBufs,
          L0VsolvBufsWf P.n P.p sb1 ∧
          (∀ k : Fin P.p, k.val < j.toNat → sb1.betaBestWs.getD k.val 0#64 = 0#64) ∧
          (∀ k : Fin P.p, k.val < j.toNat → sb1.stackBs.getD k.val 0#8 = 0#8) ∧
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0VsolvStateMem stPtr st0 sb1 ⋆ R) m1)
      (fun (j, ()) _ => P.p - j.toNat)
      (fun J1 hJ1 => ?_) (fun J1 (j, ()) m1 hinv1 ih1 => ?_)
    · fsteps_straight
      exact hJ1 (0#64, ()) mem
        ⟨Nat.zero_le _, sb0, hWf0, fun _ h => by simp at h, fun _ h => by simp at h,
          (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb0 mem).mpr hm0⟩
    · rcases hinv1 with ⟨hjLe, sb1, hWf1, hZeroB1, hZero1, hm1P⟩
      have hm1 := (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb1 m1).mp hm1P
      have hm1Cert := (dfsFullMem_iff_certSplit st0 (dfsPtEq_refl st0) sb1 m1).mp hm1P
      clear hm1P; unfold DfsExpMem at hm1
      have hbLen1 : sb1.betaBestWs.length = ps.p.toNat := by have := hWf1.1; omega
      have hstkGeP : ps.p.toNat ≤ sb1.stackBs.length := by
        have := hWf1.2.2.2.2.2.2; have := P.hp.1
        have h2 : 0 < bwenAlign8 P.p := by unfold bwenAlign8; omega
        have h3 : P.p + 2 ≤ (P.p + 2) * bwenAlign8 P.p := Nat.le_mul_of_pos_right _ h2
        omega
      refine wp_blocks_get_here ?_
      fsteps_straight
      fguard => hjLtBv hjGeBv
      · have hjLt : j.toNat < P.p := by omega
        have hj1 := bv64_add1_toNat j (by unfold l0VsolvMaxP at hPpMax; omega)
        fsteps_straight
        refine wp_ld_i64_eq stPtr (stWords st0 st0) 9 st0.pBetaBest (fperm% hm1) rfl
          (stWords_lt _ _ 9 (by decide)) rfl ?_
        fsteps_straight
        refine wp_st_f64 st0.pBetaBest sb1.betaBestWs j.toNat (fperm% hm1)
          (bv64_addr_idx _ _) (by omega) fun m1a hm1a => ?_
        fsteps_straight
        refine wp_ld_i64_eq stPtr (stWords st0 st0) 15 st0.pStackBuf (fperm% hm1a) rfl
          (stWords_lt _ _ 15 (by decide)) rfl ?_
        fsteps_straight
        refine wp_st_i8 st0.pStackBuf sb1.stackBs j.toNat (fperm% hm1a)
          (bv64_addr_i8 _ _) (by omega) fun m1b hm1b => ?_
        fsteps_straight
        refine ih1 (j + 1, ()) m1b (by dsimp only; rw [hj1]; omega) ?_
        let sb1' : L0VsolvBufs :=
          { sb1 with betaBestWs := sb1.betaBestWs.set j.toNat 0#64,
                     stackBs := sb1.stackBs.set j.toNat 0#8 }
        refine ⟨by rw [hj1]; omega, sb1',
          ⟨by simp [sb1', hWf1.1], hWf1.2.1, hWf1.2.2.1, hWf1.2.2.2.1, hWf1.2.2.2.2.1,
            hWf1.2.2.2.2.2.1, by simp [sb1', hWf1.2.2.2.2.2.2]⟩,
          fun k hk => ?_, fun k hk => ?_,
          (dfsFullMem_iff_expMem st0 (dfsPtEq_refl st0) sb1' m1b).mpr
            (by unfold DfsExpMem; dsimp only [sb1']; exact fperm% hm1b)⟩
        · rw [hj1] at hk; dsimp only [sb1']
          by_cases hkj : k.val = j.toNat
          · rw [hkj]
            simp [List.getD_eq_getElem?_getD, show j.toNat < sb1.betaBestWs.length by omega]
          · have hne : j.toNat ≠ k.val := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
            exact hZeroB1 k (by omega)
        · rw [hj1] at hk; dsimp only [sb1']
          by_cases hkj : k.val = j.toNat
          · rw [hkj]
            simp [List.getD_eq_getElem?_getD, show j.toNat < sb1.stackBs.length by omega]
          · have hne : j.toNat ≠ k.val := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
            exact hZero1 k (by omega)
      · have hZeroBAll : ∀ k : Fin P.p, sb1.betaBestWs.getD k.val 0#64 = 0#64 :=
          fun k => hZeroB1 k (by omega)
        have hRootAll : ∀ k : Fin P.p, sb1.stackBs.getD k.val 0#8 = 0#8 :=
          fun k => hZero1 k (by omega)
        fsteps_straight
        refine wp_ld_i64_eq stPtr (stWords st0 st0) 9 st0.pBetaBest (fperm% hm1) rfl
          (stWords_lt _ _ 9 (by decide)) rfl ?_
        fsteps_straight
        refine head_wp_call
          (vs := (probPtr, lam0Ptr, st0.pBetaBest, stPtr, ())) rfl
          (hLeafPrimal (probPtr, lam0Ptr, st0.pBetaBest, stPtr, ()) m1 _ X
            ⟨ps, pb, P, lam0, lam0Ws, sb1.betaBestWs, st0.cert, _, fperm% hm1Cert,
              hVal, hL0Val, hlamLen, hWf1.1, hlamVal,
              fun ok0 cert1 m2 hm2 hok0 hPrimReg => ?_⟩)
        let st1 : BwenL0VsolvStateStruct := { st0 with cert := cert1 }
        have hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0VsolvStateMem stPtr st1 sb1 ⋆ R) m2 :=
          (dfsFullMem_iff_certSplit st1 (dfsPtEq_refl st0) sb1 m2).mpr (fperm% hm2)
        cases ok0
        · refine wp_jnz_f rfl ?_
          have hm2Exp := (dfsFullMem_iff_expMem st1 (dfsPtEq_refl st0) sb1 m2).mp hm2Full
          clear hm1 hm1Cert hm2 hm2Full
          unfold DfsExpMem at hm2Exp
          let st1a : BwenL0VsolvStateStruct := { st1 with bestPHi := ivPInfBits }
          let st1b : BwenL0VsolvStateStruct := { st1a with minDLo := ivNInfBits }
          let st1c : BwenL0VsolvStateStruct := { st1b with maxGapHi := ivPInfBits }
          let st1' : BwenL0VsolvStateStruct := { st1c with nodesExplored := 0#64 }
          fsteps_straight
          refine wp_st_f64_eq stPtr (stWords st0 st1) (stWords st0 st1a) 16 (fperm% hm2Exp) rfl
            (stWords_lt _ _ 16 (by decide)) rfl fun m2a hm2a => ?_
          fsteps_straight
          refine wp_st_f64_eq stPtr (stWords st0 st1a) (stWords st0 st1b) 17 (fperm% hm2a) rfl
            (stWords_lt _ _ 17 (by decide)) rfl fun m2b hm2b => ?_
          fsteps_straight
          refine wp_st_f64_eq stPtr (stWords st0 st1b) (stWords st0 st1c) 18 (fperm% hm2b) rfl
            (stWords_lt _ _ 18 (by decide)) rfl fun m2c hm2c => ?_
          fsteps_straight
          refine wp_st_i64_eq stPtr (stWords st0 st1c) (stWords st0 st1') 19 (fperm% hm2c) rfl
            (stWords_lt _ _ 19 (by decide)) rfl fun m2d hm2d => ?_
          fsteps_straight
          refine hQ false st1' sb1 m2d hWf1 (dfsPtEq_refl st0)
            ((dfsFullMem_iff_expMem st1' (dfsPtEq_refl st0) sb1 m2d).mpr
              (by unfold DfsExpMem; exact fperm% hm2d))
            (fun h => nomatch h) ?_
          intro _ _ hAny
          have hFin0 : ∀ k : Fin P.p, f64IsFinite (sb1.betaBestWs.getD k.val 0#64) = true :=
            fun k => by rw [hZeroBAll k]; exact f64IsFinite_zero
          have hBox0 : P.BoxFeas
              (fun k : Fin P.p => f64ValRat (sb1.betaBestWs.getD k.val 0#64)) :=
            fun k => by
              dsimp only; rw [hZeroBAll k, f64ValRat_zero]
              exact ⟨(hL0Val.2.2.2 k).1, (hL0Val.2.2.2 k).2.1⟩
          rcases hAny with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩ |
            ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, _, hBaseReg, _⟩ |
            ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, _, _, _, M_lam0, _, hBaseReg, _⟩
          · exact (hPrimReg loVal hiVal hlo hhi hcurv Rg M_lam0
              ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩ hFin0 hBox0).1
          · exact (hPrimReg loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hFin0 hBox0).1
          · exact (hPrimReg loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hFin0 hBox0).1
        refine wp_jnz_t rfl ?_
        obtain ⟨hBestPHiF, hBeta0F, hBeta0Box, hBeta0Obj⟩ := hok0 rfl
        have hInitInv : UnifiedL0OpenStackInv P lam0
            (fun q => f64ValRat (sb1.betaBestWs.getD q.val 0#64))
            (f64ValRat st1.cert.P_hi) (f64ValRat tol)
            (decodeStack P.p stride sb1.stackBs 1) := by
          rw [decodeStack_root sb1.stackBs hRootAll]
          exact unifiedL0_stack_init hBeta0Box hBeta0Obj
        have hStkV1 : StackBytesValid P.p stride sb1.stackBs 1 :=
          stackBytesValid_init sb1.stackBs hRootAll
        have hDepth1 : StackDepthInv (decodeStackSlot P.p stride sb1.stackBs) 1 :=
          stackDepthInv_init _ (decodeStackSlot_root sb1.stackBs hRootAll)
        have hPot1 : stackPotential (decodeStack P.p stride sb1.stackBs 1) ≤
            2 ^ (P.p + 1) - 1 := by
          rw [decodeStack_root sb1.stackBs hRootAll, stackPotential_root]; omega
        fsteps_straight
        exact dfs_loop_wp (X := X) (flags := flags) (jInit := j) (st1 := st1)
          hSubHi hPrimalL0 hDualL0 hScreenL0 hPropose
          hLeafCert hVal hL0Val hlamLen hlamVal htolF htolNN rfl rfl rfl hWf1
          (dfsPtEq_refl st0) hStkV1 hDepth1 hPot1 hBestPHiF hBeta0F hInitInv hm2Full
          (fun ok st' sb' m' hWf' hPt' hm' hSound hComp =>
            hQ ok st' sb' m' hWf' hPt' hm' hSound
              (fun hl0 hBud hAny => hComp ⟨hl0, hBud, hLeafItersEq.symm ▸ hAny⟩))

#assert_std3 bwen_l0_vsolv_dfs_core_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.DfsCore
