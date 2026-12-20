/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StepHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.StackBranch
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.MathHelpers

/-!
# `NumOpt.Proofs.L0CardChecker.StackBranchSos1`: WP Proof for `l0c1_step_sos1` (`<= std3`)

Verifies `l0c1_step_sos1` (`OP_SOS1_BRANCH`, `OP_SOS1_SPLIT`, `OP_SOS1_SINGLETON`) using
`StepHelpers.{l0c1_poolInv_sos1_branch, l0c1_poolInv_sos1_split, l0c1_poolInv_sos1_singleton}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackBranchSos1

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Spec Src.L0CardChecker Proofs CheckerHelpers L0CardSpecs
open Specs FrameHelpers MathHelpers StepHelpers StackBranch LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.MathHelpers.Kit (bv_sub1_toNat)
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.FrameHelpers.Kit (bv_pos_of_ne0 n_align8_le
  n_le_align8 n_lt_succ_iff_ne n_lt_succ_ne n_sub1_add1 n_sub1_lt n_sub1_ne n_sub_lt sos1_prod_lt)

/-! ## 1. Pure Helpers, O(1) State/Array Combinators, & Sub-AST Definitions -/

private theorem n_cur2_eq (c r : Nat) : r + c + 2 = c + 2 + r := by
  rw [Nat.add_comm r c, Nat.add_right_comm]

private theorem n_cur2_lt {c r cnt n : Nat} (hr : r < cnt) (hf : c + 2 + cnt ≤ n) :
    r + c + 2 < n := n_cur2_eq c r ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) hf

private theorem bv8_3_add_ne255 (g : Fin 64) : BitVec.ofNat 8 (3 + g.val) ≠ 255#8 := fun h => by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h1
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.isLt 3) (by decide))] at h1
  exact Nat.not_lt_of_ge (Nat.le_of_eq h1.symm)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left g.isLt 3) (by decide))

private theorem opBodyWords_tag3 (n p : Nat) (cws : List (BitVec 64)) (pos : Nat) :
    l0c1OpBodyWords n p cws 3#64 pos = 2 + (cws.getD (pos + 1) 0#64).toNat := by
  simp [l0c1OpBodyWords]

private theorem opBodyWords_tag4 (n p : Nat) (cws : List (BitVec 64)) (pos : Nat) :
    l0c1OpBodyWords n p cws 4#64 pos = 2 + (cws.getD (pos + 1) 0#64).toNat := by
  simp [l0c1OpBodyWords]

private theorem bv64_mul8_ofNat (i : BitVec 64) :
    BitVec.ofNat 64 (8 * i.toNat) = i * 8#64 := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.mul_comm]

private theorem bv64_mul1_ofNat (i : BitVec 64) :
    BitVec.ofNat 64 (1 * i.toNat) = i := by
  rw [Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem loadVal_u64_array64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    loadVal m i64 (a + i * 8#64) = some xs[i.toNat] := by
  rw [← bv64_mul8_ofNat i]; exact loadVal_array64 hi h

private theorem store_u64_array64_bv {a : BitVec 64} {xs : List (BitVec 64)} {i : BitVec 64}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < xs.length) (h : (array64 a xs ⋆ R) m) :
    storeOk m i64 (a + i * 8#64) ∧
      (array64 a (xs.set i.toNat v) ⋆ R) (storeMem m i64 (a + i * 8#64) v) := by
  rw [← bv64_mul8_ofNat i]; exact store_array64 v hi h

private theorem loadVal_i8_array_bv {a : BitVec 64} {xs : List (BitVec 8)} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i.toNat < xs.length)
    (h : (array (t := i8) a xs ⋆ R) m) :
    loadVal m i8 (a + i) = some xs[i.toNat] := by
  have h1 := loadVal_array (t := i8) (by decide) hi h
  rwa [show BitVec.ofNat 64 (i8.bytes * i.toNat) = i from bv64_mul1_ofNat i] at h1

private theorem store_i8_array_bv {a : BitVec 64} {xs : List (BitVec 8)} {i : BitVec 64}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < xs.length) (h : (array (t := i8) a xs ⋆ R) m) :
    storeOk m i8 (a + i) ∧
      (array (t := i8) a (xs.set i.toNat v) ⋆ R) (storeMem m i8 (a + i) v) := by
  have h1 := store_array (t := i8) v (by decide) hi h
  rwa [show BitVec.ofNat 64 (i8.bytes * i.toNat) = i from bv64_mul1_ofNat i] at h1

private theorem l0c1St_len (st : BwenL0C1StateStruct) : (l0c1StList st).length = 39 := rfl

private theorem l0c1St_ld {stPtr : BitVec 64} {st : BwenL0C1StateStruct}
    {R : Mem 64 → Prop} {m : Mem 64} (k : Nat) (hk : k < 39)
    (hm : (BwenL0C1StateMem stPtr st ⋆ R) m) :
    loadVal m i64 (stPtr + BitVec.ofNat 64 (8 * k)) =
      some ((l0c1StList st)[k]'(l0c1St_len st ▸ hk)) := by
  unfold BwenL0C1StateMem at hm; rw [l0c1StList_eq] at hm
  exact loadVal_array64 (i := k) (l0c1St_len st ▸ hk) hm

private theorem l0c1St_st_err {stPtr : BitVec 64} {st : BwenL0C1StateStruct}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BwenL0C1StateMem stPtr st ⋆ R) m) :
    storeOk m i64 (stPtr + 32#64) ∧
      (BwenL0C1StateMem stPtr { st with cert := { st.cert with err_code := v } } ⋆ R)
        (storeMem m i64 (stPtr + 32#64) v) := by
  unfold BwenL0C1StateMem at hm ⊢; rw [l0c1StList_eq] at hm ⊢
  exact store_array64 (i := 4) v (l0c1St_len st ▸ by decide) hm

private theorem l0c1St_st_sp {stPtr : BitVec 64} {st : BwenL0C1StateStruct}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BwenL0C1StateMem stPtr st ⋆ R) m) :
    storeOk m i64 (stPtr + 248#64) ∧
      (BwenL0C1StateMem stPtr { st with sp := v } ⋆ R)
        (storeMem m i64 (stPtr + 248#64) v) := by
  unfold BwenL0C1StateMem at hm ⊢; rw [l0c1StList_eq] at hm ⊢
  exact store_array64 (i := 31) v (l0c1St_len st ▸ by decide) hm

private theorem l0c1St_st_curPos {stPtr : BitVec 64} {st : BwenL0C1StateStruct}
    (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BwenL0C1StateMem stPtr st ⋆ R) m) :
    storeOk m i64 (stPtr + 264#64) ∧
      (BwenL0C1StateMem stPtr { st with curPos := v } ⋆ R)
        (storeMem m i64 (stPtr + 264#64) v) := by
  unfold BwenL0C1StateMem at hm ⊢; rw [l0c1StList_eq] at hm ⊢
  exact store_array64 (i := 33) v (l0c1St_len st ▸ by decide) hm

private theorem wp_sos1_err_ret {Γ : Env} {Q : Post [.bool]} {X : XPost} {m : Mem 64}
    {stPtr : BitVec 64} {st : BwenL0C1StateStruct} {R : Mem 64 → Prop}
    (hm : (BwenL0C1StateMem stPtr st ⋆ R) m)
    (hQ : ∀ m', (BwenL0C1StateMem stPtr { st with cert := { st.cert with err_code := 8#64 } } ⋆
      R) m' → Q (false, ()) m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var stPtr, .imm 32, ())⟩ fun a =>
      .store (t := i64) (.imm 8) (.var a.1) (.ret (.imm false, ()))) m := by
  fsteps_straight
  exact head_wp_store (val := 8#64) (addr := stPtr + 32#64) rfl rfl (l0c1St_st_err 8#64 hm)
    fun m' hm' => head_wp_ret rfl (hQ m' hm')

private def sos1BufsSh (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs) : Mem 64 → Prop :=
  Shield (array64 st0.pPoolPHi sb0.poolPHiWs ⋆ array64 st0.pPoolBeta sb0.poolBetaWs ⋆
    array64 st0.pWork2n sb0.w2nWs ⋆ array64 st0.pColNormHi sb0.colNormHiWs ⋆
    array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
    array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
    array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
    array64 st0.pTmpBeta sb0.tmpBetaWs)

private theorem sos1_unpack_st {stPtr : BitVec 64} {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (L0C1StateMem stPtr st0 sb0 ⋆ R) m) :
    (BwenL0C1StateMem stPtr st0 ⋆
      (array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆
       array64 st0.pStackMm sb0.stackMmWs ⋆ (sos1BufsSh st0 sb0 ⋆ R))) m := by
  unfold L0C1StateMem at hm; unfold sos1BufsSh Shield; exact sep_cast hm (by fperm)

private theorem sos1_pack_st {stPtr : BitVec 64} {st0 st' : BwenL0C1StateStruct}
    {sb0 : L0C1Bufs} {sa' : List (BitVec 8)} {mm' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hPt : L0C1PtEq st' st0)
    (hm' : (BwenL0C1StateMem stPtr st' ⋆
      (array (t := i8) st0.pStackAssign sa' ⋆
       array64 st0.pStackMm mm' ⋆ (sos1BufsSh st0 sb0 ⋆ R))) m') :
    (L0C1StateMem stPtr st' { sb0 with stackAssignBs := sa', stackMmWs := mm' } ⋆ R) m' := by
  unfold L0C1StateMem
  rw [hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2.1, hPt.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  unfold sos1BufsSh Shield at hm'; exact sep_cast hm' (by fperm)

private theorem sos1_mk_wf {n p M maxD : Nat} {sb0 : L0C1Bufs} (hwf : L0C1BufsWf n p M maxD sb0)
    (sa' : List (BitVec 8)) (mm' : List (BitVec 64))
    (hsa : sa'.length = maxD * bwenAlign8 p) (hmm : mm'.length = maxD) :
    L0C1BufsWf n p M maxD { sb0 with stackAssignBs := sa', stackMmWs := mm' } :=
  ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hsa, hmm, hwf.2.2.2.2.2.2.2.1,
   hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.1,
   hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem sep4_to2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D)) m) : (B ⋆ (A ⋆ C ⋆ D)) m := sep_cast h (by fperm)

private theorem sep4_from2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D)) m) : (A ⋆ (B ⋆ C ⋆ D)) m := sep_cast h (by fperm)

private theorem sep4_to3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D)) m) : (C ⋆ (A ⋆ B ⋆ D)) m := sep_cast h (by fperm)

private theorem sep4_from3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D)) m) : (A ⋆ (B ⋆ C ⋆ D)) m := sep_cast h (by fperm)

private theorem sep5_to2 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ E)) m := sep_cast h (by fperm)

private theorem sep5_from2 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ E)) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m := sep_cast h (by fperm)

private theorem sep5_to3 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m := sep_cast h (by fperm)

private theorem sep5_from3 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E)) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m := sep_cast h (by fperm)

private theorem sep5_to4 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m := sep_cast h (by fperm)

private theorem sep5_from4 {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m := sep_cast h (by fperm)

private theorem sos1_stepRo_lift {P R : Mem 64 → Prop} {m : Mem 64}
    {flags compPtr certWPtr : BitVec 64} {compWs certWs : List (BitVec 64)}
    (hm : (P ⋆ R) m) (hRo : L0C1StepRo flags compPtr certWPtr compWs certWs R) :
    (l0c1HasCompDist flags = true → ∀ (j : BitVec 64) (hj : j.toNat < compWs.length),
      loadVal m i64 (compPtr + j * 8#64) = some (compWs[j.toNat]'hj)) ∧
    (∀ (i : BitVec 64) (hi : i.toNat < certWs.length),
      loadVal m i64 (certWPtr + i * 8#64) = some (certWs[i.toNat]'hi)) := by
  obtain ⟨hCompM, ⟨Rw, hRw⟩⟩ := stepRo_lift hm hRo
  refine ⟨fun hcd j hj => ?_, fun i hi => loadVal_u64_array64_bv hi hRw⟩
  obtain ⟨Rc, hRc⟩ := hCompM hcd
  exact loadVal_u64_array64_bv hj hRc

private c0_subexpr! sos1Tag5Sub from l0c1_step_sos1_body at [to_jnz 1, jnzT]

private c0_subexpr! sos1Tag34Sub from l0c1_step_sos1_body at [to_jnz 1, jnzF]

private c0_subexpr! sos1PostCopySub from l0c1_step_sos1_body at
  [to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_loop 1, body 0, to_jnz 1, jnzF, to_group 1]

private c0_subexpr! sos1Tag3Sub from sos1PostCopySub at [entry, to_jnz 1, jnzT]

private c0_subexpr! sos1Tag4Sub from sos1PostCopySub at [entry, to_jnz 1, jnzF]

private c0_subexpr! sos1Tag4JLoopSub from sos1Tag4Sub at
  [to_jnz 1, jnzF, to_loop 1, body 0, to_jnz 1, jnzF]

/-! ## 2. Tag 3 (`OP_SOS1_BRANCH`) & Tag 4 (`OP_SOS1_SPLIT`) Post-Copy Bodies -/

private theorem sos1_tag3_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {Jfin : Cont [i64]}
    {pBV compPtr certWPtr clenW stPtr gBV cntBV c0Ptr c1Ptr jFin : BitVec 64}
    {compDB : Bool}
    {P : UnifiedProb} {lam0 : RVec P.p} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tileLeaves : List (L0C1TileLeaf P.p)}
    {tol : Rat} {extra : RVec P.p → Prop} {R Rbufs RsaRest : Mem 64 → Prop} {m1 : Mem 64}
    {r0Init r1 : List (BitVec 8)}
    (hRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (hp16k : P.p ≤ 16384)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hspPos : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hgLt : gBV.toNat < 64) (hcntPos : 0 < cntBV.toNat) (hcntLeP : cntBV.toNat ≤ P.p)
    (hcntFit : st0.curPos.toNat + 2 + cntBV.toNat ≤ clenW.toNat)
    (hr0L : r0Init.length = bwenAlign8 P.p) (hr1L : r1.length = bwenAlign8 P.p)
    (hr0InitDef : r0Init =
      (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)).raw k)
    (hInv0 : let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        tileLeaves extra)
    (hm1 : (BwenL0C1StateMem stPtr { st0 with curPos := st0.curPos + 2#64 } ⋆
      (array (t := i8) c0Ptr r0Init ⋆ array (t := i8) c1Ptr r1 ⋆
       array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m1)
    (hErrAdj : ∀ (r0 r1 : List (BitVec 8)) (m' : Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p →
      (BwenL0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := st0.curPos + 2#64 } ⋆
        (array (t := i8) c0Ptr r0 ⋆ array (t := i8) c1Ptr r1 ⋆
         array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m' →
      Q (false, ()) m')
    (hDone : ∀ (jv : BitVec 64) (r0S r1S : List (BitVec 8)) (mmFin : List (BitVec 64))
      (m' : Mem 64),
      r0S.length = bwenAlign8 P.p → r1S.length = bwenAlign8 P.p →
      mmFin.length = st0.maxDepth.toNat →
      (BwenL0C1StateMem stPtr { st0 with curPos := st0.curPos + 2#64 } ⋆
        (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
         array64 st0.pStackMm mmFin ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m' →
      (∀ (saFin : List (BitVec 8)),
        (∀ r < st0.maxDepth.toNat, ∀ j < bwenAlign8 P.p,
          saFin.getD (r * bwenAlign8 P.p + j) 0#8 =
            if r = st0.sp.toNat - 1 then r0S.getD j 0#8
            else if r = st0.sp.toNat then r1S.getD j 0#8
            else sb0.stackAssignBs.getD (r * bwenAlign8 P.p + j) 0#8) →
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
          (decodeL0C1Stack P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat + 1))
          tileLeaves extra) →
      Jfin (jv, ()) m') :
    wp Γ Q X (sos1Tag3Sub pBV compPtr certWPtr stPtr compDB gBV cntBV
      (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64) c0Ptr c1Ptr
      (BitVec.ofNat 8 (3 + gBV.toNat)) jFin (Jfin, ())) m1 := by
  unfold sos1Tag3Sub
  let compId : Fin P.p → Nat := fun j =>
    if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
  let ndTop : L0C1Node P.p :=
    decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) :=
    decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  let mtag8 : BitVec 8 := BitVec.ofNat 8 (3 + gF.val)
  have hModG : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  c0_hsplit_nobound
  · exact wp_sos1_err_ret hm1 fun m' hm' => hErrAdj r0Init r1 m' hr0L hr1L hm'
  have hgFree : ((ndTop.mm >>> gF.val) &&& 1#64) = 0#64 := by
    dsimp only [ndTop, decodeL0C1Node, gF]
    simpa [hModG] using hc
  have hNoMtag : ∀ k : Fin P.p, ndTop.raw k ≠ mtag8 := by
    intro k heq
    have hwf := hInv0.2.1 ndTop (List.mem_cons_self ..)
    rcases hwf.1 k with h0 | h1 | h2 | ⟨g', hge, hbt⟩
    · exact (bv8_3_add_ne gF).1 (heq.symm.trans h0)
    · exact (bv8_3_add_ne gF).2.1 (heq.symm.trans h1)
    · exact (bv8_3_add_ne gF).2.2 (heq.symm.trans h2)
    · have hgEq : g' = gF := bv8_3_add_inj (hge.symm.trans heq)
      subst hgEq; rw [hgFree] at hbt; cases hbt
  let st2 : BwenL0C1StateStruct := { st0 with curPos := st0.curPos + 2#64 }
  refine wp_loop_inv (ts := [i64, i64])
    (fun (cid0, rBV, ()) m2 =>
      ∃ r0S r1S : List (BitVec 8),
        (BwenL0C1StateMem stPtr st2 ⋆
          (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
           array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m2 ∧
        r0S.length = bwenAlign8 P.p ∧ r1S.length = bwenAlign8 P.p ∧ rBV.toNat ≤ cntBV.toNat ∧
        (∀ k : Fin P.p, r1S.getD k.val 0#8 = mtag8 → ndTop.raw k = 0#8) ∧
        (∀ k : Fin P.p, r0S.getD k.val 0#8 =
          if r1S.getD k.val 0#8 = mtag8 then 1#8 else ndTop.raw k) ∧
        (∀ k : Fin P.p, r1S.getD k.val 0#8 ≠ mtag8 → r1S.getD k.val 0#8 = ndTop.raw k) ∧
        (rBV.toNat = 0 → ∀ k : Fin P.p, r1S.getD k.val 0#8 ≠ mtag8) ∧
        (l0c1HasCompDist st0.flags = true → 0 < rBV.toNat →
          ∀ k : Fin P.p, r1S.getD k.val 0#8 = mtag8 → compId k = cid0.toNat))
    (fun (_, rBV, ()) _ => cntBV.toNat - rBV.toNat)
    (fun J2 hJ2 => head_wp_jump rfl rfl (hJ2 (0#64, 0#64, ()) m1
      ⟨r0Init, r1, hm1, hr0L, hr1L, Nat.zero_le _,
       fun k h => absurd (hCopyAll k ▸ h) (hNoMtag k),
       fun k => by
         rw [hCopyAll k, ite_eq_right (hNoMtag k), hr0InitDef]
         exact i8_row_take_getD (j := k.val) (Nat.lt_of_lt_of_le k.isLt hStrGeP),
       fun k _ => hCopyAll k, fun _ k => by rw [hCopyAll k]; exact hNoMtag k,
       fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩))
    (fun J2 (cid0, rBV, ()) m2
      ⟨r0S, r1S, hm2, hr0SL, hr1SL, hrLe, hSUnd, hr0Eq, hr1Oth, hr0Empty, hSComp⟩ ih2 => ?_)
  c0_hsplit_nobound
  · have hrLt : rBV.toNat < cntBV.toNat := hc
    have hr1 : (rBV + 1#64).toNat = rBV.toNat + 1 := bv64_add1_toNat rBV
      (Nat.lt_of_le_of_lt hrLt (Nat.lt_of_le_of_lt (Nat.le_trans hcntLeP hp16k) (by decide)))
    have hcurR : (st0.curPos + 2#64 + rBV).toNat = st0.curPos.toNat + 2 + rBV.toNat := by
      rw [BitVec.toNat_add, hcur2]
      have hlt : st0.curPos.toNat + 2 + rBV.toNat < clenW.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrLt _) hcntFit
      exact Nat.mod_eq_of_lt (Nat.lt_trans hlt clenW.isLt)
    have hrFitCw : (st0.curPos + 2#64 + rBV).toNat < certWs.length := by
      rw [hcurR, ← hclenEq]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrLt _) hcntFit
    obtain ⟨hLdComp, hLdCert⟩ := sos1_stepRo_lift
      (P := BwenL0C1StateMem stPtr st2 ⋆ array (t := i8) c0Ptr r0S ⋆
        array (t := i8) c1Ptr r1S ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆ RsaRest ⋆ Rbufs)
      (sep_cast hm2 (by fperm)) hRo
    fsteps_straight
    refine head_wp_load rfl (l0c1St_ld 33 (by decide) hm2) ?_
    fsteps_straight
    refine head_wp_load rfl (hLdCert (st0.curPos + 2#64 + rBV) hrFitCw) ?_
    let idxBV := certWs[(st0.curPos + 2#64 + rBV).toNat]'hrFitCw
    refine wp_join_group (fun _ m' => m' = m2)
      (fun _ _ _ hEq => hEq ▸ wp_sos1_err_ret hm2 fun m' hm' => hErrAdj r0S r1S m' hr0SL hr1SL hm')
      (fun _ hJerr => ?_)
    c0_hsplit_nobound
    · exact head_wp_jump rfl rfl (hJerr () m2 rfl)
    have hidxLt : idxBV.toNat < P.p := by
      have h2 : (st0.curPos + 2#64 + rBV).toNat = (st0.curPos.toNat + 2 + rBV.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_add, hcur2]
      have h1 : ¬(pBV.toNat ≤ idxBV.toNat) := by
        dsimp only [idxBV]
        have h3 : certWs[(st0.curPos + 2#64 + rBV).toNat]'hrFitCw =
            certWs[(st0.curPos.toNat + 2 + rBV.toNat) % 2 ^ 64]'(h2 ▸ hrFitCw) := by
          congr 1
        rwa [h3]
      exact hpEq ▸ Nat.lt_of_not_ge h1
    let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
    have hidxR0 : idxBV.toNat < r0S.length := hr0SL ▸ Nat.lt_of_lt_of_le hidxLt hStrGeP
    have hidxR1 : idxBV.toNat < r1S.length := hr1SL ▸ Nat.lt_of_lt_of_le hidxLt hStrGeP
    fsteps_straight
    refine head_wp_load rfl (loadVal_i8_array_bv hidxR1 (sep5_to3 hm2)) ?_
    c0_hsplit_nobound
    · exact head_wp_jump rfl rfl (hJerr () m2 rfl)
    have hr1Idx0 : r1S.getD idxBV.toNat 0#8 = 0#8 := by
      have h2 := bv8_eq_of_setWidth32_eq (b := 0#8) hc
      rwa [getElem_eq_getD r1S 0#8 hidxR1 rfl] at h2
    have hndIdx0 : ndTop.raw idxF = 0#8 := by
      have hne : r1S.getD idxBV.toNat 0#8 ≠ mtag8 := by
        rw [hr1Idx0]; exact (bv8_3_add_ne gF).1.symm
      rw [← hr1Oth idxF hne]; exact hr1Idx0
    refine wp_join_same_eb (ts := [i64])
      (fun (cidN, ()) =>
        l0c1HasCompDist st0.flags = true →
          compId idxF = cidN.toNat ∧ (0 < rBV.toNat → cidN = cid0))
      (fun Jc hJc => ?_)
      (fun _ (cidN, ()) hCidN => ?_)
    · by_cases hcdB : l0c1HasCompDist st0.flags = true
      · have hcompL' := hcompL hcdB
        have hidxComp : idxBV.toNat < compWs.length := hcompL' ▸ hidxLt
        have hcdBT : compDB = true := hCompD.trans hcdB
        c0_hsplit_nobound
        · refine wp_join_same_eb (ts := [i64])
            (fun (cidN, ()) =>
              l0c1HasCompDist st0.flags = true →
                compId idxF = cidN.toNat ∧ (0 < rBV.toNat → cidN = cid0))
            (fun Jc2 hJc2 => ?_)
            (fun _ (cidN, ()) hCidN => head_wp_jump rfl rfl (hJc (cidN, ()) hCidN))
          c0_hsplit_nobound
          · have hr0 : rBV.toNat = 0 := by rw [hc]; rfl
            fsteps_straight
            refine head_wp_load (addr := compPtr + idxBV * 8#64) rfl
              (hLdComp hcdB idxBV hidxComp) ?_
            refine head_wp_jump rfl rfl (hJc2 (compWs[idxBV.toNat]'hidxComp, ()) fun _ =>
              ⟨?_, fun hpos => absurd (hr0 ▸ hpos) (Nat.not_lt_zero _)⟩)
            dsimp only [compId]; rw [ite_eq_left hcdB, getElem_eq_getD compWs 0#64 hidxComp rfl]
          · fsteps_straight
            refine head_wp_load (addr := compPtr + idxBV * 8#64) rfl
              (hLdComp hcdB idxBV hidxComp) ?_
            c0_hsplit_nobound
            · exact wp_sos1_err_ret hm2 fun m' hm' => hErrAdj r0S r1S m' hr0SL hr1SL hm'
            refine head_wp_jump rfl rfl (hJc2 (cid0, ()) fun _ => ⟨?_, fun _ => rfl⟩)
            dsimp only [compId]; rw [ite_eq_left hcdB]
            have h' := congrArg BitVec.toNat hc
            rwa [getElem_eq_getD compWs 0#64 hidxComp rfl] at h'
        · exact absurd (hcdBT.symm.trans hc) Bool.false_ne_true.symm
      · have hcdBF : compDB = false := hCompD.trans (Bool.eq_false_iff.mpr hcdB)
        c0_hsplit_nobound
        · exact absurd (hcdBF.symm.trans hc) Bool.false_ne_true
        exact head_wp_jump rfl rfl (hJc (cid0, ()) fun hcd => absurd hcd hcdB)
    · fsteps_straight
      refine head_wp_store (val := 1#8) (addr := c0Ptr + idxBV) rfl rfl
        (store_i8_array_bv 1#8 hidxR0 (sep5_to2 hm2)) fun m3 hm3 => ?_
      have hm3' := sep5_from2 hm3
      fsteps_straight
      refine head_wp_store (val := mtag8) (addr := c1Ptr + idxBV) rfl rfl
        (store_i8_array_bv mtag8 hidxR1 (sep5_to3 hm3')) fun m4 hm4 => ?_
      fsteps_straight
      let r0N := r0S.set idxBV.toNat 1#8
      let r1N := r1S.set idxBV.toNat mtag8
      exact ih2 (cidN, rBV + 1#64, ()) m4 (by dsimp only; rw [hr1]; exact n_sub_lt hrLt)
        ⟨r0N, r1N, sep5_from3 hm4, by simp [r0N, hr0SL], by simp [r1N, hr1SL], hr1 ▸ hrLt,
         fun k hk => by
           dsimp only [r1N] at hk; rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hk
           by_cases hki : k.val = idxBV.toNat
           · have hkf : k = idxF := Fin.ext hki; subst hkf; exact hndIdx0
           · simp only [hki, ↓reduceIte] at hk; exact hSUnd k hk,
         fun k => by
           dsimp only [r0N, r1N]
           rw [list_set_getD_eq _ _ _ _ _ hidxR0, list_set_getD_eq _ _ _ _ _ hidxR1]
           by_cases hki : k.val = idxBV.toNat
           · simp [hki]
           · simp only [hki, ↓reduceIte]; exact hr0Eq k,
         fun k hne => by
           dsimp only [r1N] at hne ⊢
           rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hne ⊢
           by_cases hki : k.val = idxBV.toNat
           · simp [hki] at hne
           · simp only [hki, ↓reduceIte] at hne ⊢; exact hr1Oth k hne,
         fun h0 => absurd (hr1 ▸ h0) (Nat.succ_ne_zero _),
         fun hcd _ k hk => by
           dsimp only [r1N] at hk; rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hk
           obtain ⟨hcIdx, hcSame⟩ := hCidN hcd
           by_cases hki : k.val = idxBV.toNat
           · have hkf : k = idxF := Fin.ext hki; subst hkf; exact hcIdx
           · simp only [hki, ↓reduceIte] at hk
             have hrPos : 0 < rBV.toNat :=
               Nat.pos_of_ne_zero fun hr0 => absurd hk (hr0Empty hr0 k)
             rw [hcSame hrPos]; exact hSComp hcd hrPos k hk⟩
  · have hrEq : rBV.toNat = cntBV.toNat := Nat.le_antisymm hrLe (Nat.not_lt.mp hc)
    let mmFin := sb0.stackMmWs.set st0.sp.toNat (ndTop.mm ||| (1#64 <<< gF.val))
    fsteps_straight
    refine head_wp_load rfl (l0c1St_ld 13 (by decide) hm2) ?_
    fsteps_straight
    refine head_wp_load rfl (l0c1St_ld 31 (by decide) hm2) ?_
    fsteps_straight
    refine head_wp_store (val := ndTop.mm ||| (1#64 <<< gF.val))
      (by dsimp only [ndTop, decodeL0C1Node, gF]; rw [hModG]; rfl) rfl
      (store_u64_array64_bv (ndTop.mm ||| (1#64 <<< gF.val)) (hMmL ▸ hspLt) (sep5_to4 hm2))
      fun m3 hm3 => ?_
    refine head_wp_jump rfl rfl (hDone jFin r0S r1S mmFin m3 hr0SL hr1SL (by simp [mmFin, hMmL])
      (sep5_from4 hm3) fun saFin hSaGet => ?_)
    have hStFin : decodeL0C1Stack P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat + 1) =
        decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin st0.sp.toNat ::
        decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat - 1) :: restStack := by
      simp only [decodeL0C1Stack]; congr 1
      rw [n_sub1_add1 hspPos]; simp only [decodeL0C1Stack]; congr 1
      refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun r hr => ?_)
      · rw [hSaGet r (Nat.lt_trans hr (Nat.lt_trans (n_sub1_lt hspPos) hspLt)) j.val
          (Nat.lt_of_lt_of_le j.isLt hStrGeP)]
        simp [Nat.ne_of_lt hr, Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
      · dsimp only [mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
        simp [Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
    rw [hStFin]
    let S : Fin P.p → Bool := fun k => decide (r1S.getD k.val 0#8 = mtag8)
    refine l0c1_poolInv_sos1_branch (g := gF) (S := S) hInv0 hgFree
      (fun k hk => hSUnd k (of_decide_eq_true hk))
      (fun hcd k₁ k₂ h1 h2 => by
        change compId k₁ = compId k₂
        rw [hSComp hcd (hrEq ▸ hcntPos) k₁ (of_decide_eq_true h1),
          hSComp hcd (hrEq ▸ hcntPos) k₂ (of_decide_eq_true h2)])
      (by
        dsimp only [decodeL0C1Node, mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
        simp [n_sub1_ne hspPos])
      (by
        dsimp only [decodeL0C1Node, mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
        simp only [↓reduceIte]; rfl)
      (fun k => by
        dsimp only [decodeL0C1Node, S]
        rw [hSaGet (st0.sp.toNat - 1) (Nat.lt_trans (n_sub1_lt hspPos) hspLt) k.val
          (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
        simp only [↓reduceIte, decide_eq_true_eq]; exact hr0Eq k)
      (fun k => by
        dsimp only [decodeL0C1Node, S]
        rw [hSaGet st0.sp.toNat hspLt k.val (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
        simp only [(n_sub1_ne hspPos).symm, ↓reduceIte, decide_eq_true_eq]
        by_cases hm : r1S.getD k.val 0#8 = mtag8
        · rw [ite_eq_left hm, hm]
        · rw [ite_eq_right hm]; exact hr1Oth k hm)

private theorem sos1_tag4_jloop_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {Jfin : Cont [i64]}
    {pBV stPtr gBV c0Ptr c1Ptr : BitVec 64} {compDB : Bool}
    {P : UnifiedProb} {lam0 : RVec P.p} {compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tileLeaves : List (L0C1TileLeaf P.p)}
    {tol : Rat} {extra : RVec P.p → Prop} {R Rbufs RsaRest : Mem 64 → Prop} {m2 : Mem 64}
    {r0S r1S : List (BitVec 8)}
    (hpEq : pBV.toNat = P.p) (hp16k : P.p ≤ 16384)
    (hStrGeP : P.p ≤ bwenAlign8 P.p) (hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hspPos : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hCompD : compDB = l0c1HasCompDist st0.flags) (hgLt : gBV.toNat < 64)
    (hgAct : (((decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
      (st0.sp.toNat - 1)).mm >>> gBV.toNat) &&& 1#64) = 1#64)
    (hr0SL : r0S.length = bwenAlign8 P.p) (hr1SL : r1S.length = bwenAlign8 P.p)
    (hSInG : ∀ k : Fin P.p, r1S.getD k.val 0#8 = 255#8 →
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)).raw k = BitVec.ofNat 8 (3 + gBV.toNat))
    (hr0Eq : ∀ k : Fin P.p, r0S.getD k.val 0#8 =
      if r1S.getD k.val 0#8 = 255#8 then 1#8
      else (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)).raw k)
    (hr1Oth : ∀ k : Fin P.p, r1S.getD k.val 0#8 ≠ 255#8 → r1S.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)).raw k)
    (hInv0 : let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        tileLeaves extra)
    (hm2 : (BwenL0C1StateMem stPtr { st0 with curPos := st0.curPos + 2#64 } ⋆
      (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
       array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m2)
    (hDone : ∀ (jv : BitVec 64) (r0S r1F : List (BitVec 8)) (mmFin : List (BitVec 64))
      (m' : Mem 64),
      r0S.length = bwenAlign8 P.p → r1F.length = bwenAlign8 P.p →
      mmFin.length = st0.maxDepth.toNat →
      (BwenL0C1StateMem stPtr { st0 with curPos := st0.curPos + 2#64 } ⋆
        (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1F ⋆
         array64 st0.pStackMm mmFin ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m' →
      (∀ (saFin : List (BitVec 8)),
        (∀ r < st0.maxDepth.toNat, ∀ j < bwenAlign8 P.p,
          saFin.getD (r * bwenAlign8 P.p + j) 0#8 =
            if r = st0.sp.toNat - 1 then r0S.getD j 0#8
            else if r = st0.sp.toNat then r1F.getD j 0#8
            else sb0.stackAssignBs.getD (r * bwenAlign8 P.p + j) 0#8) →
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
          (decodeL0C1Stack P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat + 1))
          tileLeaves extra) →
      Jfin (jv, ()) m') :
    wp Γ Q X (sos1Tag4JLoopSub pBV stPtr compDB
      (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64) c1Ptr
      (BitVec.ofNat 8 (3 + gBV.toNat)) (Jfin, ())) m2 := by
  unfold sos1Tag4JLoopSub
  let ndTop : L0C1Node P.p :=
    decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) :=
    decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  let mtag8 : BitVec 8 := BitVec.ofNat 8 (3 + gF.val)
  have hmtagNe255 : mtag8 ≠ 255#8 := bv8_3_add_ne255 gF
  let st2 : BwenL0C1StateStruct := { st0 with curPos := st0.curPos + 2#64 }
  let S : Fin P.p → Bool := fun k => decide (r1S.getD k.val 0#8 = 255#8)
  let repl8 : BitVec 8 := if l0c1HasCompDist st0.flags then 1#8 else 0#8
  refine wp_join_same_eb (ts := [i32]) (fun (repl32, ()) => BitVec.setWidth 8 repl32 = repl8)
    (fun Jr hJr => by
      c0_hsplit_nobound
      · fsteps_straight
        exact hJr (1#32, ()) (by
          have hT : l0c1HasCompDist st0.flags = true := hCompD.symm.trans hc
          dsimp only [repl8]; rw [ite_eq_left hT]; rfl)
      · fsteps_straight
        exact hJr (0#32, ()) (by
          have hF : l0c1HasCompDist st0.flags = false := hCompD.symm.trans hc
          dsimp only [repl8]; rw [ite_eq_right (by rw [hF]; decide)]; rfl))
    (fun _ (repl32, ()) hReplEq => ?_)
  fsteps_straight
  rw [hReplEq]
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) m3 =>
      ∃ r1F : List (BitVec 8),
        (BwenL0C1StateMem stPtr st2 ⋆
          (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1F ⋆
           array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m3 ∧
        r1F.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
        ∀ k : Fin P.p, r1F.getD k.val 0#8 =
          if k.val < jBV.toNat then
            if S k then mtag8 else if ndTop.raw k = mtag8 then repl8 else ndTop.raw k
          else r1S.getD k.val 0#8)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J3 hJ3 => head_wp_jump rfl rfl (hJ3 (0#64, ()) m2
      ⟨r1S, hm2, hr1SL, Nat.zero_le _, fun _ => by simp⟩))
    (fun J3 (jBV, ()) m3 ⟨r1F, hm3, hr1FL, hjLe3, hr1FEq⟩ ih3 => ?_)
  c0_hsplit_nobound
  · have hjLt3 : jBV.toNat < P.p := hpEq ▸ hc
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 := bv64_add1_toNat jBV
      (Nat.lt_of_le_of_lt hjLt3 (Nat.lt_of_le_of_lt hp16k (by decide)))
    let jF3 : Fin P.p := ⟨jBV.toNat, hjLt3⟩
    have hjR1F : jBV.toNat < r1F.length := hr1FL ▸ Nat.lt_of_lt_of_le hjLt3 hStrGeP
    have hr1FJ : r1F.getD jBV.toNat 0#8 = r1S.getD jBV.toNat 0#8 := by
      have h := hr1FEq jF3; simp only [jF3, Nat.lt_irrefl, ↓reduceIte] at h; exact h
    refine wp_join_group (fun _ m4 => ∃ r1N : List (BitVec 8),
        (BwenL0C1StateMem stPtr st2 ⋆
          (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1N ⋆
           array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m4 ∧
        r1N.length = bwenAlign8 P.p ∧
        ∀ k : Fin P.p, r1N.getD k.val 0#8 =
          if k.val < jBV.toNat + 1 then
            if S k then mtag8 else if ndTop.raw k = mtag8 then repl8 else ndTop.raw k
          else r1S.getD k.val 0#8)
      (fun _ _ m4 ⟨r1N, hm4, hr1NL, hr1NEq⟩ => by
        fsteps_straight
        exact ih3 (jBV + 1#64, ()) m4 (by dsimp only; rw [hj1]; exact n_sub_lt hjLt3)
          ⟨r1N, hm4, hr1NL, hj1 ▸ hjLt3, fun k => by rw [hj1]; exact hr1NEq k⟩)
      (fun _ hJstep => ?_)
    fsteps_straight
    refine head_wp_load rfl (loadVal_i8_array_bv hjR1F (sep5_to3 hm3)) ?_
    c0_hsplit_nobound
    · have hEqM : r1S.getD jBV.toNat 0#8 = mtag8 := by
        have h2 := bv8_eq_of_setWidth32_eq hc
        rwa [getElem_eq_getD r1F 0#8 hjR1F rfl, hr1FJ] at h2
      have hNotS : S jF3 = false := by dsimp only [S]; rw [hEqM]; exact decide_eq_false hmtagNe255
      have hRawM : ndTop.raw jF3 = mtag8 := by
        rw [← hr1Oth jF3 (by rw [hEqM]; exact hmtagNe255)]; exact hEqM
      fsteps_straight
      refine head_wp_store (val := repl8) (addr := c1Ptr + jBV) rfl rfl
        (store_i8_array_bv repl8 hjR1F (sep5_to3 hm3)) fun m4 hm4 => ?_
      refine head_wp_jump rfl rfl (hJstep () m4 ⟨r1F.set jBV.toNat repl8, sep5_from3 hm4,
        by simp [hr1FL], fun k => by
          rw [list_set_getD_eq _ _ _ _ _ hjR1F]
          by_cases hkj : k.val = jBV.toNat
          · have hkf : k = jF3 := Fin.ext hkj; subst hkf; rw [hkj]; simp [hNotS, hRawM]
          · simp only [hkj, ↓reduceIte, hr1FEq k, n_lt_succ_iff_ne hkj]⟩)
    · have hNeM : r1S.getD jBV.toNat 0#8 ≠ mtag8 := by
        have h2 := bv8_ne_of_setWidth32_ne hc
        rwa [getElem_eq_getD r1F 0#8 hjR1F rfl, hr1FJ] at h2
      refine wp_join_group (fun _ m4 => ∃ r1N : List (BitVec 8),
          (BwenL0C1StateMem stPtr st2 ⋆
            (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1N ⋆
             array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m4 ∧
          r1N.length = bwenAlign8 P.p ∧
          ∀ k : Fin P.p, r1N.getD k.val 0#8 =
            if k.val < jBV.toNat + 1 then
              if S k then mtag8 else if ndTop.raw k = mtag8 then repl8 else ndTop.raw k
            else r1S.getD k.val 0#8)
        (fun _ _ m4 h => head_wp_jump rfl rfl (hJstep () m4 h))
        (fun _ hJ2 => ?_)
      fsteps_straight
      refine head_wp_load (addr := c1Ptr + jBV) rfl (loadVal_i8_array_bv hjR1F (sep5_to3 hm3)) ?_
      c0_hsplit_nobound
      · have hEq255 : r1S.getD jBV.toNat 0#8 = 255#8 := by
          have h2 := bv8_eq_of_setWidth32_eq (b := 255#8) hc
          rwa [getElem_eq_getD r1F 0#8 hjR1F rfl, hr1FJ] at h2
        have hIsS : S jF3 = true := by dsimp only [S]; exact decide_eq_true hEq255
        fsteps_straight
        refine head_wp_store (val := mtag8) (addr := c1Ptr + jBV) rfl rfl
          (store_i8_array_bv mtag8 hjR1F (sep5_to3 hm3)) fun m4 hm4 => ?_
        refine head_wp_jump rfl rfl (hJ2 () m4 ⟨r1F.set jBV.toNat mtag8, sep5_from3 hm4,
          by simp [hr1FL], fun k => by
            rw [list_set_getD_eq _ _ _ _ _ hjR1F]
            by_cases hkj : k.val = jBV.toNat
            · have hkf : k = jF3 := Fin.ext hkj; subst hkf; rw [hkj]; simp [hIsS]
            · simp only [hkj, ↓reduceIte, hr1FEq k, n_lt_succ_iff_ne hkj]⟩)
      · have hNe255 : r1S.getD jBV.toNat 0#8 ≠ 255#8 := by
          have h2 := bv8_ne_of_setWidth32_ne (b := 255#8) hc
          rwa [getElem_eq_getD r1F 0#8 hjR1F rfl, hr1FJ] at h2
        have hNotS : S jF3 = false := by dsimp only [S]; exact decide_eq_false hNe255
        have hRawEq : ndTop.raw jF3 = r1S.getD jBV.toNat 0#8 := (hr1Oth jF3 hNe255).symm
        exact head_wp_jump rfl rfl (hJ2 () m3 ⟨r1F, hm3, hr1FL, fun k => by
          rw [hr1FEq k]
          by_cases hkj : k.val = jBV.toNat
          · have hkf : k = jF3 := Fin.ext hkj; subst hkf
            rw [hkj]; simp only [Nat.lt_irrefl, Nat.lt_succ_self, hNotS, hRawEq,
              hNeM, Bool.false_eq_true, ↓reduceIte]
          · simp [n_lt_succ_iff_ne hkj]⟩)
  · have hjDone : P.p ≤ jBV.toNat := hpEq ▸ Nat.not_lt.mp hc
    let mmFin := sb0.stackMmWs.set st0.sp.toNat ndTop.mm
    fsteps_straight
    refine head_wp_load rfl (l0c1St_ld 13 (by decide) hm3) ?_
    fsteps_straight
    refine head_wp_load rfl (l0c1St_ld 31 (by decide) hm3) ?_
    fsteps_straight
    refine head_wp_store (val := ndTop.mm) rfl rfl
      (store_u64_array64_bv ndTop.mm (hMmL ▸ hspLt) (sep5_to4 hm3)) fun m4 hm4 => ?_
    refine head_wp_jump rfl rfl (hDone jBV r0S r1F mmFin m4 hr0SL hr1FL (by simp [mmFin, hMmL])
      (sep5_from4 hm4) fun saFin hSaGet => ?_)
    have hStFin : decodeL0C1Stack P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat + 1) =
        decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin st0.sp.toNat ::
        decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat - 1) :: restStack := by
      simp only [decodeL0C1Stack]; congr 1
      rw [n_sub1_add1 hspPos]; simp only [decodeL0C1Stack]; congr 1
      refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun r hr => ?_)
      · rw [hSaGet r (Nat.lt_trans hr (Nat.lt_trans (n_sub1_lt hspPos) hspLt)) j.val
          (Nat.lt_of_lt_of_le j.isLt hStrGeP)]
        simp [Nat.ne_of_lt hr, Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
      · dsimp only [mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]
        simp [Nat.ne_of_lt (Nat.lt_trans hr (n_sub1_lt hspPos))]
    rw [hStFin]
    refine l0c1_poolInv_sos1_split (g := gF) (S := S) hInv0 hgAct
      (fun k hk => hSInG k (of_decide_eq_true hk))
      (by
        dsimp only [decodeL0C1Node, mmFin]
        rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]; simp [n_sub1_ne hspPos])
      (by
        dsimp only [decodeL0C1Node, mmFin]
        rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspLt)]; simp only [↓reduceIte]; rfl)
      (fun k => by
        dsimp only [decodeL0C1Node, S]
        rw [hSaGet (st0.sp.toNat - 1) (Nat.lt_trans (n_sub1_lt hspPos) hspLt) k.val
          (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
        simp only [↓reduceIte, decide_eq_true_eq]; exact hr0Eq k)
      (fun k => by
        dsimp only [decodeL0C1Node]
        rw [hSaGet st0.sp.toNat hspLt k.val (Nat.lt_of_lt_of_le k.isLt hStrGeP)]
        simp only [(n_sub1_ne hspPos).symm, ↓reduceIte]
        rw [hr1FEq k]; simp only [Nat.lt_of_lt_of_le k.isLt hjDone, ↓reduceIte]; rfl)

private theorem sos1_tag4_body_wp {Γ : Env} {Q : Post [.bool]} {X : XPost} {Jfin : Cont [i64]}
    {pBV compPtr certWPtr clenW stPtr gBV cntBV c0Ptr c1Ptr : BitVec 64}
    {compDB : Bool}
    {P : UnifiedProb} {lam0 : RVec P.p} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tileLeaves : List (L0C1TileLeaf P.p)}
    {tol : Rat} {extra : RVec P.p → Prop} {R Rbufs RsaRest : Mem 64 → Prop} {m1 : Mem 64}
    {r0Init r1 : List (BitVec 8)}
    (hRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (hp16k : P.p ≤ 16384)
    (hclenEq : clenW.toNat = certWs.length)
    (hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2)
    (hStrGeP : P.p ≤ bwenAlign8 P.p)
    (hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat)
    (hspPos : 0 < st0.sp.toNat) (hspLt : st0.sp.toNat < st0.maxDepth.toNat)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hgLt : gBV.toNat < 64) (hcntLeP : cntBV.toNat ≤ P.p)
    (hcntFit : st0.curPos.toNat + 2 + cntBV.toNat ≤ clenW.toNat)
    (hr0L : r0Init.length = bwenAlign8 P.p) (hr1L : r1.length = bwenAlign8 P.p)
    (hr0InitDef : r0Init =
      (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p))
    (hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 =
      (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs
        (st0.sp.toNat - 1)).raw k)
    (hInv0 : let compId : Fin P.p → Nat := fun j =>
        if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1) ::
          decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        tileLeaves extra)
    (hm1 : (BwenL0C1StateMem stPtr { st0 with curPos := st0.curPos + 2#64 } ⋆
      (array (t := i8) c0Ptr r0Init ⋆ array (t := i8) c1Ptr r1 ⋆
       array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m1)
    (hErrAdj : ∀ (r0 r1 : List (BitVec 8)) (m' : Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p →
      (BwenL0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := st0.curPos + 2#64 } ⋆
        (array (t := i8) c0Ptr r0 ⋆ array (t := i8) c1Ptr r1 ⋆
         array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m' →
      Q (false, ()) m')
    (hDone : ∀ (jv : BitVec 64) (r0S r1F : List (BitVec 8)) (mmFin : List (BitVec 64))
      (m' : Mem 64),
      r0S.length = bwenAlign8 P.p → r1F.length = bwenAlign8 P.p →
      mmFin.length = st0.maxDepth.toNat →
      (BwenL0C1StateMem stPtr { st0 with curPos := st0.curPos + 2#64 } ⋆
        (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1F ⋆
         array64 st0.pStackMm mmFin ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m' →
      (∀ (saFin : List (BitVec 8)),
        (∀ r < st0.maxDepth.toNat, ∀ j < bwenAlign8 P.p,
          saFin.getD (r * bwenAlign8 P.p + j) 0#8 =
            if r = st0.sp.toNat - 1 then r0S.getD j 0#8
            else if r = st0.sp.toNat then r1F.getD j 0#8
            else sb0.stackAssignBs.getD (r * bwenAlign8 P.p + j) 0#8) →
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
          (decodeL0C1Stack P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat + 1))
          tileLeaves extra) →
      Jfin (jv, ()) m') :
    wp Γ Q X (sos1Tag4Sub pBV certWPtr stPtr compDB gBV cntBV
      (sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64) c0Ptr c1Ptr
      (BitVec.ofNat 8 (3 + gBV.toNat)) (Jfin, ())) m1 := by
  unfold sos1Tag4Sub
  let ndTop : L0C1Node P.p :=
    decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  let mtag8 : BitVec 8 := BitVec.ofNat 8 (3 + gF.val)
  have hModG : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  have hNo255 : ∀ k : Fin P.p, ndTop.raw k ≠ 255#8 := by
    intro k heq
    have hwf := hInv0.2.1 ndTop (List.mem_cons_self ..)
    rcases hwf.1 k with h0 | h1 | h2 | ⟨g', hge, _⟩
    · exact absurd (heq.symm.trans h0) (by decide)
    · exact absurd (heq.symm.trans h1) (by decide)
    · exact absurd (heq.symm.trans h2) (by decide)
    · exact bv8_3_add_ne255 g' (hge.symm.trans heq)
  c0_hsplit_nobound
  · exact wp_sos1_err_ret hm1 fun m' hm' => hErrAdj r0Init r1 m' hr0L hr1L hm'
  have hgAct : ((ndTop.mm >>> gF.val) &&& 1#64) = 1#64 := by
    have hne : ((ndTop.mm >>> gF.val) &&& 1#64) ≠ 0#64 := by
      dsimp only [ndTop, decodeL0C1Node, gF]; simpa [hModG] using hc
    exact bit_test_ne_zero_iff'.mp hne
  let st2 : BwenL0C1StateStruct := { st0 with curPos := st0.curPos + 2#64 }
  refine wp_loop_inv (ts := [i64])
    (fun (rBV, ()) m2 =>
      ∃ r0S r1S : List (BitVec 8),
        (BwenL0C1StateMem stPtr st2 ⋆
          (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1S ⋆
           array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m2 ∧
        r0S.length = bwenAlign8 P.p ∧ r1S.length = bwenAlign8 P.p ∧ rBV.toNat ≤ cntBV.toNat ∧
        (∀ k : Fin P.p, r1S.getD k.val 0#8 = 255#8 → ndTop.raw k = mtag8) ∧
        (∀ k : Fin P.p, r0S.getD k.val 0#8 =
          if r1S.getD k.val 0#8 = 255#8 then 1#8 else ndTop.raw k) ∧
        (∀ k : Fin P.p, r1S.getD k.val 0#8 ≠ 255#8 → r1S.getD k.val 0#8 = ndTop.raw k))
    (fun (rBV, ()) _ => cntBV.toNat - rBV.toNat)
    (fun J2 hJ2 => head_wp_jump rfl rfl (hJ2 (0#64, ()) m1
      ⟨r0Init, r1, hm1, hr0L, hr1L, Nat.zero_le _,
       fun k h => absurd (hCopyAll k ▸ h) (hNo255 k),
       fun k => by
         rw [hCopyAll k, ite_eq_right (hNo255 k), hr0InitDef]
         exact i8_row_take_getD (j := k.val) (Nat.lt_of_lt_of_le k.isLt hStrGeP),
       fun k _ => hCopyAll k⟩))
    (fun J2 (rBV, ()) m2 ⟨r0S, r1S, hm2, hr0SL, hr1SL, hrLe, hSInG, hr0Eq, hr1Oth⟩ ih2 => ?_)
  c0_hsplit_nobound
  · have hrLt : rBV.toNat < cntBV.toNat := hc
    have hr1 : (rBV + 1#64).toNat = rBV.toNat + 1 := bv64_add1_toNat rBV
      (Nat.lt_of_le_of_lt hrLt (Nat.lt_of_le_of_lt (Nat.le_trans hcntLeP hp16k) (by decide)))
    have hcurR : (st0.curPos + 2#64 + rBV).toNat = st0.curPos.toNat + 2 + rBV.toNat := by
      rw [BitVec.toNat_add, hcur2]
      have hlt : st0.curPos.toNat + 2 + rBV.toNat < clenW.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrLt _) hcntFit
      exact Nat.mod_eq_of_lt (Nat.lt_trans hlt clenW.isLt)
    have hrFitCw : (st0.curPos + 2#64 + rBV).toNat < certWs.length := by
      rw [hcurR, ← hclenEq]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrLt _) hcntFit
    have hLdCert := (sos1_stepRo_lift
      (P := BwenL0C1StateMem stPtr st2 ⋆ array (t := i8) c0Ptr r0S ⋆
        array (t := i8) c1Ptr r1S ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆ RsaRest ⋆ Rbufs)
      (sep_cast hm2 (by fperm)) hRo).2
    fsteps_straight
    refine head_wp_load rfl (l0c1St_ld 33 (by decide) hm2) ?_
    fsteps_straight
    refine head_wp_load rfl (hLdCert (st0.curPos + 2#64 + rBV) hrFitCw) ?_
    let idxBV := certWs[(st0.curPos + 2#64 + rBV).toNat]'hrFitCw
    refine wp_join_group (fun _ m' => m' = m2)
      (fun _ _ _ hEq => hEq ▸ wp_sos1_err_ret hm2 fun m' hm' => hErrAdj r0S r1S m' hr0SL hr1SL hm')
      (fun _ hJerr => ?_)
    c0_hsplit_nobound
    · exact head_wp_jump rfl rfl (hJerr () m2 rfl)
    have hidxLt : idxBV.toNat < P.p := by
      have h2 : (st0.curPos + 2#64 + rBV).toNat = (st0.curPos.toNat + 2 + rBV.toNat) % 2 ^ 64 := by
        rw [BitVec.toNat_add, hcur2]
      have h1 : ¬(pBV.toNat ≤ idxBV.toNat) := by
        dsimp only [idxBV]
        have h3 : certWs[(st0.curPos + 2#64 + rBV).toNat]'hrFitCw =
            certWs[(st0.curPos.toNat + 2 + rBV.toNat) % 2 ^ 64]'(h2 ▸ hrFitCw) := by
          congr 1
        rwa [h3]
      exact hpEq ▸ Nat.lt_of_not_ge h1
    let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
    have hidxR0 : idxBV.toNat < r0S.length := hr0SL ▸ Nat.lt_of_lt_of_le hidxLt hStrGeP
    have hidxR1 : idxBV.toNat < r1S.length := hr1SL ▸ Nat.lt_of_lt_of_le hidxLt hStrGeP
    fsteps_straight
    refine head_wp_load rfl (loadVal_i8_array_bv hidxR0 (sep5_to2 hm2)) ?_
    c0_hsplit_nobound
    · exact head_wp_jump rfl rfl (hJerr () m2 rfl)
    have hr0IdxM : r0S.getD idxBV.toNat 0#8 = mtag8 := by
      have h2 := bv8_eq_of_setWidth32_eq hc
      rwa [getElem_eq_getD r0S 0#8 hidxR0 rfl] at h2
    have hndIdxM : ndTop.raw idxF = mtag8 := by
      have h0 := hr0Eq idxF; rw [hr0IdxM] at h0
      by_cases h255 : r1S.getD idxBV.toNat 0#8 = 255#8
      · exact hSInG idxF h255
      · rw [ite_eq_right h255] at h0; exact h0.symm
    fsteps_straight
    refine head_wp_store (val := 1#8) (addr := c0Ptr + idxBV) rfl rfl
      (store_i8_array_bv 1#8 hidxR0 (sep5_to2 hm2)) fun m3 hm3 => ?_
    have hm3' := sep5_from2 hm3
    fsteps_straight
    refine head_wp_store (val := 255#8) (addr := c1Ptr + idxBV) rfl rfl
      (store_i8_array_bv 255#8 hidxR1 (sep5_to3 hm3')) fun m4 hm4 => ?_
    fsteps_straight
    let r0N := r0S.set idxBV.toNat 1#8
    let r1N := r1S.set idxBV.toNat 255#8
    exact ih2 (rBV + 1#64, ()) m4 (by dsimp only; rw [hr1]; exact n_sub_lt hrLt)
      ⟨r0N, r1N, sep5_from3 hm4, by simp [r0N, hr0SL], by simp [r1N, hr1SL], hr1 ▸ hrLt,
       fun k hk => by
         dsimp only [r1N] at hk; rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hk
         by_cases hki : k.val = idxBV.toNat
         · have hkf : k = idxF := Fin.ext hki; subst hkf; exact hndIdxM
         · simp only [hki, ↓reduceIte] at hk; exact hSInG k hk,
       fun k => by
         dsimp only [r0N, r1N]
         rw [list_set_getD_eq _ _ _ _ _ hidxR0, list_set_getD_eq _ _ _ _ _ hidxR1]
         by_cases hki : k.val = idxBV.toNat
         · simp [hki]
         · simp only [hki, ↓reduceIte]; exact hr0Eq k,
       fun k hne => by
         dsimp only [r1N] at hne ⊢; rw [list_set_getD_eq _ _ _ _ _ hidxR1] at hne ⊢
         by_cases hki : k.val = idxBV.toNat
         · simp [hki] at hne
         · simp only [hki, ↓reduceIte] at hne ⊢; exact hr1Oth k hne⟩
  · exact sos1_tag4_jloop_wp hpEq hp16k hStrGeP hMmL hspPos hspLt hCompD hgLt hgAct hr0SL hr1SL
      hSInG hr0Eq hr1Oth hInv0 hm2 hDone

/-! ## 3. Shared Tag 3/4 Prologue + Copy Loop, Tag 5, & Public Entrypoint -/

private theorem l0c1_step_sos1_tag34_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr clenW tag stPtr : BitVec 64} {mem : Mem 64}
    {P : UnifiedProb} {lam0 : RVec P.p} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tileLeaves : List (L0C1TileLeaf P.p)}
    {tol : Rat} {extra : RVec P.p → Prop} {R : Mem 64 → Prop}
    (hm : (L0C1StateMem stPtr st0 sb0 ⋆ R) mem)
    (hRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hTag34 : tag = 3#64 ∨ tag = 4#64)
    (hpEq : pBV.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hcurLe : st0.curPos.toNat ≤ clenW.toNat)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hInv0 : let compId : Fin P.p → Nat := fun k =>
        if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat)
        tileLeaves extra)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs tag st0.curPos.toNat ∧
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)
          tileLeaves extra) →
      Q (ok, ()) m') :
    wp Γ Q X (sos1Tag34Sub pBV compPtr certWPtr clenW tag stPtr
      ((st0.flags &&& 2#64) != 0#64) st0.stride) mem := by
  unfold sos1Tag34Sub
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := sos1_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  let Rbufs := sos1BufsSh st0 sb0
  have hmU := sos1_unpack_st hm
  have hMkWf := sos1_mk_wf hsbWf
  have hErrRet : ∀ (curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64))
      (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (BwenL0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curPos' } ⋆
        (array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ (Rbufs ⋆ R))) m' →
      Q (false, ()) m' := fun curPos' sa' mm' m' hsaL hmmL hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curPos' }
      { sb0 with stackAssignBs := sa', stackMmWs := mm' } m'
      hPtSelf rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sa' mm' hsaL hmmL)
      (sos1_pack_st hPtSelf hm') (fun h => nomatch h)
  refine wp_join_group (fun _ m' => m' = mem)
    (fun _ _ _ hEq => hEq ▸ wp_sos1_err_ret hmU fun m' hm' =>
      hErrRet st0.curPos sb0.stackAssignBs sb0.stackMmWs m' hSaL hMmL hm')
    (fun _ hJe1 => ?_)
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 31 (by decide) hmU) ?_
  c0_hsplit_nobound
  · exact head_wp_jump rfl rfl (hJe1 () mem rfl)
  have hspPos : 0 < st0.sp.toNat := bv_pos_of_ne0 hc
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 31 (by decide) hmU) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 26 (by decide) hmU) ?_
  c0_hsplit_nobound
  · exact head_wp_jump rfl rfl (hJe1 () mem rfl)
  have hspLt : st0.sp.toNat < st0.maxDepth.toNat := Nat.lt_of_not_ge hc
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hmU) ?_
  c0_hsplit_nobound
  · exact head_wp_jump rfl rfl (hJe1 () mem rfl)
  have hcur2NoOv : st0.curPos.toNat + 2 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt (hclenEq ▸ hcurLe) hclen58) 2)
      (by decide)
  have hcur2Le : st0.curPos.toNat + 2 ≤ certWs.length := by
    have h1 : (st0.curPos.toNat + 2) % 2 ^ 64 ≤ clenW.toNat := Nat.not_lt.mp hc
    rw [Nat.mod_eq_of_lt hcur2NoOv] at h1; exact hclenEq ▸ h1
  have hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hcur2Le hclen58) (by decide))
  have hsp1 : (st0.sp + 1#64).toNat = st0.sp.toNat + 1 :=
    bv64_add1_toNat st0.sp (Nat.lt_of_le_of_lt (Nat.le_trans hspLt hmdLe)
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hp16k 2) (by decide)))
  have hcurLt0 : st0.curPos.toNat < certWs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hcur2Le
  have hcur1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_left (by decide) _) hcur2Le) hclen58) (by decide))
  have hcurLt1 : (st0.curPos + 1#64).toNat < certWs.length :=
    hcur1 ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcur2Le
  have hLdCert0 := (sos1_stepRo_lift hm hRo).2
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hmU) ?_
  fsteps_straight
  refine head_wp_load rfl (hLdCert0 st0.curPos hcurLt0) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hmU) ?_
  fsteps_straight
  refine head_wp_load rfl (hLdCert0 (st0.curPos + 1#64) hcurLt1) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hmU) ?_
  fsteps_straight
  refine head_wp_store (val := st0.curPos + 2#64) rfl rfl (l0c1St_st_curPos (st0.curPos + 2#64) hmU)
    fun m1 hm1 => ?_
  let st2 : BwenL0C1StateStruct := { st0 with curPos := st0.curPos + 2#64 }
  have hspM1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv_sub1_toNat hspPos
  have hspM1Mm : (st0.sp - 1#64).toNat < sb0.stackMmWs.length :=
    hspM1 ▸ hMmL ▸ Nat.lt_trans (n_sub1_lt hspPos) hspLt
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 13 (by decide) hm1) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 31 (by decide) hm1) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_u64_array64_bv hspM1Mm (sep4_to3 hm1)) ?_
  let gBV := certWs.getD st0.curPos.toNat 0#64
  let cntBV := certWs.getD (st0.curPos.toNat + 1) 0#64
  have hcw0 : certWs[st0.curPos.toNat]'hcurLt0 = gBV :=
    getElem_eq_getD certWs 0#64 hcurLt0 rfl
  have hcw1 : certWs[(st0.curPos + 1#64).toNat]'hcurLt1 = cntBV :=
    getElem_eq_getD certWs 0#64 hcurLt1 hcur1
  have hmm0Eq : sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Mm =
      sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
    getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm hspM1
  rw [hcw0, hcw1, hmm0Eq]
  refine wp_join_group (fun _ m' => m' = m1)
    (fun _ _ _ hEq => hEq ▸ wp_sos1_err_ret hm1 fun m' hm' =>
      hErrRet (st0.curPos + 2#64) sb0.stackAssignBs sb0.stackMmWs m' hSaL hMmL hm')
    (fun _ hJe2 => ?_)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe2 () m1 rfl)
  have hgLt : gBV.toNat < 64 := Nat.lt_of_not_ge hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe2 () m1 rfl)
  have hcntPos : 0 < cntBV.toNat := bv_pos_of_ne0 hc
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe2 () m1 rfl)
  have hcntLeP : cntBV.toNat ≤ P.p := hpEq ▸ Nat.not_lt.mp hc
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hm1) ?_
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe2 () m1 rfl)
  have hcntFit : st0.curPos.toNat + 2 + cntBV.toNat ≤ clenW.toNat := by
    have h1 : ((st0.curPos + 2#64).toNat + cntBV.toNat) % 2 ^ 64 ≤ clenW.toNat := Nat.not_lt.mp hc
    have hlt64 : st0.curPos.toNat + 2 + cntBV.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt (Nat.lt_of_le_of_lt hcur2Le hclen58))
        (Nat.le_trans hcntLeP hp16k)) (by decide)
    rwa [hcur2, Nat.mod_eq_of_lt hlt64] at h1
  have hAdjSplit := array_i8_adj_rows_split (base := st0.pStackAssign)
    hSaL hspPos hspLt hStrEq hProdLt
  let r0Init := (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  let r1Init := (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have hr0L : r0Init.length = bwenAlign8 P.p :=
    i8_row_take_len hSaL (Nat.lt_trans (n_sub1_lt hspPos) hspLt)
  have hr1L : r1Init.length = bwenAlign8 P.p := i8_row_take_len hSaL hspLt
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign
        (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign +
          BitVec.ofNat 64 (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p))
        (sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)))
  let c0Ptr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  let c1Ptr := st0.pStackAssign + st0.sp * st0.stride
  have hmAdj : (BwenL0C1StateMem stPtr st2 ⋆
      (array (t := i8) c0Ptr r0Init ⋆ array (t := i8) c1Ptr r1Init ⋆
       array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m1 := by
    rw [hAdjSplit] at hm1; dsimp only [c0Ptr, c1Ptr, r0Init, r1Init, RsaRest]
    unfold Shield; exact sep_cast hm1 (by fperm)
  have hErrAdj : ∀ (r0 r1 : List (BitVec 8)) (m' : Mem 64),
      r0.length = bwenAlign8 P.p → r1.length = bwenAlign8 P.p →
      (BwenL0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := st0.curPos + 2#64 } ⋆
        (array (t := i8) c0Ptr r0 ⋆ array (t := i8) c1Ptr r1 ⋆
         array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m' →
      Q (false, ()) m' := by
    intro r0 r1 m' h0L h1L hm'
    have hRej := array_i8_adj_rows_rejoin (base := st0.pStackAssign)
      hSaL h0L h1L hspPos hspLt hStrEq hProdLt
    refine hErrRet (st0.curPos + 2#64) _ sb0.stackMmWs m' hRej.1 hMmL ?_
    dsimp only [c0Ptr, c1Ptr, RsaRest] at hm'; unfold Shield at hm'
    rw [← hRej.2.2]; exact sep_cast hm' (by fperm)
  let ndTop : L0C1Node P.p :=
    decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) :=
    decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
      st0.sp.toNat = ndTop :: restStack := by rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 12 (by decide) hmAdj) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 31 (by decide) hmAdj) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 12 (by decide) hmAdj) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 31 (by decide) hmAdj) ?_
  fsteps_straight
  refine wp_loop_inv (ts := [i64])
    (fun (jBV, ()) m2 =>
      ∃ r1 : List (BitVec 8),
        (BwenL0C1StateMem stPtr st2 ⋆
          (array (t := i8) c0Ptr r0Init ⋆ array (t := i8) c1Ptr r1 ⋆
           array64 st0.pStackMm sb0.stackMmWs ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m2 ∧
        r1.length = bwenAlign8 P.p ∧ jBV.toNat ≤ P.p ∧
        ∀ k : Fin P.p, k.val < jBV.toNat → r1.getD k.val 0#8 = ndTop.raw k)
    (fun (jBV, ()) _ => P.p - jBV.toNat)
    (fun J1 hJ1 => head_wp_jump rfl rfl (hJ1 (0#64, ()) m1
      ⟨r1Init, hmAdj, hr1L, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩))
    (fun J1 (jBV, ()) m2 ⟨r1, hm2, hr1L', hjLe, hCopy⟩ ih1 => ?_)
  c0_hsplit_nobound
  · have hjLt : jBV.toNat < P.p := hpEq ▸ hc
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 := bv64_add1_toNat jBV
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
    have hjR0 : jBV.toNat < r0Init.length := hr0L ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    have hjR1 : jBV.toNat < r1.length := hr1L' ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    fsteps_straight
    refine head_wp_load rfl (loadVal_i8_array_bv hjR0 (sep5_to2 hm2)) ?_
    fsteps_straight
    refine head_wp_store (val := r0Init[jBV.toNat]'hjR0) (addr := c1Ptr + jBV) rfl rfl
      (store_i8_array_bv (r0Init[jBV.toNat]'hjR0) hjR1 (sep5_to3 hm2)) fun m3 hm3 => ?_
    fsteps_straight
    exact ih1 (jBV + 1#64, ()) m3 (by dsimp only; rw [hj1]; exact n_sub_lt hjLt)
      ⟨r1.set jBV.toNat (r0Init[jBV.toNat]'hjR0), sep5_from3 hm3, by simp [hr1L'], hj1 ▸ hjLt,
       fun k hk => by
         rw [hj1] at hk; rw [list_set_getD_eq _ _ _ _ _ hjR1]
         by_cases hkj : k.val = jBV.toNat
         · simp only [hkj, ↓reduceIte]
           rw [getElem_eq_getD r0Init 0#8 hjR0 hkj.symm]
           dsimp only [r0Init]; exact i8_row_take_getD (Nat.lt_of_lt_of_le k.isLt hStrGe)
         · simp only [hkj, ↓reduceIte]; exact hCopy k (n_lt_succ_ne hk hkj)⟩
  · have hjDone : P.p ≤ jBV.toNat := hpEq ▸ Nat.not_lt.mp hc
    have hCopyAll : ∀ k : Fin P.p, r1.getD k.val 0#8 = ndTop.raw k := fun k =>
      hCopy k (Nat.lt_of_lt_of_le k.isLt hjDone)
    have hcurFin : (st0.curPos + 2#64 + cntBV).toNat = st0.curPos.toNat + 2 + cntBV.toNat := by
      rw [BitVec.toNat_add, hcur2]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (hclenEq ▸ hcntFit) hclen58)
        (by decide))
    refine wp_join_group (ts := [i64]) (fun _ m3 =>
        ∃ (r0S r1F : List (BitVec 8)) (mmFin : List (BitVec 64)),
          r0S.length = bwenAlign8 P.p ∧ r1F.length = bwenAlign8 P.p ∧
          mmFin.length = st0.maxDepth.toNat ∧
          (BwenL0C1StateMem stPtr st2 ⋆
            (array (t := i8) c0Ptr r0S ⋆ array (t := i8) c1Ptr r1F ⋆
             array64 st0.pStackMm mmFin ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m3 ∧
          ∀ (saFin : List (BitVec 8)),
            (∀ r < st0.maxDepth.toNat, ∀ j < bwenAlign8 P.p,
              saFin.getD (r * bwenAlign8 P.p + j) 0#8 =
                if r = st0.sp.toNat - 1 then r0S.getD j 0#8
                else if r = st0.sp.toNat then r1F.getD j 0#8
                else sb0.stackAssignBs.getD (r * bwenAlign8 P.p + j) 0#8) →
            let compId : Fin P.p → Nat := fun j =>
              if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
            L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
              st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
              (decodeL0C1Stack P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat + 1))
              tileLeaves extra)
      (fun _ _ m3 ⟨r0S, r1F, mmFin, hr0S, hr1F, hmmF, hm3, hInvFin⟩ => ?_)
      (fun Jfin hJfin => ?_)
    · fsteps_straight
      refine head_wp_load rfl (l0c1St_ld 31 (by decide) hm3) ?_
      fsteps_straight
      refine head_wp_store (val := st0.sp + 1#64) rfl rfl (l0c1St_st_sp (st0.sp + 1#64) hm3)
        fun m4 hm4 => ?_
      fsteps_straight
      refine head_wp_load rfl (l0c1St_ld 33 (by decide) hm4) ?_
      fsteps_straight
      refine head_wp_store (val := st0.curPos + 2#64 + cntBV) rfl rfl
        (l0c1St_st_curPos (st0.curPos + 2#64 + cntBV) hm4) fun m5 hm5 => ?_
      have hRej := array_i8_adj_rows_rejoin (base := st0.pStackAssign)
        hSaL hr0S hr1F hspPos hspLt hStrEq hProdLt
      let saFin := sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p) ++
        r0S ++ r1F ++ sb0.stackAssignBs.drop (st0.sp.toNat * bwenAlign8 P.p + bwenAlign8 P.p)
      let stFin : BwenL0C1StateStruct :=
        { st0 with sp := st0.sp + 1#64, curPos := st0.curPos + 2#64 + cntBV }
      have hm5Pack : (L0C1StateMem stPtr stFin
          { sb0 with stackAssignBs := saFin, stackMmWs := mmFin } ⋆ R) m5 := by
        refine sos1_pack_st hPtSelf ?_
        dsimp only [c0Ptr, c1Ptr, RsaRest] at hm5; unfold Shield at hm5
        dsimp only [saFin, stFin]; rw [← hRej.2.2]; exact sep_cast hm5 (by fperm)
      refine head_wp_ret rfl (hQ true stFin { sb0 with stackAssignBs := saFin, stackMmWs := mmFin }
        m5 hPtSelf rfl rfl rfl rfl (by dsimp only [stFin]; exact hsp1 ▸ hspLt)
        rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf saFin mmFin hRej.1 hmmF) hm5Pack fun _ => ?_)
      refine ⟨by dsimp only [stFin]; rw [hcurFin]
                 exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _),
        by dsimp only [stFin]; rw [hcurFin]; exact hcntFit, ?_, ?_⟩
      · dsimp only [stFin]; rw [hcurFin]
        rcases hTag34 with rfl | rfl
        · rw [opBodyWords_tag3]; dsimp only [cntBV]; rw [Nat.add_assoc]
        · rw [opBodyWords_tag4]; dsimp only [cntBV]; rw [Nat.add_assoc]
      · dsimp only [stFin]; rw [hStrEq, hsp1]
        exact hInvFin saFin hRej.2.1
    · have hmtagEq : BitVec.setWidth 8 (3#64 + gBV) = BitVec.ofNat 8 (3 + gBV.toNat) :=
        bv8_setWidth8_3_add gBV hgLt
      have hDone := fun jv r0S r1F mmFin m' h1 h2 h3 h4 h5 =>
        hJfin (jv, ()) m' ⟨r0S, r1F, mmFin, h1, h2, h3, h4, h5⟩
      c0_hsplit_nobound
      · rw [hmtagEq]
        exact sos1_tag3_body_wp hRo hpEq hp16k hcompL hclenEq hcur2 hStrGe hMmL hspPos hspLt rfl
          hgLt hcntPos hcntLeP hcntFit hr0L hr1L' rfl hCopyAll hInv0 hm2 hErrAdj hDone
      · rw [hmtagEq]
        exact sos1_tag4_body_wp hRo hpEq hp16k hclenEq hcur2 hStrGe hMmL
          hspPos hspLt rfl hgLt hcntLeP hcntFit hr0L hr1L' rfl hCopyAll hInv0 hm2 hErrAdj hDone

private theorem l0c1_step_sos1_tag5_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    {pBV compPtr certWPtr clenW stPtr : BitVec 64} {mem : Mem 64}
    {P : UnifiedProb} {lam0 : RVec P.p} {compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {tileLeaves : List (L0C1TileLeaf P.p)}
    {tol : Rat} {extra : RVec P.p → Prop} {R : Mem 64 → Prop}
    (hm : (L0C1StateMem stPtr st0 sb0 ⋆ R) mem)
    (hRo : L0C1StepRo st0.flags compPtr certWPtr compWs certWs R)
    (hpEq : pBV.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hclenEq : clenW.toNat = certWs.length) (hclen58 : certWs.length < 2 ^ 58)
    (hcurLe : st0.curPos.toNat ≤ clenW.toNat)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hInv0 : let compId : Fin P.p → Nat := fun k =>
        if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
        st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat) tol
        (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat)
        tileLeaves extra)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = st0.tileCnt →
      st'.leavesChecked = st0.leavesChecked → st'.minDLo = st0.minDLo →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      sb'.colNormHiWs = sb0.colNormHiWs → sb'.colNormOkBs = sb0.colNormOkBs →
      sb'.tileAssignBs = sb0.tileAssignBs → sb'.tileThetaWs = sb0.tileThetaWs →
      sb'.tileF64Ws = sb0.tileF64Ws → sb'.tileU64Ws = sb0.tileU64Ws →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = st0.curPos.toNat + l0c1OpBodyWords P.n P.p certWs 5#64 st0.curPos.toNat ∧
        let compId : Fin P.p → Nat := fun j =>
          if l0c1HasCompDist st0.flags then (compWs.getD j.val 0#64).toNat else 0
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat) tol
          (decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs st'.sp.toNat)
          tileLeaves extra) →
      Q (ok, ()) m') :
    wp Γ Q X (sos1Tag5Sub pBV certWPtr clenW stPtr st0.stride) mem := by
  unfold sos1Tag5Sub
  have hp16k : P.p ≤ 16384 := by unfold l0c1MaxP at hpM; exact hpM
  have hPtSelf := l0c1PtEq_refl st0
  have hStrGe : P.p ≤ bwenAlign8 P.p := n_le_align8 P.p
  have hProdLt : st0.maxDepth.toNat * bwenAlign8 P.p < 2 ^ 40 := sos1_prod_lt hp16k hmdLe
  have hSaL : sb0.stackAssignBs.length = st0.maxDepth.toNat * bwenAlign8 P.p := hsbWf.2.2.2.2.2.1
  have hMmL : sb0.stackMmWs.length = st0.maxDepth.toNat := hsbWf.2.2.2.2.2.2.1
  let Rbufs := sos1BufsSh st0 sb0
  have hmU := sos1_unpack_st hm
  have hMkWf := sos1_mk_wf hsbWf
  have hErrRet : ∀ (curPos' : BitVec 64) (sa' : List (BitVec 8)) (mm' : List (BitVec 64))
      (m' : Mem 64),
      sa'.length = st0.maxDepth.toNat * bwenAlign8 P.p → mm'.length = st0.maxDepth.toNat →
      (BwenL0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curPos' } ⋆
        (array (t := i8) st0.pStackAssign sa' ⋆ array64 st0.pStackMm mm' ⋆ (Rbufs ⋆ R))) m' →
      Q (false, ()) m' := fun curPos' sa' mm' m' hsaL hmmL hm' =>
    hQ false { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := curPos' }
      { sb0 with stackAssignBs := sa', stackMmWs := mm' } m'
      hPtSelf rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl (hMkWf sa' mm' hsaL hmmL)
      (sos1_pack_st hPtSelf hm') (fun h => nomatch h)
  have hcur2NoOv : st0.curPos.toNat + 2 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_of_le_of_lt (hclenEq ▸ hcurLe) hclen58) 2)
      (by decide)
  refine wp_join_group (fun _ m' => m' = mem)
    (fun _ _ _ hEq => hEq ▸ wp_sos1_err_ret hmU fun m' hm' =>
      hErrRet st0.curPos sb0.stackAssignBs sb0.stackMmWs m' hSaL hMmL hm')
    (fun _ hJe1 => ?_)
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 31 (by decide) hmU) ?_
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe1 () mem rfl)
  have hspPos : 0 < st0.sp.toNat := bv_pos_of_ne0 hc
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hmU) ?_
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe1 () mem rfl)
  have hcur2Le : st0.curPos.toNat + 2 ≤ certWs.length := by
    have h1 : (st0.curPos.toNat + 2) % 2 ^ 64 ≤ clenW.toNat := Nat.not_lt.mp hc
    rw [Nat.mod_eq_of_lt hcur2NoOv] at h1; exact hclenEq ▸ h1
  have hcur2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hcur2NoOv
  have hcur1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_left (by decide) _) hcur2Le) hclen58) (by decide))
  have hcurLt0 : st0.curPos.toNat < certWs.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hcur2Le
  have hcurLt1 : (st0.curPos + 1#64).toNat < certWs.length :=
    hcur1 ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcur2Le
  have hspm1 : (st0.sp - 1#64).toNat = st0.sp.toNat - 1 := bv_sub1_toNat hspPos
  have hspM1Lt : st0.sp.toNat - 1 < st0.maxDepth.toNat :=
    Nat.lt_of_lt_of_le (n_sub1_lt hspPos) hspLe
  have hspM1Mm : (st0.sp - 1#64).toNat < sb0.stackMmWs.length := hspm1 ▸ hMmL ▸ hspM1Lt
  have hLdCert0 := (sos1_stepRo_lift hm hRo).2
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hmU) ?_
  fsteps_straight
  refine head_wp_load rfl (hLdCert0 st0.curPos hcurLt0) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hmU) ?_
  fsteps_straight
  refine head_wp_load rfl (hLdCert0 (st0.curPos + 1#64) hcurLt1) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 33 (by decide) hmU) ?_
  fsteps_straight
  refine head_wp_store (val := st0.curPos + 2#64) rfl rfl (l0c1St_st_curPos (st0.curPos + 2#64) hmU)
    fun m1 hm1 => ?_
  let st2 : BwenL0C1StateStruct := { st0 with curPos := st0.curPos + 2#64 }
  have hRowSplit := array_i8_row_split (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
    (sBV := st0.stride) hSaL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
  let topInit :=
    (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p)).take (bwenAlign8 P.p)
  have htopL : topInit.length = bwenAlign8 P.p := i8_row_take_len hSaL hspM1Lt
  let RsaRest : Mem 64 → Prop :=
    Shield (array (t := i8) st0.pStackAssign
        (sb0.stackAssignBs.take ((st0.sp.toNat - 1) * bwenAlign8 P.p)) ⋆
      array (t := i8) (st0.pStackAssign +
          BitVec.ofNat 64 ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p))
        (sb0.stackAssignBs.drop ((st0.sp.toNat - 1) * bwenAlign8 P.p + bwenAlign8 P.p)))
  let topPtr := st0.pStackAssign + (st0.sp - 1#64) * st0.stride
  have hmRow : (BwenL0C1StateMem stPtr st2 ⋆
      (array (t := i8) topPtr topInit ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
       (RsaRest ⋆ Rbufs ⋆ R))) m1 := by
    rw [hRowSplit, hspm1] at hm1; dsimp only [topPtr, topInit, RsaRest]
    unfold Shield; exact sep_cast hm1 (by fperm)
  have hErrRow : ∀ (m' : Mem 64),
      (BwenL0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := 8#64 }, curPos := st0.curPos + 2#64 } ⋆
        (array (t := i8) topPtr topInit ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
         (RsaRest ⋆ Rbufs ⋆ R))) m' →
      Q (false, ()) m' := by
    intro m' hm'
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rBV := st0.sp - 1#64)
      (sBV := st0.stride) hSaL htopL (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
    refine hErrRet (st0.curPos + 2#64) _ sb0.stackMmWs m' hRej.1 hMmL ?_
    dsimp only [topPtr, RsaRest] at hm'; unfold Shield at hm'; rw [← hspm1] at hm'
    rw [← hRej.2.2]; exact sep_cast hm' (by fperm)
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 13 (by decide) hmRow) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 31 (by decide) hmRow) ?_
  fsteps_straight
  refine head_wp_load rfl (loadVal_u64_array64_bv hspM1Mm (sep4_to3 hmRow)) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 12 (by decide) hmRow) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 31 (by decide) hmRow) ?_
  fsteps_straight
  let gBV := certWs.getD st0.curPos.toNat 0#64
  let idxBV := certWs.getD (st0.curPos.toNat + 1) 0#64
  have hcw0 : certWs[st0.curPos.toNat]'hcurLt0 = gBV :=
    getElem_eq_getD certWs 0#64 hcurLt0 rfl
  have hcw1 : certWs[(st0.curPos + 1#64).toNat]'hcurLt1 = idxBV :=
    getElem_eq_getD certWs 0#64 hcurLt1 hcur1
  have hmm0Eq : sb0.stackMmWs[(st0.sp - 1#64).toNat]'hspM1Mm =
      sb0.stackMmWs.getD (st0.sp.toNat - 1) 0#64 :=
    getElem_eq_getD sb0.stackMmWs 0#64 hspM1Mm hspm1
  rw [hcw0, hcw1, hmm0Eq]
  refine wp_join_group (fun _ m' => m' = m1)
    (fun _ _ _ hEq => hEq ▸ wp_sos1_err_ret hmRow fun m' hm' => hErrRow m' hm')
    (fun _ hJe2 => ?_)
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe2 () m1 rfl)
  have hgLt : gBV.toNat < 64 := Nat.lt_of_not_ge hc
  let gF : Fin 64 := ⟨gBV.toNat, hgLt⟩
  let mtag8 : BitVec 8 := BitVec.ofNat 8 (3 + gF.val)
  have hModG : gBV.toNat % 64 = gBV.toNat := Nat.mod_eq_of_lt hgLt
  have hmtagEq : BitVec.setWidth 8 (3#64 + gBV) = mtag8 := bv8_setWidth8_3_add gBV hgLt
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe2 () m1 rfl)
  let ndTop : L0C1Node P.p :=
    decodeL0C1Node P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  let restStack : List (L0C1Node P.p) :=
    decodeL0C1Stack P.p (bwenAlign8 P.p) sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)
  have hStackDecomp : decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
      st0.sp.toNat = ndTop :: restStack := by rw [hStrEq, n_sub1_add1 hspPos]; rfl
  rw [hStackDecomp] at hInv0
  have hgAct : ((ndTop.mm >>> gF.val) &&& 1#64) = 1#64 := by
    have hne : ((ndTop.mm >>> gF.val) &&& 1#64) ≠ 0#64 := by
      dsimp only [ndTop, decodeL0C1Node, gF]; simpa [hModG] using hc
    exact bit_test_ne_zero_iff'.mp hne
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe2 () m1 rfl)
  have hidxLt : idxBV.toNat < P.p := hpEq ▸ Nat.lt_of_not_ge hc
  let idxF : Fin P.p := ⟨idxBV.toNat, hidxLt⟩
  have hidxTop : idxBV.toNat < topInit.length := htopL ▸ Nat.lt_of_lt_of_le hidxLt hStrGe
  fsteps_straight
  refine head_wp_load rfl (loadVal_i8_array_bv hidxTop (sep4_to2 hmRow)) ?_
  c0_hsplit_nobound; · exact head_wp_jump rfl rfl (hJe2 () m1 rfl)
  have hIdxTag : ndTop.raw idxF = mtag8 := by
    have h2 := bv8_eq_of_setWidth32_eq hc
    rw [hmtagEq, getElem_eq_getD topInit 0#8 hidxTop rfl] at h2
    dsimp only [topInit] at h2
    rwa [i8_row_take_getD (j := idxF.val) (Nat.lt_of_lt_of_le hidxLt hStrGe)] at h2
  refine wp_loop_inv_same (ts := [i64])
    (fun (jBV, ()) => jBV.toNat ≤ P.p ∧
      ∀ k : Fin P.p, k.val < jBV.toNat → k ≠ idxF → ndTop.raw k ≠ mtag8)
    (fun (jBV, ()) => P.p - jBV.toNat)
    (fun J1 hJ1 => head_wp_jump rfl rfl (hJ1 (0#64, ())
      ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩))
    (fun J1 (jBV, ()) ⟨hjLe, hUniq⟩ ih1 => ?_)
  c0_hsplit_nobound
  · have hjLt : jBV.toNat < P.p := hpEq ▸ hc
    have hj1 : (jBV + 1#64).toNat = jBV.toNat + 1 := bv64_add1_toNat jBV
      (Nat.lt_of_le_of_lt hjLt (Nat.lt_of_le_of_lt hp16k (by decide)))
    have hjTop : jBV.toNat < topInit.length := htopL ▸ Nat.lt_of_lt_of_le hjLt hStrGe
    refine wp_join_group (fun _ m' => m' = m1 ∧
        ∀ k : Fin P.p, k.val < jBV.toNat + 1 → k ≠ idxF → ndTop.raw k ≠ mtag8)
      (fun _ _ _ ⟨hEq, hNext⟩ => by
        subst hEq; fsteps_straight
        exact ih1 (jBV + 1#64, ()) (by dsimp only; rw [hj1]; exact n_sub_lt hjLt)
          ⟨hj1 ▸ hjLt, hj1 ▸ hNext⟩)
      (fun _ hJstep => ?_)
    c0_hsplit_nobound
    · fsteps_straight
      refine head_wp_load rfl (loadVal_i8_array_bv hjTop (sep4_to2 hmRow)) ?_
      c0_hsplit_nobound
      · exact wp_sos1_err_ret hmRow fun m' hm' => hErrRow m' hm'
      have hneT : topInit[jBV.toNat]'hjTop ≠ mtag8 := by
        have h2 := bv8_ne_of_setWidth32_ne hc; rwa [hmtagEq] at h2
      rw [getElem_eq_getD topInit 0#8 hjTop rfl] at hneT
      dsimp only [topInit] at hneT
      rw [i8_row_take_getD (j := jBV.toNat) (Nat.lt_of_lt_of_le hjLt hStrGe)] at hneT
      refine head_wp_jump rfl rfl (hJstep () m1 ⟨rfl, fun k hk hne => ?_⟩)
      by_cases hkj : k.val = jBV.toNat
      · have hkf : k = ⟨jBV.toNat, hjLt⟩ := Fin.ext hkj; subst hkf; exact hneT
      · exact hUniq k (n_lt_succ_ne hk hkj) hne
    · refine head_wp_jump rfl rfl (hJstep () m1 ⟨rfl, fun k hk hne => ?_⟩)
      by_cases hkj : k.val = jBV.toNat
      · exfalso; apply hne; apply Fin.ext; dsimp only [idxF]
        exact hkj.trans (congrArg BitVec.toNat hc)
      · exact hUniq k (n_lt_succ_ne hk hkj) hne
  · have hjDone : P.p ≤ jBV.toNat := hpEq ▸ Nat.not_lt.mp hc
    let topFin := topInit.set idxBV.toNat 2#8
    let mmFin := sb0.stackMmWs.set (st0.sp.toNat - 1) (ndTop.mm &&& ~~~(1#64 <<< gF.val))
    fsteps_straight
    refine head_wp_store (val := 2#8) (addr := topPtr + idxBV) rfl rfl
      (store_i8_array_bv 2#8 hidxTop (sep4_to2 hmRow)) fun m2 hm2 => ?_
    have hm2' := sep4_from2 hm2
    fsteps_straight
    refine head_wp_load rfl (l0c1St_ld 13 (by decide) hm2') ?_
    fsteps_straight
    refine head_wp_load rfl (l0c1St_ld 31 (by decide) hm2') ?_
    fsteps_straight
    refine head_wp_store (val := ndTop.mm &&& ~~~(1#64 <<< gF.val))
      (by dsimp only [ndTop, decodeL0C1Node, gF]; rw [hModG]; rfl) rfl
      (store_u64_array64_bv (ndTop.mm &&& ~~~(1#64 <<< gF.val)) hspM1Mm (sep4_to3 hm2'))
      fun m3 hm3 => ?_
    have hm3' : (BwenL0C1StateMem stPtr st2 ⋆
        (array (t := i8) topPtr topFin ⋆ array64 st0.pStackMm mmFin ⋆
         (RsaRest ⋆ Rbufs ⋆ R))) m3 := by
      have h1 := sep4_from3 hm3
      change (BwenL0C1StateMem stPtr st2 ⋆
        (array (t := i8) topPtr topFin ⋆
         array64 st0.pStackMm (sb0.stackMmWs.set (st0.sp - 1#64).toNat
           (ndTop.mm &&& ~~~(1#64 <<< gF.val))) ⋆ (RsaRest ⋆ Rbufs ⋆ R))) m3 at h1
      rwa [hspm1] at h1
    have hRej := array_i8_row_rejoin (base := st0.pStackAssign) (rowNew := topFin)
      (rBV := st0.sp - 1#64) (sBV := st0.stride) hSaL (by rw [List.length_set, htopL])
      (hspm1.symm ▸ hspM1Lt) hStrEq hProdLt
    let saFin := sb0.stackAssignBs.take ((st0.sp - 1#64).toNat * bwenAlign8 P.p) ++
      topFin ++ sb0.stackAssignBs.drop ((st0.sp - 1#64).toNat * bwenAlign8 P.p + bwenAlign8 P.p)
    have hm3Pack : (L0C1StateMem stPtr st2
        { sb0 with stackAssignBs := saFin, stackMmWs := mmFin } ⋆ R) m3 := by
      refine sos1_pack_st hPtSelf ?_
      dsimp only [topPtr, RsaRest] at hm3'; unfold Shield at hm3'
      dsimp only [saFin]; rw [← hspm1] at hm3'; rw [← hRej.2.2]; exact sep_cast hm3' (by fperm)
    refine head_wp_ret rfl (hQ true st2 { sb0 with stackAssignBs := saFin, stackMmWs := mmFin } m3
      hPtSelf rfl rfl rfl rfl hspLe rfl rfl rfl rfl rfl rfl rfl rfl
      (hMkWf saFin mmFin hRej.1 (by simp [mmFin, hMmL])) hm3Pack fun _ => ?_)
    refine ⟨by dsimp only [st2]; rw [hcur2]; exact Nat.le_add_right _ 2,
      by dsimp only [st2]; rw [hcur2, hclenEq]; exact hcur2Le,
      by dsimp only [st2]; rw [hcur2]; simp [l0c1OpBodyWords], ?_⟩
    have hStFin : decodeL0C1Stack P.p st2.stride.toNat saFin mmFin st2.sp.toNat =
        decodeL0C1Node P.p (bwenAlign8 P.p) saFin mmFin (st0.sp.toNat - 1) :: restStack := by
      dsimp only [st2]; rw [hStrEq, n_sub1_add1 hspPos]
      simp only [decodeL0C1Stack]; congr 1
      refine decodeL0C1Stack_congr (st0.sp.toNat - 1) (fun r hr j => ?_) (fun r hr => ?_)
      · rw [hRej.2.1 r (Nat.lt_trans hr hspM1Lt) j.val
          (Nat.lt_of_lt_of_le j.isLt hStrGe), hspm1]
        simp [Nat.ne_of_lt hr]
      · dsimp only [mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspM1Lt)]
        simp [Nat.ne_of_lt hr]
    rw [hStFin]
    refine l0c1_poolInv_sos1_singleton (g := gF) (idx := idxF) hInv0 hgAct hIdxTag
      (fun k hne => hUniq k (Nat.lt_of_lt_of_le k.isLt hjDone) hne)
      (by
        dsimp only [decodeL0C1Node, mmFin]; rw [list_set_getD_eq _ _ _ _ _ (hMmL ▸ hspM1Lt)]
        simp only [↓reduceIte])
      (fun k => by
        dsimp only [decodeL0C1Node]
        rw [hRej.2.1 (st0.sp.toNat - 1) hspM1Lt k.val
          (Nat.lt_of_lt_of_le k.isLt hStrGe), hspm1]
        simp only [↓reduceIte]; dsimp only [topFin]
        rw [list_set_getD_eq _ _ _ _ _ hidxTop]
        by_cases hki : k = idxF
        · subst hki; simp [idxF]
        · have hne : k.val ≠ idxBV.toNat := fun h => hki (Fin.ext h)
          simp only [hki, hne, ↓reduceIte]; dsimp only [topInit]
          exact i8_row_take_getD (j := k.val) (Nat.lt_of_lt_of_le k.isLt hStrGe))

public section

theorem l0c1_step_sos1_wp (Γ : Env) :
    ∀ xs m Q X, l0c1StepSos1Spec xs m Q X →
      Func.wp Γ l0c1_step_sos1_body xs m Q X := by
  rintro ⟨pBV, compPtr, certWPtr, clenW, tag, stPtr, ⟨⟩⟩ mem Q X
    ⟨P, lam0, compWs, certWs, st0, sb0, tileLeaves, tol, extra, R, hm, hRo, hTag, hpEq, _hp1, hpM,
     hcompL, hclenEq, hclen58, hcurLe, hsbWf, hStrEq, hspLe, hmdLe, _hTileM, hInv0, hQ⟩
  dsimp only [Func.wp, l0c1_step_sos1_body]
  have hmU := sos1_unpack_st hm
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 23 (by decide) hmU) ?_
  fsteps_straight
  refine head_wp_load rfl (l0c1St_ld 29 (by decide) hmU) ?_
  c0_hsplit_nobound
  · subst hc
    exact l0c1_step_sos1_tag5_wp hm hRo hpEq hpM hclenEq hclen58 hcurLe hsbWf hStrEq hspLe hmdLe
      hInv0 hQ
  · have hTag34 : tag = 3#64 ∨ tag = 4#64 := by
      rcases hTag with h3 | h4 | h5
      · exact Or.inl h3
      · exact Or.inr h4
      · exact absurd h5 hc
    exact l0c1_step_sos1_tag34_wp hm hRo hTag34 hpEq hpM hcompL hclenEq hclen58 hcurLe hsbWf hStrEq
      hspLe hmdLe hInv0 hQ

end

#assert_std3 l0c1_step_sos1_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StackBranchSos1
