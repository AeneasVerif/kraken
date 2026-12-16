/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.El0psMathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.StepMulticut`: WP Proof for `l0c1_step_multicut` (`<= std3`)

Verifies `l0c1_step_multicut` (`bwen_l0_card_checker.h:1118-1151`): parses `OP_MULTICUT_PRUNE`
(tag 13) or `OP_MULTICUT_SCREEN` (tag 14), composes `l0c1_mc_prep_cuts`, `l0c1_mc_fill_cj`,
`l0c1_eval_cj_top`, and either `l0c1_apply_screen_ops` (preserving `L0C1PoolInv` +
`CachedDualBound`) or the dual-gap pruning check (popping stack top via
`l0c1_eval_cj_weak_duality` + `l0c1_poolInv_multicut_prune`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepMulticut

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Spec Src.L0CardChecker Proofs CheckerHelpers L0CardSpecs Specs FrameHelpers MathHelpers
open El0psMathHelpers Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem n_sub1_lt {a : Nat} (h : 0 < a) : a - 1 < a := Nat.sub_lt h Nat.zero_lt_one
private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem n_mul8_lt64 {a : Nat} (h : a < 2 ^ 58) : 8 * a < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem n_lt64_of_58 {a : Nat} (h : a < 2 ^ 58) : a < 2 ^ 64 :=
  Nat.lt_trans h (by decide)
private theorem opBodyWords_13 {n p : Nat} {cws : List (BitVec 64)} {pos : Nat} :
    l0c1OpBodyWords n p cws 13#64 pos =
      2 + (cws.getD (pos + 1) 0#64).toNat + (cws.getD (pos + 1) 0#64).toNat * n := by
  simp [l0c1OpBodyWords]
private theorem opBodyWords_14 {n p : Nat} {cws : List (BitVec 64)} {pos : Nat} :
    l0c1OpBodyWords n p cws 14#64 pos =
      3 + (cws.getD (pos + 1) 0#64).toNat + (cws.getD (pos + 2) 0#64).toNat +
        (cws.getD (pos + 1) 0#64).toNat * n := by
  simp [l0c1OpBodyWords]

private theorem n_wrap_sub1 {a : Nat} (h0 : 0 < a) (hlt : a < 2 ^ 64) :
    (18446744073709551615 + a) % 18446744073709551616 = a - 1 := by
  have h1 : 18446744073709551615 + a = 18446744073709551616 + (a - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel h0, ← Nat.add_assoc, Nat.add_right_comm]
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_trans (n_sub1_lt h0) hlt)]

/-! ## 1. Compact 9-Cell State Split & Array Slicing Helpers -/

private def mcStShield (stPtr : BitVec 64) (st : BwenL0C1StateStruct) : Mem 64 → Prop :=
  Shield (cell64 stPtr st.cert.certified ⋆
    array64 (stPtr + 16#64) [st.cert.P_hi, st.cert.gap_hi] ⋆
    array64 (stPtr + 40#64) [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta,
      st.pWork2n, st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm,
      st.pTileAssign, st.pTileTheta] ⋆
    array64 (stPtr + 136#64) [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt,
      st.pCjBuf, st.pTmpBeta, st.flags, st.cardK] ⋆
    array64 (stPtr + 208#64) [st.maxDepth, st.nComps, st.nEvents, st.stride] ⋆
    cell64 (stPtr + 256#64) st.tileCnt ⋆
    array64 (stPtr + 280#64) [st.deltaMin, st.nCoeffHi, st.etaN])

private abbrev mcStCells (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' curP' lc' md' : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 8#64) st.cert.D_lo ⋆ cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
  cell64 (stPtr + 240#64) st.poolLen ⋆ cell64 (stPtr + 248#64) sp' ⋆
  cell64 (stPtr + 264#64) curP' ⋆ cell64 (stPtr + 272#64) lc' ⋆
  cell64 (stPtr + 304#64) md' ⋆ mcStShield stPtr st

fc_unfold mcStCells

private theorem array64_one (a x : BitVec 64) : array64 a [x] = cell64 a x := by
  change (cell64 a x ⋆ emp) = _; rw [sep_emp]

private theorem l0c1StMem_split_mc (stPtr : BitVec 64) (st : BwenL0C1StateStruct) :
    BwenL0C1StateMem stPtr st =
      mcStCells stPtr st st.cert.err_code st.sp st.curPos st.leavesChecked st.minDLo := by
  unfold BwenL0C1StateMem mcStCells mcStShield Shield
  rw [l0c1StList_eq]; unfold l0c1StList
  let a0 := [st.cert.certified]
  let a1 := [st.cert.D_lo]
  let a2 := [st.cert.P_hi, st.cert.gap_hi]
  let a3 := [st.cert.err_code]
  let a4 := [st.cert.tmp_lo, st.cert.tmp_hi, st.pPoolPHi, st.pPoolBeta, st.pWork2n,
    st.pColNormHi, st.pColNormOk, st.pStackAssign, st.pStackMm, st.pTileAssign, st.pTileTheta]
  let a5 := [st.pTileF64]
  let a6 := [st.pTileU64, st.pTileClG, st.pTileMpMax, st.pTileMpCnt, st.pCjBuf, st.pTmpBeta,
    st.flags, st.cardK]
  let a7 := [st.poolM]
  let a8 := [st.maxDepth, st.nComps, st.nEvents, st.stride]
  let a9 := [st.poolLen]
  let a10 := [st.sp]
  let a11 := [st.tileCnt]
  let a12 := [st.curPos]
  let a13 := [st.leavesChecked]
  let a14 := [st.deltaMin, st.nCoeffHi, st.etaN]
  let a15 := [st.minDLo]
  change array64 stPtr (a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 ++ a8 ++ a9 ++
    a10 ++ a11 ++ a12 ++ a13 ++ a14 ++ a15) = _
  repeat rw [array64_append]
  have hl : a0.length = 1 ∧ a1.length = 1 ∧ a2.length = 2 ∧ a3.length = 1 ∧ a4.length = 11 ∧
      a5.length = 1 ∧ a6.length = 8 ∧ a7.length = 1 ∧ a8.length = 4 ∧ a9.length = 1 ∧
      a10.length = 1 ∧ a11.length = 1 ∧ a12.length = 1 ∧ a13.length = 1 ∧ a14.length = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.length_append, hl]
  rw [array64_one, array64_one, array64_one, array64_one, array64_one, array64_one,
    array64_one, array64_one, array64_one, array64_one, array64_one]
  change (cell64 stPtr st.cert.certified ⋆ cell64 (stPtr + 8#64) st.cert.D_lo ⋆
    array64 (stPtr + 16#64) a2 ⋆ cell64 (stPtr + 32#64) st.cert.err_code ⋆
    array64 (stPtr + 40#64) a4 ⋆ cell64 (stPtr + 128#64) st.pTileF64 ⋆
    array64 (stPtr + 136#64) a6 ⋆ cell64 (stPtr + 200#64) st.poolM ⋆
    array64 (stPtr + 208#64) a8 ⋆ cell64 (stPtr + 240#64) st.poolLen ⋆
    cell64 (stPtr + 248#64) st.sp ⋆ cell64 (stPtr + 256#64) st.tileCnt ⋆
    cell64 (stPtr + 264#64) st.curPos ⋆ cell64 (stPtr + 272#64) st.leavesChecked ⋆
    array64 (stPtr + 280#64) a14 ⋆ cell64 (stPtr + 304#64) st.minDLo) = _
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

private theorem l0c1StMem_join_mc (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC sp' curP' lc' md' : BitVec 64) :
    mcStCells stPtr st errC sp' curP' lc' md' =
      BwenL0C1StateMem stPtr
        { st with cert := { st.cert with err_code := errC },
                  sp := sp', curPos := curP', leavesChecked := lc', minDLo := md' } :=
  (l0c1StMem_split_mc stPtr
    { st with cert := { st.cert with err_code := errC },
              sp := sp', curPos := curP', leavesChecked := lc', minDLo := md' }).symm

private theorem array64_slice_ro {base : BitVec 64} {ws : List (BitVec 64)}
    {off len : Nat} {m : Mem 64} {Rw : Mem 64 → Prop}
    (hm : (array64 base ws ⋆ Rw) m) (hfit : off + len ≤ ws.length) :
    ∃ R', (array64 (base + BitVec.ofNat 64 (8 * off)) ((ws.drop off).take len) ⋆ R') m := by
  rw [array64_split_at base ws off (Nat.le_trans (Nat.le_add_right off len) hfit),
    array64_split_at (base + BitVec.ofNat 64 (8 * off)) (ws.drop off) len
      (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hfit)] at hm
  exact ⟨array64 base (ws.take off) ⋆
    array64 (base + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 (8 * len))
      ((ws.drop off).drop len) ⋆ Rw, by fperm hm⟩

private theorem mc_ptr_eq {base offBV : BitVec 64} {off : Nat}
    (hoff : offBV.toNat = off) (h58 : off < 2 ^ 58) :
    base + offBV * 8#64 = base + BitVec.ofNat 64 (8 * off) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hoff]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  rw [h8, Nat.mul_comm off 8, Nat.mod_eq_of_lt (n_mul8_lt64 h58)]

private theorem mc_ptr2_eq {base aBV bBV : BitVec 64} {a b : Nat}
    (ha : aBV.toNat = a) (hb : bBV.toNat = b) (h58 : a + b < 2 ^ 58) :
    base + aBV * 8#64 + bBV * 8#64 = base + BitVec.ofNat 64 (8 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, ha, hb]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  have ha8 := n_mul8_lt64 (Nat.lt_of_le_of_lt (Nat.le_add_right a b) h58)
  have hb8 := n_mul8_lt64 (Nat.lt_of_le_of_lt (Nat.le_add_left b a) h58)
  have hab8 := n_mul8_lt64 h58
  rw [h8, Nat.mul_comm a 8, Nat.mul_comm b 8, Nat.mod_eq_of_lt ha8, Nat.mod_eq_of_lt hb8,
    ← Nat.mul_add 8 a b, Nat.mod_eq_of_lt hab8]

private theorem mc_ptr3_eq {base aBV bBV cBV : BitVec 64} {a b c : Nat}
    (ha : aBV.toNat = a) (hb : bBV.toNat = b) (hc : cBV.toNat = c) (h58 : a + b + c < 2 ^ 58) :
    base + aBV * 8#64 + bBV * 8#64 + cBV * 8#64 = base + BitVec.ofNat 64 (8 * (a + b + c)) := by
  have hab58 : a + b < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_add_right _ c) h58
  rw [mc_ptr2_eq ha hb hab58, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hc]
  have h8 : 8 % 2 ^ 64 = 8 := rfl
  have hc8 := n_mul8_lt64 (Nat.lt_of_le_of_lt (Nat.le_add_left c _) h58)
  have habc8 := n_mul8_lt64 h58
  rw [h8, Nat.mul_comm c 8, Nat.mod_eq_of_lt (n_mul8_lt64 hab58), Nat.mod_eq_of_lt hc8,
    ← Nat.mul_add 8 (a + b) c, Nat.mod_eq_of_lt habc8]

private theorem bv64_add_toNat_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_mul_toNat_of_lt {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem f64Ge_zero_of_cmp {x : BitVec 64} (hF : f64IsFinite x = true)
    (hge : fcmpLeaf .ge .d x 0#64 = true) : 0 ≤ f64ValRat x := by
  have hz : f64IsFinite 0#64 = true := by decide
  have h := (fcmpLeaf_eq_rat_ge hF hz).mp hge
  rwa [f64ValRat_zero] at h

private theorem mc_stack_cons {p stride sp : Nat} {sa : List (BitVec 8)} {sm : List (BitVec 64)}
    (hsp : 0 < sp) :
    decodeL0C1Stack p stride sa sm sp =
      decodeL0C1Node p stride sa sm (sp - 1) :: decodeL0C1Stack p stride sa sm (sp - 1) := by
  cases sp with
  | zero => exact absurd hsp (Nat.not_lt_zero _)
  | succ k => rfl

private theorem mc_prune_sound {P : UnifiedProb} {lam0 : RVec P.p} {flags : BitVec 64}
    {nComps K M : Nat} {dmin : Rat} {compId : Fin P.p → Nat}
    {ndTop : L0C1Node P.p} {rest : List (L0C1Node P.p)} {extra : RVec P.p → Prop}
    {poolPHiWs poolBetaWs tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs : List (BitVec 64)}
    {fitBit muB dLoBit tolBit : BitVec 64}
    (hVal : L0C1ValidProb P lam0 flags nComps compId)
    (hM1 : 1 ≤ M) (hmuNN : 0 ≤ f64ValRat muB)
    (hInv : L0C1PoolInv P lam0 flags K dmin compId M
      (decodePool P.p poolPHiWs poolBetaWs M) (f64ValRat tolBit) (ndTop :: rest) [] extra)
    (hCb : CachedDualBound P lam0 ndTop fitBit cjWs)
    (hEval : EvalCjTopPost P lam0 flags nComps K M compId ndTop poolPHiWs fitBit muB dLoBit
      tfWs clgWs mmaxWs mcntWs cjWs tmpBetaWs)
    (hGapLe : f64ValRat (tfWs.getD 1 0#64) ≤ f64ValRat tolBit) :
    L0C1PoolInv P lam0 flags K dmin compId M
      (decodePool P.p poolPHiWs poolBetaWs M) (f64ValRat tolBit) rest [] extra := by
  have hwf : L0C1NodeWf flags compId ndTop := hInv.2.1 ndTop List.mem_cons_self
  have hpoolLen : (decodePool P.p poolPHiWs poolBetaWs M).len = M := by
    simp [decodePool, TopMPool.len]
  refine l0c1_poolInv_multicut_prune hInv hpoolLen hM1 fun β hβ hcons => ?_
  have hwd := l0c1_eval_cj_weak_duality hVal hwf hβ hcons hCb hmuNN hEval
  have hgapGe : (decodePool P.p poolPHiWs poolBetaWs M).pHi (M - 1) - f64ValRat dLoBit ≤
      f64ValRat (tfWs.getD 1 0#64) := by
    have hpHi : (decodePool P.p poolPHiWs poolBetaWs M).pHi (M - 1) =
        f64ValRat (poolPHiWs.getD (M - 1) 0#64) := by
      unfold TopMPool.pHi decodePool decodePoolEntry
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (n_sub1_lt hM1), Option.map_some, Option.getD_some]
    rw [hpHi]; exact hEval.2.2.2.1
  grind

private theorem wp_jnz_true {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (ht : wp Γ Q X t m) :
    wp Γ Q X (Expr.jnz (Arg.var true) t e) m := by
  rw [wp_jnz]; exact ⟨fun _ => ht, fun h => Bool.noConfusion h⟩

private theorem wp_jnz_false {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (he : wp Γ Q X e m) :
    wp Γ Q X (Expr.jnz (Arg.var false) t e) m := by
  rw [wp_jnz]; exact ⟨fun h => Bool.noConfusion h, fun _ => he⟩

/-! ## 2. Sub-AST Decompositions for `l0c1_step_multicut_body` -/

private c0_subexpr! mcAfterHdrSub from l0c1_step_multicut_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0]

private c0_subexpr! mcGuard3Sub from l0c1_step_multicut_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0]

private c0_subexpr! mcCallsSub from l0c1_step_multicut_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF]

private c0_subexpr! mcAfterFillSub from l0c1_step_multicut_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_jnz 1, jnzT, to_jnz 1, jnzT]

private c0_subexpr! mcPostEvalSub from l0c1_step_multicut_body at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF, to_group 1, body 0,
   to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_jnz 1, jnzF,
   to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzT]

/-! ## 3. Post-Eval Branch (`OP_MULTICUT_SCREEN` vs `OP_MULTICUT_PRUNE`) -/

private theorem mc_post_eval_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr pos1 muB tBV nFix : BitVec 64}
    {isScr : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 st3 : BwenL0C1StateStruct} {sb0 sb3 : L0C1Bufs} {extra : RVec P.p → Prop}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P) (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hHdr : l0c1HdrWords ≤ certWs.length)
    (_hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplEq : st0.poolLen = st0.poolM) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hLcWrap : st0.leavesChecked.toNat + 1 < 2 ^ 60)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hIsScrEq : isScr = (certWs.getD (st0.curPos.toNat - 1) 0#64 == 14#64))
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hnFixLe : nFix.toNat ≤ 2 * P.p) (hPosGe : st0.curPos.toNat ≤ pos1.toNat)
    (hEndNat : (pos1 + tBV + nFix + tBV * ps.n).toNat =
      pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n)
    (hEndFit : pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n ≤ certWs.length)
    (hFixPtr : certWPtr + pos1 * 8#64 + tBV * 8#64 =
      certWPtr + BitVec.ofNat 64 (8 * (pos1.toNat + tBV.toNat)))
    (hPt30 : L0C1PtEq st3 st0) (hpl30 : st3.poolLen = st0.poolLen)
    (hsp30 : st3.sp = st0.sp) (htc30 : st3.tileCnt = 0#64)
    (hlc30 : st3.leavesChecked = st0.leavesChecked) (_hmd30 : st3.minDLo = st0.minDLo)
    (hPhi30 : sb3.poolPHiWs = sb0.poolPHiWs) (hBeta30 : sb3.poolBetaWs = sb0.poolBetaWs)
    (hSa30 : sb3.stackAssignBs = sb0.stackAssignBs) (hSm30 : sb3.stackMmWs = sb0.stackMmWs)
    (hWf30 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb3)
    (hCn3 : ColNormCacheOk P pb sb3.colNormHiWs sb3.colNormOkBs)
    (hm3 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st3 sb3 ⋆ R) m3)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [] extra)
    (hCb3 : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb3.tileF64Ws.getD 0 0#64) sb3.cjWs)
    (hEval3 : EvalCjTopPost P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat st0.cardK.toNat st0.poolM.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb3.tileF64Ws.getD 0 0#64) muB st3.cert.D_lo
      sb3.tileF64Ws sb3.tileClGWs sb3.tileMpMaxWs sb3.tileMpCntWs sb3.cjWs sb3.tmpBetaWs)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        st'.leavesChecked.toNat ≤ st0.leavesChecked.toNat + 1 ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
          st'.sp.toNat
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack' [] extra ∧
        (certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64 →
          0 < st'.sp.toNat ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
              (st'.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs)) →
      Q (ok, ()) m') :
    wp Γ Q X
      (mcPostEvalSub lam0Ptr compPtr certWPtr stPtr ps.n ps.p isScr tBV nFix pos1
        (certWPtr + pos1 * 8#64 + tBV * 8#64)) m3 := by
  unfold mcPostEvalSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hPt30s : L0C1PtEq st3 st0 := hPt30
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hFl3, hK3, hM3, hMd3, hNComps3, _, hStr3, hDm3, _, _⟩ := hPt30
  have hTf23 : sb3.tileF64Ws.getD 2 0#64 = muB := hEval3.2.2.2.2.2.1
  refine wp_join_group (ts := [])
    (fun () mE =>
      ∃ (stE : BwenL0C1StateStruct) (sbE : L0C1Bufs),
        L0C1PtEq stE st0 ∧ stE.poolLen = st0.poolLen ∧ stE.tileCnt = 0#64 ∧
        stE.sp.toNat ≤ st0.maxDepth.toNat ∧
        sbE.poolPHiWs = sb0.poolPHiWs ∧ sbE.poolBetaWs = sb0.poolBetaWs ∧
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sbE ∧
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr stE sbE ⋆ R) mE ∧
        ColNormCacheOk P pb sbE.colNormHiWs sbE.colNormOkBs ∧
        stE.leavesChecked.toNat ≤ st0.leavesChecked.toNat + 1 ∧
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat (decodePool P.p sbE.poolPHiWs sbE.poolBetaWs stE.poolLen.toNat)
          (f64ValRat (certWs.getD 2 0#64))
          (decodeL0C1Stack P.p stE.stride.toNat sbE.stackAssignBs sbE.stackMmWs stE.sp.toNat)
          [] extra ∧
        (certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64 →
          0 < stE.sp.toNat ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p stE.stride.toNat sbE.stackAssignBs sbE.stackMmWs (stE.sp.toNat - 1))
            (sbE.tileF64Ws.getD 0 0#64) sbE.cjWs))
    (fun _ () mE ⟨stE, sbE, hPtE, hplE, htcE, hspE, hPhiE, hBetaE, hWfE, hmE, hCnE, hlcE,
      hInvE, hCbE⟩ => by
      have hmEs : (mcStCells stPtr stE stE.cert.err_code stE.sp stE.curPos stE.leavesChecked
          stE.minDLo ⋆ Shield (L0C1ProbMem probPtr ps pb ⋆
          array64 stE.pPoolPHi sbE.poolPHiWs ⋆ array64 stE.pPoolBeta sbE.poolBetaWs ⋆
          array64 stE.pWork2n sbE.w2nWs ⋆ array64 stE.pColNormHi sbE.colNormHiWs ⋆
          array (t := i8) stE.pColNormOk sbE.colNormOkBs ⋆
          array (t := i8) stE.pStackAssign sbE.stackAssignBs ⋆
          array64 stE.pStackMm sbE.stackMmWs ⋆
          array (t := i8) stE.pTileAssign sbE.tileAssignBs ⋆
          array64 stE.pTileTheta sbE.tileThetaWs ⋆ array64 stE.pTileF64 sbE.tileF64Ws ⋆
          array64 stE.pTileU64 sbE.tileU64Ws ⋆ array64 stE.pTileClG sbE.tileClGWs ⋆
          array64 stE.pTileMpMax sbE.tileMpMaxWs ⋆ array64 stE.pTileMpCnt sbE.tileMpCntWs ⋆
          array64 stE.pCjBuf sbE.cjWs ⋆ array64 stE.pTmpBeta sbE.tmpBetaWs ⋆ R)) mE := by
        unfold L0C1StateMem at hmE; rw [l0c1StMem_split_mc] at hmE; unfold Shield; fperm hmE
      sym => fsteps_nogrp; tactic =>
        let stF := { stE with curPos := pos1 + tBV + nFix + tBV * ps.n }
        refine hQ true stF sbE _ hPtE hplE htcE hspE hPhiE hBetaE hWfE ?_ fun _ =>
          ⟨by dsimp only [stF]; rw [hEndNat]
              exact Nat.le_trans hPosGe (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
           by dsimp only [stF]; rw [hEndNat, hclenEq]; exact hEndFit,
           by dsimp only [stF]; exact hEndNat, hCnE, hlcE, hInvE, hCbE⟩
        unfold L0C1StateMem
        rw [show BwenL0C1StateMem stPtr stF = mcStCells stPtr stE stE.cert.err_code stE.sp
          (pos1 + tBV + nFix + tBV * ps.n) stE.leavesChecked stE.minDLo from
          (l0c1StMem_join_mc stPtr stE stE.cert.err_code stE.sp
            (pos1 + tBV + nFix + tBV * ps.n) stE.leavesChecked stE.minDLo).symm]
        unfold Shield at *; framecalc)
    (fun Js hJs => ?_)
  cases hScr : isScr
  · -- `isScr = false`: `OP_MULTICUT_PRUNE`!
    have hTagNe : certWs.getD (st0.curPos.toNat - 1) 0#64 ≠ 14#64 := by
      intro h; rw [h, hScr] at hIsScrEq; simp at hIsScrEq
    obtain ⟨Rw3, hmRw3⟩ :=
      (certRo_lift (m := m3) (P := L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st3 sb3)
        (by fperm hm3) hRo).2.2
    let Rsh3 : Mem 64 → Prop :=
      Shield (L0C1ProbMem probPtr ps pb ⋆
        array64 st3.pPoolPHi sb3.poolPHiWs ⋆ array64 st3.pPoolBeta sb3.poolBetaWs ⋆
        array64 st3.pWork2n sb3.w2nWs ⋆ array64 st3.pColNormHi sb3.colNormHiWs ⋆
        array (t := i8) st3.pColNormOk sb3.colNormOkBs ⋆
        array (t := i8) st3.pStackAssign sb3.stackAssignBs ⋆ array64 st3.pStackMm sb3.stackMmWs ⋆
        array (t := i8) st3.pTileAssign sb3.tileAssignBs ⋆ array64 st3.pTileTheta sb3.tileThetaWs ⋆
        array64 st3.pTileU64 sb3.tileU64Ws ⋆ array64 st3.pTileClG sb3.tileClGWs ⋆
        array64 st3.pTileMpMax sb3.tileMpMaxWs ⋆ array64 st3.pTileMpCnt sb3.tileMpCntWs ⋆
        array64 st3.pCjBuf sb3.cjWs ⋆ array64 st3.pTmpBeta sb3.tmpBetaWs ⋆ R)
    have hRsh : (mcStCells stPtr st3 st3.cert.err_code st3.sp st3.curPos st3.leavesChecked
        st3.minDLo ⋆ array64 st3.pTileF64 sb3.tileF64Ws ⋆ Rsh3) m3 := by
      unfold L0C1StateMem at hm3; rw [l0c1StMem_split_mc] at hm3
      dsimp only [Rsh3]; unfold Shield; fperm hm3
    have hPack3 : ∀ (errC sp' lc' md' : BitVec 64) (m' : Mem 64),
        (mcStCells stPtr st3 errC sp' st3.curPos lc' md' ⋆
          array64 st3.pTileF64 sb3.tileF64Ws ⋆ Rsh3) m' →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
          { st3 with cert := { st3.cert with err_code := errC },
                     sp := sp', leavesChecked := lc', minDLo := md' } sb3 ⋆ R) m' := by
      intro errC sp' lc' md' m' hm'
      unfold L0C1StateMem; rw [← l0c1StMem_join_mc]
      dsimp only [Rsh3] at hm'; unfold Shield at hm'; fperm hm'
    have htfL : sb3.tileF64Ws.length = 128 := hWf30.2.2.2.2.2.2.2.2.2.1
    have hHdr2 : 2 < certWs.length := Nat.lt_of_lt_of_le (by decide) hHdr
    sym =>
      fsteps_nogrp
      · -- `gap <= tol` true: update `min_D_lo`, `leaves_checked += 1`, `sp -= 1`!
        ftactic =>
          have h1Tf : 1 < sb3.tileF64Ws.length := htfL ▸ (by decide)
          have hgapEq : sb3.tileF64Ws[1]'h1Tf = sb3.tileF64Ws.getD 1 0#64 :=
            getElem_eq_getD sb3.tileF64Ws 0#64 h1Tf rfl
          have htolEq : certWs[2]'hHdr2 = certWs.getD 2 0#64 :=
            getElem_eq_getD certWs 0#64 hHdr2 rfl
          have hgapF : f64IsFinite (sb3.tileF64Ws.getD 1 0#64) = true := hEval3.2.1
          have hgapLe : f64ValRat (sb3.tileF64Ws.getD 1 0#64) ≤
              f64ValRat (certWs.getD 2 0#64) :=
            (fcmpLeaf_eq_rat_le hgapF htolF).mp (by rw [← hgapEq, ← htolEq]; assumption)
          have hInvPop : L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin)
              compId st0.poolM.toNat
              (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolM.toNat)
              (f64ValRat (certWs.getD 2 0#64))
              (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs
                (st0.sp.toNat - 1)) [] extra := by
            have hcons := mc_stack_cons (p := P.p) (stride := st0.stride.toNat)
              (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hspPos
            rw [hplEq, hcons] at hInv0
            exact mc_prune_sound hValid hM1 hmuNN hInv0 hCb3 hEval3 hgapLe
          have hdLoF : f64IsFinite st3.cert.D_lo = true := hEval3.1
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          have hlc1 : (st3.leavesChecked + 1#64).toNat = st0.leavesChecked.toNat + 1 := by
            rw [hlc30, bv64_add_toNat_of_lt (Nat.lt_trans (h1 ▸ hLcWrap) (by decide)), h1]
          have hspm1 : (st3.sp - 1#64).toNat = st0.sp.toNat - 1 := by
            have hle1 : (1#64 : BitVec 64) ≤ st0.sp := BitVec.le_def.mpr hspPos
            rw [hsp30, BitVec.toNat_sub_of_le hle1, h1]
          refine wp_join_group (ts := [])
            (fun () mM =>
              ∃ md' : BitVec 64,
                (mcStCells stPtr st3 st3.cert.err_code st3.sp st3.curPos
                  st3.leavesChecked md' ⋆ array64 st3.pTileF64 sb3.tileF64Ws ⋆ Rsh3) mM)
            (fun _ () mM ⟨md', hmM⟩ => by
              sym => fsteps_nogrp; tactic =>
                refine ⟨{ st3 with sp := st3.sp - 1#64,
                                   leavesChecked := st3.leavesChecked + 1#64,
                                   minDLo := md' }, sb3, hPt30s, hpl30, htc30,
                  by dsimp only; rw [hspm1]; exact Nat.le_trans (Nat.sub_le _ 1) hspLe,
                  hPhi30, hBeta30, hWf30,
                  hPack3 st3.cert.err_code (st3.sp - 1#64) (st3.leavesChecked + 1#64) md' _
                    (by framecalc),
                  hCn3, by dsimp only; rw [hlc1]; exact Nat.le_refl _,
                  by dsimp only; rw [hPhi30, hBeta30, hpl30, hplEq, hStr3, hSa30, hSm30, hspm1]
                     exact hInvPop,
                  fun h => absurd h hTagNe⟩)
            (fun Jm hJm => ?_)
          refine wp_join_same (ts := []) (fun () => True)
            (fun _ () _ => by
              sym => fsteps_nogrp; tactic => exact ⟨st3.cert.D_lo, by framecalc⟩)
            (fun Jset hJset => ?_)
          sym =>
            fsteps_nogrp
            · tactic => trivial
            · tactic => trivial
            · tactic => exact ⟨st3.minDLo, by framecalc⟩
      · -- `gap <= tol` false: `err_code = 6`, return `false`!
        tactic =>
          exact hQ false { st3 with cert := { st3.cert with err_code := 6#64 } } sb3 _
            hPt30s hpl30 htc30 (by rw [hsp30]; exact hspLe) hPhi30 hBeta30 hWf30
            (hPack3 6#64 st3.sp st3.leavesChecked st3.minDLo _ (by framecalc))
            (fun h => nomatch h)
  · -- `isScr = true`: `OP_MULTICUT_SCREEN` → call `l0c1_apply_screen_ops`!
    let Rscr : Mem 64 → Prop := L0C1ProbMem probPtr ps pb ⋆ R
    have hRoScr : L0C1CertRo st3.flags lam0Ptr compPtr
        (certWPtr + pos1 * 8#64 + tBV * 8#64) lam0Ws compWs
        ((certWs.drop (pos1.toNat + tBV.toNat)).take nFix.toNat) Rscr := by
      intro mR hmR
      dsimp only [Rscr] at hmR
      rw [sep_iff] at hmR
      rcases hmR with ⟨mP, mR0, rfl, hdisj, hP, hR0⟩
      obtain ⟨⟨Rl, hRl⟩, hC, ⟨Rw, hRw⟩⟩ := hRo mR0 hR0
      refine ⟨⟨L0C1ProbMem probPtr ps pb ⋆ Rl, by
          have h1 : (L0C1ProbMem probPtr ps pb ⋆ (array64 lam0Ptr lam0Ws ⋆ Rl)) (mP.union mR0) :=
            sep_iff.mpr ⟨mP, mR0, rfl, hdisj, hP, hRl⟩
          fperm h1⟩,
        fun hcd => by
          rw [hFl3] at hcd
          obtain ⟨Rc, hRc⟩ := hC hcd
          exact ⟨L0C1ProbMem probPtr ps pb ⋆ Rc, by
            have h1 : (L0C1ProbMem probPtr ps pb ⋆ (array64 compPtr compWs ⋆ Rc)) (mP.union mR0) :=
              sep_iff.mpr ⟨mP, mR0, rfl, hdisj, hP, hRc⟩
            fperm h1⟩,
        by
          rw [hFixPtr]
          obtain ⟨R', hR'⟩ := array64_slice_ro hRw (off := pos1.toNat + tBV.toNat)
            (len := nFix.toNat) (Nat.le_trans (Nat.le_add_right _ _) hEndFit)
          exact ⟨L0C1ProbMem probPtr ps pb ⋆ R', by
            have h1 : (L0C1ProbMem probPtr ps pb ⋆
              (array64 (certWPtr + BitVec.ofNat 64 (8 * (pos1.toNat + tBV.toNat)))
                ((certWs.drop (pos1.toNat + tBV.toNat)).take nFix.toNat) ⋆ R')) (mP.union mR0) :=
              sep_iff.mpr ⟨mP, mR0, rfl, hdisj, hP, hR'⟩
            fperm h1⟩⟩
    rw [wp_jnz]; constructor
    · intro _
      refine head_wp_call
        (vs := (ps.p, lam0Ptr, compPtr, certWPtr + pos1 * 8#64 + tBV * 8#64, nFix, stPtr, ())) rfl
        (hApplyScr _ _ _ _
          ⟨P, lam0Ws, compWs, (certWs.drop (pos1.toNat + tBV.toNat)).take nFix.toNat,
            st3, sb3, f64ValRat (certWs.getD 2 0#64), extra, Rscr, by dsimp only [Rscr]; fperm hm3,
            hRoScr, hPp, hVal.hp1, hpM, hlam0L, by rw [hFl3]; exact hcompL,
            by rw [List.length_take, List.length_drop]
               exact Nat.le_min.mpr ⟨Nat.le_refl _,
                 Nat.le_sub_of_add_le' (Nat.le_trans (Nat.le_add_right _ _) hEndFit)⟩,
            hnFixLe, by rw [hM3, hMd3]; exact hWf30,
            by rw [hStr3]; exact hStrEq, by rw [hK3]; exact hKLe, by rw [hM3]; exact hM1,
            by rw [hM3]; exact hMM, by rw [hpl30, hplEq, hM3],
            by rw [hsp30]; exact hspPos, by rw [hsp30, hMd3]; exact hspLe,
            by rw [hMd3]; exact hmdLe, htc30, htolNN, by rw [hTf23]; exact hmuF,
            by rw [hTf23]; exact hmuNN,
            ⟨by rw [hFl3, hNComps3]; exact hValid, hlam0Fin,
              by rw [hFl3, hK3, hDm3, hM3, hPhi30, hBeta30, hpl30, hStr3, hSa30, hSm30, hsp30]
                 exact hInv0,
              by rw [hStr3, hSa30, hSm30, hsp30]; exact hCb3,
              by rw [hFl3, hNComps3, hK3, hM3, hStr3, hSa30, hSm30, hsp30, hPhi30, hTf23]
                 exact hEval3⟩,
            fun ok4 st4 sb4 m4 hPt4 hpl4 hsp4 htc4 hcur4 hlc4 hmd4 hPhi4 hBeta4 hCnH4 hCnO4
              hTf4 hCj4 hWf4 hm4 hPost4 => ?_⟩)
      have hPt40 := l0c1PtEq_trans hPt4 hPt30s
      have hWf40 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb4 := by
        rw [← hM3, ← hMd3]; exact hWf4
      have hm4' : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st4 sb4 ⋆ R) m4 := by
        dsimp only [Rscr] at hm4; fperm hm4
      cases ok4
      · dsimp only; rw [wp_jnz]; constructor
        · intro h; cases h
        · intro _; rw [wp_ret]
          exact hQ false st4 sb4 m4 hPt40 (hpl4.trans hpl30) htc4
            (by rw [hsp4, hsp30]; exact hspLe) (hPhi4.trans hPhi30) (hBeta4.trans hBeta30)
            hWf40 hm4' (fun h => nomatch h)
      obtain ⟨hInv4, hCb4⟩ := hPost4 rfl
      dsimp only; rw [wp_jnz]; constructor
      · intro _; rw [wp_jump]
        exact hJs () m4 ⟨st4, sb4, hPt40, hpl4.trans hpl30, htc4,
          by rw [hsp4, hsp30]; exact hspLe, hPhi4.trans hPhi30, hBeta4.trans hBeta30,
          hWf40, hm4', by rw [hCnH4, hCnO4]; exact hCn3,
          by rw [hlc4, hlc30]; exact Nat.le_succ _,
          by rw [hFl3, hK3, hDm3, hM3] at hInv4; exact hInv4,
          fun _ => ⟨by rw [hsp4, hsp30]; exact hspPos, hCb4⟩⟩
      · intro h; cases h
    · intro h; cases h

/-! ## 4a. After `l0c1_mc_fill_cj` (`l0c1_eval_cj_top` + Post-Eval Tail) -/

private theorem mc_after_fill_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr pos1 muB tBV nFix : BitVec 64}
    {isScr : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 st2 : BwenL0C1StateStruct} {sb0 sb2 : L0C1Bufs} {extra : RVec P.p → Prop}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P) (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplEq : st0.poolLen = st0.poolM) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (hLcWrap : st0.leavesChecked.toNat + 1 < 2 ^ 60)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hIsScrEq : isScr = (certWs.getD (st0.curPos.toNat - 1) 0#64 == 14#64))
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hnFixLe : nFix.toNat ≤ 2 * P.p) (hPosGe : st0.curPos.toNat ≤ pos1.toNat)
    (hEndNat : (pos1 + tBV + nFix + tBV * ps.n).toNat =
      pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n)
    (hEndFit : pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n ≤ certWs.length)
    (hFixPtr : certWPtr + pos1 * 8#64 + tBV * 8#64 =
      certWPtr + BitVec.ofNat 64 (8 * (pos1.toNat + tBV.toNat)))
    (hPt20 : L0C1PtEq st2 st0) (hpl20 : st2.poolLen = st0.poolLen)
    (hsp20 : st2.sp = st0.sp) (htc20 : st2.tileCnt = 0#64)
    (hlc20 : st2.leavesChecked = st0.leavesChecked) (hmd20 : st2.minDLo = st0.minDLo)
    (hPhi20 : sb2.poolPHiWs = sb0.poolPHiWs) (hBeta20 : sb2.poolBetaWs = sb0.poolBetaWs)
    (hSa20 : sb2.stackAssignBs = sb0.stackAssignBs) (hSm20 : sb2.stackMmWs = sb0.stackMmWs)
    (hFitFin : f64IsFinite (sb2.tileF64Ws.getD 0 0#64) = true)
    (hWf20 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb2)
    (hCn2 : ColNormCacheOk P pb sb2.colNormHiWs sb2.colNormOkBs)
    (hm2 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st2 sb2 ⋆ R) m2)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [] extra)
    (hCb2 : CachedDualBound P (fun k => f64ValRat (lam0Ws.getD k.val 0#64))
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb2.tileF64Ws.getD 0 0#64) sb2.cjWs)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        st'.leavesChecked.toNat ≤ st0.leavesChecked.toNat + 1 ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
          st'.sp.toNat
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack' [] extra ∧
        (certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64 →
          0 < st'.sp.toNat ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
              (st'.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs)) →
      Q (ok, ()) m') :
    wp Γ Q X
      (mcAfterFillSub probPtr lam0Ptr compPtr certWPtr stPtr ps.n ps.p isScr muB tBV nFix pos1
        (certWPtr + pos1 * 8#64 + tBV * 8#64)) m2 := by
  unfold mcAfterFillSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hDualRo := certRo_to_dualRo hRo
  have hPt20s : L0C1PtEq st2 st0 := hPt20
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hFl2, hK2, hM2, hMd2, hNComps2, _, hStr2, _, _, _⟩ := hPt20
  have hwfTop : L0C1NodeWf st0.flags compId
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1)) := by
    have hcons := mc_stack_cons (p := P.p) (stride := st0.stride.toNat)
      (sa := sb0.stackAssignBs) (sm := sb0.stackMmWs) hspPos
    rw [hcons] at hInv0; exact hInv0.2.1 _ List.mem_cons_self
  have hPoolMFin : f64IsFinite (sb0.poolPHiWs.getD (st0.poolM.toNat - 1) 0#64) = true :=
    (hPoolFin (st0.poolM.toNat - 1) (by rw [hplEq]; exact n_sub1_lt hM1)).1
  have hCallEval : ∀ Q' : Post [.bool],
      (∀ (ok3 : Bool) (st3 : BwenL0C1StateStruct) (sb3 : L0C1Bufs) (m3 : Mem 64),
        L0C1PtEq st3 st2 → st3.poolLen = st2.poolLen → st3.sp = st2.sp →
        st3.tileCnt = st2.tileCnt → st3.curPos = st2.curPos →
        st3.leavesChecked = st2.leavesChecked → st3.minDLo = st2.minDLo →
        sb3.poolPHiWs = sb2.poolPHiWs → sb3.poolBetaWs = sb2.poolBetaWs →
        sb3.colNormHiWs = sb2.colNormHiWs → sb3.colNormOkBs = sb2.colNormOkBs →
        sb3.stackAssignBs = sb2.stackAssignBs → sb3.stackMmWs = sb2.stackMmWs →
        sb3.cjWs = sb2.cjWs →
        L0C1BufsWf P.n P.p st2.poolM.toNat st2.maxDepth.toNat sb3 →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st3 sb3 ⋆ R) m3 →
        (ok3 = true →
          (∀ k, P.p ≤ k → sb3.tileClGWs.getD k 0#64 = sb2.tileClGWs.getD k 0#64) ∧
          EvalCjTopPost P lam0 st2.flags st2.nComps.toNat st2.cardK.toNat st2.poolM.toNat
            (fun k => if l0c1HasCompDist st2.flags then (compWs.getD k.val 0#64).toNat else 0)
            (decodeL0C1Node P.p st2.stride.toNat sb2.stackAssignBs sb2.stackMmWs (st2.sp.toNat - 1))
            sb2.poolPHiWs (sb2.tileF64Ws.getD 0 0#64) muB st3.cert.D_lo
            sb3.tileF64Ws sb3.tileClGWs sb3.tileMpMaxWs sb3.tileMpCntWs sb3.cjWs sb3.tmpBetaWs) →
        Q' (ok3, ()) m3) →
      Γ "l0c1_eval_cj_top" [i64, i64, i64, f64, i64] [.bool]
        (probPtr, lam0Ptr, compPtr, muB, stPtr, ()) m2 Q' X := fun Q' hPost =>
    hEvalCj _ _ _ _ ⟨ps, pb, P, lam0Ws, compWs, st2, sb2, R, hm2,
      by rw [hFl2]; exact hDualRo, hVal, hlam0L,
      by rw [hFl2]; exact hcompL, by rw [hM2, hMd2]; exact hWf20, by rw [hStr2]; exact hStrEq,
      by rw [hK2]; exact hKLe, by rw [hM2]; exact hM1, by rw [hM2]; exact hMM,
      by rw [hpl20, hplEq, hM2], by rw [hsp20]; exact hspPos,
      by rw [hsp20, hMd2]; exact hspLe, by rw [hMd2]; exact hmdLe, hmuF, hmuNN, hFitFin,
      by rw [hPhi20, hM2]; exact hPoolMFin,
      ⟨by rw [hFl2, hNComps2]; exact hValid, hlam0Fin,
        by rw [hFl2, hStr2, hSa20, hSm20, hsp20]; exact hwfTop⟩, hPost⟩
  refine head_wp_call (vs := (probPtr, lam0Ptr, compPtr, muB, stPtr, ())) rfl
    (hCallEval _ fun ok3 st3 sb3 m3 hPt3 hpl3 hsp3 htc3 hcur3 hlc3 hmd3 hPhi3 hBeta3 hCnH3 hCnO3
      hSa3 hSm3 hCj3 hWf3 hm3 hPost3 => ?_)
  have hPt30 := l0c1PtEq_trans hPt3 hPt20s
  have hWf30 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb3 := by
    rw [← hM2, ← hMd2]; exact hWf3
  have hpl30 : st3.poolLen = st0.poolLen := hpl3.trans hpl20
  have hsp30 : st3.sp = st0.sp := hsp3.trans hsp20
  have htc30 : st3.tileCnt = 0#64 := htc3.trans htc20
  have hlc30 : st3.leavesChecked = st0.leavesChecked := hlc3.trans hlc20
  have hmd30 : st3.minDLo = st0.minDLo := hmd3.trans hmd20
  have hPhi30 : sb3.poolPHiWs = sb0.poolPHiWs := hPhi3.trans hPhi20
  have hBeta30 : sb3.poolBetaWs = sb0.poolBetaWs := hBeta3.trans hBeta20
  have hSa30 : sb3.stackAssignBs = sb0.stackAssignBs := hSa3.trans hSa20
  have hSm30 : sb3.stackMmWs = sb0.stackMmWs := hSm3.trans hSm20
  cases ok3
  · apply wp_jnz_false; rw [wp_ret]
    exact hQ false st3 sb3 m3 hPt30 hpl30 htc30 (by rw [hsp30]; exact hspLe)
      hPhi30 hBeta30 hWf30 hm3 (fun h => nomatch h)
  have hEval3' := (hPost3 rfl).2
  have hEval3 : EvalCjTopPost P lam0 st0.flags st0.nComps.toNat st0.cardK.toNat
      st0.poolM.toNat compId
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      sb0.poolPHiWs (sb2.tileF64Ws.getD 0 0#64) muB st3.cert.D_lo
      sb3.tileF64Ws sb3.tileClGWs sb3.tileMpMaxWs sb3.tileMpCntWs sb3.cjWs sb3.tmpBetaWs := by
    rwa [hFl2, hNComps2, hK2, hM2, hStr2, hSa20, hSm20, hsp20, hPhi20] at hEval3'
  have hTf03 : sb3.tileF64Ws.getD 0 0#64 = sb2.tileF64Ws.getD 0 0#64 := hEval3.2.2.2.2.1
  have hCb3 : CachedDualBound P lam0
      (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
      (sb3.tileF64Ws.getD 0 0#64) sb3.cjWs := by rw [hTf03, hCj3]; exact hCb2
  have hCn3 : ColNormCacheOk P pb sb3.colNormHiWs sb3.colNormOkBs := by
    rw [hCnH3, hCnO3]; exact hCn2
  rw [← hTf03] at hEval3
  apply wp_jnz_true
  fsplit_wp (mc_post_eval_wp hApplyScr hRo hVal hPp hpM hlam0L hcompL hclenEq hHdr hclen58
    htolF htolNN hStrEq hKLe hM1 hMM hplEq hspPos hspLe hmdLe hLcWrap hValid
    hlam0Fin hIsScrEq hmuF hmuNN hnFixLe hPosGe hEndNat hEndFit hFixPtr hPt30 hpl30 hsp30
    htc30 hlc30 hmd30 hPhi30 hBeta30 hSa30 hSm30 hWf30 hCn3 hm3 hInv0 hCb3 hEval3 hQ)

/-! ## 4b. Prep + Fill Calls (`l0c1_mc_prep_cuts`, `l0c1_mc_fill_cj`) -/

private theorem mc_calls_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hMcPrep : Γ.Has "l0c1_mc_prep_cuts" l0c1McPrepCutsSpec)
    (hMcFill : Γ.Has "l0c1_mc_fill_cj" l0c1McFillCjSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr pos1 muB tBV nFix : BitVec 64}
    {isScr : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {extra : RVec P.p → Prop}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplEq : st0.poolLen = st0.poolM) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htc0 : st0.tileCnt = 0#64)
    (hLcWrap : st0.leavesChecked.toNat + 1 < 2 ^ 60)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hWf0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hm0 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) m0)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [] extra)
    (hIsScrEq : isScr = (certWs.getD (st0.curPos.toNat - 1) 0#64 == 14#64))
    (hmuF : f64IsFinite muB = true) (hmuNN : 0 ≤ f64ValRat muB)
    (hT1 : 1 ≤ tBV.toNat) (hT16 : tBV.toNat ≤ l0c1TileB)
    (hnFixLe : nFix.toNat ≤ 2 * P.p) (hPosGe : st0.curPos.toNat ≤ pos1.toNat)
    (hEndFit : pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n ≤ certWs.length)
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        st'.curPos.toNat = pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        st'.leavesChecked.toNat ≤ st0.leavesChecked.toNat + 1 ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
          st'.sp.toNat
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack' [] extra ∧
        (certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64 →
          0 < st'.sp.toNat ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
              (st'.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs)) →
      Q (ok, ()) m') :
    wp Γ Q X
      (mcCallsSub probPtr lam0Ptr compPtr certWPtr stPtr ps.n ps.p isScr muB tBV nFix pos1) m0 := by
  unfold mcCallsSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  have hDualRo := certRo_to_dualRo hRo
  have hEnd58 : pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n < 2 ^ 58 :=
    Nat.lt_of_le_of_lt hEndFit hclen58
  have hPtn58 : pos1.toNat + tBV.toNat + nFix.toNat < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hEnd58
  have hPt58 : pos1.toNat + tBV.toNat < 2 ^ 58 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hPtn58
  have hPosT : (pos1 + tBV).toNat = pos1.toNat + tBV.toNat :=
    bv64_add_toNat_of_lt (n_lt64_of_58 hPt58)
  have hPosTN : (pos1 + tBV + nFix).toNat = pos1.toNat + tBV.toNat + nFix.toNat := by
    rw [bv64_add_toNat_of_lt (hPosT ▸ n_lt64_of_58 hPtn58), hPosT]
  have hTN : (tBV * ps.n).toNat = tBV.toNat * P.n := by
    have h1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul hT16 hnM)
      (by decide : l0c1TileB * bwenMaxDim < 2 ^ 64)
    rw [← hPn]; exact bv64_mul_toNat_of_lt (hPn ▸ h1)
  have hEndNat : (pos1 + tBV + nFix + tBV * ps.n).toNat =
      pos1.toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n := by
    rw [bv64_add_toNat_of_lt (by rw [hPosTN, hTN]; exact n_lt64_of_58 hEnd58), hPosTN, hTN]
  have hWPtr : certWPtr + pos1 * 8#64 = certWPtr + BitVec.ofNat 64 (8 * pos1.toNat) :=
    mc_ptr_eq rfl (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hPt58)
  have hFixPtr : certWPtr + pos1 * 8#64 + tBV * 8#64 =
      certWPtr + BitVec.ofNat 64 (8 * (pos1.toNat + tBV.toNat)) :=
    mc_ptr2_eq rfl rfl hPt58
  have hThPtr : certWPtr + pos1 * 8#64 + tBV * 8#64 + nFix * 8#64 =
      certWPtr + BitVec.ofNat 64 (8 * (pos1.toNat + tBV.toNat + nFix.toNat)) :=
    mc_ptr3_eq rfl rfl rfl hPtn58
  have hFitW : pos1.toNat + tBV.toNat ≤ certWs.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hEndFit)
  have hPrepRo : ∀ mR, R mR →
      (∃ Rw, (array64 (certWPtr + pos1 * 8#64) ((certWs.drop pos1.toNat).take tBV.toNat) ⋆ Rw) mR) ∧
      (∃ Rt, (array64 (certWPtr + pos1 * 8#64 + tBV * 8#64 + nFix * 8#64)
        ((certWs.drop (pos1.toNat + tBV.toNat + nFix.toNat)).take (tBV.toNat * P.n)) ⋆ Rt) mR) := by
    intro mR hmR
    obtain ⟨Rw, hmRw⟩ := (hRo mR hmR).2.2
    rw [hThPtr, hWPtr]
    exact ⟨array64_slice_ro hmRw hFitW, array64_slice_ro hmRw hEndFit⟩
  have hCallPrep : ∀ Q' : Post [.bool],
      (∀ (ok1 : Bool) (st1 : BwenL0C1StateStruct) (sb1 : L0C1Bufs) (m1 : Mem 64),
        L0C1PtEq st1 st0 → st1.poolLen = st0.poolLen → st1.sp = st0.sp →
        st1.tileCnt = st0.tileCnt → st1.curPos = st0.curPos →
        st1.leavesChecked = st0.leavesChecked → st1.minDLo = st0.minDLo →
        sb1.poolPHiWs = sb0.poolPHiWs → sb1.poolBetaWs = sb0.poolBetaWs →
        sb1.colNormHiWs = sb0.colNormHiWs → sb1.colNormOkBs = sb0.colNormOkBs →
        sb1.stackAssignBs = sb0.stackAssignBs → sb1.stackMmWs = sb0.stackMmWs →
        L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb1 →
        (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st1 sb1 ⋆ R) m1 →
        (ok1 = true → McPrepCutsPost P tBV.toNat st0.nCoeffHi sb1.tileThetaWs sb1.tileF64Ws) →
        Q' (ok1, ()) m1) →
      Γ "l0c1_mc_prep_cuts" [i64, i64, i64, i64, i64] [.bool]
        (probPtr, certWPtr + pos1 * 8#64, certWPtr + pos1 * 8#64 + tBV * 8#64 + nFix * 8#64,
          tBV, stPtr, ()) m0 Q' X := fun Q' hPost =>
    hMcPrep _ _ _ _ ⟨ps, pb, P, (certWs.drop pos1.toNat).take tBV.toNat,
      (certWs.drop (pos1.toNat + tBV.toNat + nFix.toNat)).take (tBV.toNat * P.n),
      st0, sb0, R, hm0, hPrepRo, hVal, hT1, hT16,
      by rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hFitW)],
      by rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hEndFit)],
      hWf0, hCs, hPost⟩
  sym => fsteps_nogrp; ftactic =>
    refine head_wp_call
      (vs := (probPtr, certWPtr + pos1 * 8#64,
        certWPtr + pos1 * 8#64 + tBV * 8#64 + nFix * 8#64, tBV, stPtr, ())) rfl
      (hCallPrep _ fun ok1 st1 sb1 m1 hPt1 hpl1 hsp1 htc1 hcur1 hlc1 hmd1 hPhi1 hBeta1 hCnH1 hCnO1
        hSa1 hSm1 hWf1 hm1 hPost1 => ?_)
    cases ok1
    · apply wp_jnz_false; rw [wp_ret]
      exact hQ false st1 sb1 m1 hPt1 hpl1 (htc1.trans htc0) (by rw [hsp1]; exact hspLe)
        hPhi1 hBeta1 hWf1 hm1 (fun h => nomatch h)
    have hPrepPost := hPost1 rfl
    have hPt1s : L0C1PtEq st1 st0 := hPt1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hM1', hMd1, _, _, hStr1, _, hNch1, hEn1⟩ := hPt1
    have hCallFill : ∀ Q' : Post [.bool],
        (∀ (ok2 : Bool) (st2 : BwenL0C1StateStruct) (sb2 : L0C1Bufs) (m2 : Mem 64),
          L0C1PtEq st2 st1 → st2.poolLen = st1.poolLen → st2.sp = st1.sp →
          st2.tileCnt = st1.tileCnt → st2.curPos = st1.curPos →
          st2.leavesChecked = st1.leavesChecked → st2.minDLo = st1.minDLo →
          sb2.poolPHiWs = sb1.poolPHiWs → sb2.poolBetaWs = sb1.poolBetaWs →
          sb2.stackAssignBs = sb1.stackAssignBs → sb2.stackMmWs = sb1.stackMmWs →
          sb2.tileF64Ws.getD 0 0#64 = sb1.tileF64Ws.getD 0 0#64 →
          L0C1BufsWf P.n P.p st1.poolM.toNat st1.maxDepth.toNat sb2 →
          (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st2 sb2 ⋆ R) m2 →
          (ok2 = true →
            ColNormCacheOk P pb sb2.colNormHiWs sb2.colNormOkBs ∧
            CachedDualBound P lam0
              (decodeL0C1Node P.p st1.stride.toNat sb1.stackAssignBs sb1.stackMmWs
                (st1.sp.toNat - 1))
              (sb2.tileF64Ws.getD 0 0#64) sb2.cjWs) →
          Q' (ok2, ()) m2) →
        Γ "l0c1_mc_fill_cj" [i64, i64, i64] [.bool] (probPtr, tBV, stPtr, ()) m1 Q' X :=
      fun Q' hPost =>
        hMcFill _ _ _ _ ⟨ps, pb, P, lam0, st1, sb1, R, hm1, hVal, by rw [hM1', hMd1]; exact hWf1,
          by rw [hStr1]; exact hStrEq, by rw [hsp1]; exact hspPos,
          by rw [hsp1, hMd1]; exact hspLe, by rw [hMd1]; exact hmdLe,
          by rw [hNch1, hEn1]; exact hCs, by rw [hCnH1, hCnO1]; exact hCn0,
          by rw [hNch1]; exact hPrepPost, hPost⟩
    refine wp_jnz_true (head_wp_call (vs := (probPtr, tBV, stPtr, ())) rfl
      (hCallFill _ fun ok2 st2 sb2 m2 hPt2 hpl2 hsp2 htc2 hcur2 hlc2 hmd2 hPhi2 hBeta2 hSa2 hSm2
        hTf02 hWf2 hm2 hPost2 => ?_))
    have hPt20 := l0c1PtEq_trans hPt2 hPt1s
    have hWf20 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb2 := by
      rw [← hM1', ← hMd1]; exact hWf2
    cases ok2
    · apply wp_jnz_false; rw [wp_ret]
      exact hQ false st2 sb2 m2 hPt20 (hpl2.trans hpl1) ((htc2.trans htc1).trans htc0)
        (by rw [hsp2, hsp1]; exact hspLe) (hPhi2.trans hPhi1) (hBeta2.trans hBeta1)
        hWf20 hm2 (fun h => nomatch h)
    obtain ⟨hCn2, hCb2'⟩ := hPost2 rfl
    have hCb2 : CachedDualBound P lam0
        (decodeL0C1Node P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs (st0.sp.toNat - 1))
        (sb2.tileF64Ws.getD 0 0#64) sb2.cjWs := by
      rwa [hStr1, hSa1, hSm1, hsp1] at hCb2'
    apply wp_jnz_true
    exact mc_after_fill_wp hEvalCj hApplyScr hRo hVal hPp hpM hlam0L hcompL hclenEq
      hHdr hclen58 htolF htolNN hStrEq hKLe hM1 hMM hplEq hspPos hspLe hmdLe hLcWrap
      hPoolFin hValid hlam0Fin hIsScrEq hmuF hmuNN hnFixLe hPosGe hEndNat hEndFit hFixPtr
      hPt20 (hpl2.trans hpl1) (hsp2.trans hsp1) ((htc2.trans htc1).trans htc0)
      (hlc2.trans hlc1) (hmd2.trans hmd1) (hPhi2.trans hPhi1) (hBeta2.trans hBeta1)
      (hSa2.trans hSa1) (hSm2.trans hSm1) (by rw [hTf02]; exact hPrepPost.2.2.2.2.1)
      hWf20 hCn2 hm2 hInv0 hCb2 hQ

/-! ## 5. Guard 3 (`mu`, `T`, `n_fix`, payload bounds) -/

private theorem mc_guard3_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hMcPrep : Γ.Has "l0c1_mc_prep_cuts" l0c1McPrepCutsSpec)
    (hMcFill : Γ.Has "l0c1_mc_fill_cj" l0c1McFillCjSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr hdrW muB tBV nFix : BitVec 64}
    {isScr : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {extra : RVec P.p → Prop}
    {R Rsh0 : Mem 64 → Prop} {mem : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplEq : st0.poolLen = st0.poolM) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htc0 : st0.tileCnt = 0#64)
    (hLcWrap : st0.leavesChecked.toNat + 1 < 2 ^ 60)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hWf0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hm0 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) mem)
    (hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆
      mcStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos st0.leavesChecked st0.minDLo ⋆
      Rsh0) mem)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [] extra)
    (hIsScrEq : isScr = (certWs.getD (st0.curPos.toNat - 1) 0#64 == 14#64))
    (hPosHdr : (st0.curPos + hdrW).toNat = st0.curPos.toNat + hdrW.toNat)
    (hPosHdrLe : st0.curPos.toNat + hdrW.toNat ≤ certWs.length)
    (hnFix0 : isScr = false → nFix = 0#64)
    (htEq : tBV = certWs.getD (st0.curPos.toNat + 1) 0#64)
    (hnFixT : isScr = true → nFix = certWs.getD (st0.curPos.toNat + 2) 0#64)
    (hHdrT : isScr = true → hdrW = 3#64) (hHdrF : isScr = false → hdrW = 2#64)
    (hErr0 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
        mcStCells stPtr st0 errC st0.sp st0.curPos st0.leavesChecked st0.minDLo ⋆ Rsh0) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        ((certWs.getD (st0.curPos.toNat - 1) 0#64 = 13#64 ∨
          certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64) →
          st'.curPos.toNat = st0.curPos.toNat +
            l0c1OpBodyWords P.n P.p certWs (certWs.getD (st0.curPos.toNat - 1) 0#64)
              st0.curPos.toNat) ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        st'.leavesChecked.toNat ≤ st0.leavesChecked.toNat + 1 ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
          st'.sp.toNat
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack' [] extra ∧
        (certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64 →
          0 < st'.sp.toNat ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
              (st'.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs)) →
      Q (ok, ()) m') :
    wp Γ Q X
      (mcGuard3Sub probPtr lam0Ptr compPtr certWPtr clenW stPtr st0.curPos ps.n ps.p isScr hdrW
        muB tBV nFix) mem := by
  unfold mcGuard3Sub
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_same (ts := []) (fun () => True)
      (fun _ () _ => by sym => fsteps_nogrp; tactic => exact hErr0 8#64 _ (by framecalc))
      (fun Je3 hJe3 => ?_)
    sym =>
      fsteps_nogrp
      · tactic => trivial
      · tactic => trivial
      · -- `is_finite(mu)` & `mu >= 0` & `T != 0` & `T <= 16`!
        ftactic =>
          have hmuF : f64IsFinite muB = true := (f64IsFinite_iff_expMask _).mpr (by assumption)
          have hmuNN : 0 ≤ f64ValRat muB := f64Ge_zero_of_cmp hmuF (by assumption)
          have hTNe0 : tBV ≠ 0#64 := by assumption
          have hT1 : 1 ≤ tBV.toNat := bv_pos_of_ne0 hTNe0
          have hT16 : tBV.toNat ≤ l0c1TileB := Nat.le_of_not_lt (by assumption)
          refine wp_join_same (ts := []) (fun () => nFix.toNat ≤ 2 * P.p)
            (fun _ () hnFixLe => ?_)
            (fun Jscr hJscr => by
              sym =>
                fsteps_nogrp
                · tactic => trivial
                · tactic => trivial
                · tactic =>
                    have hle : nFix.toNat ≤ 2 * ps.p.toNat % 2 ^ 64 := by assumption
                    rw [hPp, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hpM)
                      (by decide))] at hle
                    exact hle
                · tactic =>
                    have hF : isScr = false := by assumption
                    rw [hnFix0 hF]; simp)
          have hTNBd : tBV.toNat * P.n < 2 ^ 25 :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul hT16 hnM) (by decide)
          have hTN : (tBV * ps.n).toNat = tBV.toNat * P.n := by
            rw [← hPn]; exact bv64_mul_toNat_of_lt (hPn ▸ Nat.lt_trans hTNBd (by decide))
          have hPosHdr58 : (st0.curPos + hdrW).toNat < 2 ^ 58 :=
            hPosHdr ▸ Nat.lt_of_le_of_lt hPosHdrLe hclen58
          have hSumT : (st0.curPos + hdrW + tBV).toNat =
              (st0.curPos + hdrW).toNat + tBV.toNat :=
            bv64_add_toNat_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hPosHdr58 hT16)
              (by decide))
          have hSumTN : (st0.curPos + hdrW + tBV + nFix).toNat =
              (st0.curPos + hdrW).toNat + tBV.toNat + nFix.toNat := by
            have hlt : (st0.curPos + hdrW).toNat + tBV.toNat + nFix.toNat < 2 ^ 64 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
                (Nat.add_lt_add_of_lt_of_le hPosHdr58 hT16)
                (Nat.le_trans hnFixLe (Nat.mul_le_mul_left 2 hpM))) (by decide)
            rw [bv64_add_toNat_of_lt (hSumT ▸ hlt), hSumT]
          have hSumAll : (st0.curPos + hdrW + tBV + nFix + tBV * ps.n).toNat =
              (st0.curPos + hdrW).toNat + tBV.toNat + nFix.toNat + tBV.toNat * P.n := by
            have hlt : (st0.curPos + hdrW).toNat + tBV.toNat + nFix.toNat +
                tBV.toNat * P.n < 2 ^ 64 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add_of_lt_of_le
                (Nat.add_lt_add_of_lt_of_le hPosHdr58 hT16)
                (Nat.le_trans hnFixLe (Nat.mul_le_mul_left 2 hpM))) hTNBd) (by decide)
            rw [bv64_add_toNat_of_lt (by rw [hSumTN, hTN]; exact hlt), hSumTN, hTN]
          sym =>
            fsteps_nogrp
            · tactic => trivial
            · ftactic =>
                have hPosGe : st0.curPos.toNat ≤ (st0.curPos + hdrW).toNat :=
                  hPosHdr ▸ Nat.le_add_right _ _
                have hEndFit : (st0.curPos + hdrW).toNat + tBV.toNat + nFix.toNat +
                    tBV.toNat * P.n ≤ certWs.length := by
                  rw [hPosHdr, ← hPn, ← hclenEq]; exact (by assumption)
                have hQMc : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs)
                    (m' : Mem 64),
                    L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 →
                    st'.sp.toNat ≤ st0.maxDepth.toNat →
                    sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
                    L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
                    (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
                    (ok = true →
                      st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
                      st'.curPos.toNat = (st0.curPos + hdrW).toNat + tBV.toNat + nFix.toNat +
                        tBV.toNat * P.n ∧
                      ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
                      st'.leavesChecked.toNat ≤ st0.leavesChecked.toNat + 1 ∧
                      let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
                      let compId : Fin P.p → Nat := fun k =>
                        if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
                      let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
                      let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs
                        sb'.stackMmWs st'.sp.toNat
                      L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
                        st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack' [] extra ∧
                      (certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64 →
                        0 < st'.sp.toNat ∧
                        CachedDualBound P lam0
                          (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
                            (st'.sp.toNat - 1))
                          (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs)) →
                    Q (ok, ()) m' := by
                  intro ok st' sb' m' h1 h2 h3 h4 h5 h6 hwf hm' hok
                  refine hQ ok st' sb' m' h1 h2 h3 h4 h5 h6 hwf hm' fun ht => ?_
                  obtain ⟨c1, c2, cEq, c3, c4, c5, c6⟩ := hok ht
                  refine ⟨c1, c2, fun htag => ?_, c3, c4, c5, c6⟩
                  rcases htag with h13 | h14
                  · have hsF : isScr = false := by rw [hIsScrEq, h13]; decide
                    rw [hPosHdr, hHdrF hsF, hnFix0 hsF, htEq] at cEq
                    rw [h13, cEq, opBodyWords_13, show (2#64 : BitVec 64).toNat = 2 from rfl,
                      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
                    simp only [Nat.add_assoc]
                  · have hsT : isScr = true := by rw [hIsScrEq, h14]; decide
                    rw [hPosHdr, hHdrT hsT, hnFixT hsT, htEq] at cEq
                    rw [h14, cEq, opBodyWords_14, show (3#64 : BitVec 64).toNat = 3 from rfl]
                    simp only [Nat.add_assoc]
                fsplit_wp (mc_calls_wp hMcPrep hMcFill hEvalCj hApplyScr hRo hVal hPn hPp hnM hpM
                  hlam0L hcompL hclenEq hHdr hclen58 htolF htolNN hStrEq hKLe hM1 hMM hplEq hspPos
                  hspLe hmdLe htc0 hLcWrap hCs hCn0 hPoolFin hValid hlam0Fin hWf0 hm0 hInv0
                  hIsScrEq hmuF hmuNN hT1 hT16 hnFixLe hPosGe hEndFit hQMc)
      · tactic => trivial
      · tactic => trivial

/-! ## 5b. Guard 2 (`pos + hdr_w > clen_w`) + `n_fix` Read -/

private theorem mc_after_hdr_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hMcPrep : Γ.Has "l0c1_mc_prep_cuts" l0c1McPrepCutsSpec)
    (hMcFill : Γ.Has "l0c1_mc_fill_cj" l0c1McFillCjSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec)
    {probPtr lam0Ptr compPtr certWPtr clenW stPtr hdrW : BitVec 64} {isScr : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs certWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs} {extra : RVec P.p → Prop}
    {R Rsh0 Rw0 : Mem 64 → Prop} {mem : Mem 64}
    (hRo : L0C1CertRo st0.flags lam0Ptr compPtr certWPtr lam0Ws compWs certWs R)
    (hmRw0 : (array64 certWPtr certWs ⋆ Rw0) mem)
    (hVal : ValidatedL0C1Prob ps pb P)
    (hPn : ps.n.toNat = P.n) (hPp : ps.p.toNat = P.p) (hnM : P.n ≤ bwenMaxDim)
    (hpM : P.p ≤ l0c1MaxP) (hlam0L : lam0Ws.length = P.p)
    (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hclenEq : clenW.toNat = certWs.length) (hHdr : l0c1HdrWords ≤ certWs.length)
    (hclen58 : certWs.length < 2 ^ 58) (hcurLe : st0.curPos.toNat ≤ clenW.toNat)
    (htolF : f64IsFinite (certWs.getD 2 0#64) = true)
    (htolNN : 0 ≤ f64ValRat (certWs.getD 2 0#64))
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p) (hKLe : st0.cardK.toNat ≤ P.p)
    (hM1 : 1 ≤ st0.poolM.toNat) (hMM : st0.poolM.toNat ≤ l0c1MaxM)
    (hplEq : st0.poolLen = st0.poolM) (hspPos : 0 < st0.sp.toNat)
    (hspLe : st0.sp.toNat ≤ st0.maxDepth.toNat) (hmdLe : st0.maxDepth.toNat ≤ P.p + 2)
    (htc0 : st0.tileCnt = 0#64)
    (hLcWrap : st0.leavesChecked.toNat + 1 < 2 ^ 60)
    (hCs : CsConstsOk P.n st0.nCoeffHi st0.etaN)
    (hCn0 : ColNormCacheOk P pb sb0.colNormHiWs sb0.colNormOkBs)
    (hPoolFin : PoolWordsFinite P.p st0.poolLen.toNat sb0.poolPHiWs sb0.poolBetaWs)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hWf0 : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hm0 : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0 ⋆ R) mem)
    (hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆
      mcStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos st0.leavesChecked st0.minDLo ⋆
      Rsh0) mem)
    (hInv0 : L0C1PoolInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.cardK.toNat
      (f64ValRat st0.deltaMin)
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.poolM.toNat (decodePool P.p sb0.poolPHiWs sb0.poolBetaWs st0.poolLen.toNat)
      (f64ValRat (certWs.getD 2 0#64))
      (decodeL0C1Stack P.p st0.stride.toNat sb0.stackAssignBs sb0.stackMmWs st0.sp.toNat) [] extra)
    (hIsScrEq : isScr = (certWs.getD (st0.curPos.toNat - 1) 0#64 == 14#64))
    (hHdrT : isScr = true → hdrW = 3#64) (hHdrF : isScr = false → hdrW = 2#64)
    (hErr0 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
        mcStCells stPtr st0 errC st0.sp st0.curPos st0.leavesChecked st0.minDLo ⋆ Rsh0) m' →
      Q (false, ()) m')
    (hQ : ∀ (ok : Bool) (st' : BwenL0C1StateStruct) (sb' : L0C1Bufs) (m' : Mem 64),
      L0C1PtEq st' st0 → st'.poolLen = st0.poolLen → st'.tileCnt = 0#64 →
      st'.sp.toNat ≤ st0.maxDepth.toNat →
      sb'.poolPHiWs = sb0.poolPHiWs → sb'.poolBetaWs = sb0.poolBetaWs →
      L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb' →
      (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st' sb' ⋆ R) m' →
      (ok = true →
        st0.curPos.toNat ≤ st'.curPos.toNat ∧ st'.curPos.toNat ≤ clenW.toNat ∧
        ((certWs.getD (st0.curPos.toNat - 1) 0#64 = 13#64 ∨
          certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64) →
          st'.curPos.toNat = st0.curPos.toNat +
            l0c1OpBodyWords P.n P.p certWs (certWs.getD (st0.curPos.toNat - 1) 0#64)
              st0.curPos.toNat) ∧
        ColNormCacheOk P pb sb'.colNormHiWs sb'.colNormOkBs ∧
        st'.leavesChecked.toNat ≤ st0.leavesChecked.toNat + 1 ∧
        let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
        let compId : Fin P.p → Nat := fun k =>
          if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
        let pool := decodePool P.p sb'.poolPHiWs sb'.poolBetaWs st'.poolLen.toNat
        let stack' := decodeL0C1Stack P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
          st'.sp.toNat
        L0C1PoolInv P lam0 st0.flags st0.cardK.toNat (f64ValRat st0.deltaMin) compId
          st0.poolM.toNat pool (f64ValRat (certWs.getD 2 0#64)) stack' [] extra ∧
        (certWs.getD (st0.curPos.toNat - 1) 0#64 = 14#64 →
          0 < st'.sp.toNat ∧
          CachedDualBound P lam0
            (decodeL0C1Node P.p st'.stride.toNat sb'.stackAssignBs sb'.stackMmWs
              (st'.sp.toNat - 1))
            (sb'.tileF64Ws.getD 0 0#64) sb'.cjWs)) →
      Q (ok, ()) m') :
    wp Γ Q X
      (mcAfterHdrSub probPtr lam0Ptr compPtr certWPtr clenW stPtr st0.curPos ps.n ps.p isScr hdrW)
      mem := by
  unfold mcAfterHdrSub
  have hHdr23 : 2 ≤ hdrW.toNat ∧ hdrW.toNat ≤ 3 := by
    cases hS : isScr
    · rw [hHdrF hS]; decide
    · rw [hHdrT hS]; decide
  have hcur58 : st0.curPos.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt (hclenEq ▸ hcurLe) hclen58
  have hPosHdr : (st0.curPos + hdrW).toNat = st0.curPos.toNat + hdrW.toNat :=
    bv64_add_toNat_of_lt
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hcur58 hHdr23.2) (by decide))
  sym =>
    fsteps_nogrp
    · tactic => exact hErr0 8#64 _ (by framecalc)
    · ftactic =>
        have hPosHdrLe : st0.curPos.toNat + hdrW.toNat ≤ certWs.length := by
          rw [← hclenEq]; exact (by assumption)
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
        have hpos1 : (st0.curPos + 1#64).toNat = st0.curPos.toNat + 1 :=
          bv64_add_toNat_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hcur58 1) (by decide))
        have hpos2 : (st0.curPos + 2#64).toNat = st0.curPos.toNat + 2 :=
          bv64_add_toNat_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hcur58 2) (by decide))
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_same (ts := [i64])
            (fun (nFix, ()) => (isScr = false → nFix = 0#64) ∧
              (isScr = true → nFix = certWs.getD (st0.curPos.toNat + 2) 0#64))
            (fun _ (nFix, ()) ⟨hnFix0, hnFixT⟩ => ?_)
            (fun Jn hJn => by
              cases hS : isScr
              · sym => fsteps_nogrp; tactic =>
                  exact ⟨fun _ => rfl, fun h => Bool.noConfusion (hS.symm.trans h)⟩
              · have h3 := hHdrT hS; rw [h3] at hPosHdrLe
                have hlt2 : st0.curPos.toNat + 2 < certWs.length :=
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hPosHdrLe
                sym => fsteps_nogrp; tactic =>
                  exact ⟨fun h => Bool.noConfusion (hS.symm.trans h),
                    fun _ => getElem_eq_getD certWs 0#64 hlt2 rfl⟩)
          have hlt1 : st0.curPos.toNat + 1 < certWs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hHdr23.1) _)
              hPosHdrLe
          have htEq : certWs[st0.curPos.toNat + 1]'hlt1 =
              certWs.getD (st0.curPos.toNat + 1) 0#64 :=
            getElem_eq_getD certWs 0#64 hlt1 rfl
          fsplit_wp (mc_guard3_wp hMcPrep hMcFill hEvalCj hApplyScr hRo hVal hPn hPp hnM
            hpM hlam0L hcompL hclenEq hHdr hclen58 htolF htolNN hStrEq hKLe hM1 hMM
            hplEq hspPos hspLe hmdLe htc0 hLcWrap hCs hCn0 hPoolFin hValid
            hlam0Fin hWf0 hm0 hmS hInv0 hIsScrEq hPosHdr hPosHdrLe hnFix0 htEq hnFixT hHdrT hHdrF
            hErr0 hQ)

/-! ## 6. Main Theorem `l0c1_step_multicut_wp` -/

/-- WP soundness of `l0c1_step_multicut` (`bwen_l0_card_checker.h:1118-1151`, `<= std3`). -/
public theorem l0c1_step_multicut_wp (Γ : Env)
    (hMcPrep : Γ.Has "l0c1_mc_prep_cuts" l0c1McPrepCutsSpec)
    (hMcFill : Γ.Has "l0c1_mc_fill_cj" l0c1McFillCjSpec)
    (hEvalCj : Γ.Has "l0c1_eval_cj_top" l0c1EvalCjTopSpec)
    (hApplyScr : Γ.Has "l0c1_apply_screen_ops" l0c1ApplyScreenOpsSpec) :
    ∀ xs m Q X, l0c1StepMulticutSpec xs m Q X →
      Func.wp Γ l0c1_step_multicut_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, compPtr, certWPtr, clenW, stPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0Ws, compWs, certWs, st0, sb0, extra, R, hm0, hRo, hVal, hlam0L, hcompL,
     hclenEq, hHdr, hclen58, hcurLe, htolF, htolNN, hWf0, hStrEq, hKLe, hM1, hMM, hplLe,
     hspLe, hmdLe, htc0, hLcWrap, hCs, hCn0, hPoolFin, ⟨hValid, hlam0Fin, hInv0⟩, hQ⟩
  unfold Func.wp l0c1_step_multicut_body
  have hPn := hVal.hn; have hPp := hVal.hp; have hnM := hVal.hnM; have hpM := hVal.hpM
  have hPtSelf := l0c1PtEq_refl st0
  obtain ⟨Rw0, hmRw0⟩ :=
    (certRo_lift (m := mem) (P := L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr st0 sb0)
      (by fperm hm0) hRo).2.2
  let Rsh0 : Mem 64 → Prop :=
    Shield (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆ array64 ps.pLamPos pb.lpWs ⋆
      array64 ps.pLamNeg pb.lnWs ⋆ array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆
      array64 ps.pHi pb.hiWs ⋆ array64 st0.pPoolPHi sb0.poolPHiWs ⋆
      array64 st0.pPoolBeta sb0.poolBetaWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
      array64 st0.pColNormHi sb0.colNormHiWs ⋆ array (t := i8) st0.pColNormOk sb0.colNormOkBs ⋆
      array (t := i8) st0.pStackAssign sb0.stackAssignBs ⋆ array64 st0.pStackMm sb0.stackMmWs ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆ array64 st0.pTileTheta sb0.tileThetaWs ⋆
      array64 st0.pTileF64 sb0.tileF64Ws ⋆ array64 st0.pTileU64 sb0.tileU64Ws ⋆
      array64 st0.pTileClG sb0.tileClGWs ⋆ array64 st0.pTileMpMax sb0.tileMpMaxWs ⋆
      array64 st0.pTileMpCnt sb0.tileMpCntWs ⋆ array64 st0.pCjBuf sb0.cjWs ⋆
      array64 st0.pTmpBeta sb0.tmpBetaWs ⋆ R)
  have hmS : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆
      mcStCells stPtr st0 st0.cert.err_code st0.sp st0.curPos st0.leavesChecked st0.minDLo ⋆
      Rsh0) mem := by
    unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem at hm0
    rw [l0c1StMem_split_mc] at hm0; dsimp only [Rsh0]; unfold Shield; fperm hm0
  have hErr0 : ∀ (errC : BitVec 64) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆
        mcStCells stPtr st0 errC st0.sp st0.curPos st0.leavesChecked st0.minDLo ⋆ Rsh0) m' →
      Q (false, ()) m' := by
    intro errC m' hm'
    have hPack : (L0C1ProbMem probPtr ps pb ⋆ L0C1StateMem stPtr
        { st0 with cert := { st0.cert with err_code := errC } } sb0 ⋆ R) m' := by
      unfold L0C1ProbMem BwenL0C1ProbMem BwenL0C1ProbStruct.toWords L0C1StateMem
      rw [← l0c1StMem_join_mc]; dsimp only [Rsh0] at hm'; unfold Shield at hm'; fperm hm'
    exact hQ false { st0 with cert := { st0.cert with err_code := errC } } sb0 m'
      hPtSelf rfl htc0 hspLe rfl rfl hWf0 hPack (fun h => nomatch h)
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_same (ts := []) (fun () => True)
      (fun _ () _ => by sym => fsteps_nogrp; tactic => exact hErr0 8#64 _ (by framecalc))
      (fun Je1 hJe1 => ?_)
    sym =>
      fsteps_nogrp
      · tactic => trivial
      · tactic => trivial
      · tactic => trivial
      · ftactic =>
          have hspPos : 0 < st0.sp.toNat := bv_pos_of_ne0 (by assumption)
          have hplEq : st0.poolLen = st0.poolM := by assumption
          have hpos3 : 3 ≤ st0.curPos.toNat := Nat.le_of_not_lt (by assumption)
          have hpos0 : 0 < st0.curPos.toNat := Nat.lt_of_lt_of_le (by decide) hpos3
          have hpm1Eq : (18446744073709551615 + st0.curPos.toNat) % 18446744073709551616 =
              st0.curPos.toNat - 1 := n_wrap_sub1 hpos0 st0.curPos.isLt
          have hpm1Lt : st0.curPos.toNat - 1 < certWs.length :=
            Nat.lt_of_lt_of_le (n_sub1_lt hpos0) (hclenEq ▸ hcurLe)
          have htagEq : certWs[st0.curPos.toNat - 1]'hpm1Lt =
              certWs.getD (st0.curPos.toNat - 1) 0#64 :=
            getElem_eq_getD certWs 0#64 hpm1Lt rfl
          let tagW := certWs[st0.curPos.toNat - 1]'hpm1Lt
          have hIsScrEq : (tagW == 14#64) = (certWs.getD (st0.curPos.toNat - 1) 0#64 == 14#64) := by
            dsimp only [tagW]; rw [htagEq]
          sym => fsteps_nogrp; ftactic =>
            refine wp_join_same (ts := [i64])
              (fun (hdrW, ()) => ((tagW == 14#64) = true → hdrW = 3#64) ∧
                ((tagW == 14#64) = false → hdrW = 2#64))
              (fun _ (hdrW, ()) ⟨hHdrT, hHdrF⟩ =>
                mc_after_hdr_wp hMcPrep hMcFill hEvalCj hApplyScr hRo hmRw0 hVal hPn hPp hnM hpM
                  hlam0L hcompL hclenEq hHdr hclen58 hcurLe htolF htolNN hStrEq hKLe hM1 hMM hplEq
                  hspPos hspLe hmdLe htc0 hLcWrap hCs hCn0 hPoolFin hValid hlam0Fin hWf0 hm0
                  hmS hInv0 hIsScrEq hHdrT hHdrF hErr0 hQ)
              (fun Jh hJh => by
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have h14 : tagW = 14#64 := by assumption
                      exact ⟨fun _ => rfl, fun hF => by rw [h14] at hF; cases hF⟩
                  · tactic =>
                      have h14 : tagW ≠ 14#64 := by assumption
                      exact ⟨fun hT => absurd (beq_iff_eq.mp hT) h14, fun _ => rfl⟩)

#assert_std3 l0c1_step_multicut_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.StepMulticut
