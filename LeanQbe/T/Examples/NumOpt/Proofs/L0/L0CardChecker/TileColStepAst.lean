/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.Specs
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.FrameHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.MathHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0CardChecker.TileColStepHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0CardChecker.TileColStepAst`: WP Proof for `l0c1_tile_col_step` (`<= std3`)

Verifies `l0c1_tile_col_step` (`bwen_l0_card_checker.h:585-677`):
1. Lazy `col_norm_ok[j]` cache population (`iv_norm2_sq_f64` + `f64_sqrt_hi` → `ColNormCacheOk`).
2. Batched 4-leaf AVX2 `v4f64` FMA dot loop (`l0c1_dot4_tile`) + scalar tail (`iv_dot_norm_f64`)
   with unified Cauchy-Schwarz enclosure `v_lo ≤ (X^T θ)_j ≤ v_hi`.
3. Per-leaf `l0c1_coord_conj_hi` update for `FIXED1`, SOS1 `MP_BASE + g`, and `UNDEC`
   (`COMP_DISTINCT` cluster-max vs standard sum), advancing `TileColScanInv` from `j` to `j + 1`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepAst

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Spec Src.L0CardChecker Proofs CheckerSpecs CheckerHelpers Specs FrameHelpers MathHelpers
open TileColStepHelpers Examples.GrindCheckers.Common

private theorem n_lt16_ne_add {k c t : Nat} (hk : k < 16) (hc : decide (16 ≤ c) = true) :
    k ≠ c + t :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_trans (of_decide_eq_true hc) (Nat.le_add_right c t)))

private theorem n_lt_ne {k a : Nat} (h : k < a + 1) (hne : k ≠ a) : k < a :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne
private theorem n_lt_succ_iff_ne {k a : Nat} (hne : k ≠ a) : (k < a + 1) ↔ (k < a) :=
  ⟨fun h => n_lt_ne h hne, fun h => Nat.lt_succ_of_lt h⟩
private theorem bv_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)
private theorem n_mul_add_lt {a b c d : Nat} (ha : a < d) (hb : b < c) : a * c + b < d * c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (Nat.succ_mul a c ▸ Nat.mul_le_mul_right c ha)
private theorem n_mul_add_ne {k1 k2 c r1 r2 : Nat} (hne : k1 ≠ k2) (h1 : r1 < c) (h2 : r2 < c) :
    k1 * c + r1 ≠ k2 * c + r2 := fun h =>
  match Nat.lt_or_gt_of_ne hne with
  | .inl hlt => Nat.not_lt_of_ge (Nat.le_trans (Nat.succ_mul k1 c ▸ Nat.mul_le_mul_right c hlt)
      (Nat.le_add_right _ r2)) (h ▸ Nat.add_lt_add_left h1 _)
  | .inr hgt => Nat.not_lt_of_ge (Nat.le_trans (Nat.succ_mul k2 c ▸ Nat.mul_le_mul_right c hgt)
      (Nat.le_add_right _ r1)) (h.symm ▸ Nat.add_lt_add_left h2 _)
private theorem bv8_eq_3_add {a : BitVec 8} (h3 : 3 ≤ a.toNat) :
    a = BitVec.ofNat 8 (3 + (a.toNat - 3)) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.add_sub_of_le h3, Nat.mod_eq_of_lt a.isLt])
private theorem n_add_lt128 {c t : Nat} (ht : t < 16) (hc : decide (c + 16 ≤ 128) = true) :
    c + t < 128 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left ht c) (of_decide_eq_true hc)
private theorem n_add_ne16 {a b t1 t2 : Nat} (h1 : t1 < 16) (hab : decide (a + 16 ≤ b) = true) :
    a + t1 ≠ b + t2 :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a)
    (Nat.le_trans (of_decide_eq_true hab) (Nat.le_add_right b t2)))
private theorem n_align8_le (x : Nat) : bwenAlign8 x ≤ x + 7 := by
  rw [bwenAlign8, Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_right _ ((x + 7) % 8)) (Nat.le_of_eq (Nat.div_add_mod (x + 7) 8))

fc_unfold colStepStCells

public theorem bv8_eq_of_setWidth32_eq {a b : BitVec 8}
    (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : a = b := by
  apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at h1
  rw [Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at h1
  exact h1

public theorem bv8_ne_of_setWidth32_ne {a b : BitVec 8}
    (h : BitVec.setWidth 32 a ≠ BitVec.setWidth 32 b) : a ≠ b :=
  fun hab => h (by rw [hab])

public theorem rat_abs_sub_le {a b e : Rat} (h : Rat.abs (a - b) ≤ e) :
    a - e ≤ b ∧ b ≤ a + e := by
  rw [rat_abs_eq] at h
  by_cases hnn : 0 ≤ a - b
  · rw [ite_eq_left hnn] at h; grind
  · rw [ite_eq_right hnn] at h; grind

public theorem tcs_sub_le_sub_left {a b c : Rat} (h : b ≤ c) : a - c ≤ a - b := by grind

public theorem tcs_max_le {a b c : Rat} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h2
  · rw [ite_eq_right h]; exact h1

public theorem tcs_max_eq_left {a b : Rat} (h : b ≤ a) : max a b = a := by
  change (if a ≤ b then b else a) = a
  by_cases hle : a ≤ b
  · rw [ite_eq_left hle]; exact Rat.le_antisymm h hle
  · rw [ite_eq_right hle]

@[expose] public def colStepStNoTmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC : BitVec 64) : Mem 64 → Prop :=
  cell64 (stPtr + 32#64) errC ⋆
  cell64 (stPtr + 80#64) st.pColNormHi ⋆ cell64 (stPtr + 88#64) st.pColNormOk ⋆
  cell64 (stPtr + 112#64) st.pTileAssign ⋆ cell64 (stPtr + 120#64) st.pTileTheta ⋆
  cell64 (stPtr + 128#64) st.pTileF64 ⋆ cell64 (stPtr + 144#64) st.pTileClG ⋆
  cell64 (stPtr + 152#64) st.pTileMpMax ⋆ cell64 (stPtr + 160#64) st.pTileMpCnt ⋆
  cell64 (stPtr + 184#64) st.flags ⋆ cell64 (stPtr + 232#64) st.stride ⋆
  cell64 (stPtr + 256#64) st.tileCnt ⋆ cell64 (stPtr + 296#64) st.etaN ⋆
  colStepStShield stPtr st

public theorem colStepStCells_split_tmp (stPtr : BitVec 64) (st : BwenL0C1StateStruct)
    (errC tlo thi : BitVec 64) :
    colStepStCells stPtr st errC tlo thi =
      (cell64 (stPtr + 40#64) tlo ⋆ cell64 (stPtr + 48#64) thi ⋆ colStepStNoTmp stPtr st errC) := by
  unfold colStepStCells colStepStNoTmp; ac_rfl

@[expose] public def colStepMpRest (probPtr stPtr tloV thiV : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (cnHi1 tf3 clg3 : List (BitVec 64)) (cnOk1 : List (BitVec 8))
    (RprobRest RsbSh R : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
    cell64 (stPtr + 32#64) st0.cert.err_code ⋆
    cell64 (stPtr + 40#64) tloV ⋆ cell64 (stPtr + 48#64) thiV ⋆
    cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
    cell64 (stPtr + 112#64) st0.pTileAssign ⋆ cell64 (stPtr + 120#64) st0.pTileTheta ⋆
    cell64 (stPtr + 128#64) st0.pTileF64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
    cell64 (stPtr + 256#64) st0.tileCnt ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    colStepStShield stPtr st0 ⋆
    array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
    array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
    array64 st0.pTileClG clg3 ⋆ RsbSh ⋆ R)

@[expose] public def colStepMpPostRest (probPtr stPtr tloV thiV : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (cnHi1 clg3 mmaxM : List (BitVec 64)) (cnOk1 : List (BitVec 8))
    (RprobRest RsbSh : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
    cell64 (stPtr + 40#64) tloV ⋆ cell64 (stPtr + 48#64) thiV ⋆
    cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
    cell64 (stPtr + 112#64) st0.pTileAssign ⋆ cell64 (stPtr + 120#64) st0.pTileTheta ⋆
    cell64 (stPtr + 128#64) st0.pTileF64 ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
    cell64 (stPtr + 256#64) st0.tileCnt ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    colStepStShield stPtr st0 ⋆
    array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
    array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmaxM ⋆ RsbSh)

public theorem wp_join_group_eb {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m', Inv xs m' → J xs m') → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m', Inv xs m' → wp Γ Q X ((bodies (J, ())).get Member.here xs) m') :
    wp Γ Q X (Expr.group bodies entry) m :=
  wp_join_group Inv hbody hentry
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

public abbrev ColStepAstPost
    {probPtr stPtr tBV tloV thiV cj : BitVec 64}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0 : RVec P.p} {compId : Fin P.p → Nat}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi1 tf3 clg3 mmax3 mcnt3 : List (BitVec 64)} {cnOk1 : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop}
    (jF : Fin P.p) (astB : BitVec 8) (muR : Rat) (mA : Mem 64) : Prop :=
  ∃ (tfA clgA mmaxA mcntA : List (BitVec 64)),
    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      colStepStCells stPtr st0 st0.cert.err_code tloV thiV ⋆
      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tfA ⋆
      array64 st0.pTileClG clgA ⋆ array64 st0.pTileMpMax mmaxA ⋆
      array64 st0.pTileMpCnt mcntA ⋆ RsbSh ⋆ R) mA ∧
    tfA.length = 128 ∧ clgA.length = l0c1TileB * P.p ∧
    mmaxA.length = l0c1TileB * 64 ∧ mcntA.length = l0c1TileB * 64 ∧
    (∀ k < 128, k ≠ 64 + tBV.toNat → k ≠ 80 + tBV.toNat → tfA.getD k 0#64 = tf3.getD k 0#64) ∧
    (∀ k < l0c1TileB, k ≠ tBV.toNat → ∀ c < P.p,
      clgA.getD (k * P.p + c) 0#64 = clg3.getD (k * P.p + c) 0#64) ∧
    (∀ k < l0c1TileB, k ≠ tBV.toNat → ∀ g : Fin 64,
      mmaxA.getD (k * 64 + g.val) 0#64 = mmax3.getD (k * 64 + g.val) 0#64 ∧
      mcntA.getD (k * 64 + g.val) 0#64 = mcnt3.getD (k * 64 + g.val) 0#64) ∧
    (f64IsFinite (tfA.getD (64 + tBV.toNat) 0#64) = true →
      f64ValRat (tfA.getD (64 + tBV.toNat) 0#64) ≤
        f64ValRat (tf3.getD (64 + tBV.toNat) 0#64) + (if astB = 2#8 then lam0 jF else 0)) ∧
    (f64IsFinite (tfA.getD (80 + tBV.toNat) 0#64) = true →
      if l0c1HasCompDist st0.flags then
        f64ValRat (tf3.getD (80 + tBV.toNat) 0#64) + (if astB = 2#8 then f64ValRat cj else 0) ≤
          f64ValRat (tfA.getD (80 + tBV.toNat) 0#64) ∧
        ∀ c < st0.nComps.toNat,
          f64IsFinite (clgA.getD (tBV.toNat * P.p + c) 0#64) = true ∧
          f64ValRat (clg3.getD (tBV.toNat * P.p + c) 0#64) ≤
            f64ValRat (clgA.getD (tBV.toNat * P.p + c) 0#64) ∧
          (compId jF = c → astB = 0#8 →
            f64ValRat cj - lam0 jF - muR ≤
              f64ValRat (clgA.getD (tBV.toNat * P.p + c) 0#64))
      else
        f64ValRat (tf3.getD (80 + tBV.toNat) 0#64) +
          (if astB = 1#8 then 0
           else if astB = 2#8 then f64ValRat cj
           else max 0 (f64ValRat cj - lam0 jF - muR)) ≤
          f64ValRat (tfA.getD (80 + tBV.toNat) 0#64)) ∧
    (sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 → ∀ g : Fin 64,
      (mcntA.getD (tBV.toNat * 64 + g.val) 0#64).toNat =
        (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat +
          (if astB == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
      (astB = BitVec.ofNat 8 (3 + g.val) →
        f64IsFinite (mmaxA.getD (tBV.toNat * 64 + g.val) 0#64) = true ∧
        f64ValRat cj - lam0 jF ≤
          f64ValRat (mmaxA.getD (tBV.toNat * 64 + g.val) 0#64) ∧
        (0 < (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat →
          f64ValRat (mmax3.getD (tBV.toNat * 64 + g.val) 0#64) ≤
            f64ValRat (mmaxA.getD (tBV.toNat * 64 + g.val) 0#64))) ∧
      (astB ≠ BitVec.ofNat 8 (3 + g.val) →
        mmaxA.getD (tBV.toNat * 64 + g.val) 0#64 =
          mmax3.getD (tBV.toNat * 64 + g.val) 0#64))

c0_subexpr! colStepPhase3Sub from l0c1_tile_col_step_body at [to_loop 2]

c0_subexpr! colStepPostVSub from colStepPhase3Sub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT,
   after_call "f64_mul_hi", after_call "f64_add_hi", to_group 1, body 0]

c0_subexpr! colStepAstSub from colStepPhase3Sub at
  [body 0, to_jnz 1, jnzT, to_group 1, entry, to_jnz 1, jnzT,
   after_call "f64_mul_hi", after_call "f64_add_hi",
   to_group 1, body 0, to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT,
   after_call "l0c1_coord_conj_hi", to_jnz 1, jnzT]

c0_subexpr! colStepAstElseSub from colStepAstSub at [to_group 1, entry, to_jnz 1, jnzF]

c0_subexpr! colStepAstMpPostSub from colStepAstElseSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzF, after_call "f64_sub_hi", to_jnz 1, jnzT,
    to_group 1, body 0]

c0_subexpr! colStepAstUndecSub from colStepAstElseSub at
  [to_group 1, entry, to_jnz 1, jnzF, after_call "f64_add_lo", after_call "f64_sub_hi"]

private theorem col_step_ast_mp_post_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr lam0Ptr compPtr stPtr jBV tBV tloV thiV cj muB slotBV : BitVec 64}
    {astB : BitVec 8} {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi1 tf3 clg3 mmax3 mmaxM mcnt3 : List (BitVec 64)} {cnOk1 : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop} {mM : Mem 64} {J : Cont []}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hlam0L : lam0Ws.length = P.p)
    (hjLt : jBV.toNat < P.p) (hpM : P.p ≤ l0c1MaxP)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hcnHiL : cnHi1.length = P.p) (hcnOkL : cnOk1.length = bwenAlign8 P.p)
    (htf3L : tf3.length = 128) (hclg3L : clg3.length = l0c1TileB * P.p)
    (hmmaxML : mmaxM.length = l0c1TileB * 64) (hmcnt3L : mcnt3.length = l0c1TileB * 64)
    (ht16 : tBV.toNat < l0c1TileB) (ht16' : tBV.toNat < 16)
    (hAstGe3 : 3 ≤ astB.toNat) (hgLt64 : astB.toNat - 3 < 64)
    (hNotF0 : astB ≠ 1#8) (hAstNe2 : astB ≠ 2#8)
    (hSlotEq : slotBV.toNat = tBV.toNat * 64 + (astB.toNat - 3))
    (hKeep4 : ∀ k < st0.tileCnt.toNat,
      tf3.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
      tf3.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
      tf3.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
      tf3.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64)
    (hLeafCur : TileColScanLeafInv P (fun k =>
      f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.cardK.toNat
      jBV.toNat
      { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                 tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 } tBV.toNat)
    (hmmaxOther : ∀ idx < l0c1TileB * 64, idx ≠ tBV.toNat * 64 + (astB.toNat - 3) →
      mmaxM.getD idx 0#64 = mmax3.getD idx 0#64)
    (hmmaxGF : sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 →
      f64IsFinite (mmaxM.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64) = true)
    (hmmaxGLe : sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 →
      f64ValRat cj - f64ValRat (lam0Ws.getD jBV.toNat 0#64) ≤
      f64ValRat (mmaxM.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64))
    (hmmaxGMono : sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 →
      0 < (mcnt3.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64).toNat →
      f64ValRat (mmax3.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64) ≤
        f64ValRat (mmaxM.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64))
    (hmMpM : (cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
      cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileMpMax mmaxM ⋆ array64 st0.pTileMpCnt mcnt3 ⋆
      colStepMpRest probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 tf3 clg3 cnOk1 RprobRest RsbSh R)
        mM)
    (hErrRet : ∀ (errC tlo' thi' : BitVec 64) (cnHi' : List (BitVec 64)) (cnOk' : List (BitVec 8))
      (tf' clg' mmax' mcnt' : List (BitVec 64)) (m' : Mem 64),
      cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p →
      tf'.length = 128 → clg'.length = l0c1TileB * P.p →
      mmax'.length = l0c1TileB * 64 → mcnt'.length = l0c1TileB * 64 →
      (∀ k < st0.tileCnt.toNat,
        tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
        tf'.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
        tf'.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
        tf'.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64) →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tlo' thi' ⋆
        array64 st0.pColNormHi cnHi' ⋆ array (t := i8) st0.pColNormOk cnOk' ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
        array64 st0.pTileClG clg' ⋆ array64 st0.pTileMpMax mmax' ⋆
        array64 st0.pTileMpCnt mcnt' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hJa2 : ∀ mA, ColStepAstPost (probPtr := probPtr) (stPtr := stPtr)
        (tBV := tBV) (tloV := tloV) (thiV := thiV) (cj := cj) (ps := ps) (pb := pb) (P := P)
        (lam0 := fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (compId := fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        (st0 := st0) (sb0 := sb0)
        (cnHi1 := cnHi1) (tf3 := tf3) (clg3 := clg3) (mmax3 := mmax3) (mcnt3 := mcnt3) (cnOk1 :=
          cnOk1)
        (R := R) (RprobRest := RprobRest) (RsbSh :=
          RsbSh) ⟨jBV.toNat, hjLt⟩ astB (f64ValRat muB) mA →
      J () mA) :
    wp Γ Q X (colStepAstMpPostSub lam0Ptr jBV stPtr compDB st0.pTileF64 tBV cj muB (J,
      ()) slotBV) mM := by
  unfold colStepAstMpPostSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let muR : Rat := f64ValRat muB
  let gF : Fin 64 := ⟨astB.toNat - 3, hgLt64⟩
  have hAstEqG : astB = BitVec.ofNat 8 (3 + gF.val) := bv8_eq_3_add hAstGe3
  have hAstNe0 : astB ≠ 0#8 := by rw [hAstEqG]; exact (bv8_3_add_ne gF).1
  have hAstNe1 : astB ≠ 1#8 := hNotF0
  have hSlotLt : tBV.toNat * 64 + gF.val < l0c1TileB * 64 := n_mul_add_lt ht16 gF.isLt
  have hmP : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
      array64 st0.pTileF64 tf3 ⋆ array64 st0.pTileMpCnt mcnt3 ⋆
      colStepMpPostRest probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 clg3 mmaxM cnOk1 RprobRest RsbSh
        ⋆ R) mM := by
    unfold colStepMpRest Shield at hmMpM; unfold colStepMpPostRest Shield; fperm hmMpM
  clear hmMpM
  have hUnpackP : ∀ (errC : BitVec 64) (tf' mcnt' : List (BitVec 64)) (m' : Mem 64),
      (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
        array64 st0.pTileF64 tf' ⋆ array64 st0.pTileMpCnt mcnt' ⋆
        colStepMpPostRest probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 clg3 mmaxM cnOk1 RprobRest
          RsbSh ⋆ R) m' →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tloV thiV ⋆
        array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
        array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmaxM ⋆
        array64 st0.pTileMpCnt mcnt' ⋆ RsbSh ⋆ R) m' := by
    intro errC tf' mcnt' m' hm'
    unfold colStepMpPostRest Shield at hm'; fperm hm'
  have hCntInc :
      sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 →
      ((mcnt3.getD (tBV.toNat * 64 + gF.val) 0#64) + 1#64).toNat =
        (mcnt3.getD (tBV.toNat * 64 + gF.val) 0#64).toNat + 1 := by
    intro hmm
    rcases hLeafCur.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, hmp3⟩
    have hmm' : (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.tileAssignBs
        (sb0.tileU64Ws.drop 16) tBV.toNat).mm ≠ 0#64 := by
      simpa [decodeL0C1Node, list_getD_drop_eq] using hmm
    have hcEq := (hmp3 hmm' gF).1
    dsimp only at hcEq
    have hcLe := finCount_le_card (fun k : Fin P.p =>
      decide (k.val < jBV.toNat) &&
        ((decodeL0C1Node P.p (bwenAlign8 P.p) sb0.tileAssignBs
          (sb0.tileU64Ws.drop 16) tBV.toNat).raw k == BitVec.ofNat 8 (3 + gF.val)))
    exact bv64_add1_toNat _
      (by rw [hcEq]
          exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_trans hcLe hpM)) (by decide))
  let mcntM := mcnt3.set (tBV.toNat * 64 + gF.val)
    (mcnt3.getD (tBV.toNat * 64 + gF.val) 0#64 + 1#64)
  have hMpPack : sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 →
      ∀ g : Fin 64,
        (mcntM.getD (tBV.toNat * 64 + g.val) 0#64).toNat =
          (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat +
            (if astB == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
        (astB = BitVec.ofNat 8 (3 + g.val) →
          f64IsFinite (mmaxM.getD (tBV.toNat * 64 + g.val) 0#64) = true ∧
          f64ValRat cj - lam0 jF ≤ f64ValRat (mmaxM.getD (tBV.toNat * 64 + g.val) 0#64) ∧
          (0 < (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat →
            f64ValRat (mmax3.getD (tBV.toNat * 64 + g.val) 0#64) ≤
              f64ValRat (mmaxM.getD (tBV.toNat * 64 + g.val) 0#64))) ∧
        (astB ≠ BitVec.ofNat 8 (3 + g.val) →
          mmaxM.getD (tBV.toNat * 64 + g.val) 0#64 =
            mmax3.getD (tBV.toNat * 64 + g.val) 0#64) := by
    intro hmm g
    dsimp only [mcntM]
    rw [list_set_getD_eq _ _ _ _ _ (hmcnt3L ▸ hSlotLt)]
    by_cases hgg : g = gF
    · subst hgg; simp only [hAstEqG, beq_self_eq_true, ↓reduceIte]
      exact ⟨hCntInc hmm, fun _ => ⟨hmmaxGF hmm, hmmaxGLe hmm, hmmaxGMono hmm⟩,
        fun hne => absurd rfl hne⟩
    · have hneIdx : tBV.toNat * 64 + g.val ≠ tBV.toNat * 64 + gF.val := fun h =>
        hgg (Fin.ext (Nat.add_left_cancel h))
      have hneTag : astB ≠ BitVec.ofNat 8 (3 + g.val) := fun h =>
        hgg (bv8_3_add_inj (hAstEqG.symm.trans h)).symm
      simp only [hneIdx, beq_false_of_ne hneTag, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ⟨trivial, fun he => absurd he hneTag,
        fun _ => hmmaxOther (tBV.toNat * 64 + g.val) (n_mul_add_lt ht16 g.isLt) hneIdx⟩
  have hMpOtherM : ∀ k < l0c1TileB, k ≠ tBV.toNat → ∀ g : Fin 64,
      mmaxM.getD (k * 64 + g.val) 0#64 = mmax3.getD (k * 64 + g.val) 0#64 ∧
      mcntM.getD (k * 64 + g.val) 0#64 = mcnt3.getD (k * 64 + g.val) 0#64 := by
    intro k hk hkt g
    have hneI : k * 64 + g.val ≠ tBV.toNat * 64 + gF.val := n_mul_add_ne hkt g.isLt gF.isLt
    have hkLt : k * 64 + g.val < l0c1TileB * 64 := n_mul_add_lt hk g.isLt
    refine ⟨hmmaxOther _ hkLt hneI, ?_⟩
    dsimp only [mcntM]; rw [list_set_getD_eq _ _ _ _ _ (hmcnt3L ▸ hSlotLt)]; simp [hneI]
  have hSlotLtC : slotBV.toNat < mcnt3.length := hSlotEq.symm ▸ hmcnt3L ▸ hSlotLt
  have hmcntM_eq : mcntM = mcnt3.set slotBV.toNat (mcnt3[slotBV.toNat]'hSlotLtC + 1#64) := by
    dsimp only [mcntM]
    rw [getElem_eq_getD mcnt3 0#64 (j := tBV.toNat * 64 + gF.val) hSlotLtC hSlotEq]
    congr 1; exact hSlotEq.symm
  sym =>
    fsteps
    · -- `comp_d == true`: `conj_hi` and `clg` unchanged (SOS1 handled in finalize)!
      tactic =>
        clear hmP
        rename_i pk hpk _hpkL hmPost
        have hcdT : l0c1HasCompDist st0.flags = true := by
          rw [← hCompD]; assumption
        refine ⟨tf3, clg3, mmaxM, mcntM, hUnpackP _ _ _ _ (by
          rw [hmcntM_eq, ← hpk]; fperm hmPost),
          htf3L, hclg3L, hmmaxML, by simp [mcntM, hmcnt3L],
          fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, hMpOtherM,
          fun _ => by simp only [hAstNe2, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl,
          fun _ => by
            rcases hLeafCur.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, hmode3, _⟩
            rw [ite_eq_left hcdT] at hmode3
            rw [ite_eq_left hcdT]; simp only [hAstNe2, ↓reduceIte, Rat.add_zero]
            exact ⟨Rat.le_refl, fun c hc => ⟨(hmode3.2 c hc).1, Rat.le_refl,
              fun _ h0 => absurd h0 hAstNe0⟩⟩,
          hMpPack⟩
    ·
      -- `comp_d == false`: lift `hRo` onto post-`mcnt[slot]++` memory, add `max(0, sub_hi(cj,
      -- add_lo(lam0[j], mu)))`!
      ftactic =>
        clear hmP
        rename_i pk hpk _hpkL hmPost
        have hRoM' := dualRo_lift
          (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆
            cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
            array64 st0.pTileF64 tf3 ⋆ array64 st0.pTileMpCnt pk ⋆
            colStepMpPostRest probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 clg3 mmaxM cnOk1 RprobRest
              RsbSh)
          (by simpa only [sep_assoc] using hmPost) hRo
        obtain ⟨⟨RlM', hRlM'⟩, _⟩ := hRoM'
        sym =>
          fsteps_nogrp
          fcall hAddLo; rename_i lmLo hLmLo
          fcall hSubHi; rename_i diffHi hDiffHi
          fsteps
          · -- `diff_hi > 0`: update `tf[80 + t]`!
            fcall hAddHi; rename_i chNew hChNew
            fsteps_nogrp
            tactic =>
              have hcdF : l0c1HasCompDist st0.flags = false := by
                rw [← hCompD]; assumption
              have hdiffF : f64IsFinite diffHi = true :=
                (f64IsFinite_iff_expMask diffHi).mpr (by assumption)
              have hdiffPos : 0 < f64ValRat diffHi :=
                (fcmpLeaf_gt_zero_iff hdiffF).mp (by assumption)
              obtain ⟨_, hlmF, hdiffLe⟩ := hDiffHi hdiffF
              obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
              rw [getElem_eq_getD lam0Ws 0#64 (hlam0L ▸ hjLt) rfl] at hlmLe
              have h80Lt : 80 + tBV.toNat < tf3.length := htf3L ▸ n_add_lt128 ht16' rfl
              let tfN := tf3.set (80 + tBV.toNat) chNew
              refine ⟨tfN, clg3, mmaxM, mcntM, hUnpackP _ _ _ _ (by
                dsimp only [tfN]; rw [hmcntM_eq, ← hpk]; framecalc),
                by simp [tfN, htf3L], hclg3L, hmmaxML, by simp [mcntM, hmcnt3L],
                fun k hk _ hne80 => by
                  dsimp only [tfN]
                  rw [list_set_getD_eq _ _ _ _ _ h80Lt]; simp [hne80],
                fun _ _ _ _ _ => rfl, hMpOtherM,
                fun _ => by
                  dsimp only [tfN]; rw [list_set_getD_eq _ _ _ _ _ h80Lt]
                  simp only [n_add_ne16 (a := 64) (b := 80) ht16' rfl, hAstNe2, ↓reduceIte,
                    Rat.add_zero]
                  exact Rat.le_refl,
                fun hchF => by
                  dsimp only [tfN] at hchF ⊢
                  rw [list_set_getD_eq _ _ _ _ _ h80Lt] at hchF ⊢
                  simp only [↓reduceIte] at hchF ⊢
                  rw [ite_eq_right (by rw [hcdF]; decide)]
                  simp only [hAstNe1, hAstNe2, ↓reduceIte]
                  have h1 := (hChNew hchF).2.2
                  rw [getElem_eq_getD tf3 0#64 (j := 80 + tBV.toNat)
                    (Nat.add_comm 80 tBV.toNat ▸ h80Lt) (Nat.add_comm _ _)] at h1
                  have hsub : f64ValRat cj - f64ValRat (lam0Ws.getD jBV.toNat 0#64) -
                    f64ValRat muB ≤ f64ValRat diffHi := by
                    have h1 := Rat.le_trans (tcs_sub_le_sub_left hlmLe) hdiffLe; grind
                  have hmax : max (0 : Rat) (f64ValRat cj - f64ValRat (lam0Ws.getD jBV.toNat 0#64) -
                    f64ValRat muB) ≤ f64ValRat diffHi :=
                    tcs_max_le (Rat.le_of_lt hdiffPos) hsub
                  exact Rat.le_trans (Rat.add_le_add_left.mpr hmax) h1,
                hMpPack⟩
          · -- `!(diff_hi > 0)`: `tf[80 + t]` unchanged!
            tactic =>
              have hcdF : l0c1HasCompDist st0.flags = false := by
                rw [← hCompD]; assumption
              have hdiffF : f64IsFinite diffHi = true :=
                (f64IsFinite_iff_expMask diffHi).mpr (by assumption)
              have hdiffLe0 : f64ValRat diffHi ≤ 0 := by
                refine Classical.byContradiction fun h => ?_
                have hgt := (fcmpLeaf_gt_zero_iff hdiffF).mpr (Rat.not_le.mp h)
                have hf : fcmpLeaf .gt .d diffHi 0#64 = false := by assumption
                rw [hgt] at hf; cases hf
              obtain ⟨_, hlmF, hdiffLe⟩ := hDiffHi hdiffF
              obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
              rw [getElem_eq_getD lam0Ws 0#64 (hlam0L ▸ hjLt) rfl] at hlmLe
              refine ⟨tf3, clg3, mmaxM, mcntM, hUnpackP _ _ _ _ (by
                rw [hmcntM_eq, ← hpk]; fperm hmPost),
                htf3L, hclg3L, hmmaxML, by simp [mcntM, hmcnt3L],
                fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, hMpOtherM,
                fun _ => by simp only [hAstNe2, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl,
                fun _ => by
                  rw [ite_eq_right (by rw [hcdF]; decide)]
                  simp only [hAstNe1, hAstNe2, ↓reduceIte]
                  have hsub : f64ValRat cj - f64ValRat (lam0Ws.getD jBV.toNat 0#64) -
                    f64ValRat muB ≤ 0 := by
                    have h1 := Rat.le_trans (Rat.le_trans (tcs_sub_le_sub_left hlmLe) hdiffLe)
                      hdiffLe0; grind
                  rw [tcs_max_eq_left hsub, Rat.add_zero]; exact Rat.le_refl,
                hMpPack⟩
          · tactic =>
              exact (hErrRet 5#64 tloV thiV cnHi1 cnOk1 tf3 clg3 mmaxM mcntM _ hcnHiL hcnOkL
                htf3L hclg3L hmmaxML (by
                simp [mcntM,
                hmcnt3L]) hKeep4 (hUnpackP _ _ _ _ (by rw [hmcntM_eq, ← hpk]; framecalc)))

private def colStepUndecSh (probPtr stPtr tloV thiV : BitVec 64)
    (ps : BwenL0C1ProbStruct) (pb : L0C1ProbBufs)
    (st0 : BwenL0C1StateStruct) (sb0 : L0C1Bufs)
    (cnHi1 mmax3 mcnt3 : List (BitVec 64)) (cnOk1 : List (BitVec 8))
    (RprobRest RsbSh : Mem 64 → Prop) : Mem 64 → Prop :=
  Shield (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
    cell64 (stPtr + 40#64) tloV ⋆ cell64 (stPtr + 48#64) thiV ⋆
    cell64 (stPtr + 80#64) st0.pColNormHi ⋆ cell64 (stPtr + 88#64) st0.pColNormOk ⋆
    cell64 (stPtr + 112#64) st0.pTileAssign ⋆ cell64 (stPtr + 120#64) st0.pTileTheta ⋆
    cell64 (stPtr + 128#64) st0.pTileF64 ⋆
    cell64 (stPtr + 152#64) st0.pTileMpMax ⋆ cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
    cell64 (stPtr + 184#64) st0.flags ⋆ cell64 (stPtr + 232#64) st0.stride ⋆
    cell64 (stPtr + 256#64) st0.tileCnt ⋆ cell64 (stPtr + 296#64) st0.etaN ⋆
    colStepStShield stPtr st0 ⋆
    array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
    array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
    array64 st0.pTileTheta sb0.tileThetaWs ⋆
    array64 st0.pTileMpMax mmax3 ⋆ array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh)

private theorem col_step_ast_undec_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    {probPtr lam0Ptr compPtr jBV stPtr tBV tloV thiV cj muB lmLo diffHi : BitVec 64}
    {astB : BitVec 8} {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi1 tf3 clg3 mmax3 mcnt3 : List (BitVec 64)} {cnOk1 : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop} {mV : Mem 64}
    {J : Cont []}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hjLt : jBV.toNat < P.p)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hcnHiL : cnHi1.length = P.p) (hcnOkL : cnOk1.length = bwenAlign8 P.p)
    (htf3L : tf3.length = 128) (hclg3L : clg3.length = l0c1TileB * P.p)
    (hmmax3L : mmax3.length = l0c1TileB * 64) (hmcnt3L : mcnt3.length = l0c1TileB * 64)
    (ht16 : tBV.toNat < l0c1TileB) (ht16' : tBV.toNat < 16)
    (hAst0 : astB = 0#8)
    (hLmLo : f64IsFinite lmLo = true →
      f64IsFinite (lam0Ws[jBV.toNat]'(hlam0L ▸ hjLt)) = true ∧ f64IsFinite muB = true ∧
      f64ValRat lmLo ≤ f64ValRat (lam0Ws[jBV.toNat]'(hlam0L ▸ hjLt)) + f64ValRat muB)
    (hDiffHi : f64IsFinite diffHi = true →
      f64IsFinite cj = true ∧ f64IsFinite lmLo = true ∧
      f64ValRat cj - f64ValRat lmLo ≤ f64ValRat diffHi)
    (hKeep4 : ∀ k < st0.tileCnt.toNat,
      tf3.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
      tf3.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
      tf3.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
      tf3.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64)
    (hLeafCur : TileColScanLeafInv P (fun k =>
      f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.cardK.toNat
      jBV.toNat
      { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                 tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 } tBV.toNat)
    (hmV : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      colStepStCells stPtr st0 st0.cert.err_code tloV thiV ⋆
      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
      array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
      array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R) mV)
    (hErrRet : ∀ (errC tlo' thi' : BitVec 64) (cnHi' : List (BitVec 64)) (cnOk' : List (BitVec 8))
      (tf' clg' mmax' mcnt' : List (BitVec 64)) (m' : Mem 64),
      cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p →
      tf'.length = 128 → clg'.length = l0c1TileB * P.p →
      mmax'.length = l0c1TileB * 64 → mcnt'.length = l0c1TileB * 64 →
      (∀ k < st0.tileCnt.toNat,
        tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
        tf'.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
        tf'.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
        tf'.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64) →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tlo' thi' ⋆
        array64 st0.pColNormHi cnHi' ⋆ array (t := i8) st0.pColNormOk cnOk' ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
        array64 st0.pTileClG clg' ⋆ array64 st0.pTileMpMax mmax' ⋆
        array64 st0.pTileMpCnt mcnt' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hJa2 : ∀ mA, ColStepAstPost (probPtr := probPtr) (stPtr := stPtr)
        (tBV := tBV) (tloV := tloV) (thiV := thiV) (cj := cj) (ps := ps) (pb := pb) (P := P)
        (lam0 := fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (compId := fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        (st0 := st0) (sb0 := sb0)
        (cnHi1 := cnHi1) (tf3 := tf3) (clg3 := clg3) (mmax3 := mmax3) (mcnt3 := mcnt3) (cnOk1 :=
          cnOk1)
        (R := R) (RprobRest := RprobRest) (RsbSh :=
          RsbSh) ⟨jBV.toNat, hjLt⟩ astB (f64ValRat muB) mA →
      J () mA) :
    wp Γ Q X (colStepAstUndecSub compPtr jBV stPtr ps.p compDB st0.pTileF64 tBV (J,
      ()) diffHi) mV := by
  unfold colStepAstUndecSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let muR : Rat := f64ValRat muB
  have hmS : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
      cell64 (stPtr + 144#64) st0.pTileClG ⋆
      array64 st0.pTileF64 tf3 ⋆ array64 st0.pTileClG clg3 ⋆
      colStepUndecSh probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 mmax3 mcnt3 cnOk1 RprobRest RsbSh ⋆
        R) mV := by
    dsimp only [colStepStCells] at hmV; unfold colStepUndecSh Shield; fperm hmV
  have hUnpackS : ∀ (errC : BitVec 64) (tf' clg' : List (BitVec 64)) (m' : Mem 64),
      (cell64 (stPtr + 32#64) errC ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
        array64 st0.pTileF64 tf' ⋆ array64 st0.pTileClG clg' ⋆
        colStepUndecSh probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 mmax3 mcnt3 cnOk1 RprobRest RsbSh
          ⋆ R) m' →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tloV thiV ⋆
        array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
        array64 st0.pTileClG clg' ⋆ array64 st0.pTileMpMax mmax3 ⋆
        array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R) m' := by
    intro errC tf' clg' m' hm'; dsimp only [colStepStCells]; unfold colStepUndecSh Shield at hm'
    fperm hm'
  have hRoV := dualRo_lift (m := mV)
    (P := cell64 (stPtr + 32#64) st0.cert.err_code ⋆ cell64 (stPtr + 144#64) st0.pTileClG ⋆
      array64 st0.pTileF64 tf3 ⋆ array64 st0.pTileClG clg3 ⋆
      colStepUndecSh probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 mmax3 mcnt3 cnOk1 RprobRest RsbSh)
    (by fperm hmS) hRo
  obtain ⟨⟨RlV, hRlV⟩, hCompV⟩ := hRoV
  have hmVSave : Unit → _ := fun _ => hmV
  clear hmV hRlV
  sym =>
    fsteps_nogrp
    · -- `is_finite(diffHi)`: open `if (diff_hi > 0)` group!
      fstep; ftactic =>
        have hJa3 : ∀ mA, ColStepAstPost (probPtr := probPtr) (stPtr := stPtr)
            (tBV := tBV) (tloV := tloV) (thiV := thiV) (cj := cj) (ps := ps) (pb := pb) (P := P)
            (lam0 := lam0) (compId := compId) (st0 := st0) (sb0 := sb0)
            (cnHi1 := cnHi1) (tf3 := tf3) (clg3 := clg3) (mmax3 := mmax3) (mcnt3 := mcnt3) (cnOk1 :=
              cnOk1)
            (R := R) (RprobRest := RprobRest) (RsbSh := RsbSh) jF astB muR mA → J () mA :=
          fun mA h => by apply hJ () mA; sym => fsteps_nogrp; tactic => exact h
        clear hJ hJa2
        sym =>
          fsteps_nogrp
          · -- `diff_hi > 0`: open `if (comp_d)` group!
            fstep; ftactic =>
              have hJa4 : ∀ mA, ColStepAstPost (probPtr := probPtr) (stPtr := stPtr)
                  (tBV := tBV) (tloV := tloV) (thiV := thiV) (cj := cj) (ps := ps) (pb := pb) (P :=
                    P)
                  (lam0 := lam0) (compId := compId) (st0 := st0) (sb0 := sb0)
                  (cnHi1 := cnHi1) (tf3 := tf3) (clg3 := clg3) (mmax3 := mmax3) (mcnt3 :=
                    mcnt3) (cnOk1 := cnOk1)
                  (R := R) (RprobRest := RprobRest) (RsbSh := RsbSh) jF astB muR mA → J () mA :=
                fun mA h => by apply hJ () mA; sym => fsteps_nogrp; tactic => exact h
              clear hJ hJa3
              have hdiffF : f64IsFinite diffHi = true :=
                (f64IsFinite_iff_expMask diffHi).mpr (by assumption)
              have hdiffPos : 0 < f64ValRat diffHi :=
                (fcmpLeaf_gt_zero_iff hdiffF).mp (by assumption)
              obtain ⟨_, hlmF, hdiffLe⟩ := hDiffHi hdiffF
              obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
              rw [getElem_eq_getD lam0Ws 0#64 (hlam0L ▸ hjLt) rfl] at hlmLe
              have hMpUnch : sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 →
                  ∀ g : Fin 64,
                    (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat =
                      (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat +
                        (if astB == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
                    (astB = BitVec.ofNat 8 (3 + g.val) →
                      f64IsFinite (mmax3.getD (tBV.toNat * 64 + g.val) 0#64) = true ∧
                      f64ValRat cj - lam0 jF ≤
                        f64ValRat (mmax3.getD (tBV.toNat * 64 + g.val) 0#64) ∧
                      (0 < (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat →
                        f64ValRat (mmax3.getD (tBV.toNat * 64 + g.val) 0#64) ≤
                          f64ValRat (mmax3.getD (tBV.toNat * 64 + g.val) 0#64))) ∧
                    (astB ≠ BitVec.ofNat 8 (3 + g.val) →
                      mmax3.getD (tBV.toNat * 64 + g.val) 0#64 =
                        mmax3.getD (tBV.toNat * 64 + g.val) 0#64) := by
                intro _ g
                have hneG : astB ≠ BitVec.ofNat 8 (3 + g.val) := by
                  rw [hAst0]; exact (bv8_3_add_ne g).1.symm
                simp [beq_false_of_ne hneG, hneG]
              sym =>
                fsteps_nogrp
                · -- `comp_d == true`: update `cg[cid]` if `diff_hi > cg[cid]`!
                  ftactic =>
                    have hcdT : l0c1HasCompDist st0.flags = true := by
                      rw [← hCompD]; assumption
                    obtain ⟨RcV, hRcV⟩ := hCompV hcdT
                    have hcompL' := hcompL hcdT
                    have hVcd := hValid.2.2.2.2; rw [ite_eq_left hcdT] at hVcd
                    have hcidLt : (compWs.getD jBV.toNat 0#64).toNat < st0.nComps.toNat := by
                      have h := hVcd.2.2 jF; dsimp only [compId] at h; rw [ite_eq_left hcdT] at h;
                      exact h
                    have hcidLtP : (compWs.getD jBV.toNat 0#64).toNat < P.p :=
                      Nat.lt_of_lt_of_le hcidLt hVcd.2.1
                    rcases hLeafCur.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, hmode3, _⟩
                    rw [ite_eq_left hcdT] at hmode3
                    let cidN := (compWs.getD jBV.toNat 0#64).toNat
                    have hclSplit := array64_col_split (base := st0.pTileClG) (xs := clg3)
                      (n := P.p) (p := l0c1TileB) (jBV := tBV) (nBV := ps.p)
                      (by rw [hclg3L, Nat.mul_comm]) ht16 hPp
                      (Nat.le_trans hpM (by decide)) (by decide)
                    let cgRow := (clg3.drop (tBV.toNat * P.p)).take P.p
                    have hcgRowL : cgRow.length = P.p :=
                      col_take_len (by rw [hclg3L, Nat.mul_comm]) ht16
                    let RclgRest : Mem 64 → Prop :=
                      Shield (array64 st0.pTileClG (clg3.take (tBV.toNat * P.p)) ⋆
                        array64 (st0.pTileClG + BitVec.ofNat 64 (8 * (tBV.toNat * P.p + P.p)))
                          (clg3.drop (tBV.toNat * P.p + P.p)))
                    have hmCg : (cell64 (stPtr + 32#64) st0.cert.err_code ⋆
                        cell64 (stPtr + 144#64) st0.pTileClG ⋆
                        array64 st0.pTileF64 tf3 ⋆
                        array64 (st0.pTileClG + tBV * ps.p * 8#64) cgRow ⋆ RclgRest ⋆
                        colStepUndecSh probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 mmax3 mcnt3 cnOk1
                          RprobRest RsbSh ⋆ R) mV := by
                      rw [hclSplit] at hmS; dsimp only [cgRow, RclgRest]; unfold Shield
                      fperm hmS
                    clear hmS
                    have h8eq : (8#64 : BitVec 64) = 8 := rfl
                    rw [h8eq] at hmCg
                    have hjComp : jBV.toNat < compWs.length := hcompL' ▸ hjLt
                    have hcompEqJ : compWs[jBV.toNat]'hjComp = compWs.getD jBV.toNat 0#64 :=
                      getElem_eq_getD compWs 0#64 hjComp rfl
                    have hcidLtCg : (compWs[jBV.toNat]'hjComp).toNat < cgRow.length := by
                      rw [hcgRowL, hcompEqJ]; exact hcidLtP
                    generalize hcgPtr : st0.pTileClG + tBV * ps.p * 8 = cgPtr at hmCg ⊢
                    sym =>
                      fsteps
                      · -- `diff_hi > cg[cid]`: store `cg[cid] = diff_hi`!
                        tactic =>
                          have hclIdx : tBV.toNat * P.p + cidN < l0c1TileB * P.p :=
                            n_mul_add_lt ht16 hcidLtP
                          have hgt : fcmpLeaf .gt .d diffHi (clg3.getD (tBV.toNat * P.p +
                            cidN) 0#64) = true := by
                            have h : fcmpLeaf .gt .d diffHi
                              (cgRow[(compWs[jBV.toNat]'hjComp).toNat]'hcidLtCg) = true := by
                              assumption
                            rw [getElem_eq_getD cgRow 0#64 hcidLtCg rfl, hcompEqJ] at h
                            dsimp only [cgRow] at h; rwa [col_take_getD hcidLtP] at h
                          have hclMono : f64ValRat (clg3.getD (tBV.toNat * P.p + cidN) 0#64) ≤
                            f64ValRat diffHi :=
                            Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hdiffF (hmode3.2 cidN hcidLt).1).mp
                              hgt)
                          rename_i pk hpk _ hmPost
                          let clgN := clg3.set (tBV.toNat * P.p + cidN) diffHi
                          have hclgNL : clgN.length = l0c1TileB * P.p := by simp [clgN, hclg3L]
                          have hclN_take : clgN.take (tBV.toNat * P.p) = clg3.take (tBV.toNat *
                            P.p) := by
                            apply List.ext_getElem (by simp [clgN, hclg3L])
                            intro i hi1 hi2
                            have hiLt : i < tBV.toNat * P.p :=
                              Nat.lt_of_lt_of_le (List.length_take ▸ hi2) (Nat.min_le_left _ _)
                            simp only [List.getElem_take, clgN]
                            rw [List.getElem_set_ne (Nat.ne_of_gt
                              (Nat.lt_of_lt_of_le hiLt (Nat.le_add_right _ _)))]
                          have hclN_drop : clgN.drop (tBV.toNat * P.p + P.p) =
                            clg3.drop (tBV.toNat * P.p + P.p) := by
                            apply List.ext_getElem (by simp [clgN, hclg3L])
                            intro i hi1 hi2; simp only [List.getElem_drop, clgN]
                            rw [List.getElem_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
                              (Nat.add_lt_add_left hcidLtP _) (Nat.le_add_right _ _)))]
                          have hclN_row : (clgN.drop (tBV.toNat * P.p)).take P.p = pk := by
                            have hpkL : pk.length = P.p := by rw [hpk, List.length_set, hcgRowL]
                            have hl1 : ((clgN.drop (tBV.toNat * P.p)).take P.p).length = P.p :=
                              col_take_len (by rw [hclgNL, Nat.mul_comm]) ht16
                            apply List.ext_getElem (hl1.trans hpkL.symm)
                            intro i hi1 hi2
                            simp only [List.getElem_take, List.getElem_drop, clgN, hpk]
                            by_cases hic : i = cidN
                            · simp only [hic, hcompEqJ, cidN, List.getElem_set_self]
                            · have hNeC : (compWs[jBV.toNat]'hjComp).toNat ≠ i := by
                                rw [hcompEqJ]; exact Ne.symm hic
                              rw [List.getElem_set_ne (fun h => hic (Nat.add_left_cancel h).symm),
                                List.getElem_set_ne hNeC]
                              simp [cgRow]
                          have hclSplitN := array64_col_split (base := st0.pTileClG) (xs := clgN)
                            (n := P.p) (p := l0c1TileB) (jBV := tBV) (nBV := ps.p)
                            (by rw [hclgNL, Nat.mul_comm]) ht16 hPp
                            (Nat.le_trans hpM (by decide)) (by decide)
                          rw [hclN_take, hclN_drop, hclN_row, h8eq, hcgPtr] at hclSplitN
                          refine ⟨tf3, clgN, mmax3, mcnt3,
                            hUnpackS st0.cert.err_code tf3 clgN _ (by
                              rw [hclSplitN]; dsimp only [RclgRest] at hmPost;
                              unfold Shield at hmPost; fperm hmPost),
                            htf3L, hclgNL, hmmax3L, hmcnt3L,
                            fun _ _ _ _ => rfl,
                            fun k hk hkt c hc => by
                              dsimp only [clgN]; rw [list_set_getD_eq _ _ _ _ _ (hclg3L ▸ hclIdx),
                                ite_eq_right (n_mul_add_ne hkt hc hcidLtP)],
                            fun _ _ _ _ => ⟨rfl, rfl⟩,
                            fun _ => by simp [hAst0, Rat.add_zero],
                            fun _ => by
                              rw [ite_eq_left hcdT]; simp only [hAst0,
                                show (0#8 : BitVec 8) ≠ 2#8 by decide, ↓reduceIte, Rat.add_zero]
                              refine ⟨Rat.le_refl, fun c hc => ?_⟩
                              dsimp only [clgN]; rw [list_set_getD_eq _ _ _ _ _ (hclg3L ▸ hclIdx)]
                              by_cases hcc : c = cidN
                              · subst hcc; simp only [↓reduceIte]
                                exact ⟨hdiffF, hclMono, fun _ _ =>
                                  by dsimp only [lam0, muR] at *; grind⟩
                              · have hne : tBV.toNat * P.p + c ≠ tBV.toNat * P.p + cidN :=
                                  fun h => hcc (Nat.add_left_cancel h)
                                simp only [hne, ↓reduceIte]
                                exact ⟨(hmode3.2 c hc).1, Rat.le_refl, fun hcidEq _ => by
                                  dsimp only [compId] at hcidEq; rw [ite_eq_left hcdT] at hcidEq
                                  exact absurd hcidEq.symm hcc⟩,
                            hMpUnch⟩
                      · -- `!(diff_hi > cg[cid])`: `cg[cid] >= diff_hi`!
                        tactic =>
                          have hleCg : f64ValRat diffHi ≤ f64ValRat (clg3.getD (tBV.toNat * P.p +
                            cidN) 0#64) := by
                            refine Classical.byContradiction fun h => ?_
                            have hgt := (fcmpLeaf_eq_rat_gt hdiffF (hmode3.2 cidN hcidLt).1).mpr
                              (by grind)
                            have hf : fcmpLeaf .gt .d diffHi
                              (cgRow[(compWs[jBV.toNat]'hjComp).toNat]'hcidLtCg) = false := by
                              assumption
                            rw [getElem_eq_getD cgRow 0#64 hcidLtCg rfl, hcompEqJ] at hf
                            dsimp only [cgRow] at hf; rw [col_take_getD hcidLtP] at hf
                            rw [hgt] at hf; cases hf
                          refine ⟨tf3, clg3, mmax3, mcnt3, hmVSave (), htf3L, hclg3L, hmmax3L,
                            hmcnt3L,
                            fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩,
                            fun _ => by simp [hAst0, Rat.add_zero],
                            fun _ => by
                              rw [ite_eq_left hcdT]; simp only [hAst0,
                                show (0#8 : BitVec 8) ≠ 2#8 by decide, ↓reduceIte, Rat.add_zero]
                              refine ⟨Rat.le_refl, fun c hc =>
                                ⟨(hmode3.2 c hc).1, Rat.le_refl, fun hcidEq _ => ?_⟩⟩
                              dsimp only [compId] at hcidEq; rw [ite_eq_left hcdT] at hcidEq
                              rw [← hcidEq]; dsimp only [lam0, muR, cidN] at *; grind,
                            hMpUnch⟩
                · -- `comp_d == false`: add `diff_hi` to `tf[80 + t]`!
                  fcall hAddHi; rename_i chNew hChNew
                  fsteps_nogrp
                  tactic =>
                    have hcdF : l0c1HasCompDist st0.flags = false := by
                      rw [← hCompD]; assumption
                    rename_i pk hpk _ hmPost
                    have h80Lt : 80 + tBV.toNat < tf3.length := htf3L ▸ n_add_lt128 ht16' rfl
                    let tfN := tf3.set (80 + tBV.toNat) chNew
                    have hpkEq : pk = tfN := by
                      dsimp only [tfN]; rw [hpk, Nat.add_comm tBV.toNat 80]
                    refine ⟨tfN, clg3, mmax3, mcnt3,
                      hUnpackS st0.cert.err_code tfN clg3 _ (by rw [← hpkEq]; fperm hmPost),
                      by simp [tfN, htf3L], hclg3L, hmmax3L, hmcnt3L,
                      fun k hk _ hne80 => by dsimp only [tfN]
                                             rw [list_set_getD_eq _ _ _ _ _ h80Lt]; simp [hne80],
                      fun _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩,
                      fun _ => by
                        dsimp only [tfN]; rw [list_set_getD_eq _ _ _ _ _ h80Lt]
                        simp only [n_add_ne16 (a := 64) (b := 80) ht16' rfl, hAst0,
                          show (0#8 : BitVec 8) ≠ 2#8 by decide, ↓reduceIte, Rat.add_zero]
                        exact Rat.le_refl,
                      fun hchF => by
                        dsimp only [tfN] at hchF ⊢
                        rw [list_set_getD_eq _ _ _ _ _ h80Lt] at hchF ⊢
                        simp only [↓reduceIte] at hchF ⊢
                        rw [ite_eq_right (by rw [hcdF]; decide)]
                        simp only [hAst0, show (0#8 : BitVec 8) ≠ 1#8 by decide,
                          show (0#8 : BitVec 8) ≠ 2#8 by decide, ↓reduceIte]
                        have h1 := (hChNew hchF).2.2
                        rw [getElem_eq_getD tf3 0#64 (j := 80 + tBV.toNat)
                          (Nat.add_comm 80 tBV.toNat ▸ h80Lt) (Nat.add_comm _ _)] at h1
                        change f64ValRat (tf3.getD (80 + tBV.toNat) 0#64) +
                            (if (0 : Rat) ≤ f64ValRat cj - lam0 jF - muR then f64ValRat cj -
                              lam0 jF - muR else 0) ≤
                            f64ValRat chNew
                        have hleD : f64ValRat cj - lam0 jF - muR ≤ f64ValRat diffHi := by
                          dsimp only [lam0, muR, jF] at *; grind
                        by_cases h0 : (0 : Rat) ≤ f64ValRat cj - lam0 jF - muR
                        · simp only [h0, ↓reduceIte]
                          exact Rat.le_trans (Rat.add_le_add_left.mpr hleD) h1
                        · simp only [h0, ↓reduceIte]
                          exact Rat.le_trans (Rat.add_le_add_left.mpr (Rat.le_of_lt hdiffPos)) h1,
                      hMpUnch⟩
          · -- `!(diff_hi > 0)`: nothing changes!
            tactic =>
              have hdiffF : f64IsFinite diffHi = true :=
                (f64IsFinite_iff_expMask diffHi).mpr (by assumption)
              have hdiffLe0 : f64ValRat diffHi ≤ 0 := by
                refine Classical.byContradiction fun h => ?_
                have hgt := (fcmpLeaf_gt_zero_iff hdiffF).mpr (by grind)
                have hf : fcmpLeaf .gt .d diffHi 0#64 = false := by assumption
                rw [hgt] at hf; cases hf
              obtain ⟨_, hlmF, hdiffLe⟩ := hDiffHi hdiffF
              obtain ⟨_, _, hlmLe⟩ := hLmLo hlmF
              rw [getElem_eq_getD lam0Ws 0#64 (hlam0L ▸ hjLt) rfl] at hlmLe
              refine ⟨tf3, clg3, mmax3, mcnt3, hmVSave (), htf3L, hclg3L, hmmax3L, hmcnt3L,
                fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩,
                fun _ => by simp [hAst0, Rat.add_zero],
                fun _ => by
                  by_cases hcd : l0c1HasCompDist st0.flags = true
                  · rw [ite_eq_left hcd]; simp only [hAst0, show (0#8 : BitVec 8) ≠ 2#8 by decide,
                      ↓reduceIte, Rat.add_zero]
                    rcases hLeafCur.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, hmode3, _⟩
                    rw [ite_eq_left hcd] at hmode3
                    refine ⟨Rat.le_refl, fun c hc => ⟨(hmode3.2 c hc).1, Rat.le_refl, fun _ _ =>
                      ?_⟩⟩
                    have hc0 := (hmode3.2 c hc).2.1
                    dsimp only [lam0, muR] at *; grind
                  · rw [ite_eq_right hcd]
                    simp only [hAst0, show (0#8 : BitVec 8) ≠ 1#8 by decide,
                      show (0#8 : BitVec 8) ≠ 2#8 by decide, ↓reduceIte]
                    change f64ValRat (tf3.getD (80 + tBV.toNat) 0#64) +
                        (if (0 : Rat) ≤ f64ValRat cj - lam0 jF - muR then f64ValRat cj - lam0 jF -
                          muR else 0) ≤
                        f64ValRat (tf3.getD (80 + tBV.toNat) 0#64)
                    have hle0 : f64ValRat cj - lam0 jF - muR ≤ 0 := by
                      dsimp only [lam0, muR, jF] at *; grind
                    by_cases h0 : (0 : Rat) ≤ f64ValRat cj - lam0 jF - muR
                    · simp only [h0, ↓reduceIte]
                      have : f64ValRat (tf3.getD (80 + tBV.toNat) 0#64) + 0 =
                        f64ValRat (tf3.getD (80 + tBV.toNat) 0#64) := Rat.add_zero _
                      grind
                    · simp only [h0, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl,
                fun _ g => by
                  have hneG : astB ≠ BitVec.ofNat 8 (3 + g.val) := by
                    rw [hAst0]; exact (bv8_3_add_ne g).1.symm
                  simp [beq_false_of_ne hneG, hneG]⟩

    · tactic =>
        exact (hErrRet 5#64 tloV thiV cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 _ hcnHiL hcnOkL htf3L
          hclg3L hmmax3L hmcnt3L hKeep4 (hUnpackS 5#64 tf3 clg3 _ (by framecalc)))


private theorem col_step_ast_else_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr lam0Ptr compPtr jBV stPtr tBV tloV thiV cj muB : BitVec 64}
    {astB : BitVec 8} {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi1 tf3 clg3 mmax3 mcnt3 : List (BitVec 64)} {cnOk1 : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop} {mV : Mem 64}
    {Ja : Cont []}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (_hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (_hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (_hTileLe : st0.tileCnt.toNat ≤ l0c1TileB) (hjLt : jBV.toNat < P.p)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (_hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (_hp16k : P.p ≤ 16384)
    (_hb16 : st0.tileCnt.toNat ≤ 16) (_hStrGeP : P.p ≤ bwenAlign8 P.p) (_hStrLt : bwenAlign8 P.p <
      2 ^ 30)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hcnHiL : cnHi1.length = P.p) (hcnOkL : cnOk1.length = bwenAlign8 P.p)
    (htf3L : tf3.length = 128) (hclg3L : clg3.length = l0c1TileB * P.p)
    (hmmax3L : mmax3.length = l0c1TileB * 64) (hmcnt3L : mcnt3.length = l0c1TileB * 64)
    (_htLt3 : tBV.toNat < st0.tileCnt.toNat) (ht16 : tBV.toNat < l0c1TileB) (ht16' : tBV.toNat < 16)
    (_hAstDef : astB = sb0.tileAssignBs.getD (tBV.toNat * bwenAlign8 P.p + jBV.toNat) 0#8)
    (_hMuDef : muB = tf3.getD tBV.toNat 0#64)
    (hNotF0 : astB ≠ 1#8) (hAstNe2 : astB ≠ 2#8)
    (hKeep4 : ∀ k < st0.tileCnt.toNat,
      tf3.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
      tf3.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
      tf3.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
      tf3.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64)
    (hLeafCur : TileColScanLeafInv P (fun k =>
      f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.cardK.toNat
      jBV.toNat
      { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                 tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 } tBV.toNat)
    (_hcjF : f64IsFinite cj = true)
    (hmV : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      colStepStCells stPtr st0 st0.cert.err_code tloV thiV ⋆
      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
      array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
      array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R) mV)
    (hErrRet : ∀ (errC tlo' thi' : BitVec 64) (cnHi' : List (BitVec 64)) (cnOk' : List (BitVec 8))
      (tf' clg' mmax' mcnt' : List (BitVec 64)) (m' : Mem 64),
      cnHi'.length = P.p → cnOk'.length = bwenAlign8 P.p →
      tf'.length = 128 → clg'.length = l0c1TileB * P.p →
      mmax'.length = l0c1TileB * 64 → mcnt'.length = l0c1TileB * 64 →
      (∀ k < st0.tileCnt.toNat,
        tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
        tf'.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
        tf'.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
        tf'.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64) →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tlo' thi' ⋆
        array64 st0.pColNormHi cnHi' ⋆ array (t := i8) st0.pColNormOk cnOk' ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
        array64 st0.pTileClG clg' ⋆ array64 st0.pTileMpMax mmax' ⋆
        array64 st0.pTileMpCnt mcnt' ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hJa : ∀ mA, ColStepAstPost (probPtr := probPtr) (stPtr := stPtr)
        (tBV := tBV) (tloV := tloV) (thiV := thiV) (cj := cj) (ps := ps) (pb := pb) (P := P)
        (lam0 := fun k => f64ValRat (lam0Ws.getD k.val 0#64))
        (compId := fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        (st0 := st0) (sb0 := sb0)
        (cnHi1 := cnHi1) (tf3 := tf3) (clg3 := clg3) (mmax3 := mmax3) (mcnt3 := mcnt3) (cnOk1 :=
          cnOk1)
        (R := R) (RprobRest := RprobRest) (RsbSh :=
          RsbSh) ⟨jBV.toNat, hjLt⟩ astB (f64ValRat muB) mA →
      Ja () mA) :
    wp Γ Q X (colStepAstElseSub lam0Ptr compPtr jBV stPtr ps.p compDB st0.pTileF64 tBV cj astB muB
      (Ja, ())) mV := by
  unfold colStepAstElseSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k => if l0c1HasCompDist st0.flags then
    (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  let muR : Rat := f64ValRat muB
  have hRoV := dualRo_lift (m := mV)
    (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      colStepStCells stPtr st0 st0.cert.err_code tloV thiV ⋆
      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
      array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
      array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh)
    (by framecalc) hRo
  obtain ⟨⟨RlV, hRlV⟩, hCompV⟩ := hRoV
  sym =>
  fstep; ftactic =>
    have hJa2 : ∀ mA, ColStepAstPost (probPtr := probPtr) (stPtr := stPtr)
        (tBV := tBV) (tloV := tloV) (thiV := thiV) (cj := cj) (ps := ps) (pb := pb) (P := P)
        (lam0 := lam0) (compId := compId) (st0 := st0) (sb0 := sb0)
        (cnHi1 := cnHi1) (tf3 := tf3) (clg3 := clg3) (mmax3 := mmax3) (mcnt3 := mcnt3) (cnOk1 :=
          cnOk1)
        (R := R) (RprobRest := RprobRest) (RsbSh := RsbSh) jF astB muR mA → J () mA :=
      fun mA h => by apply hJ () mA; sym => fsteps_nogrp; tactic => exact h
    clear hJ hJa
    sym =>
      fsteps_nogrp
      · -- `ast >= 3` (`MP_BASE`) & `g >= 64`: err = 8!
        tactic =>
          exact (hErrRet 8#64 tloV thiV cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 _ hcnHiL hcnOkL
            htf3L hclg3L hmmax3L hmcnt3L hKeep4 (by framecalc))
      · -- `ast >= 3` (`MP_BASE`) & `g < 64`:
        fcall hSubHi; rename_i gjHi hGjHi
        fsteps_nogrp
        · ftactic =>
            have hAstGe3 : 3 ≤ astB.toNat := by assumption
            have hgLt64 : astB.toNat - 3 < 64 := by assumption
            let gF : Fin 64 := ⟨astB.toNat - 3, hgLt64⟩
            have hAstEqG : astB = BitVec.ofNat 8 (3 + gF.val) := bv8_eq_3_add hAstGe3
            have hAstNe0 : astB ≠ 0#8 := by rw [hAstEqG]; exact (bv8_3_add_ne gF).1
            have hAstNe1 : astB ≠ 1#8 := by rw [hAstEqG]; exact (bv8_3_add_ne gF).2.1
            have hAstNe2 : astB ≠ 2#8 := by rw [hAstEqG]; exact (bv8_3_add_ne gF).2.2
            have hgjF : f64IsFinite gjHi = true :=
              (f64IsFinite_iff_expMask gjHi).mpr (by assumption)
            have hgjLe : f64ValRat cj - lam0 jF ≤ f64ValRat gjHi := by
              have h1 := (hGjHi hgjF).2.2
              rwa [getElem_eq_getD lam0Ws 0#64 (hlam0L ▸ hjLt) rfl] at h1
            have hSlotLt : tBV.toNat * 64 + gF.val < l0c1TileB * 64 := n_mul_add_lt ht16 gF.isLt
            -- Pre-extract `mmax3[slot]` finiteness so `fsteps` doesn't carry `hLeafCur`!
            have hmp3F : sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 →
                0 < (mcnt3.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64).toNat →
                f64IsFinite (mmax3.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64) = true := by
              intro hmm hpos
              have hmm' : (decodeL0C1Node P.p (bwenAlign8 P.p) sb0.tileAssignBs (sb0.tileU64Ws.drop
                16) tBV.toNat).mm ≠ 0#64 := by
                simpa [decodeL0C1Node, list_getD_drop_eq] using hmm
              rcases hLeafCur.2.2.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, hmp3⟩
              exact ((hmp3 hmm' gF).2 hpos).1
            -- Join after `if (cnt == 0 || gj_hi > mmax[slot]) mmax[slot] = gj_hi`!
            have hmMp : (cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                array64 st0.pTileMpMax mmax3 ⋆ array64 st0.pTileMpCnt mcnt3 ⋆
                colStepMpRest probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 tf3 clg3 cnOk1 RprobRest
                  RsbSh R) mV := by
              unfold colStepMpRest Shield; fperm hmV
            refine wp_join_group (ts := [])
              (fun () mM =>
                ∃ mmaxM : List (BitVec 64),
                  (cell64 (stPtr + 152#64) st0.pTileMpMax ⋆
                    cell64 (stPtr + 160#64) st0.pTileMpCnt ⋆
                    array64 st0.pTileMpMax mmaxM ⋆ array64 st0.pTileMpCnt mcnt3 ⋆
                    colStepMpRest probPtr stPtr tloV thiV ps pb st0 sb0 cnHi1 tf3 clg3 cnOk1
                      RprobRest RsbSh R) mM ∧
                  mmaxM.length = l0c1TileB * 64 ∧
                  (∀ idx < l0c1TileB * 64, idx ≠ tBV.toNat * 64 + (astB.toNat - 3) →
                    mmaxM.getD idx 0#64 = mmax3.getD idx 0#64) ∧
                  (sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 →
                    f64IsFinite (mmaxM.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64) = true ∧
                    f64ValRat cj - lam0 jF ≤ f64ValRat (mmaxM.getD (tBV.toNat * 64 + (astB.toNat -
                      3)) 0#64) ∧
                    (0 < (mcnt3.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64).toNat →
                      f64ValRat (mmax3.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64) ≤
                        f64ValRat (mmaxM.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64))))
              (fun _ () mM ⟨mmaxM, hmMpM, hmmaxML, hmmaxOther, hmmaxGPack⟩ => by
                have hSlotBV : ((tBV * 64 + BitVec.setWidth 64 (BitVec.setWidth 32 astB - 3),
                  ()).fst).toNat =
                    tBV.toNat * 64 + (astB.toNat - 3) := by
                  have h3 : (3 : BitVec 32).toNat = 3 := rfl
                  have h64 : (64 : BitVec 64).toNat = 64 := rfl
                  have hast32 : astB.toNat < 2 ^ 32 := Nat.lt_trans astB.isLt (by decide)
                  have hsub32 : (BitVec.setWidth 32 astB - 3 : BitVec 32).toNat = astB.toNat - 3 :=
                    by
                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hast32, h3]; exact hAstGe3)),
                      BitVec.toNat_setWidth, Nat.mod_eq_of_lt hast32, h3]
                  dsimp only []
                  rw [BitVec.toNat_add, BitVec.toNat_mul, h64, BitVec.toNat_setWidth, hsub32,
                    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
                      (Nat.mul_le_mul_right 64 (Nat.le_of_lt ht16')) (by decide)),
                    Nat.mod_eq_of_lt (Nat.lt_trans hgLt64 (by decide)),
                    Nat.mod_eq_of_lt (Nat.lt_trans hSlotLt (by decide))]
                fsplit_wp (col_step_ast_mp_post_wp hAddLo hAddHi hSubHi hRo hlam0L hjLt hpM hCompD
                  hcnHiL hcnOkL htf3L hclg3L hmmaxML hmcnt3L ht16 ht16' hAstGe3 hgLt64 hNotF0
                    hAstNe2
                  hSlotBV hKeep4 hLeafCur hmmaxOther (fun h => (hmmaxGPack h).1) (fun h =>
                    (hmmaxGPack h).2.1)
                  (fun h => (hmmaxGPack h).2.2) hmMpM hErrRet hJa2))
              (fun Jm hJm => ?_)
            -- Branches of `if (cnt == 0 || gj_hi > mmax[slot]) mmax[slot] = gj_hi`
            have hSlotComm : 64 * tBV.toNat + (astB.toNat - 3) = tBV.toNat * 64 + (astB.toNat -
              3) := congrArg (· + _) (Nat.mul_comm 64 tBV.toNat)
            have hSlotLt' : 64 * tBV.toNat + (astB.toNat - 3) < l0c1TileB * 64 :=
              hSlotComm.symm ▸ hSlotLt
            have hSlotLtM : 64 * tBV.toNat + (astB.toNat - 3) < mmax3.length :=
              hmmax3L ▸ hSlotLt'
            have hSlotLtC : 64 * tBV.toNat + (astB.toNat - 3) < mcnt3.length :=
              hmcnt3L ▸ hSlotLt'
            clear hmV hRlV hCompV hLeafCur
            sym =>
              fsteps
              · -- `cnt == 0`: set `mmax[slot] = gj_hi`!
                tactic =>
                  rename_i pk hpk _ hmPost
                  have hcnt0 : (mcnt3.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64).toNat = 0 := by
                    rw [← getElem_eq_getD mcnt3 0#64 hSlotLtC hSlotComm]
                    have h : mcnt3[64 * tBV.toNat + (astB.toNat - 3)]'hSlotLtC = 0#64 := by
                      assumption
                    rw [h]; rfl
                  refine ⟨pk, by fperm hmPost, by rw [hpk, List.length_set, hmmax3L],
                    fun idx hidx hne => by
                      rw [hpk, list_set_getD_eq _ _ _ _ _ hSlotLtM,
                        ite_eq_right (hSlotComm.symm ▸ hne)],
                    fun _ => ⟨by rw [hpk, list_set_getD_eq _ _ _ _ _ hSlotLtM,
                      ite_eq_left hSlotComm.symm]; exact hgjF,
                      by rw [hpk, list_set_getD_eq _ _ _ _ _ hSlotLtM,
                        ite_eq_left hSlotComm.symm]; exact hgjLe,
                      fun hpos => absurd (hcnt0 ▸ hpos) (Nat.not_lt_zero _)⟩⟩
              · -- `cnt != 0 && gj_hi > mmax[slot]`: set `mmax[slot] = gj_hi`!
                tactic =>
                  rename_i pk hpk _ hmPost
                  refine ⟨pk, by fperm hmPost, by rw [hpk, List.length_set, hmmax3L],
                    fun idx hidx hne => by
                      rw [hpk, list_set_getD_eq _ _ _ _ _ hSlotLtM,
                        ite_eq_right (hSlotComm.symm ▸ hne)],
                    fun hmm => ⟨by rw [hpk, list_set_getD_eq _ _ _ _ _ hSlotLtM,
                      ite_eq_left hSlotComm.symm]; exact hgjF,
                      by rw [hpk, list_set_getD_eq _ _ _ _ _ hSlotLtM,
                        ite_eq_left hSlotComm.symm]; exact hgjLe,
                      fun hpos => by
                        rw [hpk, list_set_getD_eq _ _ _ _ _ hSlotLtM, ite_eq_left hSlotComm.symm]
                        have hgt : fcmpLeaf .gt .d gjHi (mmax3.getD (tBV.toNat * 64 + (astB.toNat -
                          3)) 0#64) = true := by
                          rw [← getElem_eq_getD mmax3 0#64 hSlotLtM hSlotComm]; assumption
                        exact Rat.le_of_lt ((fcmpLeaf_eq_rat_gt hgjF (hmp3F hmm hpos)).mp hgt)⟩⟩
              · -- `cnt != 0 && !(gj_hi > mmax[slot])`: keep `mmax3`!
                tactic =>
                  have hpos : 0 < (mcnt3.getD (tBV.toNat * 64 + (astB.toNat - 3)) 0#64).toNat := by
                    rw [← getElem_eq_getD mcnt3 0#64 hSlotLtC hSlotComm]
                    exact bv_pos_of_ne0 (by assumption)
                  refine ⟨mmax3, hmMp, hmmax3L, fun _ _ _ => rfl, fun hmm => ?_⟩
                  have hmF := hmp3F hmm hpos
                  have hleM : f64ValRat gjHi ≤ f64ValRat (mmax3.getD (tBV.toNat * 64 + (astB.toNat -
                    3)) 0#64) := by
                    refine Classical.byContradiction fun h => ?_
                    have hgt := (fcmpLeaf_eq_rat_gt hgjF hmF).mpr (Rat.not_le.mp h)
                    rw [← getElem_eq_getD mmax3 0#64 hSlotLtM hSlotComm] at hgt
                    have hf : fcmpLeaf .gt .d gjHi (mmax3[64 * tBV.toNat + (astB.toNat -
                      3)]'hSlotLtM) = false := by assumption
                    rw [hgt] at hf; cases hf
                  exact ⟨hmF, Rat.le_trans hgjLe hleM, fun _ => Rat.le_refl⟩
        · tactic =>
            exact (hErrRet 5#64 tloV thiV cnHi1 cnOk1 tf3 clg3 mmax3 mcnt3 _ hcnHiL hcnOkL
              htf3L hclg3L hmmax3L hmcnt3L hKeep4 (by framecalc))
      · -- Branch 3: `ast == 0` (`UNDEC`) → delegate to `col_step_ast_undec_wp`!
        fcall hAddLo; rename_i lmLo hLmLo
        fcall hSubHi; rename_i diffHi hDiffHi
        ftactic =>
          have hAst0 : astB = 0#8 := by
            have hlt3 : astB.toNat < 3 := by assumption
            apply BitVec.eq_of_toNat_eq
            have hne1 : astB.toNat ≠ 1 := fun h => hNotF0 (BitVec.eq_of_toNat_eq h)
            have hne2 : astB.toNat ≠ 2 := fun h => hAstNe2 (BitVec.eq_of_toNat_eq h)
            have hlt2 := n_lt_ne hlt3 hne2
            exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (n_lt_ne hlt2 hne1))
          fsplit_wp (col_step_ast_undec_wp hAddHi hRo hlam0L hcompL hjLt hValid hPp hpM hCompD
            hcnHiL hcnOkL htf3L hclg3L hmmax3L hmcnt3L ht16 ht16' hAst0 hLmLo hDiffHi hKeep4
              hLeafCur hmV hErrRet hJa2)

public theorem col_step_ast_wp {Γ : Env} {Q : Post [.bool]} {X : XPost}
    (hAddLo : Γ.Has "f64_add_lo" f64AddLoSpec)
    (hAddHi : Γ.Has "f64_add_hi" f64AddHiSpec)
    (hSubHi : Γ.Has "f64_sub_hi" f64SubHiSpec)
    {probPtr lam0Ptr compPtr jBV stPtr tBV tloV thiV cj : BitVec 64}
    {compDB : Bool}
    {ps : BwenL0C1ProbStruct} {pb : L0C1ProbBufs} {P : UnifiedProb}
    {lam0Ws compWs : List (BitVec 64)}
    {st0 : BwenL0C1StateStruct} {sb0 : L0C1Bufs}
    {cnHi1 tf2 tf3 clg3 mmax3 mcnt3 : List (BitVec 64)} {cnOk1 : List (BitVec 8)}
    {R RprobRest RsbSh : Mem 64 → Prop} {mV : Mem 64}
    {JtNext : Cont []}
    (hRo : L0C1DualRo st0.flags lam0Ptr compPtr lam0Ws compWs R)
    (hlam0L : lam0Ws.length = P.p) (hcompL : l0c1HasCompDist st0.flags = true → compWs.length = P.p)
    (hsbWf : L0C1BufsWf P.n P.p st0.poolM.toNat st0.maxDepth.toNat sb0)
    (hStrEq : st0.stride.toNat = bwenAlign8 P.p)
    (hTileLe : st0.tileCnt.toNat ≤ l0c1TileB) (hjLt : jBV.toNat < P.p)
    (hValid : L0C1ValidProb P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
      st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0))
    (hlam0Fin : ∀ k : Fin P.p, f64IsFinite (lam0Ws.getD k.val 0#64) = true)
    (hPp : ps.p.toNat = P.p) (hpM : P.p ≤ l0c1MaxP) (hp16k : P.p ≤ 16384)
    (hb16 : st0.tileCnt.toNat ≤ 16) (hStrGeP : P.p ≤ bwenAlign8 P.p) (hStrLt : bwenAlign8 P.p <
      2 ^ 30)
    (hCompD : compDB = l0c1HasCompDist st0.flags)
    (hcnHiL : cnHi1.length = P.p) (hcnOkL : cnOk1.length = bwenAlign8 P.p)
    (htf3L : tf3.length = 128) (hclg3L : clg3.length = l0c1TileB * P.p)
    (hmmax3L : mmax3.length = l0c1TileB * 64) (hmcnt3L : mcnt3.length = l0c1TileB * 64)
    (htLt3 : tBV.toNat < st0.tileCnt.toNat) (ht16 : tBV.toNat < l0c1TileB) (ht16' : tBV.toNat < 16)
    (ht1 : (tBV + 1).toNat = tBV.toNat + 1)
    (hNotF0 : sb0.tileAssignBs.getD (tBV.toNat * bwenAlign8 P.p + jBV.toNat) 0#8 ≠ 1#8)
    (hKeep4 : ∀ k < st0.tileCnt.toNat,
      tf3.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
      tf3.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
      tf3.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
      tf3.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64)
    (hKeepDots : ∀ k < 16, tf3.getD (112 + k) 0#64 = tf2.getD (112 + k) 0#64)
    (hLeaves3 : ∀ k < st0.tileCnt.toNat,
      TileColScanLeafInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
        (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
        st0.cardK.toNat (if k < tBV.toNat then jBV.toNat + 1 else jBV.toNat)
        { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                   tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 } k)
    (hLeafCur : TileColScanLeafInv P (fun k =>
      f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags st0.nComps.toNat
      (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
      st0.cardK.toNat jBV.toNat
      { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                 tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 } tBV.toNat)
    (hcjF : f64IsFinite cj = true)
    (hCjBd : ∀ z : Rat, loSat (P.lo ⟨jBV.toNat, hjLt⟩) z → hiSat (P.hi ⟨jBV.toNat, hjLt⟩) z →
      P.xtVec (fun i => f64ValRat (sb0.tileThetaWs.getD (tBV.toNat * P.n + i.val) 0#64)) ⟨jBV.toNat,
        hjLt⟩ * z ≤
        P.penCoord ⟨jBV.toNat, hjLt⟩ z + f64ValRat cj)
    (hmV : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      colStepStCells stPtr st0 st0.cert.err_code tloV thiV ⋆
      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
      array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
      array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh ⋆ R) mV)
    (hErrRet : ∀ (errC tlo thi : BitVec 64) (cnHi : List (BitVec 64)) (cnOk : List (BitVec 8))
      (tf clg mmax mcnt : List (BitVec 64)) (m' : Mem 64),
      cnHi.length = P.p → cnOk.length = bwenAlign8 P.p → tf.length = 128 →
      clg.length = l0c1TileB * P.p → mmax.length = l0c1TileB * 64 → mcnt.length = l0c1TileB * 64 →
      (∀ t < st0.tileCnt.toNat,
        tf.getD t 0#64 = sb0.tileF64Ws.getD t 0#64 ∧
        tf.getD (16 + t) 0#64 = sb0.tileF64Ws.getD (16 + t) 0#64 ∧
        tf.getD (32 + t) 0#64 = sb0.tileF64Ws.getD (32 + t) 0#64 ∧
        tf.getD (48 + t) 0#64 = sb0.tileF64Ws.getD (48 + t) 0#64) →
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 errC tlo thi ⋆
        array64 st0.pColNormHi cnHi ⋆ array (t := i8) st0.pColNormOk cnOk ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf ⋆
        array64 st0.pTileClG clg ⋆ array64 st0.pTileMpMax mmax ⋆
        array64 st0.pTileMpCnt mcnt ⋆ RsbSh ⋆ R) m' →
      Q (false, ()) m')
    (hJtNext : ∀ (tlo' thi' : BitVec 64) (tf' clg' mmax' mcnt' : List (BitVec 64)) (m' : Mem 64),
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
        colStepStCells stPtr st0 st0.cert.err_code tlo' thi' ⋆
        array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
        array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
        array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf' ⋆
        array64 st0.pTileClG clg' ⋆ array64 st0.pTileMpMax mmax' ⋆
        array64 st0.pTileMpCnt mcnt' ⋆ RsbSh ⋆ R) m' →
      tf'.length = 128 → clg'.length = l0c1TileB * P.p →
      mmax'.length = l0c1TileB * 64 → mcnt'.length = l0c1TileB * 64 →
      (∀ k < st0.tileCnt.toNat,
        tf'.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
        tf'.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
        tf'.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
        tf'.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64) →
      (∀ k < 16, tf'.getD (112 + k) 0#64 = tf2.getD (112 + k) 0#64) →
      (∀ k < st0.tileCnt.toNat,
        TileColScanLeafInv P (fun k => f64ValRat (lam0Ws.getD k.val 0#64)) st0.flags
          st0.nComps.toNat
          (fun k => if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0)
          st0.cardK.toNat (if k < (tBV + 1).toNat then jBV.toNat + 1 else jBV.toNat)
          { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf',
                     tileClGWs := clg', tileMpMaxWs := mmax', tileMpCntWs := mcnt' } k) →
      JtNext () m') :
    wp Γ Q X (colStepAstSub lam0Ptr compPtr jBV stPtr ps.p st0.stride compDB st0.pTileF64 tBV
      (JtNext, ()) cj) mV := by
  unfold colStepAstSub
  let lam0 : RVec P.p := fun k => f64ValRat (lam0Ws.getD k.val 0#64)
  let compId : Fin P.p → Nat := fun k =>
    if l0c1HasCompDist st0.flags then (compWs.getD k.val 0#64).toNat else 0
  let jF : Fin P.p := ⟨jBV.toNat, hjLt⟩
  have hmmax3L' : mmax3.length = 1024 := by rw [hmmax3L]; rfl
  have hmcnt3L' : mcnt3.length = 1024 := by rw [hmcnt3L]; rfl
  have hTaL' : sb0.tileAssignBs.length = 16 * bwenAlign8 P.p := by
    have h := hsbWf.2.2.2.2.2.2.2.1; unfold l0c1TileB at h; exact h
  have hStr16k : bwenAlign8 P.p ≤ 16392 :=
    Nat.le_trans (n_align8_le P.p) (Nat.le_trans (Nat.add_le_add_right hp16k 7) (by decide))
  -- Join after `if (ast == FIXED1) ... else if (ast >= MP_BASE) ... else ...`!
  let astB := sb0.tileAssignBs.getD (tBV.toNat * bwenAlign8 P.p + jBV.toNat) 0#8
  let muB := tf3.getD tBV.toNat 0#64
  let muR := f64ValRat muB
  let l0B := lam0Ws.getD jBV.toNat 0#64
  have hRoV := dualRo_lift (m := mV)
    (P := array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
        ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
      colStepStCells stPtr st0 st0.cert.err_code tloV thiV ⋆
      array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
      array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
      array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tf3 ⋆
      array64 st0.pTileClG clg3 ⋆ array64 st0.pTileMpMax mmax3 ⋆
      array64 st0.pTileMpCnt mcnt3 ⋆ RsbSh)
    (by fperm hmV) hRo
  obtain ⟨⟨RlV, hRlV⟩, hCompV⟩ := hRoV
  have hAstIdx : tBV.toNat * bwenAlign8 P.p + jBV.toNat < sb0.tileAssignBs.length :=
    hsbWf.2.2.2.2.2.2.2.1 ▸ n_mul_add_lt ht16 (Nat.lt_of_lt_of_le hjLt hStrGeP)
  have hMuF3 : f64IsFinite muB = true := hLeafCur.2.1
  have hL0F : f64IsFinite l0B = true := hlam0Fin jF
  have hMulB : tBV.toNat * st0.stride.toNat ≤ 262272 := by
    rw [hStrEq]; exact Nat.mul_le_mul (Nat.le_of_lt ht16') hStr16k
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [])
        (fun () mA =>
          ∃ (tfA clgA mmaxA mcntA : List (BitVec 64)),
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi] ⋆ array64 ps.pX pb.xWs ⋆ RprobRest ⋆
              colStepStCells stPtr st0 st0.cert.err_code tloV thiV ⋆
              array64 st0.pColNormHi cnHi1 ⋆ array (t := i8) st0.pColNormOk cnOk1 ⋆
              array (t := i8) st0.pTileAssign sb0.tileAssignBs ⋆
              array64 st0.pTileTheta sb0.tileThetaWs ⋆ array64 st0.pTileF64 tfA ⋆
              array64 st0.pTileClG clgA ⋆ array64 st0.pTileMpMax mmaxA ⋆
              array64 st0.pTileMpCnt mcntA ⋆ RsbSh ⋆ R) mA ∧
            tfA.length = 128 ∧ clgA.length = l0c1TileB * P.p ∧
            mmaxA.length = l0c1TileB * 64 ∧ mcntA.length = l0c1TileB * 64 ∧
            (∀ k < 128, k ≠ 64 + tBV.toNat → k ≠ 80 + tBV.toNat →
              tfA.getD k 0#64 = tf3.getD k 0#64) ∧
            (∀ k < l0c1TileB, k ≠ tBV.toNat → ∀ c < P.p,
              clgA.getD (k * P.p + c) 0#64 = clg3.getD (k * P.p + c) 0#64) ∧
            (∀ k < l0c1TileB, k ≠ tBV.toNat → ∀ g : Fin 64,
              mmaxA.getD (k * 64 + g.val) 0#64 = mmax3.getD (k * 64 + g.val) 0#64 ∧
              mcntA.getD (k * 64 + g.val) 0#64 = mcnt3.getD (k * 64 + g.val) 0#64) ∧
            (f64IsFinite (tfA.getD (64 + tBV.toNat) 0#64) = true →
              f64ValRat (tfA.getD (64 + tBV.toNat) 0#64) ≤
                f64ValRat (tf3.getD (64 + tBV.toNat) 0#64) +
                  (if astB = 2#8 then lam0 jF else 0)) ∧
            (f64IsFinite (tfA.getD (80 + tBV.toNat) 0#64) = true →
              if l0c1HasCompDist st0.flags then
                f64ValRat (tf3.getD (80 + tBV.toNat) 0#64) +
                  (if astB = 2#8 then f64ValRat cj else 0) ≤
                  f64ValRat (tfA.getD (80 + tBV.toNat) 0#64) ∧
                ∀ c < st0.nComps.toNat,
                  f64IsFinite (clgA.getD (tBV.toNat * P.p + c) 0#64) = true ∧
                  f64ValRat (clg3.getD (tBV.toNat * P.p + c) 0#64) ≤
                    f64ValRat (clgA.getD (tBV.toNat * P.p + c) 0#64) ∧
                  (compId jF = c → astB = 0#8 →
                    f64ValRat cj - lam0 jF - muR ≤
                      f64ValRat (clgA.getD (tBV.toNat * P.p + c) 0#64))
              else
                f64ValRat (tf3.getD (80 + tBV.toNat) 0#64) +
                  (if astB = 1#8 then 0
                   else if astB = 2#8 then f64ValRat cj
                   else max 0 (f64ValRat cj - lam0 jF - muR)) ≤
                  f64ValRat (tfA.getD (80 + tBV.toNat) 0#64)) ∧
            (sb0.tileU64Ws.getD (16 + tBV.toNat) 0#64 ≠ 0#64 → ∀ g : Fin 64,
              (mcntA.getD (tBV.toNat * 64 + g.val) 0#64).toNat =
                (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat +
                  (if astB == BitVec.ofNat 8 (3 + g.val) then 1 else 0) ∧
              (astB = BitVec.ofNat 8 (3 + g.val) →
                f64IsFinite (mmaxA.getD (tBV.toNat * 64 + g.val) 0#64) = true ∧
                f64ValRat cj - lam0 jF ≤
                  f64ValRat (mmaxA.getD (tBV.toNat * 64 + g.val) 0#64) ∧
                (0 < (mcnt3.getD (tBV.toNat * 64 + g.val) 0#64).toNat →
                  f64ValRat (mmax3.getD (tBV.toNat * 64 + g.val) 0#64) ≤
                    f64ValRat (mmaxA.getD (tBV.toNat * 64 + g.val) 0#64))) ∧
              (astB ≠ BitVec.ofNat 8 (3 + g.val) →
                mmaxA.getD (tBV.toNat * 64 + g.val) 0#64 =
                  mmax3.getD (tBV.toNat * 64 + g.val) 0#64)))
        (fun _ () mA ⟨tfA, clgA, mmaxA, mcntA, hmA, htfAL, hclgAL, hmmaxAL, hmcntAL,
          hTfOther, hClOther, hMpOther, hFlA, hModeA, hMpA⟩ => by
          have hKeep4A : ∀ k < st0.tileCnt.toNat,
              tfA.getD k 0#64 = sb0.tileF64Ws.getD k 0#64 ∧
              tfA.getD (16 + k) 0#64 = sb0.tileF64Ws.getD (16 + k) 0#64 ∧
              tfA.getD (32 + k) 0#64 = sb0.tileF64Ws.getD (32 + k) 0#64 ∧
              tfA.getD (48 + k) 0#64 = sb0.tileF64Ws.getD (48 + k) 0#64 := by
            intro k hk
            have hk16 : k < 16 := Nat.lt_of_lt_of_le hk hb16
            rw [hTfOther k (Nat.lt_trans hk16 (by decide))
                (n_lt16_ne_add hk16 rfl) (n_lt16_ne_add hk16 rfl),
              hTfOther (16 + k) (n_add_lt128 hk16 rfl) (n_add_ne16 hk16 rfl) (n_add_ne16 hk16 rfl),
              hTfOther (32 + k) (n_add_lt128 hk16 rfl) (n_add_ne16 hk16 rfl) (n_add_ne16 hk16 rfl),
              hTfOther (48 + k) (n_add_lt128 hk16 rfl) (n_add_ne16 hk16 rfl) (n_add_ne16 hk16 rfl)]
            exact hKeep4 k hk
          sym =>
            fsteps_nogrp; fstep
            ftactic =>
              have hJeFin : J () mA := by
                apply hJ () mA; sym => fsteps_nogrp; tactic =>
                  exact (hErrRet 5#64 tloV thiV cnHi1 cnOk1 tfA clgA mmaxA mcntA _ hcnHiL hcnOkL
                    htfAL hclgAL hmmaxAL hmcntAL hKeep4A (by framecalc))
              clear hJ
              sym =>
                fsteps_nogrp
                tactic =>
                  have h64A : tBV.toNat + 64 < tfA.length :=
                    htfAL ▸ Nat.add_comm 64 tBV.toNat ▸ n_add_lt128 ht16' rfl
                  have h80A : tBV.toNat + 80 < tfA.length :=
                    htfAL ▸ Nat.add_comm 80 tBV.toNat ▸ n_add_lt128 ht16' rfl
                  have htf64 : tfA[tBV.toNat + 64]'h64A = tfA.getD (64 + tBV.toNat) 0#64 :=
                    getElem_eq_getD tfA 0#64 h64A (Nat.add_comm _ _)
                  have htf80 : tfA[tBV.toNat + 80]'h80A = tfA.getD (80 + tBV.toNat) 0#64 :=
                    getElem_eq_getD tfA 0#64 h80A (Nat.add_comm _ _)
                  have hflAF : f64IsFinite (tfA.getD (64 + tBV.toNat) 0#64) = true := by
                    rw [← htf64]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                  have hchAF : f64IsFinite (tfA.getD (80 + tBV.toNat) 0#64) = true := by
                    rw [← htf80]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                  refine hJtNext tloV thiV tfA clgA mmaxA mcntA mA hmA htfAL hclgAL hmmaxAL hmcntAL
                    hKeep4A
                    (fun k hk => by
                      rw [hTfOther (112 + k) (n_add_lt128 hk rfl)
                        (n_add_ne16 ht16' rfl).symm (n_add_ne16 ht16' rfl).symm]
                      exact hKeepDots k hk)
                    (fun k hk => ?_)
                  by_cases hkt : k = tBV.toNat
                  · subst hkt; simp only [ht1, Nat.lt_succ_self, ↓reduceIte]
                    exact tileColScanLeafInv_step_active hjLt hLeafCur rfl rfl rfl
                      (hTfOther tBV.toNat (Nat.lt_trans ht16' (by decide))
                        (n_lt16_ne_add ht16' rfl) (n_lt16_ne_add ht16' rfl))
                      (hTfOther (32 + tBV.toNat) (n_add_lt128 ht16' rfl)
                        (n_add_ne16 ht16' rfl) (n_add_ne16 ht16' rfl))
                      (hTfOther (48 + tBV.toNat) (n_add_lt128 ht16' rfl)
                        (n_add_ne16 ht16' rfl) (n_add_ne16 ht16' rfl))
                      (hTfOther (96 + tBV.toNat) (n_add_lt128 ht16' rfl)
                        (n_add_ne16 ht16' rfl).symm (n_add_ne16 ht16' rfl).symm)
                      hflAF hchAF hCjBd (hFlA hflAF) (hModeA hchAF) hMpA
                  · simp only [ht1, n_lt_succ_iff_ne hkt]
                    have hk16 : k < 16 := Nat.lt_of_lt_of_le hk hb16
                    have hncLe : st0.nComps.toNat ≤ P.p := by
                      by_cases hcd : l0c1HasCompDist st0.flags = true
                      · have h := hValid.2.2.2.2; rw [ite_eq_left hcd] at h; exact h.2.1
                      · have h := hValid.2.2.2.2; rw [ite_eq_right hcd] at h
                        exact h ▸ Nat.zero_le _
                    let sbOld : L0C1Bufs :=
                      { sb0 with colNormHiWs := cnHi1, colNormOkBs := cnOk1, tileF64Ws := tf3,
                                 tileClGWs := clg3, tileMpMaxWs := mmax3, tileMpCntWs := mcnt3 }
                    exact tileColScanLeafInv_congr (sb1 := sbOld) rfl rfl rfl
                      (hTfOther k (Nat.lt_trans hk16 (by decide))
                        (n_lt16_ne_add hk16 rfl) (n_lt16_ne_add hk16 rfl))
                      (hTfOther (32 + k) (n_add_lt128 hk16 rfl)
                        (n_add_ne16 hk16 rfl) (n_add_ne16 hk16 rfl))
                      (hTfOther (48 + k) (n_add_lt128 hk16 rfl)
                        (n_add_ne16 hk16 rfl) (n_add_ne16 hk16 rfl))
                      (hTfOther (64 + k) (n_add_lt128 hk16 rfl)
                        (fun h => hkt (Nat.add_left_cancel h)) (n_add_ne16 hk16 rfl))
                      (hTfOther (80 + k) (n_add_lt128 hk16 rfl) (n_add_ne16 ht16' rfl).symm
                        (fun h => hkt (Nat.add_left_cancel h)))
                      (hTfOther (96 + k) (n_add_lt128 hk16 rfl) (n_add_ne16 ht16' rfl).symm
                        (n_add_ne16 ht16' rfl).symm)
                      (fun c hc => hClOther k (Nat.lt_of_lt_of_le hk hTileLe) hkt c
                        (Nat.lt_of_lt_of_le hc hncLe))
                      (fun g => (hMpOther k (Nat.lt_of_lt_of_le hk hTileLe) hkt g).1)
                      (fun g => (hMpOther k (Nat.lt_of_lt_of_le hk hTileLe) hkt g).2)
                      (hLeaves3 k hk))
        (fun Ja hJa => ?_)
      clear hJtNext hLeaves3 hKeepDots hCjBd ht1
      have hAstIdxC : jBV.toNat + tBV.toNat * st0.stride.toNat < sb0.tileAssignBs.length := by
        rw [hStrEq, Nat.add_comm]; exact hAstIdx
      have hAstComm : jBV.toNat + tBV.toNat * st0.stride.toNat =
          tBV.toNat * bwenAlign8 P.p + jBV.toNat := by rw [hStrEq, Nat.add_comm]
      have h64L : 64 + tBV.toNat < tf3.length := htf3L ▸ n_add_lt128 ht16' rfl
      have h80L : 80 + tBV.toNat < tf3.length := htf3L ▸ n_add_lt128 ht16' rfl
      -- 3 branches: `ast == FIXED1` (2), `ast >= MP_BASE` (3+), `else` (`UNDEC`, 0)!
      sym =>
        fsteps_nogrp
        · -- Branch 1: `ast == 2` (`FIXED1`)
          fcall hAddLo; rename_i flNew hFlNew
          fsteps_nogrp
          fcall hAddHi; rename_i chNew hChNew
          fsteps_nogrp
          tactic =>
            have hAst2 : astB = 2#8 := by
              dsimp only [astB]; rw [← getElem_eq_getD sb0.tileAssignBs 0#8 hAstIdxC hAstComm]
              exact bv8_eq_of_setWidth32_eq (by assumption)
            let tf1 := (tf3.set (64 + tBV.toNat) flNew).set (80 + tBV.toNat) chNew
            have h80L1 : 80 + tBV.toNat < (tf3.set (64 + tBV.toNat) flNew).length :=
              (List.length_set ..).symm ▸ h80L
            refine ⟨tf1, clg3, mmax3, mcnt3, by dsimp only [tf1]; framecalc,
              by simp [tf1, htf3L], hclg3L, hmmax3L, hmcnt3L, ?_, fun _ _ _ _ _ => rfl,
              fun _ _ _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
            · intro k hk hne64 hne80; dsimp only [tf1]
              rw [list_set_getD_eq _ _ _ _ _ h80L1, list_set_getD_eq _ _ _ _ _ h64L]
              simp [hne64, hne80]
            · intro hflF; dsimp only [tf1]
              rw [list_set_getD_eq _ _ _ _ _ h80L1, list_set_getD_eq _ _ _ _ _ h64L] at hflF ⊢
              simp only [n_add_ne16 (a := 64) (b := 80) ht16' rfl, ↓reduceIte] at hflF ⊢
              simp only [hAst2, ↓reduceIte]
              have h1 := (hFlNew hflF).2.2
              have h64 : tf3[tBV.toNat + 64]'(Nat.add_comm 64 tBV.toNat ▸ h64L) =
                  tf3.getD (64 + tBV.toNat) 0#64 :=
                getElem_eq_getD tf3 0#64 (Nat.add_comm 64 tBV.toNat ▸ h64L) (Nat.add_comm _ _)
              have hlam : lam0Ws[jBV.toNat]'(hlam0L ▸ hjLt) = lam0Ws.getD jBV.toNat 0#64 :=
                getElem_eq_getD lam0Ws 0#64 (hlam0L ▸ hjLt) rfl
              rw [h64, hlam] at h1
              exact h1
            · intro hchF; dsimp only [tf1]
              rw [list_set_getD_eq _ _ _ _ _ h80L1] at hchF ⊢
              simp only [↓reduceIte] at hchF ⊢
              have h1 := (hChNew hchF).2.2
              have h80 : (tf3.set (tBV.toNat + 64) flNew)[tBV.toNat + 80]'(
                  (List.length_set ..).symm ▸ Nat.add_comm 80 tBV.toNat ▸ h80L) =
                  tf3.getD (80 + tBV.toNat) 0#64 := by
                rw [List.getElem_set_ne (by
                  rw [Nat.add_comm tBV.toNat 64, Nat.add_comm tBV.toNat 80]
                  exact n_add_ne16 (a := 64) (b := 80) ht16' rfl)]
                exact getElem_eq_getD tf3 0#64 (Nat.add_comm 80 tBV.toNat ▸ h80L) (Nat.add_comm _ _)
              simp only [‹_ = tf3.set (tBV.toNat + 64) flNew›, h80] at h1
              by_cases hcd : l0c1HasCompDist st0.flags = true
              · rw [ite_eq_left hcd]; simp only [hAst2, ↓reduceIte]
                have hm3 := hLeafCur.2.2.2.2.2.2.2.2.2.2.2
                rcases hm3 with ⟨_, _, _, hmode3, _⟩
                rw [ite_eq_left hcd] at hmode3
                refine ⟨h1, fun c hc => ⟨(hmode3.2 c hc).1, Rat.le_refl,
                  fun _ h0 => absurd h0 (by decide)⟩⟩
              · rw [ite_eq_right hcd]; simp only [hAst2, show (2#8 : BitVec 8) ≠ 1#8 by decide,
                  ↓reduceIte]
                exact h1
            · intro _ g
              have hneG : astB ≠ BitVec.ofNat 8 (3 + g.val) := by
                rw [hAst2]; exact (bv8_3_add_ne g).2.2.symm
              simp [beq_false_of_ne hneG, hneG]
        · -- `ast != 2`: delegate to `col_step_ast_else_wp`!
          ftactic =>
            have hAstNe2 : astB ≠ 2#8 := by
              dsimp only [astB]; rw [← getElem_eq_getD sb0.tileAssignBs 0#8 hAstIdxC hAstComm]
              exact bv8_ne_of_setWidth32_ne (by assumption)
            have hAstEqG : sb0.tileAssignBs[jBV.toNat + tBV.toNat * st0.stride.toNat]'hAstIdxC =
                astB := getElem_eq_getD sb0.tileAssignBs 0#8 hAstIdxC hAstComm
            have htTf : tBV.toNat < tf3.length := htf3L ▸ Nat.lt_trans ht16' (by decide)
            have hMuEqG : tf3[tBV.toNat]'htTf = muB := getElem_eq_getD tf3 0#64 htTf rfl
            rw [hAstEqG, hMuEqG]
            fsplit_wp (col_step_ast_else_wp hAddLo hAddHi hSubHi
              hRo hlam0L hcompL hsbWf hStrEq hTileLe hjLt hValid hlam0Fin
              hPp hpM hp16k hb16 hStrGeP hStrLt hCompD hcnHiL hcnOkL
              htf3L hclg3L hmmax3L hmcnt3L htLt3 ht16 ht16' rfl rfl hNotF0 hAstNe2
              hKeep4 hLeafCur hcjF hmV hErrRet (hJa ()))

end LeanQbe.T.Examples.NumOpt.Proofs.L0CardChecker.TileColStepAst
