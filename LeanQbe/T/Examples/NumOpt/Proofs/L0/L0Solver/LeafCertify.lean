/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.MathHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.RelaxedComplete
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafCertify`: WP Proof for `bwen_l0_vsolv_leaf_certify`

Verifies function 12 of `bwen_l0_verified_solver.h` (`<= std3`, zero `sorry`) against
`bwenL0VsolvLeafCertifySpec`:
1. Calls `bwen_l0_vsolv_leaf_ccd` for `leaf_iters` sweeps on the leaf support.
2. Evaluates `bwen_l0_vsolv_leaf_primal_upper` and updates incumbent `(best_P_hi, beta_best)` if
   strictly improved (preserving box feasibility & `unifiedL0Obj ≤ best_P_hi`).
3. Evaluates `bwen_l0_vsolv_leaf_dual_lower` and outward-rounded gap
   `gap_hi = f64_next_up(best_P_hi - D_lo)`:
   - Soundness (`ok = true`): certifies `L0NodeDualCert` with `best_P_hi - D_lo ≤ tol`.
   - Completeness (`L0CompleteRegime` at any leaf with `l0LeafFpFloor < tol` and
     `l0LeafIterBound ≤ leaf_iters`): guarantees `ok = true` via `Spec.l0_leaf_gap_closes`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCertify

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.L0VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.MathHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.RelaxedComplete
open LeanQbe.T.Examples.NumOpt.Proofs.DualGap.Specs
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 0. Pure-Kernel `Rat` / `pow2Z` & Direct WP Combinator Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at this
private theorem r_mul_le_of_le_one {c x : Rat} (hc : c ≤ 1) (hx : 0 ≤ x) : c * x ≤ x := by
  have := Rat.mul_le_mul_of_nonneg_right hc hx; rwa [Rat.one_mul] at this
private theorem r_frac_nn (a b : Nat) : (0 : Rat) ≤ OfNat.ofNat a / OfNat.ofNat b := by
  change (0 : Rat) ≤ (a : Rat) / (b : Rat)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Rat.div_def, show ((0 : Nat) : Rat) = 0 from rfl, Rat.inv_zero, Rat.mul_zero]
    exact Rat.le_refl
  · exact rat_div_nonneg (Rat.natCast_nonneg (a := a)) (Rat.natCast_pos.mpr hb)
private theorem r_frac_le_nat (a b c : Nat) (h : (Nat.ble 1 b && Nat.ble a (c * b)) = true) :
    OfNat.ofNat (α := Rat) a / OfNat.ofNat b ≤ OfNat.ofNat c := by
  have ⟨hb, hle⟩ := Bool.and_eq_true_iff.mp h; change (a : Rat) / (b : Rat) ≤ (c : Rat)
  rw [rat_div_le_iff (Rat.natCast_pos.mpr (Nat.le_of_ble_eq_true hb)), ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true hle)
private theorem r_u64_nn : 0 ≤ u64 := Rat.le_of_lt u64_pos
private theorem r_eta_nn : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
private theorem r_cu_nn (c : Nat) : 0 ≤ OfNat.ofNat c * u64 :=
  r_mn (Rat.natCast_nonneg (a := c)) r_u64_nn
private theorem r_ce_nn (c : Nat) : 0 ≤ OfNat.ofNat c * eta64 :=
  r_mn (Rat.natCast_nonneg (a := c)) r_eta_nn
private theorem r_abs_of_nonneg {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  rw [rat_abs_eq, ite_eq_left hx]
private theorem r_abs_sub {x y a b : Rat} (hx : x.abs ≤ a) (hy : y.abs ≤ b) :
    (x - y).abs ≤ a + b := by
  rw [Rat.sub_eq_add_neg]; exact r_tr (rat_abs_add_le x (-y)) (r_add_le hx (by rwa [rat_abs_neg]))
private theorem p2_nat_le (m k : Nat) (h : Nat.ble m (2 ^ k) = true) :
    OfNat.ofNat (α := Rat) m ≤ pow2Z (k : Int) := by
  change (m : Rat) ≤ pow2Z (k : Int)
  rw [pow2Z_ofNat_eq k]; exact Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h)
private theorem p2_le {x : Rat} {a : Int} (hx : x ≤ pow2Z a) (b : Int)
    (h : decide (a ≤ b) = true) : x ≤ pow2Z b := r_tr hx (pow2Z_le_of_le (of_decide_eq_true h))
private theorem p2_m {x y : Rat} {a b : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ pow2Z a)
    (hy : y ≤ pow2Z b) (c : Int) (h : decide (a + b ≤ c) = true) : x * y ≤ pow2Z c :=
  pow2Z_mul_le hx0 hy0 hx hy (c := c) (of_decide_eq_true h)
private theorem p2_s {x y : Rat} {a b : Int} (hx : x ≤ pow2Z a) (hy : y ≤ pow2Z b) (c : Int)
    (h : decide (a ≤ c - 1 ∧ b ≤ c - 1 ∧ (c - 1) + 1 ≤ c) = true) : x + y ≤ pow2Z c :=
  have ⟨h1, h2, h3⟩ := of_decide_eq_true h; pow2Z_sum_le hx hy (k := c - 1) (c := c) h1 h2 h3
private theorem p2_4u_le : 4 * u64 ≤ pow2Z (-51) := by rw [four_u64_eq]; exact Rat.le_refl
private theorem p2_4e_le : 4 * eta64 ≤ pow2Z (-1073) := by rw [four_eta64_eq]; exact Rat.le_refl
private theorem p2_8u_le : 8 * u64 ≤ pow2Z (-50) := by
  unfold u64; rw [← pow2Z_3_eq, ← pow2Z_add]; exact Rat.le_refl
private theorem p2_8e_le : 8 * eta64 ≤ pow2Z (-1072) := by
  unfold eta64; rw [← pow2Z_3_eq, ← pow2Z_add]; exact Rat.le_refl
private theorem p2_32u_le_one : 32 * u64 ≤ 1 := r_tr u64_mul_32_le_quarter (r_frac_le_nat 1 4 1 rfl)
private theorem p2_16u_le_one : 16 * u64 ≤ 1 :=
  r_tr (Rat.mul_le_mul_of_nonneg_right (by decide : (16 : Rat) ≤ 32) r_u64_nn) p2_32u_le_one
private theorem p2_4u_le_one : 4 * u64 ≤ 1 :=
  r_tr (Rat.mul_le_mul_of_nonneg_right (by decide : (4 : Rat) ≤ 32) r_u64_nn) p2_32u_le_one
private theorem wp_ld_i64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩
private theorem wp_ld_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (v : BitVec 64) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hv : xs[i]'hi = v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load f64 a k) m := ⟨v, hv ▸ ha ▸ loadVal_array64 hi hm, hk⟩
private theorem wp_ld_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val f64 → Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i]'hi, ha ▸ loadVal_array64 hi hm, hk⟩
private theorem wp_st_f64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm; ⟨ha ▸ hok, hk _ (ha ▸ hst)⟩
private theorem wp_st_f64_eq {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (xs xs' : List (BitVec 64)) (i : Nat) {R : Mem 64 → Prop}
    {v : Arg Val f64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (array64 base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hi : i < xs.length) (hxs : xs.set i v.val = xs')
    (hk : ∀ m', (array64 base xs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store (t := f64) v a cont) m :=
  let ⟨hok, hst⟩ := store_array64 v.val hi hm; ⟨ha ▸ hok, hk _ (hxs ▸ ha ▸ hst)⟩
private theorem wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t e) m := ⟨fun _ => ht, fun h => nomatch hc.symm.trans h⟩
private theorem wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {t e : Expr Val Cont rs} (hc : c.val = false) (he : wp Γ Q X e m) :
    wp Γ Q X (.jnz c t e) m := ⟨fun h => Bool.noConfusion (hc.symm.trans h), fun _ => he⟩
private theorem wp_blocks_get_here {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ts : List Ty} {ss : List (List Ty)} {b : Tup Val ts → Expr Val Cont rs}
    {bs : Blocks Val Cont rs ss} {xs : Tup Val ts} (h : wp Γ Q X (b xs) m) :
    wp Γ Q X ((Blocks.cons b bs).get Member.here xs) m := h
private theorem list_lt {α : Type} {xs : List α} (n : Nat) {i : Nat}
    (hlen : xs.length = n) (hi : i < n) : i < xs.length := hlen ▸ hi
private theorem lt20 {xs : List (BitVec 64)} {i : Nat} (hl : xs.length = 20)
    (hi : Nat.ble (i + 1) 20 = true) : i < xs.length := hl ▸ Nat.le_of_ble_eq_true hi
private theorem bv64_mul8_eq (j : BitVec 64) : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
private theorem bv64_addr_idx (base j : BitVec 64) :
    base + j * 8#64 = base + BitVec.ofNat 64 (8 * j.toNat) := congrArg (base + ·) (bv64_mul8_eq j)
private theorem bv64_addr_zero (base : BitVec 64) : base = base + BitVec.ofNat 64 (8 * 0) := by simp
private theorem bv64_add1_of_lt {a : BitVec 64} {bound lim : Nat}
    (hlt : a.toNat < bound) (hb : bound ≤ lim) (hlim : lim < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hlt hb) hlim)
private theorem nat_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem nat_lt_of_lt_succ_ne {a b : Nat} (hlt : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
private theorem bwenAlign8_ge (p : Nat) : p ≤ bwenAlign8 p := by
  unfold bwenAlign8; have h1 := Nat.div_add_mod (p + 7) 8
  have h3 : (p + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (p + 7) (by decide : 0 < 8))
  rw [Nat.mul_comm] at h1
  have h4 : (p + 7) / 8 * 8 + (p + 7) % 8 ≤ (p + 7) / 8 * 8 + 7 := Nat.add_le_add_left h3 _
  rw [h1] at h4; exact Nat.le_of_add_le_add_right h4
private theorem bwenAlign8_lt_2_58 {p : Nat} (hp : p ≤ l0VsolvMaxP) : bwenAlign8 p < 2 ^ 58 := by
  unfold bwenAlign8
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right 8 (Nat.div_le_div_right (Nat.add_le_add_right hp 7))) (by decide)

/-! ## 1. Pure Regime & Objective Bridge Helpers (`<= std3`) -/

private theorem lc_state_split_cert (stPtr : BitVec 64) (st : BwenL0VsolvStateStruct) :
    BwenL0VsolvStateMem stPtr st = (BwenCertOutMem stPtr st.cert ⋆ array64 (stPtr + 72#64)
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
private def LcFlatMem (probPtr lam0Ptr stPtr : BitVec 64)
    (ps : BwenProbStruct) (pb : ProbBufs) (lam0Ws : List (BitVec 64))
    (st : BwenL0VsolvStateStruct) (sb : L0VsolvBufs) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
      ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
    array64 stPtr [st.cert.D_lo, st.cert.P_hi, st.cert.gap_hi, st.cert.rad_hi,
      st.cert.tmp_lo, st.cert.tmp_hi, st.cert.certified, st.cert.screenedCount,
      st.cert.errCode, st.pBetaBest, st.pBetaCand, st.pThetaCand, st.pRCand,
      st.pWork2n, st.pCurAssign, st.pStackBuf, st.bestPHi, st.minDLo,
      st.maxGapHi, st.nodesExplored] ⋆
    array64 st.pBetaBest sb.betaBestWs ⋆ array64 st.pBetaCand sb.betaCandWs ⋆
    array64 st.pThetaCand sb.thetaCandWs ⋆ array64 st.pRCand sb.rCandWs ⋆
    array64 st.pWork2n sb.w2nWs ⋆ array (t := i8) st.pCurAssign sb.curAssignBs ⋆
    array (t := i8) st.pStackBuf sb.stackBs ⋆
    (array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
      array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
      array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
      (if ps.nGroups = 0#64 then emp else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
            array (t := i32) ps.pGroupKind pb.gKindWs ⋆
            array64 ps.pGroupW pb.gWws) ⋆
      array64 lam0Ptr lam0Ws ⋆ R)
private theorem lc_flat_iff {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    (st : BwenL0VsolvStateStruct) (sb : L0VsolvBufs) {R : Mem 64 → Prop} (m0 : Mem 64) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆ L0VsolvStateMem stPtr st sb ⋆ R) m0 ↔
    LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws st sb R m0 := by
  unfold ProbMem BwenProbMem BwenProbStruct.toWords L0VsolvStateMem BwenL0VsolvStateMem
    BwenL0VsolvStateStruct.toWords BwenCertOutStruct.toWords LcFlatMem
  constructor <;> exact fun h => sep_cast h (by ac_rfl)
private theorem unifiedL0Obj_eq_primalL0Obj {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    (hl0 : L0ValidProb P lam0)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j) (β : RVec P.p) :
    unifiedL0Obj P lam0 β = (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv).primalL0Obj β := by
  unfold unifiedL0Obj L0BwenProb.primalL0Obj L0BwenProb.primalL0Coord toL0BwenProb
    UnifiedProb.toBwenProblem BwenProblem.res UnifiedProb.res vecSub
    BwenProblem.matVec UnifiedProb.matVec BwenProblem.penCoord UnifiedProb.penCoord
  congr 1
private theorem unifiedL0Obj_nonneg {P : UnifiedProb} {lam0 : RVec P.p}
    (hL0 : L0ValidProb P lam0) (β : RVec P.p) : 0 ≤ unifiedL0Obj P lam0 β := by
  unfold unifiedL0Obj
  refine r_an (r_mn (r_frac_nn 1 2) (normSq_nonneg _)) (finSum_nonneg fun j => ?_)
  have hl0 : 0 ≤ (if β j = 0 then 0 else lam0 j) := by
    split; exact Rat.le_refl; exact (hL0.2.2.2 j).2.2
  unfold UnifiedProb.penCoord ratPosPart ratNegPart
  have hp : 0 ≤ P.lamPos j * (if 0 ≤ β j then β j else 0) :=
    r_mn (P.hlamPos j) (by split; assumption; exact Rat.le_refl)
  have hn : 0 ≤ P.lamNeg j * (if β j ≤ 0 then -β j else 0) := r_mn (P.hlamNeg j) (by
      split
      · rename_i h; have := Rat.neg_le_neg h; rwa [show -(0 : Rat) = 0 from rfl] at this
      · exact Rat.le_refl)
  have hr : 0 ≤ (P.rho j / 2) * ratSq (β j) :=
    r_mn (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg _)
  exact r_an hl0 (r_an (r_an hp hn) hr)
private theorem leafBoxFeas_imp_unifiedBoxFeas {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hl0 : L0ValidProb P lam0}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {a : Fin P.p → NodeState} {β : RVec P.p}
    (hβ : (leafBwenProb (toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv) a).BoxFeas β) :
    P.BoxFeas β := by
  intro j; have hlo0 : loVal j ≤ 0 := by have h := (hl0.2.2.2 j).1; rw [hlo j] at h; exact h
  have hhi0 : 0 ≤ hiVal j := by have h := (hl0.2.2.2 j).2.1; rw [hhi j] at h; exact h
  have hj := hβ j; dsimp only [leafBwenProb, toL0BwenProb, UnifiedProb.toBwenProblem] at hj
  unfold loSat hiSat; rw [hlo j, hhi j]
  by_cases ha0 : a j = .fixed0
  · simp only [ha0, ↓reduceIte] at hj; exact ⟨r_tr hlo0 hj.1, r_tr hj.2 hhi0⟩
  · simp only [ha0, ↓reduceIte] at hj; exact hj
private theorem lc_primal_upper_le_pow2_1018 {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    (hL0 : L0ValidProb P lam0)
    (hReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    {β : RVec P.p} (hβBox : P.BoxFeas β) :
    unifiedL0Obj P lam0 β + l0LeafPrimalFpErr Rg M_lam0 ≤ pow2Z 1018 := by
  have hMr413 := (l0_regime_pow2_bounds Rg hL0.2.2.1).1
  have hn20 : (P.n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 Rg.hDims.2.1
  have hp12 : (P.p : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 hL0.2.2.1
  have hnNN : (0 : Rat) ≤ (P.n : Rat) := Rat.natCast_nonneg
  have hpNN : (0 : Rat) ≤ (P.p : Rat) := Rat.natCast_nonneg
  have hβBoxB : (P.toBwenProblem loVal hiVal hlo hhi hcurv).BoxFeas β := fun j => by
    have hj := hβBox j; unfold loSat hiSat at hj; rw [hlo j, hhi j] at hj; exact hj
  have hresMr : ∀ i : Fin P.n, (P.res β i).abs ≤ Rg.M_r := fun i =>
    r_abs_sub (Rg.hy i) (r_tr (finSum_abs_le _) (by
      rw [Rat.mul_assoc (P.p : Rat), ← finSum_const (n := P.p)]
      refine finSum_le fun j => ?_; rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _)
        (Rg.hX i j) (Rg.boxFeas_abs_le hβBoxB j)))
  have hfitLe : (1 / 2) * normSq (P.res β) ≤ pow2Z 846 := by
    have hns : normSq (P.res β) ≤ (P.n : Rat) * ratSq Rg.M_r := by
      unfold normSq; rw [← finSum_const (n := P.n)]
      refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
      rw [r_abs_of_nonneg Rg.M_r_nonneg]; exact hresMr i
    have hnMr2 := p2_m hnNN (ratSq_nonneg _) hn20
      (p2_m Rg.M_r_nonneg Rg.M_r_nonneg hMr413 hMr413 826 rfl) 846 rfl
    exact r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) (normSq_nonneg _)) (r_tr hns hnMr2)
  have hMpenNN : 0 ≤ l0LeafCoordPenMax Rg M_lam0 := r_an (r_an (r_mn Rg.hMlam Rg.hMβ)
    (r_mn (r_mn (r_frac_nn 1 2) Rg.hMρ) (ratSq_nonneg Rg.M_β))) hReg.1
  have hMpen1 : l0LeafCoordPenMax Rg M_lam0 ≤ pow2Z 602 := by
    unfold l0LeafCoordPenMax
    have h1 := p2_m Rg.hMlam Rg.hMβ Rg.hNoOverflow.2.2.2.1 Rg.hNoOverflow.2.2.1 400 rfl
    have h2b := p2_m Rg.hMρ (ratSq_nonneg _) Rg.hNoOverflow.2.2.2.2.1
      (p2_m Rg.hMβ Rg.hMβ Rg.hNoOverflow.2.2.1 Rg.hNoOverflow.2.2.1 400 rfl) 600 rfl
    have h2 : (1 / 2) * Rg.M_ρ * ratSq Rg.M_β ≤ pow2Z 600 := by
      rw [Rat.mul_assoc]
      exact r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) (r_mn Rg.hMρ (ratSq_nonneg _))) h2b
    exact p2_s (p2_s h1 h2 601 rfl) hReg.2.1 602 rfl
  have hpMpen614 : (P.p : Rat) * l0LeafCoordPenMax Rg M_lam0 ≤ pow2Z 614 :=
    p2_m hpNN hMpenNN hp12 hMpen1 614 rfl
  have hpenLe : finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) ≤
      pow2Z 614 := by
    have h1 : finSum (fun j : Fin P.p => (if β j = 0 then 0 else lam0 j) + P.penCoord j (β j)) ≤
        finSum (fun _ : Fin P.p => l0LeafCoordPenMax Rg M_lam0) := by
      refine finSum_le fun j => ?_
      have hβa := Rg.boxFeas_abs_le hβBoxB j
      have hl0 : (if β j = 0 then 0 else lam0 j) ≤ M_lam0 := by
        split; exact hReg.1; exact hReg.2.2 j
      unfold UnifiedProb.penCoord ratPosPart ratNegPart l0LeafCoordPenMax
      have hlin : P.lamPos j * (if 0 ≤ β j then β j else 0) +
          P.lamNeg j * (if β j ≤ 0 then -β j else 0) ≤ Rg.M_lam * Rg.M_β := by
        have ⟨hL, hR⟩ := rat_abs_le_iff.mp hβa
        by_cases h0 : 0 ≤ β j
        · rw [ite_eq_left h0, show (if β j ≤ 0 then -β j else 0) = 0 by
              split; rename_i h; rw [Rat.le_antisymm h h0]; rfl; rfl, Rat.mul_zero, Rat.add_zero]
          exact rat_mul_le_mul (Rg.hlamNN j).1 h0 (Rg.hlam j).1 hR
        · have hnp : β j ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h0)
          have hnn : 0 ≤ -β j := by
            have := Rat.neg_le_neg hnp; rwa [show -(0 : Rat) = 0 from rfl] at this
          rw [ite_eq_right h0, ite_eq_left hnp, Rat.mul_zero, Rat.zero_add]
          exact rat_mul_le_mul (Rg.hlamNN j).2 hnn (Rg.hlam j).2 (Rat.neg_le_iff.mpr hL)
      have hq : (P.rho j / 2) * ratSq (β j) ≤ (1 / 2) * Rg.M_ρ * ratSq Rg.M_β := by
        have hsq : ratSq (β j) ≤ ratSq Rg.M_β :=
          rat_sq_le_sq_of_abs_le (by rw [r_abs_of_nonneg Rg.hMβ]; exact hβa)
        have h2 := rat_mul_le_mul (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
          (ratSq_nonneg _) (rat_div_le_div_of_nonneg_right (Rg.hrhoHi j) (by decide)) hsq
        rwa [show Rg.M_ρ / 2 = (1 / 2) * Rg.M_ρ by
          rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]] at h2
      rw [show Rg.M_lam * Rg.M_β + 1 / 2 * Rg.M_ρ * ratSq Rg.M_β + M_lam0 =
        M_lam0 + (Rg.M_lam * Rg.M_β + 1 / 2 * Rg.M_ρ * ratSq Rg.M_β) by ac_rfl]
      exact r_add_le hl0 (r_add_le hlin hq)
    rw [finSum_const] at h1; exact r_tr h1 hpMpen614
  have hFp900 : l0LeafPrimalFpErr Rg M_lam0 ≤ pow2Z 900 := by
    unfold l0LeafPrimalFpErr; let Δr := l0LeafPrimalResErr Rg; let r2Max := ratSq (Rg.M_r + Δr)
    let fitRowErr := 2 * Rg.M_r * Δr + ratSq Δr + 4 * u64 * r2Max + 4 * eta64
    let fitSumErr :=
      (P.n : Rat) * fitRowErr + (P.n : Rat) * (8 * u64 * ((P.n : Rat) * r2Max) + 8 * eta64)
    let M_fit := (P.n : Rat) * r2Max + fitSumErr
    let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
    let penSumErr := (P.p : Rat) * ((32 * u64 * l0LeafCoordPenMax Rg M_lam0 +
      (32 + 4 * Rg.M_ρ) * eta64) + 16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) +
      16 * eta64)
    let M_tot :=
      (1 / 2) * M_fit + (P.p : Rat) * l0LeafCoordPenMax Rg M_lam0 + halfFitErr + penSumErr
    change halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64 ≤ pow2Z 900
    have hΔrNN : 0 ≤ Δr := r_mn hpNN (r_an (r_mn (r_cu_nn 20) Rg.M_r_nonneg) (r_ce_nn 20))
    have hΔr : Δr ≤ pow2Z 378 := by
      have ha := p2_m (by decide : (0 : Rat) ≤ 20) r_u64_nn
        (p2_nat_le 20 5 rfl) u64_le_pow2Z (-48) rfl
      have hc := p2_m (by decide : (0 : Rat) ≤ 20) r_eta_nn
        (p2_nat_le 20 5 rfl) eta64_le_pow2Z (-1070) rfl
      exact p2_m hpNN (r_an (r_mn (r_cu_nn 20) Rg.M_r_nonneg) (r_ce_nn 20)) hp12
        (p2_s (p2_m (r_cu_nn 20) Rg.M_r_nonneg ha hMr413 365 rfl) hc 366 rfl) 378 rfl
    have hrSum414 := p2_s hMr413 hΔr 414 rfl
    have hr2_828 : r2Max ≤ pow2Z 828 :=
      p2_m (r_an Rg.M_r_nonneg hΔrNN) (r_an Rg.M_r_nonneg hΔrNN) hrSum414 hrSum414 828 rfl
    have hr2NN : 0 ≤ r2Max := ratSq_nonneg _
    have hfrNN : 0 ≤ fitRowErr := r_an (r_an (r_an (r_mn (r_mn (by decide) Rg.M_r_nonneg) hΔrNN)
      (ratSq_nonneg _)) (r_mn (r_cu_nn 4) hr2NN)) (r_ce_nn 4)
    have hfr831 : fitRowErr ≤ pow2Z 831 := by
      have ha := pow2Z_two_mul_le (p2_m Rg.M_r_nonneg hΔrNN hMr413 hΔr 791 rfl)
        (c := 792) (by decide)
      rw [← Rat.mul_assoc 2] at ha; have h12 := p2_s ha (p2_m hΔrNN hΔrNN hΔr hΔr 756 rfl) 793 rfl
      have h34 := p2_s (p2_m (r_cu_nn 4) hr2NN p2_4u_le hr2_828 777 rfl) p2_4e_le 778 rfl
      dsimp only [fitRowErr]; rw [Rat.add_assoc (2 * Rg.M_r * Δr + ratSq Δr)]
      exact p2_le (p2_s h12 h34 794 rfl) 831 rfl
    have hnr2_848 : (P.n : Rat) * r2Max ≤ pow2Z 848 := p2_m hnNN hr2NN hn20 hr2_828 848 rfl
    have hfsNN : 0 ≤ fitSumErr :=
      r_an (r_mn hnNN hfrNN) (r_mn hnNN (r_an (r_mn (r_cu_nn 8) (r_mn hnNN hr2NN)) (r_ce_nn 8)))
    have hfs853 : fitSumErr ≤ pow2Z 853 := p2_s (p2_m hnNN hfrNN hn20 hfr831 851 rfl)
        (p2_m hnNN (r_an (r_mn (r_cu_nn 8) (r_mn hnNN hr2NN)) (r_ce_nn 8)) hn20
          (p2_s (p2_m (r_cu_nn 8) (r_mn hnNN hr2NN) p2_8u_le hnr2_848 798 rfl) p2_8e_le 799 rfl)
          819 rfl) 853 rfl
    have hMfitNN : 0 ≤ M_fit := r_an (r_mn hnNN hr2NN) hfsNN
    have hMfit855 : M_fit ≤ pow2Z 855 := p2_s hnr2_848 hfs853 855 rfl
    have hhfNN : 0 ≤ halfFitErr :=
      r_an (r_an (r_mn (r_frac_nn 1 2) hfsNN)
        (r_mn (r_cu_nn 4) (r_mn (r_frac_nn 1 2) hMfitNN))) (r_ce_nn 4)
    have hhf856' : halfFitErr ≤ pow2Z 856 := by
      have h1 := r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) hfsNN) hfs853
      have h2 : 4 * u64 * ((1 / 2) * M_fit) ≤ pow2Z 854 := by
        have hm := r_tr (r_mul_le_of_le_one p2_4u_le_one (r_mn (r_frac_nn 1 2) hMfitNN))
          (Rat.mul_le_mul_of_nonneg_left hMfit855 (r_frac_nn 1 2))
        have h2a : (1 / 2) * pow2Z 855 = pow2Z 854 := by
          rw [show pow2Z 855 = 2 * pow2Z 854 by rw [← pow2Z_add_one]; rfl, ← Rat.mul_assoc,
            show (1 : Rat) / 2 * 2 = 1 by
              rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide)], Rat.one_mul]
        rwa [h2a] at hm
      exact p2_s (p2_s h1 h2 855 rfl) p2_4e_le 856 rfl
    have hinNN : 0 ≤ (32 * u64 * l0LeafCoordPenMax Rg M_lam0 + (32 + 4 * Rg.M_ρ) * eta64) +
        16 * u64 * ((P.p : Rat) * l0LeafCoordPenMax Rg M_lam0) + 16 * eta64 :=
      r_an (r_an (r_an (r_mn (r_cu_nn 32) hMpenNN)
        (r_mn (r_an (by decide) (r_mn (by decide) Rg.hMρ)) r_eta_nn))
        (r_mn (r_cu_nn 16) (r_mn hpNN hMpenNN))) (r_ce_nn 16)
    have hpsNN : 0 ≤ penSumErr := r_mn hpNN hinNN
    have hps630 : penSumErr ≤ pow2Z 630 := by
      have h1 := r_tr (r_mul_le_of_le_one p2_32u_le_one hMpenNN) hMpen1
      have h2 := r_tr (r_mul_le_of_le_one p2_16u_le_one (r_mn hpNN hMpenNN)) hpMpen614
      have h32r := p2_s (p2_nat_le 32 5 rfl) (p2_m (by decide : (0 : Rat) ≤ 4) Rg.hMρ
        (p2_nat_le 4 2 rfl) Rg.hNoOverflow.2.2.2.2.1 202 rfl) 203 rfl
      have h3 := p2_m (r_an (by decide) (r_mn (by decide) Rg.hMρ)) r_eta_nn
        h32r eta64_le_pow2Z (-872) rfl
      have h4 := p2_m (by decide : (0 : Rat) ≤ 16) r_eta_nn
        (p2_nat_le 16 4 rfl) eta64_le_pow2Z (-1071) rfl
      exact p2_le (p2_m hpNN hinNN hp12
        (p2_s (p2_s (p2_s h1 h3 603 rfl) h2 615 rfl) h4 616 rfl) 628 rfl) 630 rfl
    have hMtotNN : 0 ≤ M_tot :=
      r_an (r_an (r_an (r_mn (r_frac_nn 1 2) hMfitNN) (r_mn hpNN hMpenNN)) hhfNN) hpsNN
    have hMtot858 : M_tot ≤ pow2Z 858 := p2_s (p2_s (p2_s
      (r_tr (r_mul_le_of_le_one (r_frac_le_nat 1 2 1 rfl) hMfitNN) hMfit855)
      hpMpen614 856 rfl) hhf856' 857 rfl) hps630 858 rfl
    have h4uMtot := r_tr (r_mul_le_of_le_one p2_4u_le_one hMtotNN) hMtot858
    exact p2_le (p2_s (p2_s (p2_s hhf856' hps630 857 rfl) h4uMtot 859 rfl) p2_4e_le 860 rfl) 900 rfl
  unfold unifiedL0Obj; exact p2_le (p2_s (p2_s hfitLe hpenLe 847 rfl) hFp900 901 rfl) 1018 rfl

/-! ## 2. Main WP Proof: `bwen_l0_vsolv_leaf_certify_wp` (`<= std3`) -/

private theorem lc_leaf_primal_call {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs}
    {lam0Ws : List (BitVec 64)} {st0 : BwenL0VsolvStateStruct} {sbC : L0VsolvBufs}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr st0 sbC ⋆ R) m1) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 st0.pBetaCand sbC.betaCandWs ⋆ BwenCertOutMem stPtr st0.cert ⋆
      (array64 (stPtr + 72#64) [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
        st0.pWork2n, st0.pCurAssign, st0.pStackBuf, st0.bestPHi, st0.minDLo,
        st0.maxGapHi, st0.nodesExplored] ⋆
      array64 st0.pBetaBest sbC.betaBestWs ⋆ array64 st0.pThetaCand sbC.thetaCandWs ⋆
      array64 st0.pRCand sbC.rCandWs ⋆ array64 st0.pWork2n sbC.w2nWs ⋆
      array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
      array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R)) m1 := by
  unfold L0VsolvStateMem at hm1Full; rw [lc_state_split_cert] at hm1Full
  exact sep_cast hm1Full (by ac_rfl)
private theorem lc_primal_fallback_mem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st0 : BwenL0VsolvStateStruct} {certP1 : BwenCertOutStruct} {sbC : L0VsolvBufs}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr { st0 with cert := certP1 } sbC ⋆ R) m2) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      array64 st0.pBetaCand sbC.betaCandWs ⋆ array64 st0.pWork2n sbC.w2nWs ⋆
      BwenCertOutMem stPtr certP1 ⋆
      (array64 (stPtr + 72#64) [st0.pBetaBest, st0.pBetaCand, st0.pThetaCand, st0.pRCand,
        st0.pWork2n, st0.pCurAssign, st0.pStackBuf, st0.bestPHi, st0.minDLo,
        st0.maxGapHi, st0.nodesExplored] ⋆
      array64 st0.pBetaBest sbC.betaBestWs ⋆ array64 st0.pThetaCand sbC.thetaCandWs ⋆
      array64 st0.pRCand sbC.rCandWs ⋆
      array (t := i8) st0.pCurAssign sbC.curAssignBs ⋆
      array (t := i8) st0.pStackBuf sbC.stackBs ⋆ R)) m2 := by
  unfold L0VsolvStateMem at hm2Full; rw [lc_state_split_cert] at hm2Full
  exact sep_cast hm2Full (by ac_rfl)
private theorem lc_dual_call_mem {probPtr lam0Ptr stPtr : BitVec 64}
    {ps : BwenProbStruct} {pb : ProbBufs} {lam0Ws : List (BitVec 64)}
    {st1 : BwenL0VsolvStateStruct} {sb1 : L0VsolvBufs}
    {R : Mem 64 → Prop} {mJ : Mem 64}
    (hmJ : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr st1 sb1 ⋆ R) mJ) :
    (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      array (t := i8) st1.pCurAssign sb1.curAssignBs ⋆
      array64 st1.pThetaCand sb1.thetaCandWs ⋆ BwenCertOutMem stPtr st1.cert ⋆
      (array64 (stPtr + 72#64) [st1.pBetaBest, st1.pBetaCand, st1.pThetaCand,
        st1.pRCand, st1.pWork2n, st1.pCurAssign, st1.pStackBuf, st1.bestPHi,
        st1.minDLo, st1.maxGapHi, st1.nodesExplored] ⋆
      array64 st1.pBetaBest sb1.betaBestWs ⋆ array64 st1.pBetaCand sb1.betaCandWs ⋆
      array64 st1.pRCand sb1.rCandWs ⋆ array64 st1.pWork2n sb1.w2nWs ⋆
      array (t := i8) st1.pStackBuf sb1.stackBs ⋆ R)) mJ := by
  unfold L0VsolvStateMem at hmJ; rw [lc_state_split_cert] at hmJ; exact sep_cast hmJ (by ac_rfl)
private theorem lc_gap_bd_of_primal_dual {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {a : Fin P.p → NodeState} {βc : RVec P.p} {bestPHi1 dLo rGap : BitVec 64}
    (hL0Val : L0ValidProb P lam0) (hbestF1 : f64IsFinite bestPHi1 = true)
    (hDLoF : f64IsFinite dLo = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hbcBoxA : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βc)
    (hPHiLe : f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo1018 : (f64ValRat dLo).abs ≤ pow2Z 1018)
    (hrGap : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap) :
    f64IsFinite (ivNextUp rGap) = true ∧
    f64ValRat bestPHi1 - f64ValRat dLo ≤ f64ValRat (ivNextUp rGap) ∧
    (f64ValRat bestPHi1 ≤ f64ValRat dLo → f64ValRat (ivNextUp rGap) ≤ 4 * eta64) ∧
    (f64ValRat dLo < f64ValRat bestPHi1 →
      f64ValRat (ivNextUp rGap) ≤
        (1 + 4 * u64) * (f64ValRat bestPHi1 - f64ValRat dLo) + 4 * eta64) := by
  have hbestLe1018 : (f64ValRat bestPHi1).abs ≤ pow2Z 1018 := by
    rw [r_abs_of_nonneg hbestNN]
    exact r_tr hPHiLe
      (lc_primal_upper_le_pow2_1018 hL0Val hBaseReg (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA))
  have hdiff1021 : (f64ValRat bestPHi1 - f64ValRat dLo).abs ≤ pow2Z 1021 :=
    r_tr (r_abs_sub hbestLe1018 hDLo1018) (p2_s Rat.le_refl Rat.le_refl 1021 rfl)
  exact ivNextUp_gap_bound hbestF1 hDLoF hrGap hdiff1021
private theorem lc_gap_close_rho_pos {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {a : Fin P.p → NodeState} {βc : RVec P.p} {θ : RVec P.n}
    {bestPHi1 dLo tol leafIters : BitVec 64}
    (hL0Val : L0ValidProb P lam0) (hbestF1 : f64IsFinite bestPHi1 = true)
    (hDLoF : f64IsFinite dLo = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hReg : L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hLeaf : ∀ j : Fin P.p, a j ≠ .undec)
    (hFloor : l0LeafFpFloor Rg M_lam0 < f64ValRat tol)
    (hK : l0LeafIterBound Rg M_lam0 (f64ValRat tol) ≤ leafIters.toNat)
    (hbcBoxA : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βc)
    (hSub : ∀ γ, (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas γ →
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βc -
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj γ ≤
        ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) leafIters.toNat * l0LeafH0 Rg +
          l0LeafECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L))
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).res βc i).abs ≤
        l0LeafDeltaR0 Rg)
    (hPHiLe : f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo1018 : (f64ValRat dLo).abs ≤ pow2Z 1018)
    (hDLoGe : (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj a θ -
      l0LeafDualFpErr Rg M_lam0 ≤ f64ValRat dLo) :
    ∀ rGap : BitVec 64, floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
      f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol := by
  intro rGap hrGap
  have hGapBd := lc_gap_bd_of_primal_dual hL0Val hbestF1 hDLoF hbestNN
    ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩ hbcBoxA hPHiLe hDLo1018 hrGap
  rw [unifiedL0Obj_eq_primalL0Obj hL0Val hlo hhi hcurv] at hPHiLe
  exact ⟨hGapBd.1, l0_leaf_gap_closes (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv)
    Rg hReg.1 hReg.2.2.1 a hLeaf hbcBoxA hSub hθErr hPHiLe hDLoGe Rat.le_refl
    ⟨hGapBd.2.2.1, hGapBd.2.2.2⟩ hFloor hK⟩
private theorem lc_gap_close_rho0_box {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)} {M_lam0 : Rat}
    {a : Fin P.p → NodeState} {βc : RVec P.p} {θ : RVec P.n}
    {bestPHi1 dLo tol : BitVec 64}
    (hL0Val : L0ValidProb P lam0) (hbestF1 : f64IsFinite bestPHi1 = true)
    (hDLoF : f64IsFinite dLo = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hLeaf : ∀ j : Fin P.p, a j ≠ .undec)
    (hBase : l0RelaxedCertBase Rg M_lam0 < f64ValRat tol)
    {βstar : RVec P.p}
    (hstar : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas γ →
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βstar ≤
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj γ)
    (hbcBoxA : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βc)
    (hPrim : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βc -
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βstar ≤
        l0BoxPrimalTarget Rg M_lam0 (f64ValRat tol))
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).res βc i).abs ≤
        l0LeafDeltaR0 Rg)
    (hPHiLe : f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo1018 : (f64ValRat dLo).abs ≤ pow2Z 1018)
    (hDLoGe : (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj a θ -
      l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo) :
    ∀ rGap : BitVec 64, floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
      f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol := by
  intro rGap hrGap
  have hGapBd := lc_gap_bd_of_primal_dual hL0Val hbestF1 hDLoF hbestNN hBaseReg hbcBoxA hPHiLe
    hDLo1018 hrGap
  rw [unifiedL0Obj_eq_primalL0Obj hL0Val hlo hhi hcurv] at hPHiLe
  exact ⟨hGapBd.1, l0_leaf_gap_closes_rho0_box
    (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv)
    Rg a hLeaf hBaseReg.1 hstar hmin hbcBoxA hBase hPrim hθErr hPHiLe hDLoGe Rat.le_refl
    ⟨hGapBd.2.2.1, hGapBd.2.2.2⟩⟩
private theorem lc_gap_close_rsc {P : UnifiedProb} {lam0 loVal hiVal : RVec P.p}
    {hlo : ∀ j, P.lo j = some (loVal j)} {hhi : ∀ j, P.hi j = some (hiVal j)}
    {hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j}
    {Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)}
    {K : Nat} {μK L_max M_lam0 : Rat}
    {a : Fin P.p → NodeState} {βc : RVec P.p} {θ : RVec P.n}
    {bestPHi1 dLo tol leafIters : BitVec 64}
    (hL0Val : L0ValidProb P lam0) (hbestF1 : f64IsFinite bestPHi1 = true)
    (hDLoF : f64IsFinite dLo = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0)
    (hLeaf : ∀ j : Fin P.p, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    (hμ : 0 < μK) (hLnn : 0 ≤ L_max)
    (hL : ∀ j : Fin P.p, a j = .fixed1 →
      (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).colSq j ≤ L_max)
    (hBase : l0RelaxedCertBase Rg M_lam0 < f64ValRat tol)
    (hFl : l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max) <
      l0RscPrimalTarget Rg K L_max M_lam0 (f64ValRat tol))
    (hT : l0RscIterBound Rg K μK L_max M_lam0 (f64ValRat tol) ≤ leafIters.toNat)
    {βstar : RVec P.p}
    (hstar : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βstar)
    (hmin : ∀ γ, (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas γ →
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βstar ≤
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj γ)
    (hbcBoxA : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).BoxFeas βc)
    (hSub : (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βc -
      (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).obj βstar ≤
        ratPow (rscCycleFactorQ K μK L_max) leafIters.toNat * l0LeafH0 Rg +
          l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max))
    (hθErr : ∀ i : Fin P.n,
      (θ i - (leafBwenProb (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv) a).res βc i).abs ≤
        l0LeafDeltaR0 Rg)
    (hPHiLe : f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)
    (hDLo1018 : (f64ValRat dLo).abs ≤ pow2Z 1018)
    (hDLoGe : (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj a θ -
      l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo) :
    ∀ rGap : BitVec 64, floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
      f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol := by
  intro rGap hrGap
  have hGapBd := lc_gap_bd_of_primal_dual hL0Val hbestF1 hDLoF hbestNN hBaseReg hbcBoxA hPHiLe
    hDLo1018 hrGap
  rw [unifiedL0Obj_eq_primalL0Obj hL0Val hlo hhi hcurv] at hPHiLe
  exact ⟨hGapBd.1, l0_leaf_gap_closes_rsc (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv)
    Rg a hLeaf hcard hμ hLnn hL hBaseReg.1 hstar hmin hbcBoxA hBase hFl hT hSub hθErr hPHiLe
    hDLoGe Rat.le_refl ⟨hGapBd.2.2.1, hGapBd.2.2.2⟩⟩
private def LcBestLeCand (P : UnifiedProb) (lam0 : RVec P.p)
    (betaCand1 : List (BitVec 64)) (bestPHi1 : BitVec 64) : Prop :=
  ∀ (loVal hiVal : RVec P.p) (hlo : ∀ j, P.lo j = some (loVal j))
    (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) →
    P.BoxFeas (fun j => f64ValRat (betaCand1.getD j.val 0#64)) →
    f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 (fun j => f64ValRat (betaCand1.getD j.val 0#64)) +
      l0LeafPrimalFpErr Rg M_lam0
private def LcCcdReg (P : UnifiedProb) (lam0 : RVec P.p) (assignBs : List (BitVec 8))
    (betaCand1 thetaCand1 : List (BitVec 64)) (leafIters : BitVec 64) : Prop :=
  ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p) (hlo : ∀ j, P.lo j = some (loVal j))
    (hhi : ∀ j, P.hi j = some (hiVal j))
    (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
    L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
    (∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) →
    let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
    let B_a := leafBwenProb Pl0 (decodeAssign P.p assignBs)
    let β' : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
    (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) ∧ B_a.BoxFeas β' ∧
    (0 < Rg.ρMin → Rg.cMin = Rg.ρMin → ∀ γ : RVec P.p, B_a.BoxFeas γ → B_a.obj β' - B_a.obj γ ≤
      ratPow (bwenCycleFactorQ P.p Rg.ρMin Rg.L) leafIters.toNat * l0LeafH0 Rg +
        l0LeafECyc Rg / (1 - bwenCycleFactorQ P.p Rg.ρMin Rg.L)) ∧
    (∀ (βstar : RVec P.p) (H0 eps : Rat),
      B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
      0 < Rg.D_box2 → 0 < Rg.L → 0 < H0 → 0 < eps → l0LeafH0 Rg ≤ H0 →
      4 * l0LeafEwCMin Rg ≤ eps → 4 * l0LeafEFloorRho0 Rg ≤ Rg.a_ccd * ratSq eps →
      bwenCodeIterBoundRho0 Rg H0 eps ≤ leafIters.toNat → B_a.obj β' - B_a.obj βstar ≤ eps) ∧
    (∀ (K : Nat) (μK L_max : Rat) (βstar : RVec P.p),
      1 ≤ K → nodeFixed1Count (decodeAssign P.p assignBs) ≤ K →
      RestrictedStrongConvex Pl0 K μK → 0 ≤ L_max →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → Pl0.colSq j ≤ L_max) →
      B_a.BoxFeas βstar → (∀ γ, B_a.BoxFeas γ → B_a.obj βstar ≤ B_a.obj γ) →
      B_a.obj β' - B_a.obj βstar ≤
        ratPow (rscCycleFactorQ K μK L_max) leafIters.toNat * l0LeafH0 Rg +
          l0LeafECycRsc Rg K μK L_max / (1 - rscCycleFactorQ K μK L_max)) ∧
    ∀ i : Fin P.n, f64IsFinite (thetaCand1.getD i.val 0#64) = true ∧
      (f64ValRat (thetaCand1.getD i.val 0#64) - B_a.res β' i).abs ≤ l0LeafDeltaR0 Rg
private theorem lc_okD1_true_close {P : UnifiedProb} {lam0 : RVec P.p}
    (hL0Val : L0ValidProb P lam0) {assignBs : List (BitVec 8)}
    {betaCand1 thetaCand1 : List (BitVec 64)} {bestPHi1 dLo tol leafIters : BitVec 64}
    (hbestF1 : f64IsFinite bestPHi1 = true) (hdF1 : f64IsFinite dLo = true)
    (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hRho1 : ∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed1 → 0 < P.rho j)
    (hbestLeCand : LcBestLeCand P lam0 betaCand1 bestPHi1)
    (hCcdReg : LcCcdReg P lam0 assignBs betaCand1 thetaCand1 leafIters)
    (hDReg1 : ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0CompleteRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec) →
      (∀ i : Fin P.n, f64IsFinite (thetaCand1.getD i.val 0#64) = true ∧
        (f64ValRat (thetaCand1.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
      let θ : RVec P.n := fun i => f64ValRat (thetaCand1.getD i.val 0#64)
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      true = true ∧ (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
      Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0LeafDualFpErr Rg M_lam0 ≤ f64ValRat dLo)
    (hDEmpty1 : ∀ (hl0 : L0ValidProb P lam0) (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
      (∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed0) →
      (∀ i : Fin P.n, f64IsFinite (thetaCand1.getD i.val 0#64) = true ∧
        (f64ValRat (thetaCand1.getD i.val 0#64)).abs ≤ l0LeafMrHat Rg) →
      let θ : RVec P.n := fun i => f64ValRat (thetaCand1.getD i.val 0#64)
      let Pl0 := toL0BwenProb P lam0 hl0 loVal hiVal hlo hhi hcurv
      true = true ∧ (f64ValRat dLo).abs ≤ pow2Z 1018 ∧
      Pl0.nodeDualObj (decodeAssign P.p assignBs) θ - l0EmptyLeafDualFpErr Rg ≤ f64ValRat dLo)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec)
    (hAny : L0LeafAnyCompletePre P lam0 hL0Val (f64ValRat tol) leafIters.toNat) :
    ∀ rGap : BitVec 64, floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
      f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol := by
  rcases hAny with hPos | hBox | hRsc
  · rcases hPos with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, hFl, hIt⟩
    have hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 :=
      ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩
    have ⟨hbcFin, hbcBoxA, hSubRho, _, _, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    have hθAbs := (l0_leaf_mrHat_of_res_err hbcBoxA (fun i => (hθA i).2)).2
    have ⟨_, hDLo1018, hDLoGe⟩ := hDReg1 hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
      (fun i => ⟨(hθA i).1, hθAbs i⟩)
    exact lc_gap_close_rho_pos hL0Val hbestF1 hdF1 hbestNN hReg hLeaf hFl hIt hbcBoxA
      (hSubRho hReg.1 hReg.2.1) (fun i => (hθA i).2) hPHiLe hDLo1018 hDLoGe
  · rcases hBox with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0, hBaseReg, hMinEx,
      hDbox, hL, hBase, hepsP, hEw, hEfl, hK⟩
    have hall0 : ∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed0 := fun j => by
      cases ha : decodeAssign P.p assignBs j with
      | fixed0 => rfl
      | undec => exact absurd ha (hLeaf j)
      | fixed1 => have h := hRho1 j ha; rw [hrho0 j] at h; exact absurd h Rat.lt_irrefl
    have ⟨hbcFin, hbcBoxA, _, hSubBox, _, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    have hθAbs := (l0_leaf_mrHat_of_res_err hbcBoxA (fun i => (hθA i).2)).2
    have ⟨_, hDLo1018, hDLoGe⟩ := hDEmpty1 hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg
      hall0 (fun i => ⟨(hθA i).1, hθAbs i⟩)
    have hDLoGe2 : (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj
        (decodeAssign P.p assignBs) (fun i => f64ValRat (thetaCand1.getD i.val 0#64)) -
        l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo := r_tr (by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        exact Rat.add_le_add_left.mpr (Rat.neg_le_neg (l0NodeDualFpErr_ge_empty Rg hBaseReg.1)))
        hDLoGe
    obtain ⟨βstar, hstar, hmin⟩ := hMinEx _ hLeaf
    have hH0p : 0 < l0LeafH0 Rg + 1 :=
      rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1) (r_le_add_r (l0LeafH0_nonneg Rg) |> fun h =>
        by rwa [Rat.add_comm] at h)
    have hPrim := hSubBox βstar (l0LeafH0 Rg + 1) (l0BoxPrimalTarget Rg M_lam0 (f64ValRat tol))
      hstar hmin hDbox hL hH0p hepsP (r_le_add_r (by decide)) hEw hEfl hK
    exact lc_gap_close_rho0_box hL0Val hbestF1 hdF1 hbestNN hBaseReg hLeaf hBase hstar hmin
      hbcBoxA hPrim (fun i => (hθA i).2) hPHiLe hDLo1018 hDLoGe2
  · rcases hRsc with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, K, μK, L_max, M_lam0, hrho0,
      hBaseReg, hMinEx, hK1, hpK, hrsc, hLnn, hL, hBase, hFl, hT⟩
    have hall0 : ∀ j : Fin P.p, decodeAssign P.p assignBs j = .fixed0 := fun j => by
      cases ha : decodeAssign P.p assignBs j with
      | fixed0 => rfl
      | undec => exact absurd ha (hLeaf j)
      | fixed1 => have h := hRho1 j ha; rw [hrho0 j] at h; exact absurd h Rat.lt_irrefl
    have hcard : nodeFixed1Count (decodeAssign P.p assignBs) ≤ K :=
      Nat.le_trans (finCount_le_card _) hpK
    have ⟨hbcFin, hbcBoxA, _, _, hSubRsc, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    have hθAbs := (l0_leaf_mrHat_of_res_err hbcBoxA (fun i => (hθA i).2)).2
    have ⟨_, hDLo1018, hDLoGe⟩ := hDEmpty1 hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg
      hall0 (fun i => ⟨(hθA i).1, hθAbs i⟩)
    have hDLoGe2 : (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj
        (decodeAssign P.p assignBs) (fun i => f64ValRat (thetaCand1.getD i.val 0#64)) -
        l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo := r_tr (by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
        exact Rat.add_le_add_left.mpr (Rat.neg_le_neg (l0NodeDualFpErr_ge_empty Rg hBaseReg.1)))
        hDLoGe
    obtain ⟨βstar, hstar, hmin⟩ := hMinEx _ hLeaf
    have hSub := hSubRsc K μK L_max βstar hK1 hcard hrsc hLnn (fun j _ => hL j) hstar hmin
    exact lc_gap_close_rsc hL0Val hbestF1 hdF1 hbestNN hBaseReg hLeaf hcard hrsc.1 hLnn
      (fun j _ => hL j) hBase hFl hT hstar hmin hbcBoxA hSub (fun i => (hθA i).2)
      hPHiLe hDLo1018 hDLoGe2
private theorem lc_okD1_false_wit {P : UnifiedProb} {lam0 : RVec P.p}
    (hL0Val : L0ValidProb P lam0) {assignBs : List (BitVec 8)}
    {betaCand1 thetaCand1 : List (BitVec 64)} {bestPHi1 tol leafIters : BitVec 64}
    (hbestF1 : f64IsFinite bestPHi1 = true) (hbestNN : 0 ≤ f64ValRat bestPHi1)
    (hbestLeCand : LcBestLeCand P lam0 betaCand1 bestPHi1)
    (hCcdReg : LcCcdReg P lam0 assignBs betaCand1 thetaCand1 leafIters)
    (hLeaf : ∀ j : Fin P.p, decodeAssign P.p assignBs j ≠ .undec)
    (hRel : L0Rho0BoxLeafPre P lam0 hL0Val (f64ValRat tol) leafIters.toNat ∨
      L0RscLeafPre P lam0 hL0Val (f64ValRat tol) leafIters.toNat) :
    ∃ (loVal hiVal : RVec P.p)
      (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
      (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
      (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
      (∀ j : Fin P.p, P.rho j = 0) ∧
      L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 ∧
      (∀ dLo : BitVec 64, f64IsFinite dLo = true → (f64ValRat dLo).abs ≤ pow2Z 1018 →
        (toL0BwenProb P lam0 hL0Val loVal hiVal hlo hhi hcurv).nodeDualObj
          (decodeAssign P.p assignBs) (fun i => f64ValRat (thetaCand1.getD i.val 0#64)) -
          l0NodeDualFpErr Rg M_lam0 ≤ f64ValRat dLo →
        ∀ rGap : BitVec 64, floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d bestPHi1) (unpackFloat .d dLo)) rGap →
          f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol) := by
  rcases hRel with hBox | hRsc
  · rcases hBox with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0,
      hBaseReg, hMinEx, hDbox, hL, hBase, hepsP, hEw, hEfl, hK⟩
    refine ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0, hBaseReg,
      fun dLo hdF2 hdAbs2 hDTight2 => ?_⟩
    have ⟨hbcFin, hbcBoxA, _, hSubBox, _, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    obtain ⟨βstar, hstar, hmin⟩ := hMinEx _ hLeaf
    have hH0p : 0 < l0LeafH0 Rg + 1 :=
      rat_lt_of_lt_of_le (by decide : (0 : Rat) < 1)
        (by rw [Rat.add_comm]; exact r_le_add_r (l0LeafH0_nonneg Rg))
    have hPrim := hSubBox βstar (l0LeafH0 Rg + 1) (l0BoxPrimalTarget Rg M_lam0 (f64ValRat tol))
      hstar hmin hDbox hL hH0p hepsP (r_le_add_r (by decide)) hEw hEfl hK
    exact lc_gap_close_rho0_box hL0Val hbestF1 hdF2 hbestNN hBaseReg hLeaf hBase hstar hmin
      hbcBoxA hPrim (fun i => (hθA i).2) hPHiLe hdAbs2 hDTight2
  · rcases hRsc with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, K, μK, L_max, M_lam0, hrho0,
      hBaseReg, hMinEx, hK1, hpK, hrsc, hLnn, hL, hBase, hFl, hT⟩
    refine ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0, hBaseReg,
      fun dLo hdF2 hdAbs2 hDTight2 => ?_⟩
    have hcard : nodeFixed1Count (decodeAssign P.p assignBs) ≤ K :=
      Nat.le_trans (finCount_le_card _) hpK
    have ⟨hbcFin, hbcBoxA, _, _, hSubRsc, hθA⟩ :=
      hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
    have hPHiLe := hbestLeCand loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hbcFin
      (leafBoxFeas_imp_unifiedBoxFeas hbcBoxA)
    obtain ⟨βstar, hstar, hmin⟩ := hMinEx _ hLeaf
    have hSub := hSubRsc K μK L_max βstar hK1 hcard hrsc hLnn (fun j _ => hL j) hstar hmin
    exact lc_gap_close_rsc hL0Val hbestF1 hdF2 hbestNN hBaseReg hLeaf hcard hrsc.1 hLnn
      (fun j _ => hL j) hBase hFl hT hstar hmin hbcBoxA hSub (fun i => (hθA i).2)
      hPHiLe hdAbs2 hDTight2

public theorem bwen_l0_vsolv_leaf_certify_wp (Γ : Env)
    (hUp : Γ.Has "f64_next_up" f64NextUpSpec)
    (hPrimalL0 : Γ.Has "bwen_l0_vsolv_primal_upper" bwenL0VsolvPrimalUpperSpec)
    (hDualL0C : Γ.Has "bwen_l0_vsolv_node_dual_lower"
      (specOr bwenL0VsolvNodeDualLowerSpec bwenL0VsolvNodeDualLowerCompSpec))
    (hLeafCcd : Γ.Has "bwen_l0_vsolv_leaf_ccd" bwenL0VsolvLeafCcdSpec)
    (hLeafPrimal : Γ.Has "bwen_l0_vsolv_leaf_primal_upper" bwenL0VsolvLeafPrimalUpperSpec)
    (hLeafDual : Γ.Has "bwen_l0_vsolv_leaf_dual_lower" bwenL0VsolvLeafDualLowerSpec) :
    ∀ xs m Q X, bwenL0VsolvLeafCertifySpec xs m Q X →
      Func.wp Γ bwen_l0_vsolv_leaf_certify_body xs m Q X := by
  rintro ⟨probPtr, lam0Ptr, stPtr, tol, leafIters, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, lam0, lam0Ws, st0, sb0, R, hm, hVal, hL0Val, hWf0, hlamLen, hlamVal,
      htolF, htolNN, hbestF0, hbbFin0, hbbBox0, hbbObj0, hQ⟩
  unfold Func.wp bwen_l0_vsolv_leaf_certify_body; have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPpMax : P.p ≤ l0VsolvMaxP := hL0Val.2.2.1
  have hbbLen0 : sb0.betaBestWs.length = P.p := hWf0.1
  have hbcLen0 : sb0.betaCandWs.length = P.p := hWf0.2.1
  have htcLen0 : sb0.thetaCandWs.length = P.n := hWf0.2.2.1
  have hrcLen0 : sb0.rCandWs.length = P.n := hWf0.2.2.2.1
  have hw2nLen0 : sb0.w2nWs.length = 2 * P.n := hWf0.2.2.2.2.1
  have hcurLen0 : sb0.curAssignBs.length = bwenAlign8 P.p := hWf0.2.2.2.2.2.1
  have hcurGe : P.p ≤ sb0.curAssignBs.length := hcurLen0 ▸ bwenAlign8_ge P.p
  have hcurLt : sb0.curAssignBs.length < 2 ^ 58 := hcurLen0 ▸ bwenAlign8_lt_2_58 hPpMax
  have hmFlat := (lc_flat_iff st0 sb0 mem).mp hm; unfold LcFlatMem at hmFlat
  -- Step 1: Load `prob->p` and state pointers, call `bwen_l0_vsolv_leaf_ccd`
  fsteps_straight
  refine wp_ld_i64_eq probPtr _ 1 ps.p (fperm% hmFlat) rfl (list_lt 13 rfl (by decide)) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq stPtr _ 14 st0.pCurAssign (fperm% hmFlat) rfl (lt20 rfl rfl) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq stPtr _ 10 st0.pBetaCand (fperm% hmFlat) rfl (lt20 rfl rfl) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq stPtr _ 11 st0.pThetaCand (fperm% hmFlat) rfl (lt20 rfl rfl) rfl ?_
  fsteps_straight
  refine wp_ld_i64_eq stPtr _ 12 st0.pRCand (fperm% hmFlat) rfl (lt20 rfl rfl) rfl ?_
  fsteps_straight
  have hmCcd : (ProbMem probPtr ps pb ⋆ array (t := i8) st0.pCurAssign sb0.curAssignBs ⋆
      array64 st0.pBetaCand sb0.betaCandWs ⋆ array64 st0.pThetaCand sb0.thetaCandWs ⋆
      array64 st0.pRCand sb0.rCandWs ⋆
      (array64 lam0Ptr lam0Ws ⋆ BwenL0VsolvStateMem stPtr st0 ⋆
        array64 st0.pBetaBest sb0.betaBestWs ⋆ array64 st0.pWork2n sb0.w2nWs ⋆
        array (t := i8) st0.pStackBuf sb0.stackBs ⋆ R)) mem := by
    unfold L0VsolvStateMem at hm; exact sep_cast hm (by ac_rfl)
  refine head_wp_call
    (vs := (probPtr, st0.pCurAssign, st0.pBetaCand, st0.pThetaCand, st0.pRCand, leafIters, ())) rfl
    (hLeafCcd (probPtr, st0.pCurAssign, st0.pBetaCand, st0.pThetaCand, st0.pRCand, leafIters, ())
      mem _ X
      ⟨ps, pb, P, lam0, sb0.betaCandWs, sb0.thetaCandWs, sb0.rCandWs, sb0.curAssignBs, _,
        hmCcd, hVal, hL0Val, hcurGe, hcurLt, hbcLen0, htcLen0, hrcLen0,
        fun betaCand1 thetaCand1 rCand1 m1 hbc1 htc1 hrc1 hm1 hCcdReg => ?_⟩)
  let sbC : L0VsolvBufs :=
    { sb0 with betaCandWs := betaCand1, thetaCandWs := thetaCand1, rCandWs := rCand1 }
  have hm1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr st0 sbC ⋆ R) m1 := by
    unfold L0VsolvStateMem; exact sep_cast hm1 (by ac_rfl)
  have hm1Flat := (lc_flat_iff st0 sbC m1).mp hm1Full; unfold LcFlatMem at hm1Flat
  -- Step 2: `p_ok = leaf_primal_upper(...)`; if `!p_ok`, fallback to `primal_upper(...)`
  fsteps_straight
  refine wp_ld_i64_eq stPtr _ 10 st0.pBetaCand (fperm% hm1Flat) rfl (lt20 rfl rfl) rfl ?_
  fsteps_straight; refine head_wp_call (vs := (probPtr, lam0Ptr, st0.pBetaCand, stPtr, ())) rfl
    (hLeafPrimal (probPtr, lam0Ptr, st0.pBetaCand, stPtr, ()) m1 _ X
      ⟨ps, pb, P, lam0, lam0Ws, betaCand1, st0.cert, _,
        lc_leaf_primal_call hm1Full, hVal, hL0Val, hlamLen, hbc1, hlamVal,
        fun okP1 certP1 m2 hm2 hPS1 hPReg1 => ?_⟩)
  have hm2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
      L0VsolvStateMem stPtr { st0 with cert := certP1 } sbC ⋆ R) m2 := by
    unfold L0VsolvStateMem; rw [lc_state_split_cert]; exact sep_cast hm2 (by ac_rfl)
  refine wp_join_group (ts := [.bool]) (P := fun (pOk, ()) mP =>
    ∃ (cert1 : BwenCertOutStruct) (w2n1 : List (BitVec 64)), w2n1.length = 2 * P.n ∧
      (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
        L0VsolvStateMem stPtr { st0 with cert := cert1 } { sbC with w2nWs := w2n1 } ⋆ R) mP ∧
      (pOk = true → f64IsFinite cert1.P_hi = true ∧
        (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) ∧
        let βc : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
        P.BoxFeas βc ∧ unifiedL0Obj P lam0 βc ≤ f64ValRat cert1.P_hi) ∧
      (∀ (loVal hiVal : RVec P.p)
        (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
        (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
        (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
        L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
        (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) →
        let βc : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
        P.BoxFeas βc →
        pOk = true ∧ f64ValRat cert1.P_hi ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0))
    ?_ ?_
  · -- Body AFTER `J_p (pOk)`: `if (p_ok) { ... }` -> Join `J_inc`
    rintro J_p ⟨pOk, ⟨⟩⟩ mP ⟨cert1, w2n1, hw2n1, hmPFull, hPSound, hPReg⟩
    let sbP : L0VsolvBufs := { sbC with w2nWs := w2n1 }
    let stP : BwenL0VsolvStateStruct := { st0 with cert := cert1 }
    refine wp_join_group (P := fun () mJ =>
      ∃ (bestPHi1 : BitVec 64) (betaBest1 : List (BitVec 64)), betaBest1.length = P.p ∧
        (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0VsolvStateMem stPtr { stP with bestPHi := bestPHi1 }
            { sbP with betaBestWs := betaBest1 } ⋆ R) mJ ∧
        f64IsFinite bestPHi1 = true ∧ f64ValRat bestPHi1 ≤ f64ValRat st0.bestPHi ∧
        (∀ j : Fin P.p, f64IsFinite (betaBest1.getD j.val 0#64) = true) ∧
        (let β1 : RVec P.p := fun j => f64ValRat (betaBest1.getD j.val 0#64)
         P.BoxFeas β1 ∧ unifiedL0Obj P lam0 β1 ≤ f64ValRat bestPHi1) ∧
        (∀ (loVal hiVal : RVec P.p)
          (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
          (hcurv : ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j)
          (Rg : BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi hcurv)) (M_lam0 : Rat),
          L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 →
          (∀ j : Fin P.p, f64IsFinite (betaCand1.getD j.val 0#64) = true) →
          let βc : RVec P.p := fun j => f64ValRat (betaCand1.getD j.val 0#64)
          P.BoxFeas βc →
          f64ValRat bestPHi1 ≤ unifiedL0Obj P lam0 βc + l0LeafPrimalFpErr Rg M_lam0)) ?_ ?_
    · -- Body AFTER `J_inc`: `d_ok = leaf_dual_lower || node_dual_lower; if (d_ok) ...`
      rintro J_inc ⟨⟩ mJ ⟨bestPHi1, betaBest1, hbb1Len, hmJ, hbestF1, hbestLe0,
        hbbFin1, ⟨hbbBox1, hbbObj1⟩, hbestLeCand⟩
      let st1 : BwenL0VsolvStateStruct := { stP with bestPHi := bestPHi1 }
      let sb1 : L0VsolvBufs := { sbP with betaBestWs := betaBest1 }
      have hWf1 : L0VsolvBufsWf P.n P.p sb1 :=
        ⟨hbb1Len, hbc1, htc1, hrc1, hw2n1, hWf0.2.2.2.2.2.1, hWf0.2.2.2.2.2.2⟩
      have hbestNN : 0 ≤ f64ValRat bestPHi1 := r_tr (unifiedL0Obj_nonneg hL0Val _) hbbObj1
      have hmJFlat := (lc_flat_iff st1 sb1 mJ).mp hmJ
      unfold LcFlatMem at hmJFlat; dsimp only [st1, sb1, stP, sbP, sbC] at hmJFlat; fsteps_straight
      refine wp_ld_i64_eq stPtr _ 14 st0.pCurAssign (fperm% hmJFlat) rfl (lt20 rfl rfl) rfl ?_
      fsteps_straight
      refine wp_ld_i64_eq stPtr _ 11 st0.pThetaCand (fperm% hmJFlat) rfl (lt20 rfl rfl) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ())) rfl
        (hLeafDual (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ()) mJ _ X
          ⟨ps, pb, P, lam0, lam0Ws, thetaCand1, sb0.curAssignBs, cert1, _,
            lc_dual_call_mem hmJ, hVal, hL0Val, hlamLen, hcurGe, hcurLt, htc1, hlamVal,
            fun okD1 certD1 mD1 hmD1 hDS1 hDReg1 hDEmpty1 => ?_⟩)
      have hmD1Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0VsolvStateMem stPtr { st1 with cert := certD1 } sb1 ⋆ R) mD1 := by
        unfold L0VsolvStateMem; rw [lc_state_split_cert]; exact sep_cast hmD1 (by fperm)
      refine wp_join_group (ts := [.bool]) (P := fun (dOk, ()) mD => ∃ (cert2 : BwenCertOutStruct),
          (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
            L0VsolvStateMem stPtr { st1 with cert := cert2 } sb1 ⋆ R) mD ∧
          (dOk = true → f64IsFinite cert2.D_lo = true ∧
            (∀ i : Fin P.n, f64IsFinite (thetaCand1.getD i.val 0#64) = true) ∧
            let θ : RVec P.n := fun i => f64ValRat (thetaCand1.getD i.val 0#64)
            L0NodeDualCert P lam0 (decodeAssign P.p sb0.curAssignBs) θ (f64ValRat cert2.D_lo)) ∧
          ((∀ j : Fin P.p, decodeAssign P.p sb0.curAssignBs j ≠ .undec) →
            L0LeafAnyCompletePre P lam0 hL0Val (f64ValRat tol) leafIters.toNat →
            dOk = true ∧
            ∀ rGap : BitVec 64, floatResultRel .d (UnpackedFloat.sub .binary64
                (unpackFloat .d bestPHi1) (unpackFloat .d cert2.D_lo)) rGap →
              f64IsFinite (ivNextUp rGap) = true ∧ f64ValRat (ivNextUp rGap) ≤ f64ValRat tol))
        ?_ ?_
      · -- Body AFTER `J_d (dOk)`
        rintro J_d ⟨okD, ⟨⟩⟩ m3 ⟨cert2, hm3Full, hDualSound, hPrune⟩
        let st2 : BwenL0VsolvStateStruct := { st1 with cert := cert2 }
        have hm3Flat := (lc_flat_iff st2 sb1 m3).mp hm3Full
        have hRet : ∀ (ok : Bool) (minD' maxG' : BitVec 64) (mF : Mem 64),
            LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
              { st2 with minDLo := minD', maxGapHi := maxG' } sb1 R mF →
            (ok = true → ∃ (θ : RVec P.n) (D_lo : Rat),
              L0NodeDualCert P lam0 (decodeAssign P.p sb0.curAssignBs) θ D_lo ∧
              f64ValRat bestPHi1 - D_lo ≤ f64ValRat tol) →
            (∀ (hl0 : L0ValidProb P lam0),
              (∀ j : Fin P.p, decodeAssign P.p sb0.curAssignBs j ≠ .undec) →
              L0LeafAnyCompletePre P lam0 hl0 (f64ValRat tol) leafIters.toNat →
              ok = true) →
            Q (ok, ()) mF := fun ok minD' maxG' mF hmF hS hC =>
          let stF : BwenL0VsolvStateStruct := { st2 with minDLo := minD', maxGapHi := maxG' }
          hQ ok stF sb1 mF hWf1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
            ((lc_flat_iff stF sb1 mF).mpr hmF)
            hbestF1 hbestLe0 hbbFin1 ⟨hbbBox1, hbbObj1⟩ hS hC
        clear hm3Full
        have hm3U := hm3Flat; unfold LcFlatMem at hm3U
        dsimp only [st2, st1, sb1, stP, sbP, sbC] at hm3U
        fsteps_straight; fguard => hokT hokF
        · fsteps_straight
          refine wp_ld_f64_eq stPtr _ 16 bestPHi1 (fperm% hm3U) rfl (lt20 rfl rfl) rfl ?_
          fsteps_straight
          refine wp_ld_f64_eq stPtr _ 0 cert2.D_lo (fperm% hm3U) (bv64_addr_zero _)
            (lt20 rfl rfl) rfl ?_
          fsteps_straight; rename_i hrGap
          c0_hcall hUp; dsimp only [f64NextUpSpec]; fsteps_straight
          fguard => hGapFm hGapInf
          · fsteps_straight; fguard => hGapLeCmp hGapGtCmp
            · have hDLoF : f64IsFinite cert2.D_lo = true := (hDualSound hokT).1
              have hGapF : f64IsFinite (ivNextUp _) = true := (f64IsFinite_iff_expMask _).mpr hGapFm
              have hGapGe := sound_nextUp_fsub hbestF1 hDLoF hrGap hGapF
              have hGapLe : f64ValRat (ivNextUp _) ≤ f64ValRat tol :=
                (fcmpLeaf_eq_rat_le hGapF htolF).mp hGapLeCmp
              have hDone : ∀ (minD' maxG' : BitVec 64) (mF : Mem 64),
                  LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
                    { st2 with minDLo := minD', maxGapHi := maxG' } sb1 R mF →
                  Q (true, ()) mF := fun minD' maxG' mF hmF =>
                hRet true minD' maxG' mF hmF
                  (fun _ => ⟨fun i => f64ValRat (thetaCand1.getD i.val 0#64), f64ValRat cert2.D_lo,
                    (hDualSound hokT).2.2, r_tr hGapGe hGapLe⟩)
                  (fun _ _ _ => rfl)
              fsteps_straight; c0_hstep; fsteps_straight
              have hJminD : ∀ (minD' : BitVec 64) (m4 : Mem 64),
                  LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
                    { st2 with minDLo := minD' } sb1 R m4 → J () m4 := fun minD' m4 hm4 => by
                apply hJ () m4; apply wp_blocks_get_here; fsteps_straight; c0_hstep; fsteps_straight
                have hJmaxG : ∀ (maxG' : BitVec 64) (m5 : Mem 64),
                    LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
                      { st2 with minDLo := minD', maxGapHi := maxG' } sb1 R m5 → J () m5 :=
                  fun maxG' m5 hm5 => by
                    apply hJ () m5; apply wp_blocks_get_here; fsteps_straight
                    exact hDone minD' maxG' m5 hm5
                clear hJ; have hm4U := hm4; unfold LcFlatMem at hm4U
                dsimp only [st2, st1, sb1, stP, sbP, sbC] at hm4U
                refine wp_ld_f64_eq stPtr _ 18 st0.maxGapHi (fperm% hm4U) rfl (lt20 rfl rfl) rfl ?_
                fsteps_straight; fguard => _ _
                · fsteps_straight
                  refine wp_st_f64_eq stPtr _ _ 18 (fperm% hm4U) rfl
                    (lt20 rfl rfl) rfl fun m5 hm5 => ?_
                  exact hJmaxG (ivNextUp r) m5 (by
                    unfold LcFlatMem; dsimp only [st2, st1, sb1, stP, sbP, sbC]; exact fperm% hm5)
                · exact hJmaxG st0.maxGapHi m4 hm4
              clear hJ
              refine wp_ld_f64_eq stPtr _ 0 cert2.D_lo (fperm% hm3U) (bv64_addr_zero _)
                (lt20 rfl rfl) rfl ?_
              fsteps_straight
              refine wp_ld_f64_eq stPtr _ 17 st0.minDLo (fperm% hm3U) rfl (lt20 rfl rfl) rfl ?_
              fsteps_straight; fguard => _ _
              · fsteps_straight
                refine wp_ld_f64_eq stPtr _ 0 cert2.D_lo (fperm% hm3U) (bv64_addr_zero _)
                  (lt20 rfl rfl) rfl ?_
                fsteps_straight; refine wp_st_f64_eq stPtr _ _ 17 (fperm% hm3U) rfl
                  (lt20 rfl rfl) rfl fun m4 hm4 => ?_
                exact hJminD cert2.D_lo m4
                  (by unfold LcFlatMem; dsimp only [st2, st1, sb1, stP, sbP, sbC]; exact fperm% hm4)
              · exact hJminD st0.minDLo m3 hm3Flat
            · fsteps_straight
              refine hRet false st0.minDLo st0.maxGapHi m3 hm3Flat (fun h => nomatch h)
                fun _ hLeaf hAny => ?_
              have ⟨hGF, hGLe⟩ := (hPrune hLeaf hAny).2 _ hrGap
              exact Bool.noConfusion
                (((fcmpLeaf_eq_rat_le hGF htolF).mpr hGLe).symm.trans hGapGtCmp)
          · fsteps_straight
            refine hRet false st0.minDLo st0.maxGapHi m3 hm3Flat (fun h => nomatch h)
              fun _ hLeaf hAny => ?_
            have ⟨hGF, _⟩ := (hPrune hLeaf hAny).2 _ hrGap
            exact absurd ((f64IsFinite_iff_expMask _).mp hGF hGapInf) id
        · fsteps_straight
          refine hRet false st0.minDLo st0.maxGapHi m3 hm3Flat (fun h => nomatch h)
            fun _ hLeaf hAny => Bool.noConfusion ((hPrune hLeaf hAny).1.symm.trans hokF)
      · -- Entry INTO `J_d`: `if (!d_ok) d_ok = node_dual_lower(...)`
        intro J_d hJ_d
        cases okD1 with
        | true =>
          fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight; have hS1 := hDS1 rfl
          exact hJ_d (true, ()) mD1 ⟨certD1, hmD1Full,
            fun h => have s := hDS1 h; ⟨s.1, s.2.1, s.2.2.2⟩,
            fun hLeaf hAny => ⟨rfl, lc_okD1_true_close hL0Val hbestF1 hS1.1
              hbestNN hS1.2.2.1 hbestLeCand hCcdReg hDReg1 hDEmpty1 hLeaf hAny⟩⟩
        | false =>
          fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
          have hmD1Call : Unit → _ := fun () => lc_dual_call_mem hmD1Full
          have hmD1Flat := (lc_flat_iff { st1 with cert := certD1 } sb1 mD1).mp hmD1Full
          clear hmD1 hmD1Full
          unfold LcFlatMem at hmD1Flat; dsimp only [st1, sb1, stP, sbP, sbC] at hmD1Flat
          refine wp_ld_i64_eq stPtr _ 14 st0.pCurAssign (fperm% hmD1Flat) rfl (lt20 rfl rfl) rfl ?_
          fsteps_straight
          refine wp_ld_i64_eq stPtr _ 11 st0.pThetaCand (fperm% hmD1Flat) rfl (lt20 rfl rfl) rfl ?_
          fsteps_straight
          by_cases hRel : (∀ j : Fin P.p, decodeAssign P.p sb0.curAssignBs j ≠ .undec) ∧
              (L0Rho0BoxLeafPre P lam0 hL0Val (f64ValRat tol) leafIters.toNat ∨
               L0RscLeafPre P lam0 hL0Val (f64ValRat tol) leafIters.toNat)
          · obtain ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hrho0, hBaseReg, hClose2⟩ :=
              lc_okD1_false_wit hL0Val hbestF1 hbestNN hbestLeCand hCcdReg hRel.1 hRel.2
            have hLeaf := hRel.1
            have ⟨_, hbcBoxA, _, _, _, hθA⟩ :=
              hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
            have hθMr := (l0_leaf_mrHat_of_res_err hbcBoxA (fun i => (hθA i).2)).1
            have hRhoSep : Rg.RhoWellSeparated := fun j => Or.inl (hrho0 j)
            refine head_wp_call
              (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ())) rfl
              (hDualL0C (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ()) mD1 _ X
                (Or.inr ⟨ps, pb, P, lam0, hL0Val, loVal, hiVal, hlo, hhi, hcurv, Rg,
                  M_lam0, lam0Ws, thetaCand1, sb0.curAssignBs, certD1, _,
                  hmD1Call (), hVal, hBaseReg, hRhoSep, hlamLen, hcurGe, hcurLt,
                  htc1, hLeaf, hlamVal, fun i => ⟨(hθA i).1, hθMr i⟩,
                  fun certD2 mD2 hmD2 hdF2 hdAbs2 ⟨hCert2, hDTight2⟩ => ?_⟩))
            have hmD2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0VsolvStateMem stPtr { st1 with cert := certD2 } sb1 ⋆ R) mD2 := by
              unfold L0VsolvStateMem; rw [lc_state_split_cert]; exact sep_cast hmD2 (by fperm)
            fsteps_straight; exact hJ_d (true, ()) mD2 ⟨certD2, hmD2Full,
              fun _ => ⟨hdF2, fun i => (hθA i).1, hCert2⟩,
              fun _ _ => ⟨rfl, hClose2 certD2.D_lo hdF2 hdAbs2 hDTight2⟩⟩
          · refine head_wp_call
              (vs := (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ())) rfl
              (hDualL0C (probPtr, lam0Ptr, st0.pCurAssign, st0.pThetaCand, stPtr, ()) mD1 _ X
                (Or.inl ⟨ps, pb, P, lam0, lam0Ws, thetaCand1, sb0.curAssignBs, certD1, _,
                  hmD1Call (), hVal, hL0Val, hlamLen, hcurGe, hcurLt, htc1, hlamVal,
                  fun okD2 certD2 mD2 hmD2 hDS2 => ?_⟩))
            have hmD2Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
                L0VsolvStateMem stPtr { st1 with cert := certD2 } sb1 ⋆ R) mD2 := by
              unfold L0VsolvStateMem; rw [lc_state_split_cert]; exact sep_cast hmD2 (by fperm)
            fsteps_straight
            refine hJ_d (okD2, ()) mD2 ⟨certD2, hmD2Full, hDS2, fun hLeaf hAny => False.elim ?_⟩
            rcases hAny with hPos | hBox | hRsc
            · rcases hPos with ⟨loVal, hiVal, hlo, hhi, hcurv, Rg, M_lam0, hReg, _, _⟩
              have hBaseReg : L0BoxBaseRegime P lam0 loVal hiVal hlo hhi hcurv Rg M_lam0 :=
                ⟨hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2⟩
              have ⟨_, hbcBoxA, _, _, _, hθA⟩ :=
                hCcdReg hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hBaseReg hLeaf
              have hθAbs := (l0_leaf_mrHat_of_res_err hbcBoxA (fun i => (hθA i).2)).2
              exact Bool.noConfusion (hDReg1 hL0Val loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hLeaf
                (fun i => ⟨(hθA i).1, hθAbs i⟩)).1
            · exact hRel ⟨hLeaf, Or.inl hBox⟩
            · exact hRel ⟨hLeaf, Or.inr hRsc⟩
    · -- Entry INTO `J_inc`: `if (p_ok) { if (cert.P_hi < best_P_hi) ... }`
      intro J_inc hJ_inc; have hmPFlat := (lc_flat_iff stP sbP mP).mp hmPFull
      have hmPU := hmPFlat; unfold LcFlatMem at hmPU
      cases pOk with
      | false =>
        fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
        exact hJ_inc () mP ⟨st0.bestPHi, sb0.betaBestWs, hbbLen0, hmPFull,
          hbestF0, Rat.le_refl, hbbFin0, ⟨hbbBox0, hbbObj0⟩,
          fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox => False.elim (Bool.noConfusion
              (hPReg loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox).1)⟩
      | true =>
        fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight; c0_hstep
        refine wp_ld_f64_eq stPtr _ 1 cert1.P_hi (fperm% hmPU) rfl (lt20 rfl rfl) rfl ?_
        fsteps_straight
        refine wp_ld_f64_eq stPtr _ 16 st0.bestPHi (fperm% hmPU) rfl (lt20 rfl rfl) rfl ?_
        fsteps_straight; fguard => hltCmp hgeCmp
        · have ⟨hPF, hbcFin, hbcBox, hbcObj⟩ := hPSound rfl
          have hPLt : f64ValRat cert1.P_hi < f64ValRat st0.bestPHi :=
            (fcmpLeaf_eq_rat_lt hPF hbestF0).mp hltCmp
          fsteps_straight
          refine wp_ld_f64_eq stPtr _ 1 cert1.P_hi (fperm% hmPU) rfl (lt20 rfl rfl) rfl ?_
          fsteps_straight
          refine wp_st_f64_eq stPtr _ _ 16 (fperm% hmPU) rfl (lt20 rfl rfl) rfl fun mP' hmP' => ?_
          have hmP'F : LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
              { stP with bestPHi := cert1.P_hi } sbP R mP' := by
            unfold LcFlatMem; dsimp only [stP, sbP, sbC]; exact fperm% hmP'
          fsteps_straight
          refine wp_loop_inv (ts := [i64]) (fun (j, ()) mL => ∃ betaBestCur : List (BitVec 64),
              j.toNat ≤ P.p ∧ betaBestCur.length = P.p ∧
              (∀ k : Fin P.p, k.val < j.toNat →
                betaBestCur.getD k.val 0#64 = betaCand1.getD k.val 0#64) ∧
              LcFlatMem probPtr lam0Ptr stPtr ps pb lam0Ws
                { stP with bestPHi := cert1.P_hi } { sbP with betaBestWs := betaBestCur } R mL)
            (fun (j, ()) _ => P.p - j.toNat)
            (fun Jcp hJcp => ?_) (fun Jcp (j, ()) mL hinv ih => ?_)
          · fsteps_straight
            exact hJcp (0#64, ()) mP' ⟨sb0.betaBestWs, Nat.zero_le _, hbbLen0,
              (fun _ h => nomatch h), hmP'F⟩
          · rcases hinv with ⟨betaBestCur, hjLe, hbbCurL, hCopied, hmL⟩
            fsteps_straight; fguard => hjLtBv hjGeBv
            · have hjLt : j.toNat < P.p := hPp ▸ hjLtBv
              have hj1 : (j + 1#64).toNat = j.toNat + 1 := bv64_add1_of_lt hjLt hPpMax (by decide)
              have hjC : j.toNat < betaCand1.length := list_lt P.p hbc1 hjLt
              have hjB : j.toNat < betaBestCur.length := list_lt P.p hbbCurL hjLt
              have hmLU := hmL; unfold LcFlatMem at hmLU; dsimp only [stP, sbP, sbC] at hmLU
              fsteps_straight
              refine wp_ld_i64_eq stPtr _ 9 st0.pBetaBest (fperm% hmLU) rfl (lt20 rfl rfl) rfl ?_
              fsteps_straight
              refine wp_ld_i64_eq stPtr _ 10 st0.pBetaCand (fperm% hmLU) rfl (lt20 rfl rfl) rfl ?_
              fsteps_straight; refine wp_ld_f64 st0.pBetaCand betaCand1 j.toNat (fperm% hmLU)
                (bv64_addr_idx _ _) hjC ?_
              fsteps_straight; refine wp_st_f64 st0.pBetaBest betaBestCur j.toNat (fperm% hmLU)
                (bv64_addr_idx _ _) hjB fun mL' hmL' => ?_
              fsteps_straight
              refine ih (j + 1#64, ()) mL' (by dsimp only; rw [hj1]; exact nat_sub_succ_lt hjLt)
                ⟨betaBestCur.set j.toNat (betaCand1[j.toNat]'hjC),
                  by rw [hj1]; exact hjLt, by rw [List.length_set]; exact hbbCurL, fun k hk => ?_,
                  by unfold LcFlatMem; dsimp only [stP, sbP, sbC]; exact fperm% hmL'⟩
              rw [hj1] at hk
              by_cases hkj : k.val = j.toNat
              · rw [hkj, getD_set_self _ _ _ _ hjB, getElem_eq_getD betaCand1 0#64 hjC rfl]
              · rw [getD_set_ne _ _ _ _ _ hkj]; exact hCopied k (nat_lt_of_lt_succ_ne hk hkj)
            · have hjEq : j.toNat = P.p := Nat.le_antisymm hjLe (hPp ▸ hjGeBv)
              have hEqAll :
                  ∀ k : Fin P.p, betaBestCur.getD k.val 0#64 = betaCand1.getD k.val 0#64 :=
                fun k => hCopied k (by rw [hjEq]; exact k.isLt)
              have hVecEq : (fun k : Fin P.p => f64ValRat (betaBestCur.getD k.val 0#64)) =
                  (fun k : Fin P.p => f64ValRat (betaCand1.getD k.val 0#64)) :=
                funext fun k => congrArg f64ValRat (hEqAll k)
              fsteps_straight; exact hJ_inc () mL ⟨cert1.P_hi, betaBestCur, hbbCurL,
                (lc_flat_iff { stP with bestPHi := cert1.P_hi }
                  { sbP with betaBestWs := betaBestCur } mL).mpr hmL,
                hPF, Rat.le_of_lt hPLt, fun k => by rw [hEqAll k]; exact hbcFin k,
                by rw [hVecEq]; exact ⟨hbcBox, hbcObj⟩,
                fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox =>
                  (hPReg loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox).2⟩
        · have hPF : f64IsFinite cert1.P_hi = true := (hPSound rfl).1
          have hLe : f64ValRat st0.bestPHi ≤ f64ValRat cert1.P_hi := Rat.not_lt.mp fun hlt =>
              Bool.noConfusion (((fcmpLeaf_eq_rat_lt hPF hbestF0).mpr hlt).symm.trans hgeCmp)
          fsteps_straight; exact hJ_inc () mP ⟨st0.bestPHi, sb0.betaBestWs, hbbLen0, hmPFull,
            hbestF0, Rat.le_refl, hbbFin0, ⟨hbbBox0, hbbObj0⟩,
            fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox =>
              r_tr hLe (hPReg loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox).2⟩
  · -- Entry INTO `J_p`: `if (!p_ok) p_ok = primal_upper(...)`
    intro J_p hJ_p
    cases okP1 with
    | true =>
      fsteps_straight; refine wp_jnz_t rfl ?_; fsteps_straight
      exact hJ_p (true, ()) m2 ⟨certP1, sb0.w2nWs, hw2nLen0, hm2Full, hPS1, hPReg1⟩
    | false =>
      fsteps_straight; refine wp_jnz_f rfl ?_; fsteps_straight
      have hm2Call : Unit → _ := fun () => lc_primal_fallback_mem hm2Full
      have hm2Flat := (lc_flat_iff { st0 with cert := certP1 } sbC m2).mp hm2Full
      clear hm2 hm2Full; unfold LcFlatMem at hm2Flat; dsimp only [sbC] at hm2Flat
      refine wp_ld_i64_eq stPtr _ 10 st0.pBetaCand (fperm% hm2Flat) rfl (lt20 rfl rfl) rfl ?_
      fsteps_straight
      refine wp_ld_i64_eq stPtr _ 13 st0.pWork2n (fperm% hm2Flat) rfl (lt20 rfl rfl) rfl ?_
      fsteps_straight
      refine head_wp_call (vs := (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ())) rfl
        (hPrimalL0 (probPtr, lam0Ptr, st0.pBetaCand, st0.pWork2n, stPtr, ()) m2 _ X
          ⟨ps, pb, P, lam0, lam0Ws, betaCand1, sb0.w2nWs, certP1, _,
            hm2Call (), hVal, hL0Val, hlamLen, hbc1, hw2nLen0,
            hlamVal, fun okP2 w2n2 certP2 m2' hw2n2 hm2' hPS2 => ?_⟩)
      have hm2'Full : (ProbMem probPtr ps pb ⋆ array64 lam0Ptr lam0Ws ⋆
          L0VsolvStateMem stPtr { st0 with cert := certP2 }
            { sbC with w2nWs := w2n2 } ⋆ R) m2' := by
        unfold L0VsolvStateMem; rw [lc_state_split_cert]; exact sep_cast hm2' (by ac_rfl)
      fsteps_straight; exact hJ_p (okP2, ()) m2' ⟨certP2, w2n2, hw2n2, hm2'Full, hPS2,
        fun loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox => False.elim (Bool.noConfusion
            (hPReg1 loVal hiVal hlo hhi hcurv Rg M_lam0 hReg hFin hBox).1)⟩

#assert_std3 bwen_l0_vsolv_leaf_certify_wp

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCertify
