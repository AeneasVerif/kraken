/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# FrameCalc WP Proof for `lia_load_prob_fast` (`GrindCheckers.Cutsat.ProofsFastLoad`)

Proves (`set_option framecalc.check true`, `<= std3`):
- `fast_zero_and_accum_terms_wp`: shared Mode 0 coefficient-zeroing + term-accumulation loop WP
  reused by both `lia_load_prob_fast_wp` and `lia_branch_fast_wp`.
- `lia_load_prob_fast_wp`: Mode 0 problem wire loader contract.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic, `decodeFastFact` & Compact WP Helpers -/

private theorem slot_add_k_lt {base k nVars stride len : Nat}
    (hbnd : base + stride ≤ len) (hs : stride = nVars + 3) (hk : k < 3) : base + k < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk (Nat.le_add_left 3 nVars)) base)
    (hs ▸ hbnd)
private theorem slot_add3_v_lt {base v nVars stride len : Nat}
    (hbnd : base + stride ≤ len) (hs : stride = nVars + 3) (hv : v < nVars) : base + 3 + v < len :=
  Nat.lt_of_lt_of_le (Nat.add_assoc base 3 v ▸ Nat.add_comm 3 v ▸
    Nat.add_lt_add_left (Nat.add_lt_add_right hv 3) base) (hs ▸ hbnd)
private theorem set_coeff_pres_hdr {fs fs0 fs3 : List (BitVec 64)} {nVars stride idx v : Nat}
    {val : BitVec 64} (hstrEq : stride = nVars + 3)
    (hP : ∀ j, j < idx → decodeFastFact fs nVars stride j = decodeFastFact fs0 nVars stride j)
    (hk : fs.getD (idx * stride) 0#64 = fs3.getD (idx * stride) 0#64)
    (hd : fs.getD (idx * stride + 1) 0#64 = fs3.getD (idx * stride + 1) 0#64)
    (hc : fs.getD (idx * stride + 2) 0#64 = fs3.getD (idx * stride + 2) 0#64) :
    let fs' := fs.set (idx * stride + 3 + v) val
    (∀ j, j < idx → decodeFastFact fs' nVars stride j = decodeFastFact fs0 nVars stride j) ∧
    fs'.getD (idx * stride) 0#64 = fs3.getD (idx * stride) 0#64 ∧
    fs'.getD (idx * stride + 1) 0#64 = fs3.getD (idx * stride + 1) 0#64 ∧
    fs'.getD (idx * stride + 2) 0#64 = fs3.getD (idx * stride + 2) 0#64 :=
  ⟨fun j hj => (decodeFastFact_set_ge _ _ _ idx _ _ hstrEq
      (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ _)) j hj).trans (hP j hj),
   (getD0_set_ne _ _ _ _ (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (Nat.le_add_right _ _)))).trans hk,
   (getD0_set_ne _ _ _ _ (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) (Nat.le_add_right _ _)))).trans hd,
   (getD0_set_ne _ _ _ _ (Nat.ne_of_lt
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) (Nat.le_add_right _ _)))).trans hc⟩
private theorem addr_add_k (arr b : BitVec 64) {base : Nat} (k : Nat) (hb : b.toNat = base) :
    arr + (b + BitVec.ofNat 64 k) * 8#64 = arr + BitVec.ofNat 64 (8 * (base + k)) := by
  have hb' : BitVec.ofNat 64 base = b := hb ▸ Common.bv64_ofNat_toNat b
  change arr + (b + BitVec.ofNat 64 k) * BitVec.ofNat 64 8 = _
  rw [Nat.mul_comm 8, BitVec.ofNat_mul, BitVec.ofNat_add, hb']
private theorem addr_add3_v (facts baseBv v : BitVec 64) {base : Nat} (hb : baseBv.toNat = base) :
    facts + (baseBv + 3#64 + v) * 8#64 = facts + BitVec.ofNat 64 (8 * (base + 3 + v.toNat)) := by
  have hb' : BitVec.ofNat 64 base = baseBv := hb ▸ Common.bv64_ofNat_toNat baseBv
  change facts + (baseBv + BitVec.ofNat 64 3 + v) * BitVec.ofNat 64 8 = _
  rw [Nat.mul_comm 8, BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_add, hb',
    Common.bv64_ofNat_toNat v]
private theorem sep_pmf_pf {P M F R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ (P ⋆ M ⋆ R)) m) : (P ⋆ F ⋆ (M ⋆ R)) m := by fperm h
private theorem sep_pf_pmf {P M F R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ F ⋆ (M ⋆ R)) m) : (P ⋆ M ⋆ F ⋆ R) m := by fperm h
private theorem wp_load_meta3 {Γ : Env} {Q : Post [i64]} {X : XPost} {mPtr : BitVec 64}
    {ms : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (hms : ms.length = 8)
    (hm : (array64 mPtr ms ⋆ R) m) {k : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (ms.getD 0 0#64) (ms.getD 1 0#64) (ms.getD 5 0#64)) m) :
    wp Γ Q X (.let_ (opMul (.imm 0) (.imm 8)) fun p0 => .let_ (opAdd (.var mPtr) (.var p0.1))
      fun q0 => .load i64 (.var q0.1) fun v0 => .let_ (opMul (.imm 1) (.imm 8)) fun p1 =>
      .let_ (opAdd (.var mPtr) (.var p1.1)) fun q1 => .load i64 (.var q1.1) fun v1 =>
      .let_ (opMul (.imm 5) (.imm 8)) fun p5 => .let_ (opAdd (.var mPtr) (.var p5.1)) fun q5 =>
      .load i64 (.var q5.1) fun v5 => k v0 v1 v5) m := by
  have h0 : 0 < ms.length := hms ▸ (by decide); have h1 : 1 < ms.length := hms ▸ (by decide)
  have h5 : 5 < ms.length := hms ▸ (by decide)
  rw [getD0_eq_getElem ms 0 h0, getD0_eq_getElem ms 1 h1, getD0_eq_getElem ms 5 h5] at hk
  exact wp_load_imm 0 h0 hm (wp_load_imm 1 h1 hm (wp_load_imm 5 h5 hm hk))
private theorem wp_load_var {Γ : Env} {Q : Post [i64]} {X : XPost} {arr idxBv : BitVec 64}
    {idx : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [i64]} (hidx : idxBv.toNat = idx) (hi : idx < xs.length)
    (hm : (array64 arr xs ⋆ R) m) (hc : ∀ v, v = xs.getD idx 0#64 → wp Γ Q X (cont v) m) :
    wp Γ Q X (.let_ (opMul (.var idxBv) (.imm 8)) fun p1 =>
      .let_ (opAdd (.var arr) (.var p1.1)) fun p2 => .load i64 (.var p2.1) cont) m :=
  wp_mul_add (wp_load_array64 (addr_mul8 arr idxBv idx hidx) hi hm
    (hc _ (getD0_eq_getElem xs idx hi).symm))
private theorem wp_load_add {Γ : Env} {Q : Post [i64]} {X : XPost} {arr bBv : BitVec 64}
    {base k : Nat} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {cont : BitVec 64 → Expr Val Cont [i64]} (hb : bBv.toNat = base) (hi : base + k < xs.length)
    (hm : (array64 arr xs ⋆ R) m) (hc : ∀ v, v = xs.getD (base + k) 0#64 → wp Γ Q X (cont v) m) :
    wp Γ Q X (.let_ (opAdd (.var bBv) (.imm (BitVec.ofNat 64 k))) fun p1 =>
      .let_ (opMul (.var p1.1) (.imm 8)) fun p2 =>
      .let_ (opAdd (.var arr) (.var p2.1)) fun p3 => .load i64 (.var p3.1) cont) m :=
  wp_add_mul_add (wp_load_array64 (addr_add_k arr bBv k hb) hi hm
    (hc _ (getD0_eq_getElem xs (base + k) hi).symm))
private theorem wp_ovf_add_guard {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cur cf : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]} (hFail : Q (0#64, ()) m)
    (hk : ∀ sum : BitVec 64, sum.toInt = cur.toInt + cf.toInt →
      sum ≠ 0x8000000000000000#64 → wp Γ Q X (k (sum, ())) m) :
    wp Γ Q X (.let_ (opAdd (.var cur) (.var cf)) fun pSum =>
      .let_ (Op.mk (.xor i64) (.var cur, .var pSum.1, ())) fun p1 =>
      .let_ (Op.mk (.xor i64) (.var cf, .var pSum.1, ())) fun p2 =>
      .let_ (Op.mk (.and i64) (.var p1.1, .var p2.1, ())) fun p3 =>
      .let_ (Op.mk (.lshr i64) (.var p3.1, .imm 63, ())) fun p4 =>
      .let_ (opCmp .ne (.var p4.1) (.imm 0)) fun p5 => .jnz (.var p5.1) (.ret (.imm 0, ()))
        (.let_ (opCmp .eq (.var pSum.1) (.imm 0x8000000000000000)) fun p6 =>
          .jnz (.var p6.1) (.ret (.imm 0, ())) (k pSum))) m :=
  wp_step_add_i64 (wp_step_xor_i64 (wp_step_xor_i64 (wp_step_and_i64 (wp_step_lshr_i64
    (wp_jnz_ne (fun _ => hFail) fun hovf => wp_jnz_eq (fun _ => hFail) fun hne =>
      hk (cur + cf) (bv64_add_no_ovf_toInt cur cf hovf) hne)))))
private theorem decodeFastFact_coeffs_set_coeff (fs : List (BitVec 64))
    (nVars stride idx vr : Nat) (v : BitVec 64)
    (hvr : vr < nVars) (hbound : idx * stride + 3 + vr < fs.length) :
    (decodeFastFact (fs.set (idx * stride + 3 + vr) v) nVars stride idx).coeffs =
      (decodeFastFact fs nVars stride idx).coeffs.set vr v.toInt := by
  apply List.ext_getElem; · simp [decodeFastFact]
  · intro k hk1 _; simp only [decodeFastFact, List.length_map, List.length_range] at hk1
    by_cases heq : k = vr
    · subst heq; simp [decodeFastFact, List.getD_eq_getElem?_getD, hbound]
    · simp only [decodeFastFact, List.getElem_map, List.getElem_range,
        List.getElem_set_ne (Ne.symm heq)]
      rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]
private theorem dotEval_zero_of_getD0 (fsZ : List (BitVec 64)) (nVars stride idx : Nat)
    (h0 : ∀ u, u < nVars → fsZ.getD (idx * stride + 3 + u) 0#64 = 0#64) (ctx : Context) :
    dotEval ctx (decodeFastFact fsZ nVars stride idx).coeffs = 0 := by
  refine dotEval_zero_of_forall _ _ fun u hu => ?_
  dsimp only [decodeFastFact] at hu ⊢
  rw [List.getElem_map, List.getElem_range,
    h0 u (by rw [List.length_map, List.length_range] at hu; exact hu)]; rfl
private theorem dotEval_set_term_step (bufWs fsT : List (BitVec 64))
    (nVars stride idx offStart t off : Nat) (vr cf sum : BitVec 64)
    (hoffT : off = offStart + 2 * t) (hvr : vr = bufWs.getD off 0#64)
    (hcf : cf = bufWs.getD (off + 1) 0#64) (hvrLt : vr.toNat < nVars)
    (hvrBnd : idx * stride + 3 + vr.toNat < fsT.length)
    (hsum : sum.toInt = (fsT[idx * stride + 3 + vr.toNat]'hvrBnd).toInt + cf.toInt)
    (hTdot : ∀ ctx, dotEval ctx (decodeFastFact fsT nVars stride idx).coeffs =
      evalTermsList ctx 0 (parseTermsW bufWs offStart t)) (ctx : Context) :
    dotEval ctx
        (decodeFastFact (fsT.set (idx * stride + 3 + vr.toNat) sum) nVars stride idx).coeffs =
      evalTermsList ctx 0 (parseTermsW bufWs offStart (t + 1)) := by
  rw [parseTermsW_succ_right, evalTermsList_append, ← hoffT, ← hvr, ← hcf, ← hTdot ctx,
    decodeFastFact_coeffs_set_coeff _ nVars stride idx vr.toNat sum hvrLt hvrBnd, hsum]
  have hgetC : (decodeFastFact fsT nVars stride idx).coeffs.getD vr.toNat 0 =
      (fsT[idx * stride + 3 + vr.toNat]'hvrBnd).toInt := by
    dsimp only [decodeFastFact]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hvrLt]
    exact congrArg BitVec.toInt (getD0_eq_getElem fsT _ hvrBnd)
  rw [← hgetC]
  exact dotEval_set_add ctx (decodeFastFact fsT nVars stride idx).coeffs vr.toNat cf.toInt
    (decodeFastFact_coeffs_length .. ▸ hvrLt)

/-! ## 2. Shared Zero + Term-Accumulation Loop WP (`lia_load_prob_fast` & `lia_branch_fast`) -/

c0_subexpr_slice! fastZeroAccumSlice from lia_branch_fast_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1]
  cut [raw exitExpr at [body 0, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzF]]

/-- Shared WP for zeroing `nVars` `i64` coefficients at `idx * stride + 3` and accumulating
`nTerms` `(vr, cf)` wire pairs from `bufPtr` starting at `offInit` with overflow checks. -/
public theorem fast_zero_and_accum_terms_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {bufPtr facts : BitVec 64} {bufWs fs0 fs3 : List (BitVec 64)} {R : Mem 64 → Prop}
    {m3 : Mem 64} {nVars idx stride offStart : Nat}
    {nvBv nTerms offInit baseBv : BitVec 64}
    {exitExpr : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hnvBv : nvBv.toNat = nVars) (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hbufLt : bufWs.length < 2 ^ 58)
    (hoffInit : offInit.toNat = offStart)
    (hntBnd : offStart + 2 * nTerms.toNat ≤ bufWs.length)
    (hbaseEq : baseBv.toNat = idx * stride)
    (hbaseBnd : idx * stride + stride ≤ fs0.length)
    (hfs3Len : fs3.length = fs0.length)
    (hfs3Pres : ∀ j, j < idx →
      decodeFastFact fs3 nVars stride j = decodeFastFact fs0 nVars stride j)
    (hm3 : (array64 bufPtr bufWs ⋆ array64 facts fs3 ⋆ R) m3)
    (hFail : ∀ fsT mT, fsT.length = fs0.length →
      (array64 bufPtr bufWs ⋆ array64 facts fsT ⋆ R) mT → Q (0#64, ()) mT)
    (hExit : ∀ (offEnd tEnd : BitVec 64) (fsT : List (BitVec 64)) (mT : Mem 64),
      fsT.length = fs0.length →
      (array64 bufPtr bufWs ⋆ array64 facts fsT ⋆ R) mT →
      offEnd.toNat = offStart + 2 * nTerms.toNat →
      (∀ j, j < idx →
        decodeFastFact fsT nVars stride j = decodeFastFact fs0 nVars stride j) →
      fsT.getD (idx * stride) 0#64 = fs3.getD (idx * stride) 0#64 →
      fsT.getD (idx * stride + 1) 0#64 = fs3.getD (idx * stride + 1) 0#64 →
      fsT.getD (idx * stride + 2) 0#64 = fs3.getD (idx * stride + 2) 0#64 →
      (∀ u, u < nVars → fsT.getD (idx * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64) →
      (parseTermsW bufWs offStart nTerms.toNat).all (fun p => decide (p.1 < nVars)) = true →
      (∀ ctx, dotEval ctx (decodeFastFact fsT nVars stride idx).coeffs =
        evalTermsList ctx 0 (parseTermsW bufWs offStart nTerms.toNat)) →
      wp Γ Q X (exitExpr (offEnd, tEnd, ())) mT) :
    wp Γ Q X (fastZeroAccumSlice bufPtr facts nvBv nTerms offInit baseBv exitExpr) m3 := by
  delta fastZeroAccumSlice
  let I_zero : Tup Val [i64] → Mem 64 → Prop := fun p mZ =>
    ∃ fsZ : List (BitVec 64), fsZ.length = fs0.length ∧
      (array64 bufPtr bufWs ⋆ array64 facts fsZ ⋆ R) mZ ∧ p.1.toNat ≤ nVars ∧
      (∀ j, j < idx → decodeFastFact fsZ nVars stride j = decodeFastFact fs0 nVars stride j) ∧
      fsZ.getD (idx * stride) 0#64 = fs3.getD (idx * stride) 0#64 ∧
      fsZ.getD (idx * stride + 1) 0#64 = fs3.getD (idx * stride + 1) 0#64 ∧
      fsZ.getD (idx * stride + 2) 0#64 = fs3.getD (idx * stride + 2) 0#64 ∧
      ∀ u, u < p.1.toNat → fsZ.getD (idx * stride + 3 + u) 0#64 = 0#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_zero (fun Jz hJz =>
    hJz (0#64, ()) m3 ⟨fs3, hfs3Len, hm3, Nat.zero_le _, hfs3Pres, rfl, rfl, rfl,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jz ⟨v, ⟨⟩⟩ mZ ⟨fsZ, hfsZLen, hmZ, hvLe, hZPres, hZk, hZd, hZc, hZ0⟩ hZRec
  dsimp only [Blocks.get, id_eq]; refine wp_ult_jnz (fun hvLt0 => ?_) (fun hvGe => ?_)
  · have hvLt : v.toNat < nVars := hnvBv ▸ hvLt0
    have hvBnd := hfsZLen.symm ▸ slot_add3_v_lt hbaseBnd hstrEq hvLt
    have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hvLt hnvLe) 1) (by decide))
    refine wp_add2_mul_add (wp_store_array64 (addr_add3_v facts baseBv v hbaseEq)
      hvBnd (sep2_2 hmZ) fun mZ1 hmZ1 => wp_step_add_i64 ?_)
    obtain ⟨hP', hk', hd', hc'⟩ :=
      set_coeff_pres_hdr (v := v.toNat) (val := 0#64) hstrEq hZPres hZk hZd hZc
    refine hZRec (v + 1#64, ()) mZ1 (Nat.sub_lt_sub_left hvLt (hv1 ▸ Nat.lt_succ_self _))
      ⟨_, len_set hfsZLen, sep2_2_back hmZ1, hv1 ▸ hvLt, hP', hk', hd', hc', fun u hu => ?_⟩
    rw [hv1] at hu; by_cases heq : u = v.toNat
    · subst heq; exact getD0_set_self _ _ _ hvBnd
    · rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]
      exact hZ0 u (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hu) heq)
  · have hvEq : v.toNat = nVars := Nat.le_antisymm hvLe (hnvBv ▸ hvGe)
    let I_term : Tup Val [i64, i64] → Mem 64 → Prop := fun p mT =>
      ∃ fsT : List (BitVec 64), fsT.length = fs0.length ∧
        (array64 bufPtr bufWs ⋆ array64 facts fsT ⋆ R) mT ∧
        p.2.1.toNat ≤ nTerms.toNat ∧ p.1.toNat = offStart + 2 * p.2.1.toNat ∧
        (∀ j, j < idx → decodeFastFact fsT nVars stride j = decodeFastFact fs0 nVars stride j) ∧
        fsT.getD (idx * stride) 0#64 = fs3.getD (idx * stride) 0#64 ∧
        fsT.getD (idx * stride + 1) 0#64 = fs3.getD (idx * stride + 1) 0#64 ∧
        fsT.getD (idx * stride + 2) 0#64 = fs3.getD (idx * stride + 2) 0#64 ∧
        (∀ u, u < nVars → fsT.getD (idx * stride + 3 + u) 0#64 ≠ 0x8000000000000000#64) ∧
        (parseTermsW bufWs offStart p.2.1.toNat).all (fun q => decide (q.1 < nVars)) = true ∧
        ∀ ctx, dotEval ctx (decodeFastFact fsT nVars stride idx).coeffs =
          evalTermsList ctx 0 (parseTermsW bufWs offStart p.2.1.toNat)
    refine wp_while_record_mem id (fun p => nTerms.toNat - p.2.1.toNat) I_term (fun Jt hJt =>
      hJt (offInit, 0#64, ()) mZ ⟨fsZ, hfsZLen, hmZ, Nat.zero_le _,
        hoffInit.trans (Nat.add_zero _).symm, hZPres, hZk, hZd, hZc,
        fun u hu => by rw [hZ0 u (hvEq ▸ hu)]; decide, rfl,
        dotEval_zero_of_getD0 fsZ nVars stride idx (fun u hu => hZ0 u (hvEq ▸ hu))⟩) ?_
    rintro Jt ⟨offT, t, ⟨⟩⟩ mT ⟨fsT, hfsTLen, hmT, htLe, hoffT,
      hTPres, hTk, hTd, hTc, hTNe, hTall, hTdot⟩ hTRec
    dsimp only [Blocks.get, id_eq]; refine wp_ult_jnz (fun htLt => ?_) (fun htGe => ?_)
    · have htBnd : offT.toNat + 2 ≤ bufWs.length :=
        Nat.le_trans (hoffT ▸ Nat.add_assoc offStart (2 * t.toNat) 2 ▸
          Nat.add_le_add_left (Nat.mul_succ 2 t.toNat ▸ Nat.mul_le_mul_left 2 htLt) offStart) hntBnd
      have ho0 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) htBnd
      have ho2 : (offT + 2#64).toNat = offT.toNat + 2 :=
        bv64_add_k_toNat offT 2 (Nat.lt_trans (Nat.lt_of_le_of_lt htBnd hbufLt) (by decide))
      have ht1 : (t + 1#64).toNat = t.toNat + 1 := bv64_add1_toNat t (Nat.lt_trans
        (Nat.add_lt_add_right (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _
          (by decide)) (Nat.le_trans (Nat.le_add_left _ offStart)
            (hoffT ▸ Nat.le_of_lt ho0))) hbufLt) 1) (by decide))
      have hFT := hFail fsT mT hfsTLen hmT
      refine wp_load_var rfl ho0 (sep2_1 hmT) fun vr hvr =>
        wp_load_add (k := 1) rfl (idx_add_lt htBnd (by decide) rfl) (sep2_1 hmT) fun cf hcf =>
        wp_step_add_i64 (wp_jnz_uge (fun _ => hFT) fun hvrLt0 =>
          wp_jnz_eq (fun _ => hFT) fun _ => ?_)
      have hvrLt : vr.toNat < nVars := hnvBv ▸ hvrLt0
      have hvrBnd := hfsTLen.symm ▸ slot_add3_v_lt hbaseBnd hstrEq hvrLt
      have haddr := addr_add3_v facts baseBv vr hbaseEq
      refine wp_add2_mul_add (wp_load_array64 haddr hvrBnd (sep2_2 hmT)
        (wp_ovf_add_guard hFT fun sum hsumInt hsumNe =>
          wp_add2_mul_add (wp_store_array64 haddr hvrBnd (sep2_2 hmT) fun mT1 hmT1 =>
            wp_step_add_i64 ?_)))
      obtain ⟨hP', hk', hd', hc'⟩ :=
        set_coeff_pres_hdr (v := vr.toNat) (val := sum) hstrEq hTPres hTk hTd hTc
      refine hTRec (offT + 2#64, t + 1#64, ()) mT1
        (Nat.sub_lt_sub_left htLt (ht1 ▸ Nat.lt_succ_self _))
        ⟨_, len_set hfsTLen, sep2_2_back hmT1, ht1 ▸ htLt,
          by rw [ho2, ht1, hoffT, Nat.mul_succ, Nat.add_assoc], hP', hk', hd', hc', ?_, ?_,
          ht1 ▸ dotEval_set_term_step bufWs fsT nVars stride idx offStart t.toNat offT.toNat
            vr cf sum hoffT hvr hcf hvrLt hvrBnd hsumInt hTdot⟩
      · intro u hu; by_cases heq : u = vr.toNat
        · subst heq; rw [getD0_set_self _ _ _ hvrBnd]; exact hsumNe
        · rw [getD0_set_ne _ _ _ _ (fun h => heq (Nat.add_left_cancel h))]; exact hTNe u hu
      · rw [ht1, parseTermsW_succ_right, List.all_append, hTall, ← hoffT, ← hvr]
        simp only [List.all_cons, List.all_nil, Bool.true_and, Bool.and_true, decide_eq_true_eq]
        exact hvrLt
    · have htEq : t.toNat = nTerms.toNat := Nat.le_antisymm htLe htGe
      exact hExit offT t fsT mT hfsTLen hmT (htEq ▸ hoffT) hTPres hTk hTd hTc hTNe
        (htEq ▸ hTall) (htEq ▸ hTdot)

/-! ## 3. `lia_load_prob_fast_wp` -/

/-- WP proof for `lia_load_prob_fast(prob, pwords, meta, facts)`. -/
public theorem lia_load_prob_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaLoadProbFastSpec xs m Q X → Func.wp Γ lia_load_prob_fast_body xs m Q X := by
  rintro ⟨prob, pwords, mPtr, facts, ⟨⟩⟩ m Q X
    ⟨ps, ms, fs, R, hpwords, hps2, hpsLt, hmagic, hnvEq, hnhEq, hmsLen,
      hnvLe, hnhLe, hmfLe, hstrEq, hfsLen, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat; let nHyps := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let stride := (ms.getD 5 0#64).toNat
  have hFail : ∀ fs' m', fs'.length = fs.length →
      (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun fs' m' hfl hm' => hQ 0#64 fs' m' (Or.inl rfl) hfl hm' (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_load_prob_fast_body]
  refine wp_load_meta3 hmsLen (sep3_2 hm) ?_
  let I_outer : Tup Val [i64, i64] → Mem 64 → Prop := fun p mCur =>
    ∃ (fsCur : List (BitVec 64)) (hypsCur : List LiaHyp), fsCur.length = fs.length ∧
      (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fsCur ⋆ R) mCur ∧
      p.2.1.toNat ≤ nHyps ∧ p.1.toNat ≤ ps.length ∧
      parseHypsW ps nVars 2 p.2.1.toNat = some (hypsCur, p.1.toNat) ∧
      hypsCur.length = p.2.1.toNat ∧
      ∀ (ctx : Context), (∀ h ∈ hypsCur, h.holds ctx) →
        ∀ idx, idx < p.2.1.toNat → (decodeFastFact fsCur nVars stride idx).holds ctx
  refine wp_while_record_mem id (fun p => nHyps - p.2.1.toNat) I_outer (fun J hJ =>
    hJ (2#64, 0#64, ()) m ⟨fs, [], rfl, hm, Nat.zero_le _, hps2, rfl, rfl,
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
  rintro J ⟨off, i, ⟨⟩⟩ mCur ⟨fsCur, hypsCur, hfsCurLen, hmCur, hiLe, hoffLe, hparse,
    hhypsLen, hholdsCur⟩ hRec
  dsimp only [Blocks.get, id_eq]; have hFC := hFail fsCur mCur hfsCurLen hmCur
  refine wp_ult_jnz (fun hiLt => ?_) (fun hiGe => ?_)
  · have hlt58 : off.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hpsLt
    have hoff3Bv : (off + 3#64).toNat = off.toNat + 3 :=
      bv64_add_k_toNat off 3 (Nat.lt_trans (Nat.add_lt_add_right hlt58 3) (by decide))
    refine wp_step_add_i64 (wp_jnz_ugt (fun _ => hFC) fun hoff3Le => ?_)
    have hoff3 : off.toNat + 3 ≤ ps.length := hoff3Bv ▸ hpwords ▸ hoff3Le
    have hmP := sep3_1 hmCur
    refine wp_load_var rfl (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff3) hmP
      fun hw0 hps0 => wp_step_and_i64 (wp_step_lshr_i64
      (wp_load_add (k := 1) rfl (idx_add_lt hoff3 (by decide) rfl) hmP fun c hps1 =>
      wp_load_add (k := 2) rfl (idx_add_lt hoff3 (by decide) rfl) hmP fun d hps2' =>
      wp_step_add_i64 (wp_jnz_ugt (fun _ => hFC) fun hkindLe =>
        wp_jnz_eq (fun _ => hFC) fun _ => ?_)))
    let kind := hw0 &&& 255#64; let nTerms := hw0 >>> 8#64
    obtain ⟨hkMod, hntDiv⟩ := hw0_kind_nterms hw0
    have hkindEq : kind.toNat = (ps.getD off.toNat 0#64).toNat % 256 := hps0 ▸ hkMod
    have hntEq : nTerms.toNat = (ps.getD off.toNat 0#64).toNat / 256 := hps0 ▸ hntDiv
    refine gc_wp_join_tup _ _ (fun _ mJ => mCur = mJ ∧ (kind.toNat = 2 → 0 < d.toNat)) ?_
      (fun _ hJd => wp_jnz_eq (fun _ => wp_jnz_eq (fun _ => hFC) fun hdNe =>
          hJd () mCur ⟨rfl, fun _ => bv64_pos_of_ne0 hdNe⟩)
        fun hkNe => hJd () mCur ⟨rfl, fun hk2 => absurd (BitVec.eq_of_toNat_eq hk2) hkNe⟩)
    intro _ mJ hJ; rcases hJ with ⟨rfl, hdivOk⟩
    refine wp_jnz_ugt (fun _ => hFC) fun hntLe => wp_step_mul_i64 (wp_step_add_i64
      (wp_jnz_ugt (fun _ => hFC) fun hntBndBv => wp_step_mul_i64 ?_))
    have hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length := by
      have h2nt : (2#64 * nTerms).toNat = 2 * nTerms.toNat :=
        bv64_mul_toNat 2#64 nTerms (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hntLe) (by decide))
      have hlt64 : (off + 3#64).toNat + (2#64 * nTerms).toNat < 2 ^ 64 := by
        rw [hoff3Bv, h2nt]; exact Nat.lt_of_le_of_lt (Nat.add_le_add
          (Nat.add_le_add_right (Nat.le_of_lt hlt58) 3) (Nat.mul_le_mul_left 2 hntLe)) (by decide)
      exact (by rw [bv64_add_toNat _ _ hlt64, hoff3Bv, h2nt] :
        (off + 3#64 + 2#64 * nTerms).toNat = _) ▸ hpwords ▸ hntBndBv
    have hiMf : i.toNat < maxFacts := Nat.lt_of_lt_of_le hiLt hnhLe
    obtain ⟨hbaseEq, hbaseBnd, _, _, _⟩ := fast_slot_mul_props i (ms.getD 5 0#64)
      nVars i.toNat maxFacts stride fsCur.length hnvLe hmfLe hstrEq hiMf
      (hfsCurLen.trans hfsLen) rfl rfl
    have hlt0 : i.toNat * stride < fsCur.length :=
      slot_add_k_lt hbaseBnd hstrEq (k := 0) (by decide)
    have hlt1 := slot_add_k_lt hbaseBnd hstrEq (k := 1) (by decide)
    have hlt2 := slot_add_k_lt hbaseBnd hstrEq (k := 2) (by decide)
    refine wp_mul_add (wp_store_array64 (addr_mul8 facts _ _ hbaseEq) hlt0 (sep3_3 hmCur)
      fun m1 hm1 => wp_add_mul_add (wp_store_array64 (addr_add_k facts _ 1 hbaseEq) (set_lt hlt1)
        hm1 fun m2 hm2 => wp_add_mul_add (wp_store_array64 (addr_add_k facts _ 2 hbaseEq)
          (set_lt (set_lt hlt2)) hm2 fun m3 hm3 => ?_)))
    let fs3 := ((fsCur.set (i.toNat * stride) kind).set (i.toNat * stride + 1) d).set
      (i.toNat * stride + 2) c
    have hfs3Hdr : fs3.getD (i.toNat * stride) 0#64 = kind ∧
        fs3.getD (i.toNat * stride + 1) 0#64 = d ∧ fs3.getD (i.toNat * stride + 2) 0#64 = c :=
      ⟨by rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))),
            getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), getD0_set_self _ _ _ hlt0],
       by rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)),
            getD0_set_self _ _ _ (set_lt hlt1)],
       getD0_set_self _ _ _ (set_lt (set_lt hlt2))⟩
    refine fast_zero_and_accum_terms_wp (bufPtr := prob) (facts := facts)
      (R := array64 mPtr ms ⋆ R) (bufWs := ps) (fs0 := fsCur) (fs3 := fs3) (m3 := m3)
      (idx := i.toNat) (offStart := off.toNat + 3) (nvBv := ms.getD 0 0#64) (nTerms := nTerms)
      (offInit := off + 3#64) (baseBv := i * ms.getD 5 0#64)
      rfl hnvLe hstrEq hpsLt hoff3Bv hntBnd hbaseEq hbaseBnd (len_set (len_set (len_set rfl)))
      (fun idx h => by
        dsimp only [fs3]
        rw [decodeFastFact_set_ge _ _ _ i.toNat _ _ hstrEq (Nat.le_add_right _ 2) idx h,
          decodeFastFact_set_ge _ _ _ i.toNat _ _ hstrEq (Nat.le_add_right _ 1) idx h,
          decodeFastFact_set_ge _ _ _ i.toNat _ _ hstrEq (Nat.le_refl _) idx h])
      (sep_pmf_pf hm3) (fun fsT mT hfl hmT =>
        hFail fsT mT (hfl.trans hfsCurLen) (sep_pf_pmf hmT)) ?_
    intro offT _tEnd fsT mT hlenT hmT hoffT hTPres hTk hTd hTc _hTNe hTall hTdot
    let hNew : LiaHyp := ⟨(ps.getD off.toNat 0#64).toNat % 256,
      (ps.getD (off.toNat + 2) 0#64).toNat, (ps.getD (off.toNat + 1) 0#64).toInt,
      parseTermsW ps (off.toNat + 3) ((ps.getD off.toNat 0#64).toNat / 256)⟩
    have h1parse : parseHypsW ps nVars off.toNat 1 = some ([hNew], offT.toNat) :=
      (hntEq ▸ hoffT) ▸ parseHypsW_one ps nVars off.toNat hoff3 (hkindEq ▸ hkindLe)
        (fun hk2 => hps2' ▸ hdivOk (hkindEq.trans hk2)) (hntEq ▸ hntBnd) (hntEq ▸ hTall)
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_lt_of_le hiMf hmfLe) 1) (by decide))
    refine wp_step_add_i64 (hRec (offT, i + 1#64, ()) mT
      (Nat.sub_lt_sub_left hiLt (hi1 ▸ Nat.lt_succ_self _))
      ⟨fsT, hypsCur ++ [hNew], hlenT.trans hfsCurLen, sep_pf_pmf hmT, hi1 ▸ hiLt, hoffT ▸ hntBnd,
        hi1 ▸ parseHypsW_append ps nVars i.toNat 1 2 off.toNat offT.toNat hypsCur [hNew] hparse
          h1parse, by rw [List.length_append, hhypsLen, hi1]; rfl, ?_⟩)
    intro ctx hAll idx hidx; rw [hi1] at hidx; by_cases hlt : idx < i.toNat
    · rw [hTPres idx hlt]
      exact hholdsCur ctx (fun h hh => hAll h (List.mem_append_left _ hh)) idx hlt
    · rw [eq_of_lt_succ_not_lt hidx hlt]
      refine fact_holds_of_hyp ctx (decodeFastFact fsT nVars stride i.toNat) hNew
        (by dsimp only [decodeFastFact, hNew]; rw [hTk, hfs3Hdr.1, hkindEq])
        (by dsimp only [hNew]; exact hkindEq ▸ hkindLe)
        (fun hk2 => by dsimp only [hNew] at hk2 ⊢; exact hps2' ▸ hdivOk (hkindEq.trans hk2))
        (by dsimp only [decodeFastFact, hNew]; rw [hTd, hfs3Hdr.2.1, hps2'])
        (by dsimp only [decodeFastFact, hNew]; rw [hTc, hfs3Hdr.2.2, hps1])
        (by dsimp only [hNew]; rw [← hntEq]; exact hTdot ctx)
        (hAll hNew (List.mem_append_right _ List.mem_cons_self))
  · have hiEq : i.toNat = nHyps := Nat.le_antisymm hiLe hiGe
    exact hQ 1#64 fsCur mCur (Or.inr rfl) hfsCurLen hmCur fun _ =>
      ⟨hypsCur, parseProbW_of_hyps ps nVars nHyps hypsCur off.toNat hps2 hmagic
        hnvEq hnhEq (hiEq ▸ hparse), hhypsLen.trans hiEq,
        fun ctx hall idx hidx => hholdsCur ctx hall idx (hiEq ▸ hidx)⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
