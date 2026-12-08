/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
import Init.Data.BitVec.Lemmas
import Init.Omega

/-!
# Fast Direct Pattern-Denotation Unpackers & Rule Schemas (`Cpc.Rare.Lib.BvUnpack`)

Pure, tactic-free (`<= std3`) one-step `PatDenotes` / `SemGuardHolds` destructors and reusable
BitVec rewrite-rule sound schemas. Eliminates repeated `simp at *` loops so all 170+ BitVec RARE
rules elaborate in milliseconds per rule.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas

public section

/-! ## 1. One-Step `PatDenotes` & `SemGuardHolds` Destructors -/

section Destructors

variable {tm : TheoryModel} {si : SemInst tm}

private theorem bvOfNat_ones_eq {w : Nat} :
    BitVec.ofNat w (((2 : Int) ^ w - 1).toNat) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : Nat) ≤ 2 ^ w := Nat.one_le_two_pow
  have hcast : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  have hto : (((2 : Int) ^ w - 1 : Int).toNat) = 2 ^ w - 1 := by rw [hcast]; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes, hto, Nat.mod_eq_of_lt (by omega)]

theorem den_var {r : Nat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pvar r) v) : si.terms r = some v := h

theorem den_var_eq {r : Nat} {v1 v2 : DynVal tm.R tm.U tm.D}
    (h1 : si.terms r = some v1) (h2 : si.terms r = some v2) : v1 = v2 :=
  Option.some.inj (h1.symm.trans h2)

theorem den_var_bv_eq {r w1 w2 : Nat} {x1 : BitVec w1} {x2 : BitVec w2}
    (h1 : si.terms r = some ⟨.bv w1, x1⟩) (h2 : si.terms r = some ⟨.bv w2, x2⟩) :
    ∃ hw : w1 = w2, x1.cast hw = x2 := by
  have heq := den_var_eq h1 h2
  have hw : w1 = w2 := SmtSort.bv.inj (Sigma.mk.inj heq).1
  subst hw
  exact ⟨rfl, dynVal_bv_inj heq⟩

theorem den_var_bv_same {r w : Nat} {x1 x2 : BitVec w}
    (h1 : si.terms r = some ⟨.bv w, x1⟩) (h2 : si.terms r = some ⟨.bv w, x2⟩) : x1 = x2 :=
  dynVal_bv_inj (den_var_eq h1 h2)

theorem den_num_eq {rn v1 v2 : Nat}
    (h1 : si.nums rn = some v1) (h2 : si.nums rn = some v2) : v1 = v2 :=
  Option.some.inj (h1.symm.trans h2)

theorem den_list_eq {l : Nat} {s1 s2 : List (DynVal tm.R tm.U tm.D)}
    (h1 : si.lists l = some s1) (h2 : si.lists l = some s2) : s1 = s2 :=
  Option.some.inj (h1.symm.trans h2)

theorem den_true {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si pTrue v) : v = ⟨.bool, True⟩ := by
  rcases h with ⟨sop, hdec, _, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  exact (evalPatPureOp?_boolTrue_iff.mp hev)

theorem den_false {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si pFalse v) : v = ⟨.bool, False⟩ := by
  rcases h with ⟨sop, hdec, _, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  exact (evalPatPureOp?_boolFalse_iff.mp hev)

theorem den_not {p : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pNot p) v) :
    ∃ P : Prop, PatDenotes tm si p ⟨.bool, P⟩ ∧ v = ⟨.bool, ¬ P⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp, hr1⟩
  have hr : r1 = [] := hr1; subst hr
  rcases evalPatPureOp?_not_iff.mp hev with ⟨P, hd, hv⟩
  have hd1 : d1 = ⟨.bool, P⟩ := (List.cons.inj hd).1
  subst hd1; exact ⟨P, hp, hv⟩

theorem den_and2 {p1 p2 : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pAnd2 p1 p2) v) :
    ∃ P Q : Prop, PatDenotes tm si p1 ⟨.bool, P⟩ ∧ PatDenotes tm si p2 ⟨.bool, Q⟩ ∧
      v = ⟨.bool, P ∧ Q⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bool_nary_iff (.inl rfl)).mp hev with ⟨ps, hps, hv⟩
  cases ps with
  | nil => cases hps
  | cons P ps1 =>
    cases ps1 with
    | nil => cases hps
    | cons Q ps2 =>
      cases ps2 with
      | cons _ _ => cases hps
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hps
        rcases hps with ⟨rfl, rfl, _⟩
        refine ⟨P, Q, hp1, hp2, ?_⟩
        simpa [boolVariadicFold, foldLeft1, Ops.Core.smtAnd] using hv

theorem den_or2 {p1 p2 : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pOr2 p1 p2) v) :
    ∃ P Q : Prop, PatDenotes tm si p1 ⟨.bool, P⟩ ∧ PatDenotes tm si p2 ⟨.bool, Q⟩ ∧
      v = ⟨.bool, P ∨ Q⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bool_nary_iff (.inr (.inl rfl))).mp hev with ⟨ps, hps, hv⟩
  cases ps with
  | nil => cases hps
  | cons P ps1 =>
    cases ps1 with
    | nil => cases hps
    | cons Q ps2 =>
      cases ps2 with
      | cons _ _ => cases hps
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hps
        rcases hps with ⟨rfl, rfl, _⟩
        refine ⟨P, Q, hp1, hp2, ?_⟩
        simpa [boolVariadicFold, foldLeft1, Ops.Core.smtOr] using hv

theorem den_eq {p1 p2 : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pEq p1 p2) v) :
    ∃ (σ : SmtSort) (a b : Value tm.R tm.U tm.D σ),
      PatDenotes tm si p1 ⟨σ, a⟩ ∧ PatDenotes tm si p2 ⟨σ, b⟩ ∧ v = ⟨.bool, a = b⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases evalPatPureOp?_eq_pair_iff.mp hev with ⟨σ, a, b, rfl, rfl, hv⟩
  exact ⟨σ, a, b, hp1, hp2, hv⟩

theorem den_ite {pc pt pe : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pIte pc pt pe) v) :
    ∃ (c : Prop) (σ : SmtSort) (t e : Value tm.R tm.U tm.D σ),
      PatDenotes tm si pc ⟨.bool, c⟩ ∧ PatDenotes tm si pt ⟨σ, t⟩ ∧
      PatDenotes tm si pe ⟨σ, e⟩ ∧ v = ⟨σ, Ops.Core.smtIte c t e⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨dc, r1, rfl, hpc, dt, r2, rfl, hpt, de, r3, rfl, hpe, hr3⟩
  have hr : r3 = [] := hr3; subst hr
  rcases evalPatPureOp?_ite_iff.mp hev with ⟨c, σ, t, e, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, rfl, _⟩
  exact ⟨c, σ, t, e, hpc, hpt, hpe, hv⟩

theorem den_num {r : Nat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pnum r) v) :
    ∃ z : Int, v = ⟨.int, z⟩ ∧ si.terms r = some ⟨.int, z⟩ := by
  rcases h with ⟨z, rfl, ht⟩
  exact ⟨z, rfl, ht⟩

theorem den_numx {e : List ExprOp} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pnumx e) v) :
    ∃ n : Nat, evalExpr si.nums e = some n ∧ v = ⟨.int, Int.ofNat n⟩ := h

theorem den_numx_lit {k : Nat} (hk : k < u64Limit) {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pnumx (eLit k)) v) :
    v = ⟨.int, Int.ofNat k⟩ := by
  rcases h with ⟨n, he, rfl⟩
  simp only [eLit, evalExpr, evalExprGo, evalExprStep, maxRpnDepth, List.length_nil,
    Nat.zero_lt_succ, ↓reduceIte, Option.some.injEq] at he
  have hto : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hk
  rw [hto] at he; subst he; rfl

theorem den_bvlit {rv rw : Nat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pbvlit rv rw) v) :
    ∃ (w : Nat) (z : Int), 0 < w ∧ w < u64Limit ∧ 0 ≤ z ∧ z < 2 ^ w ∧
      v = ⟨.bv w, BitVec.ofNat w z.toNat⟩ ∧ si.terms rv = some v ∧ si.nums rw = some w := h

theorem den_bvx_zero {e : List ExprOp} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxZero e) v) :
    ∃ w, evalExpr si.nums e = some w ∧ 0 < w ∧ v = ⟨.bv w, 0#w⟩ := by
  rcases h with ⟨w, z, hbvx, rfl⟩
  unfold evalBvx at hbvx
  cases he : evalExpr si.nums e with
  | none => rw [he] at hbvx; cases hbvx
  | some w' =>
    rw [he] at hbvx
    by_cases hw : 0 < w'
    · simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbvx
      rcases hbvx with ⟨rfl, rfl⟩
      exact ⟨w', rfl, hw, rfl⟩
    · simp [hw] at hbvx

theorem den_bvx_ones {e : List ExprOp} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxOnes e) v) :
    ∃ w, evalExpr si.nums e = some w ∧ 0 < w ∧ v = ⟨.bv w, BitVec.allOnes w⟩ := by
  rcases h with ⟨w, z, hbvx, rfl⟩
  unfold evalBvx at hbvx
  cases he : evalExpr si.nums e with
  | none => rw [he] at hbvx; cases hbvx
  | some w' =>
    rw [he] at hbvx
    by_cases hw : 0 < w'
    · simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbvx
      rcases hbvx with ⟨rfl, rfl⟩
      exact ⟨w', rfl, hw, congrArg (Sigma.mk (SmtSort.bv w')) bvOfNat_ones_eq⟩
    · simp [hw] at hbvx

theorem den_bvx_val {e1 e2 : List ExprOp} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxVal e1 e2) v) :
    ∃ w n, evalExpr si.nums e2 = some w ∧ 0 < w ∧ evalExpr si.nums e1 = some n ∧
      Int.ofNat n < (2 : Int) ^ w ∧ v = ⟨.bv w, BitVec.ofNat w n⟩ := by
  rcases h with ⟨w, z, hbvx, rfl⟩
  unfold evalBvx at hbvx
  cases he2 : evalExpr si.nums e2 with
  | none => rw [he2] at hbvx; cases hbvx
  | some w' =>
    rw [he2] at hbvx
    by_cases hw : 0 < w'
    · simp only [hw, ↓reduceIte] at hbvx
      cases he1 : evalExpr si.nums e1 with
      | none => rw [he1] at hbvx; cases hbvx
      | some n =>
        rw [he1] at hbvx
        by_cases hn : Int.ofNat n < (2 : Int) ^ w'
        · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbvx
          rcases hbvx with ⟨rfl, rfl⟩
          exact ⟨w', n, rfl, hw, rfl, hn, rfl⟩
        · simp only [hn, ↓reduceIte, reduceCtorEq] at hbvx
    · simp [hw] at hbvx

theorem den_bvx_pow2 {e1 e2 : List ExprOp} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxPow2 e1 e2) v) :
    ∃ w p, evalExpr si.nums e2 = some w ∧ 0 < w ∧ evalExpr si.nums e1 = some p ∧
      p < w ∧ v = ⟨.bv w, BitVec.ofNat w (2 ^ p)⟩ := by
  rcases h with ⟨w, z, hbvx, rfl⟩
  rcases (evalBvx_pow2_iff si.nums e1 e2).mp hbvx with ⟨he2, hw, p, he1, hp, rfl⟩
  exact ⟨w, p, he2, hw, he1, hp, by rw [bitVec_ofNat_pow2_eq]⟩

theorem den_bvx_negpow2 {e1 e2 : List ExprOp} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxNegPow2 e1 e2) v) :
    ∃ w p, evalExpr si.nums e2 = some w ∧ 0 < w ∧ evalExpr si.nums e1 = some p ∧
      p < w ∧ v = ⟨.bv w, Ops.Bv.bvneg (BitVec.ofNat w (2 ^ p))⟩ := by
  rcases h with ⟨w, z, hbvx, rfl⟩
  rcases (evalBvx_negpow2_iff si.nums e1 e2).mp hbvx with ⟨he2, hw, p, he1, hp, rfl⟩
  exact ⟨w, p, he2, hw, he1, hp, by rw [bitVec_ofNat_negPow2_eq hp]⟩

theorem den_bvx_val11 {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxVal (eLit 1) (eLit 1)) v) :
    v = ⟨.bv 1, 1#1⟩ := by
  rcases den_bvx_val h with ⟨w, n, he2, _, he1, _, rfl⟩
  simp only [eLit, evalExpr, evalExprGo, evalExprStep, maxRpnDepth, List.length_nil,
    Nat.zero_lt_succ, ↓reduceIte, Option.some.injEq] at he1 he2
  have hw : w = 1 := by simpa using he2.symm
  have hn : n = 1 := by simpa using he1.symm
  subst hw; subst hn; rfl

theorem den_bvx_val01 {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (bvxVal (eLit 0) (eLit 1)) v) :
    v = ⟨.bv 1, 0#1⟩ := by
  rcases den_bvx_val h with ⟨w, n, he2, _, he1, _, rfl⟩
  simp only [eLit, evalExpr, evalExprGo, evalExprStep, maxRpnDepth, List.length_nil,
    Nat.zero_lt_succ, ↓reduceIte, Option.some.injEq] at he1 he2
  have hw : w = 1 := by simpa using he2.symm
  have hn : n = 0 := by simpa using he1.symm
  subst hw; subst hn; rfl

theorem evalExpr_eReg_mp {rn v : Nat} (h : evalExpr si.nums (eReg rn) = some v) :
    rn < maxNumRegs ∧ si.nums rn = some v ∧ v < u64Limit := by
  unfold eReg evalExpr evalExprGo evalExprStep maxRpnDepth at h
  simp only [List.length_nil, Nat.zero_lt_succ, decide_true, Bool.and_true] at h
  by_cases hlt : rn < maxNumRegs
  · simp only [hlt, decide_true, ↓reduceIte] at h
    cases hn : si.nums rn with
    | none => rw [hn] at h; cases h
    | some x =>
      rw [hn] at h
      by_cases hx : x < u64Limit
      · simp only [hx, ↓reduceIte, evalExprGo, Option.some.injEq] at h
        subst h; exact ⟨hlt, rfl, hx⟩
      · simp [hx] at h
  · simp [hlt] at h

theorem evalExpr_eLit_mp {k v : Nat} (hk : k < u64Limit)
    (h : evalExpr si.nums (eLit k) = some v) : v = k := by
  unfold eLit evalExpr evalExprGo evalExprStep maxRpnDepth at h
  simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceIte, evalExprGo, Option.some.injEq] at h
  have hto : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hk
  rw [hto] at h; exact h.symm

theorem den_withBvWidth {rw rv : Nat} {body : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (withBvWidth rw rv body) v) :
    (∃ (w : Nat) (x : BitVec w), si.terms rv = some ⟨.bv w, x⟩ ∧ si.nums rw = some w ∧
      0 < w ∧ w < u64Limit) ∧ PatDenotes tm si body v := h

theorem den_withNumv {rn r : Nat} {body : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (withNumv rn r body) v) :
    (∃ dv n, si.terms r = some dv ∧ si.nums rn = some n ∧ n < u64Limit ∧ SemNumVal n dv) ∧
      PatDenotes tm si body v := h

theorem den_bvnot {p : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvNot p) v) :
    ∃ (w : Nat) (x : BitVec w), PatDenotes tm si p ⟨.bv w, x⟩ ∧ v = ⟨.bv w, Ops.Bv.bvnot x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp, hr1⟩
  have hr : r1 = [] := hr1; subst hr
  rcases (evalPatPureOp?_bv_un_iff (.inl rfl)).mp hev with ⟨w, x, hd, hv⟩
  have hd1 : d1 = ⟨.bv w, x⟩ := (List.cons.inj hd).1
  subst hd1; exact ⟨w, x, hp, hv⟩

theorem den_bvneg {p : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvNeg p) v) :
    ∃ (w : Nat) (x : BitVec w), PatDenotes tm si p ⟨.bv w, x⟩ ∧ v = ⟨.bv w, Ops.Bv.bvneg x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp, hr1⟩
  have hr : r1 = [] := hr1; subst hr
  rcases (evalPatPureOp?_bv_un_iff (.inr rfl)).mp hev with ⟨w, x, hd, hv⟩
  have hd1 : d1 = ⟨.bv w, x⟩ := (List.cons.inj hd).1
  subst hd1; exact ⟨w, x, hp, hv⟩

theorem den_bvnego {p : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvNego p) v) :
    ∃ (w : Nat) (x : BitVec w), PatDenotes tm si p ⟨.bv w, x⟩ ∧ v = ⟨.bool, Ops.Bv.bvnego x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp, hr1⟩
  have hr : r1 = [] := hr1; subst hr
  rcases evalPatPureOp?_bvnego_iff.mp hev with ⟨w, x, hd, hv⟩
  have hd1 : d1 = ⟨.bv w, x⟩ := (List.cons.inj hd).1
  subst hd1; exact ⟨w, x, hp, hv⟩

theorem den_bv_bin {op : NodeOp} (hop : isBvBinOp op = true) {p1 p2 : Pat}
    {v : DynVal tm.R tm.U tm.D} (h : PatDenotes tm si (papp op [p1, p2]) v) :
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si p1 ⟨.bv w, x⟩ ∧ PatDenotes tm si p2 ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, bvBinSem op x y⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bv_bin_iff hop).mp hev with ⟨w, x, y, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨w, x, y, hp1, hp2, hv⟩

/-- Binary semantics of a variadic BitVec operator (`bvand`, `bvor`, `bvxor`, `bvadd`, `bvmul`). -/
@[expose] def bvNary2Sem (op : NodeOp) {w : Nat} (x y : BitVec w) : BitVec w :=
  match op with
  | .bvand => Ops.Bv.bvand x y
  | .bvor => Ops.Bv.bvor x y
  | .bvxor => Ops.Bv.bvxor x y
  | .bvadd => Ops.Bv.bvadd x y
  | .bvmul => Ops.Bv.bvmul x y
  | _ => 0#w

theorem den_bv_nary2 {op : NodeOp} (hop : isBvVariadicOp op = true) {p1 p2 : Pat}
    {v : DynVal tm.R tm.U tm.D} (h : PatDenotes tm si (papp op [p1, p2]) v) :
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si p1 ⟨.bv w, x⟩ ∧ PatDenotes tm si p2 ⟨.bv w, y⟩ ∧
      v = ⟨.bv w, bvNary2Sem op x y⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bv_nary_iff hop).mp hev with ⟨w, x0, xs, hd, hv⟩
  cases xs with
  | nil => cases hd
  | cons y ys =>
    cases ys with
    | cons _ _ => cases hd
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hd
      rcases hd with ⟨rfl, rfl, _⟩
      refine ⟨w, x0, y, hp1, hp2, ?_⟩
      cases op <;> try (simp [isBvVariadicOp] at hop; done)
      all_goals simpa [bvVariadicFold, foldLeft1, bvNary2Sem] using hv

theorem den_bv_cmp {op : NodeOp} (hop : isBvCmpOp op = true) {p1 p2 : Pat}
    {v : DynVal tm.R tm.U tm.D} (h : PatDenotes tm si (papp op [p1, p2]) v) :
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si p1 ⟨.bv w, x⟩ ∧ PatDenotes tm si p2 ⟨.bv w, y⟩ ∧
      v = ⟨.bool, bvCmpSem op x y⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bv_cmp_iff hop).mp hev with ⟨w, x, y, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨w, x, y, hp1, hp2, hv⟩

theorem den_bvcomp {p1 p2 : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvComp p1 p2) v) :
    ∃ (w : Nat) (x y : BitVec w),
      PatDenotes tm si p1 ⟨.bv w, x⟩ ∧ PatDenotes tm si p2 ⟨.bv w, y⟩ ∧
      v = ⟨.bv 1, Ops.Bv.bvcomp x y⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases evalPatPureOp?_bvcomp_iff.mp hev with ⟨w, x, y, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨w, x, y, hp1, hp2, hv⟩

theorem den_bvconcat {p1 p2 : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvConcat p1 p2) v) :
    ∃ (w1 w2 : Nat) (x1 : BitVec w1) (x2 : BitVec w2),
      PatDenotes tm si p1 ⟨.bv w1, x1⟩ ∧ PatDenotes tm si p2 ⟨.bv w2, x2⟩ ∧
      v = ⟨.bv (w1 + w2), Ops.Bv.bvconcat x1 x2⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases evalPatPureOp?_bvconcat_pair_iff.mp hev with ⟨w1, w2, x1, x2, rfl, rfl, hv⟩
  exact ⟨w1, w2, x1, x2, hp1, hp2, hv⟩

theorem den_bvextract {pHi pLo pX : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvExtract pHi pLo pX) v) :
    ∃ (hi lo w : Nat) (x : BitVec w),
      PatDenotes tm si pHi ⟨.int, Int.ofNat hi⟩ ∧
      PatDenotes tm si pLo ⟨.int, Int.ofNat lo⟩ ∧
      PatDenotes tm si pX ⟨.bv w, x⟩ ∧
      v = ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, d3, r3, rfl, hp3, hr3⟩
  have hr : r3 = [] := hr3; subst hr
  rcases evalPatPureOp?_bvextract_iff.mp hev with ⟨hi, lo, w, x, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, rfl, _⟩
  exact ⟨hi, lo, w, x, hp1, hp2, hp3, hv⟩

theorem den_bvZeroExtend {pK pX : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvZeroExt pK pX) v) :
    ∃ (k w : Nat) (x : BitVec w),
      PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
      v = ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bv_indexed1_iff (.inl rfl)).mp hev with ⟨k, w, x, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨k, w, x, hp1, hp2, hv⟩

theorem den_bvSignExtend {pK pX : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvSignExt pK pX) v) :
    ∃ (k w : Nat) (x : BitVec w),
      PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
      v = ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bv_indexed1_iff (.inr (.inl rfl))).mp hev with ⟨k, w, x, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨k, w, x, hp1, hp2, hv⟩

theorem den_bvRepeat {pK pX : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvRepeat pK pX) v) :
    ∃ (k w : Nat) (x : BitVec w),
      PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
      v = ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bv_indexed1_iff (.inr (.inr (.inl rfl)))).mp hev with ⟨k, w, x, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨k, w, x, hp1, hp2, hv⟩

theorem den_bvRotateLeft {pK pX : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvRotL pK pX) v) :
    ∃ (k w : Nat) (x : BitVec w),
      PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bv_indexed1_iff (.inr (.inr (.inr (.inl rfl))))).mp hev with
    ⟨k, w, x, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨k, w, x, hp1, hp2, hv⟩

theorem den_bvRotateRight {pK pX : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pBvRotR pK pX) v) :
    ∃ (k w : Nat) (x : BitVec w),
      PatDenotes tm si pK ⟨.int, Int.ofNat k⟩ ∧ PatDenotes tm si pX ⟨.bv w, x⟩ ∧
      v = ⟨.bv w, Ops.Bv.bvrotateRight k x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_bv_indexed1_iff (.inr (.inr (.inr (.inr rfl))))).mp hev with
    ⟨k, w, x, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨k, w, x, hp1, hp2, hv⟩

theorem den_intToBv {pW pN : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pIntToBv pW pN) v) :
    ∃ (w : Nat) (n : Int),
      PatDenotes tm si pW ⟨.int, Int.ofNat w⟩ ∧ PatDenotes tm si pN ⟨.int, n⟩ ∧
      v = ⟨.bv w, Ops.Bv.intToBv w n⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases evalPatPureOp?_intToBv_iff.mp hev with ⟨w, n, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨w, n, hp1, hp2, hv⟩

theorem den_ubvToInt {p : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pUbvToInt p) v) :
    ∃ (w : Nat) (x : BitVec w), PatDenotes tm si p ⟨.bv w, x⟩ ∧ v = ⟨.int, Ops.Bv.ubvToInt x⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp, hr1⟩
  have hr : r1 = [] := hr1; subst hr
  rcases evalPatPureOp?_ubvToInt_iff.mp hev with ⟨w, x, hd, hv⟩
  have hd1 : d1 = ⟨.bv w, x⟩ := (List.cons.inj hd).1
  subst hd1; exact ⟨w, x, hp, hv⟩

theorem den_int_cmp {op : NodeOp} (hop : isIntCmpOp op = true) {p1 p2 : Pat}
    {v : DynVal tm.R tm.U tm.D} (h : PatDenotes tm si (papp op [p1, p2]) v) :
    ∃ a b : Int, PatDenotes tm si p1 ⟨.int, a⟩ ∧ PatDenotes tm si p2 ⟨.int, b⟩ ∧
      v = ⟨.bool, intCmpSem op a b⟩ := by
  rcases h with ⟨sop, dvs, hdec, _, hlist, hev⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hlist with ⟨d1, r1, rfl, hp1, d2, r2, rfl, hp2, hr2⟩
  have hr : r2 = [] := hr2; subst hr
  rcases (evalPatPureOp?_int_cmp_iff hop).mp hev with ⟨a, b, hd, hv⟩
  simp only [List.cons.injEq] at hd
  rcases hd with ⟨rfl, rfl, _⟩
  exact ⟨a, b, hp1, hp2, hv⟩

theorem den_ite1 {pc pt pe : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pIte (pEq pc (bvxVal (eLit 1) (eLit 1))) pt pe) v) :
    ∃ (cb : BitVec 1) (σ : SmtSort) (vt ve : Value tm.R tm.U tm.D σ),
      PatDenotes tm si pc ⟨.bv 1, cb⟩ ∧ PatDenotes tm si pt ⟨σ, vt⟩ ∧
      PatDenotes tm si pe ⟨σ, ve⟩ ∧ v = ⟨σ, Ops.Core.smtIte (cb = 1#1) vt ve⟩ := by
  rcases den_ite h with ⟨c, σ, vt, ve, hpc, hpt, hpe, rfl⟩
  rcases den_eq hpc with ⟨σc, a, b, hpa, hpb, hcEq⟩
  have hb := den_bvx_val11 hpb
  have hσc : σc = .bv 1 := (Sigma.mk.inj hb).1
  subst hσc
  have hbEq : b = 1#1 := dynVal_bv_inj hb
  subst hbEq
  have hcP : c = (a = 1#1) := eq_of_heq (Sigma.mk.inj hcEq).2
  subst hcP
  exact ⟨a, σ, vt, ve, hpa, hpt, hpe, rfl⟩

theorem den_ite0 {pc pt pe : Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pIte (pEq pc (bvxVal (eLit 0) (eLit 1))) pt pe) v) :
    ∃ (cb : BitVec 1) (σ : SmtSort) (vt ve : Value tm.R tm.U tm.D σ),
      PatDenotes tm si pc ⟨.bv 1, cb⟩ ∧ PatDenotes tm si pt ⟨σ, vt⟩ ∧
      PatDenotes tm si pe ⟨σ, ve⟩ ∧ v = ⟨σ, Ops.Core.smtIte (cb = 0#1) vt ve⟩ := by
  rcases den_ite h with ⟨c, σ, vt, ve, hpc, hpt, hpe, rfl⟩
  rcases den_eq hpc with ⟨σc, a, b, hpa, hpb, hcEq⟩
  have hb := den_bvx_val01 hpb
  have hσc : σc = .bv 1 := (Sigma.mk.inj hb).1
  subst hσc
  have hbEq : b = 0#1 := dynVal_bv_inj hb
  subst hbEq
  have hcP : c = (a = 0#1) := eq_of_heq (Sigma.mk.inj hcEq).2
  subst hcP
  exact ⟨a, σ, vt, ve, hpa, hpt, hpe, rfl⟩

/-- Unpack variadic BV `appv` (for either `se = false` or `se = true`) into a typed list. -/
theorem den_appv_bv {op : NodeOp} (hop : isBvVariadicOp op = true) {se : Bool}
    {items : List Pat} {w : Nat} {x : BitVec w}
    (h : PatDenotes tm si (pappv op items se) ⟨.bv w, x⟩) :
    ∃ (childDvs : List (DynVal tm.R tm.U tm.D)) (xs : List (BitVec w)),
      AppvItemsDenotes tm si items childDvs ∧
      childDvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
      (xs = [] → 0 < w) ∧ x = bvVariadicFold op xs := by
  rcases h with ⟨sop, childDvs, hdec, _, hitems, hsem⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases (appvSemOp_bv_iff hop).mp hsem with ⟨xs, hmap, hpos, hx⟩
  exact ⟨childDvs, xs, hitems, hmap, hpos, hx⟩

theorem den_appv_bv_any {op : NodeOp} (hop : isBvVariadicOp op = true) {se : Bool}
    {items : List Pat} {v : DynVal tm.R tm.U tm.D}
    (h : PatDenotes tm si (pappv op items se) v)
    (hse : se = false ∨ ∃ w, v.1 = .bv w) :
    ∃ (w : Nat) (childDvs : List (DynVal tm.R tm.U tm.D)) (xs : List (BitVec w)),
      AppvItemsDenotes tm si items childDvs ∧
      childDvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
      (xs = [] → 0 < w) ∧ v = ⟨.bv w, bvVariadicFold op xs⟩ := by
  rcases h with ⟨sop, childDvs, hdec, _, hitems, hsem⟩
  rw [NodeOp.ofUInt16?_toUInt16, Option.some.injEq] at hdec; subst hdec
  rcases hse with rfl | ⟨w, hw⟩
  · rcases v with ⟨σv, valV⟩
    rcases hsem with ⟨rfl, hnil⟩ | ⟨hf, _⟩ | ⟨_, hev⟩
    · cases op <;> try (simp [isBvVariadicOp] at hop; done)
      all_goals
        (rcases hnil with ⟨w, hwPos, hv⟩
         cases (Sigma.mk.inj hv).1
         refine ⟨w, [], [], hitems, rfl, fun _ => hwPos, ?_⟩
         rw [hv]; simp [bvVariadicFold, foldLeft1])
    · cases hf
    · have hvar : isVariadicOp op = true := by
        cases op <;> first | exact rfl | simp [isBvVariadicOp] at hop
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar), evalPatPureOp?_bv_nary_iff hop] at hev
      rcases hev with ⟨w, x0, xs, hmap, hv⟩
      exact ⟨w, childDvs, x0 :: xs, hitems, hmap, (fun hc => by cases hc), hv⟩
  · rcases v with ⟨σv, valV⟩
    dsimp only at hw; subst hw
    rcases (appvSemOp_bv_iff hop).mp hsem with ⟨xs, hmap, hpos, hx⟩
    exact ⟨w, childDvs, xs, hitems, hmap, hpos, congrArg (Sigma.mk (SmtSort.bv w)) hx⟩

theorem list_append_eq_map_bv {w : Nat} {xs ys : List (DynVal tm.R tm.U tm.D)}
    {zs : List (BitVec w)} (h : xs ++ ys = zs.map (fun b => ⟨.bv w, b⟩)) :
    ∃ as bs : List (BitVec w), zs = as ++ bs ∧
      xs = as.map (fun b => ⟨.bv w, b⟩) ∧ ys = bs.map (fun b => ⟨.bv w, b⟩) := by
  induction xs generalizing zs with
  | nil => exact ⟨[], zs, rfl, rfl, h⟩
  | cons x xs ih =>
    cases zs with
    | nil => cases h
    | cons z zs =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
      rcases ih h.2 with ⟨as, bs, rfl, rfl, rfl⟩
      exact ⟨z :: as, bs, rfl, by simp [h.1], rfl⟩

theorem list_cons_eq_map_bv {w : Nat} {y : DynVal tm.R tm.U tm.D}
    {ys : List (DynVal tm.R tm.U tm.D)} {zs : List (BitVec w)}
    (h : y :: ys = zs.map (fun b => ⟨.bv w, b⟩)) :
    ∃ (z : BitVec w) (zs' : List (BitVec w)),
      zs = z :: zs' ∧ y = ⟨.bv w, z⟩ ∧ ys = zs'.map (fun b => ⟨.bv w, b⟩) := by
  cases zs with
  | nil => cases h
  | cons z zs' =>
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨z, zs', rfl, h.1, h.2⟩

theorem map_bv_inj {w : Nat} {as bs : List (BitVec w)}
    (h : as.map (fun b => (⟨.bv w, b⟩ : DynVal tm.R tm.U tm.D)) =
      bs.map (fun b => ⟨.bv w, b⟩)) : as = bs := by
  induction as generalizing bs with
  | nil => cases bs with | nil => rfl | cons => cases h
  | cons a as ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congr (congrArg List.cons (dynVal_bv_inj h.1)) (ih h.2)

theorem bvFold_append {w : Nat} {op : NodeOp} (hop : isBvVariadicOp op = true)
    (xs ys : List (BitVec w)) :
    bvVariadicFold op (xs ++ ys) =
      match op with
      | .bvand => Ops.Bv.bvand (bvVariadicFold .bvand xs) (bvVariadicFold .bvand ys)
      | .bvor => Ops.Bv.bvor (bvVariadicFold .bvor xs) (bvVariadicFold .bvor ys)
      | .bvxor => Ops.Bv.bvxor (bvVariadicFold .bvxor xs) (bvVariadicFold .bvxor ys)
      | .bvadd => Ops.Bv.bvadd (bvVariadicFold .bvadd xs) (bvVariadicFold .bvadd ys)
      | .bvmul => Ops.Bv.bvmul (bvVariadicFold .bvmul xs) (bvVariadicFold .bvmul ys)
      | _ => 0#w := by
  cases op <;> try (simp [isBvVariadicOp] at hop; done)
  · exact foldLeft1_append _ _ bvand_assoc bvand_allOnes_left bvand_allOnes_right xs ys
  · exact foldLeft1_append _ _ bvor_assoc bvor_zero_left bvor_zero_right xs ys
  · exact foldLeft1_append _ _ bvxor_assoc bvxor_zero_left bvxor_zero_right xs ys
  · exact foldLeft1_append _ _ bvadd_assoc bvadd_zero_left bvadd_zero_right xs ys
  · exact foldLeft1_append _ _ bvmul_assoc bvmul_one_left bvmul_one_right xs ys

theorem bvFold_cons {w : Nat} {op : NodeOp} (hop : isBvVariadicOp op = true)
    (a : BitVec w) (xs : List (BitVec w)) :
    bvVariadicFold op (a :: xs) =
      match op with
      | .bvand => Ops.Bv.bvand a (bvVariadicFold .bvand xs)
      | .bvor => Ops.Bv.bvor a (bvVariadicFold .bvor xs)
      | .bvxor => Ops.Bv.bvxor a (bvVariadicFold .bvxor xs)
      | .bvadd => Ops.Bv.bvadd a (bvVariadicFold .bvadd xs)
      | .bvmul => Ops.Bv.bvmul a (bvVariadicFold .bvmul xs)
      | _ => 0#w := by
  cases op <;> try (simp [isBvVariadicOp] at hop; done)
  · exact foldLeft1_prepend _ _ bvand_assoc bvand_allOnes_left bvand_allOnes_right xs a
  · exact foldLeft1_prepend _ _ bvor_assoc bvor_zero_left bvor_zero_right xs a
  · exact foldLeft1_prepend _ _ bvxor_assoc bvxor_zero_left bvxor_zero_right xs a
  · exact foldLeft1_prepend _ _ bvadd_assoc bvadd_zero_left bvadd_zero_right xs a
  · exact foldLeft1_prepend _ _ bvmul_assoc bvmul_one_left bvmul_one_right xs a

end Destructors

/-! ## 2. Reusable Soundness Schemas (Millisecond Elaboration) -/

theorem sound_bv_cmp_swap {op1 op2 : NodeOp}
    (h1 : isBvCmpOp op1 = true) (h2 : isBvCmpOp op2 = true)
    (heq : ∀ {w : Nat} (x y : BitVec w), bvCmpSem op1 x y ↔ bvCmpSem op2 y x) :
    (mkRewriteRule (papp op1 [pvar 0, pvar 1]) (papp op2 [pvar 1, pvar 0])).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_cmp h1 hL with ⟨w1, x1, y1, hx1, hy1, rfl⟩
  rcases den_bv_cmp h2 hR with ⟨w2, y2, x2, hy2, hx2, rfl⟩
  rcases den_var_bv_eq hx1 hx2 with ⟨rfl, rfl⟩
  have hyEq := den_var_bv_same hy1 hy2; subst hyEq
  exact dynVal_eq_of_bool_iff (heq x1 y1)

theorem sound_bv_cmp_not_swap {op1 op2 : NodeOp}
    (h1 : isBvCmpOp op1 = true) (h2 : isBvCmpOp op2 = true)
    (heq : ∀ {w : Nat} (x y : BitVec w), bvCmpSem op1 x y ↔ ¬ bvCmpSem op2 y x) :
    (mkRewriteRule (papp op1 [pvar 0, pvar 1]) (pNot (papp op2 [pvar 1, pvar 0]))).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_cmp h1 hL with ⟨w1, x1, y1, hx1, hy1, rfl⟩
  rcases den_not hR with ⟨P, hP, rfl⟩
  rcases den_bv_cmp h2 hP with ⟨w2, y2, x2, hy2, hx2, hPEq⟩
  have hP' : P = bvCmpSem op2 y2 x2 := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
  rcases den_var_bv_eq hx1 hx2 with ⟨rfl, rfl⟩
  have hyEq := den_var_bv_same hy1 hy2; subst hyEq
  exact dynVal_eq_of_bool_iff (heq x1 y1)

theorem sound_not_bv_cmp_swap {op1 op2 : NodeOp}
    (h1 : isBvCmpOp op1 = true) (h2 : isBvCmpOp op2 = true)
    (heq : ∀ {w : Nat} (x y : BitVec w), ¬ bvCmpSem op1 x y ↔ bvCmpSem op2 y x) :
    (mkRewriteRule (pNot (papp op1 [pvar 0, pvar 1])) (papp op2 [pvar 1, pvar 0])).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_not hL with ⟨P, hP, rfl⟩
  rcases den_bv_cmp h1 hP with ⟨w1, x1, y1, hx1, hy1, hPEq⟩
  have hP' : P = bvCmpSem op1 x1 y1 := eq_of_heq (Sigma.mk.inj hPEq).2; subst hP'
  rcases den_bv_cmp h2 hR with ⟨w2, y2, x2, hy2, hx2, rfl⟩
  rcases den_var_bv_eq hx1 hx2 with ⟨rfl, rfl⟩
  have hyEq := den_var_bv_same hy1 hy2; subst hyEq
  exact dynVal_eq_of_bool_iff (heq x1 y1)

theorem sound_bv_cmp_refl_true {op : NodeOp} (h1 : isBvCmpOp op = true)
    (hrefl : ∀ {w : Nat} (x : BitVec w), bvCmpSem op x x) :
    (mkRewriteRule (papp op [pvar 0, pvar 0]) pTrue).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_cmp h1 hL with ⟨w, x1, x2, hx1, hx2, rfl⟩
  have hxEq := den_var_bv_same hx1 hx2; subst hxEq
  rw [den_true hR]
  exact dynVal_eq_of_bool_iff ⟨fun _ => trivial, fun _ => hrefl x1⟩

theorem sound_bv_cmp_refl_false {op : NodeOp} (h1 : isBvCmpOp op = true)
    (hirr : ∀ {w : Nat} (x : BitVec w), ¬ bvCmpSem op x x) :
    (mkRewriteRule (papp op [pvar 0, pvar 0]) pFalse).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_cmp h1 hL with ⟨w, x1, x2, hx1, hx2, rfl⟩
  have hxEq := den_var_bv_same hx1 hx2; subst hxEq
  rw [den_false hR]
  exact dynVal_eq_of_bool_iff ⟨hirr x1, False.elim⟩

theorem sound_bv_nary2_comm {op : NodeOp} (hop : isBvVariadicOp op = true)
    (hcomm : ∀ {w : Nat} (x y : BitVec w), bvNary2Sem op x y = bvNary2Sem op y x) :
    (mkRewriteRule (papp op [pvar 0, pvar 1]) (papp op [pvar 1, pvar 0])).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_nary2 hop hL with ⟨w1, x1, y1, hx1, hy1, rfl⟩
  rcases den_bv_nary2 hop hR with ⟨w2, y2, x2, hy2, hx2, rfl⟩
  rcases den_var_bv_eq hx1 hx2 with ⟨rfl, rfl⟩
  have hyEq := den_var_bv_same hy1 hy2; subst hyEq
  exact dynVal_eq_of_bv_eq (hcomm x1 y1)

theorem sound_bv_nary2_idemp {op : NodeOp} (hop : isBvVariadicOp op = true)
    (hid : ∀ {w : Nat} (x : BitVec w), bvNary2Sem op x x = x) :
    (mkRewriteRule (papp op [pvar 0, pvar 0]) (pvar 0)).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_nary2 hop hL with ⟨w, x1, x2, hx1, hx2, rfl⟩
  have hxEq := den_var_bv_same hx1 hx2; subst hxEq
  rw [den_var_eq hR hx1]
  exact dynVal_eq_of_bv_eq (hid x1)

theorem sound_bv_bin_elim_not {op1 op2 : NodeOp}
    (h1 : isBvBinOp op1 = true) (h2 : isBvVariadicOp op2 = true)
    (heq : ∀ {w : Nat} (x y : BitVec w),
      bvBinSem op1 x y = Ops.Bv.bvnot (bvNary2Sem op2 x y)) :
    (mkRewriteRule (papp op1 [pvar 0, pvar 1]) (pBvNot (papp op2 [pvar 0, pvar 1]))).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_bin h1 hL with ⟨w1, x1, y1, hx1, hy1, rfl⟩
  rcases den_bvnot hR with ⟨w2, z, hz, rfl⟩
  rcases den_bv_nary2 h2 hz with ⟨w3, x2, y2, hx2, hy2, hzEq⟩
  have hw3 : w2 = w3 := SmtSort.bv.inj (Sigma.mk.inj hzEq).1; subst hw3
  have hzVal := dynVal_bv_inj hzEq; subst hzVal
  rcases den_var_bv_eq hx1 hx2 with ⟨rfl, rfl⟩
  have hyEq := den_var_bv_same hy1 hy2; subst hyEq
  exact dynVal_eq_of_bv_eq (heq x1 y1)

theorem sound_bv_bin_zero_right_id {op : NodeOp} (hop : isBvBinOp op = true)
    (hid : ∀ {w : Nat} (x : BitVec w), bvBinSem op x (0#w) = x) :
    (mkRewriteRule (papp op [pvar 0, withBvWidth 0 0 (bvxZero (eReg 0))]) (pvar 0)
      [] [gWidth 0 0]).Sound := by
  intro tm si _ _ vL vR hL hR _
  rcases den_bv_bin hop hL with ⟨w, x, y, hx, hy, rfl⟩
  rcases den_withBvWidth hy with ⟨_, hz⟩
  rcases den_bvx_zero hz with ⟨w0, _, _, hyEq⟩
  have hw : w = w0 := SmtSort.bv.inj (Sigma.mk.inj hyEq).1; subst hw
  have hy0 : y = 0#w := dynVal_bv_inj hyEq; subst hy0
  rw [den_var_eq hR hx]
  exact dynVal_eq_of_bv_eq (hid x)

theorem sound_bv_bin_zero_left_zero {op : NodeOp} (hop : isBvBinOp op = true)
    (hzero : ∀ {w : Nat} (x : BitVec w), bvBinSem op (0#w) x = 0#w) :
    (mkRewriteRule (papp op [pbvlit 1 0, pvar 0]) (bvxZero (eReg 0))
      [] [gLitZero 1, gWidth 0 0]).Sound := by
  intro tm si hg _ vL vR hL hR _
  have hgz : SemGuardHolds tm si (gLitZero 1) := hg _ (List.mem_cons_self ..)
  rcases den_bv_bin hop hL with ⟨w, x, y, hx, _, rfl⟩
  rcases den_bvlit hx with ⟨w1, z, _, _, _, _, hxEq, ht1, hn0⟩
  have hw1 : w = w1 := SmtSort.bv.inj (Sigma.mk.inj hxEq).1; subst hw1
  have hxVal : x = BitVec.ofNat w z.toNat := dynVal_bv_inj hxEq; subst hxVal
  rcases hgz with ⟨dv1, w2, z2, ht1', hlit, hpred⟩
  have hdv : dv1 = ⟨.bv w, BitVec.ofNat w z.toNat⟩ := den_var_eq ht1' ht1
  have hz0 : z2 = 0 := by simpa [evalLitPred] using hpred
  subst hz0
  rcases hlit with ⟨_, h0⟩ | ⟨_, _, _, hbv⟩
  · rw [hdv] at h0; cases (Sigma.mk.inj h0).1
  · rw [hdv] at hbv
    have hw2 : w = w2 := SmtSort.bv.inj (Sigma.mk.inj hbv).1; subst hw2
    have hbv0 : BitVec.ofNat w z.toNat = 0#w := dynVal_bv_inj hbv
    rw [hbv0]
    rcases den_bvx_zero hR with ⟨wR, heR, _, rfl⟩
    rcases evalExpr_eReg_mp heR with ⟨_, hnR, _⟩
    have hwR : wR = w := den_num_eq hnR hn0; subst hwR
    exact dynVal_eq_of_bv_eq (hzero y)

end

end LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
