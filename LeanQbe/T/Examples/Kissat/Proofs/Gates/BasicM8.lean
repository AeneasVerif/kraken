/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Gates.Base
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_get_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_equivalence_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_and_gate
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_match_ternary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_ite_gate_side
public import LeanQbe.T.Examples.Kissat.Spec.Gates.kissat_find_if_then_else_gate
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared FrameCalc & Pure Helpers for M8 Gates (`Proofs.Gates.BasicM8`)

Provides `Spec.XFree` witnesses for the M8 gate specs and `get_ternary_clause`, pure BitVec /
`List` / `LitMarkClear` / `ScrFrame` / `GateEntryOk` helpers shared across `Proofs/Gates/` M8
leaf proofs (`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-! ## 1. `Spec.XFree` Witnesses -/

public theorem getTernaryClauseSpec_xfree : getTernaryClauseSpec.XFree := by xfree
public theorem findEquivalenceGateSpec_xfree : findEquivalenceGateSpec.XFree := by xfree
public theorem findAndGateSpec_xfree : findAndGateSpec.XFree := by xfree
public theorem matchTernaryClauseSpec_xfree : matchTernaryClauseSpec.XFree := by xfree
public theorem findIteGateSideSpec_xfree : findIteGateSideSpec.XFree := by xfree
public theorem findIfThenElseGateSpec_xfree : findIfThenElseGateSpec.XFree := by xfree

/-! ## 2. Pure BitVec & Indexing Helpers -/

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv32_xor1_toNat (x : BitVec 32) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]

public theorem nat_xor1_lt {a n : Nat} (ha : a < 2 * n) : a ^^^ 1 < 2 * n := by
  have hparity : (a ^^^ 1) = if a % 2 = 0 then a + 1 else a - 1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero =>
      simp only [Nat.testBit_zero]
      by_cases hp : a % 2 = 0 <;> simp [hp, Nat.add_mod] <;> omega
    | succ k' =>
      rw [Nat.testBit_xor, Nat.testBit_succ, show (1 : Nat).testBit (k' + 1) = false from by
        rw [Nat.testBit_succ]; simp, Bool.xor_false]
      by_cases hp : a % 2 = 0 <;> simp [hp]
      · rw [Nat.testBit_succ, show (a + 1) / 2 = a / 2 by omega, ← Nat.testBit_succ]
      · rw [Nat.testBit_succ, show (a - 1) / 2 = a / 2 by omega, ← Nat.testBit_succ]
  rw [hparity]
  split <;> omega

public theorem bv32_pl_nl_eq (v : BitVec 32) (hv : 2 * v.toNat + 1 < 2 ^ 32) :
    (v <<< (1 : Nat)).toNat = 2 * v.toNat ∧
    ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  have h1 : (v <<< (1 : Nat)).toNat = 2 * v.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
    rw [BitVec.toNat_or, h1, show (1#32 : BitVec 32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right]
      simp [show (2 * v.toNat + 1) % 2 = 1 by omega]
    | succ j =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [Nat.mul_add_div (by omega : 0 < 2)]
  exact ⟨h1, h2⟩

public theorem m8_mask_idx_lo (base idx : BitVec 32)
    (hb : base = 4002#32 ∨ base = 4066#32) (hi : idx.toNat < 2001) :
    (base + (idx >>> (5 : Nat))).toNat = base.toNat + idx.toNat / 32 ∧
    4002 ≤ (base + (idx >>> (5 : Nat))).toNat ∧
    (base + (idx >>> (5 : Nat))).toNat < 4130 := by
  have hsh : (idx >>> (5 : Nat)).toNat = idx.toNat / 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt : base.toNat + idx.toNat / 32 < 4130 := by
    rcases hb with rfl | rfl <;> simp only [BitVec.toNat_ofNat] <;> omega
  have hge : 4002 ≤ base.toNat + idx.toNat / 32 := by
    rcases hb with rfl | rfl <;> simp only [BitVec.toNat_ofNat] <;> omega
  rw [BitVec.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, hge, hlt⟩

/-! ## 3. `ScrFrame`, `LitMarkClear`, and `GateEntryOk` Helpers -/

public theorem scrFrame_trans_sub {scr0 scr1 scr2 : List (BitVec 32)} {lo0 hi0 lo1 hi1 : Nat}
    (h1 : ScrFrame scr0 scr1 lo0 hi0) (h2 : ScrFrame scr1 scr2 lo1 hi1)
    (hlo : lo0 ≤ lo1) (hhi : hi1 ≤ hi0) :
    ScrFrame scr0 scr2 lo0 hi0 :=
  ⟨h2.1.trans h1.1, fun i hi_lt hor =>
    (h2.2 i (h1.1.symm ▸ hi_lt) (by omega)).trans (h1.2 i hi_lt hor)⟩

public theorem scrFrame_getElem {scr0 scr1 : List (BitVec 32)} {lo hi i : Nat}
    (h : ScrFrame scr0 scr1 lo hi) (hi_lt : i < scr0.length) (hor : i < lo ∨ hi ≤ i) :
    scr1[i]'(h.1.symm ▸ hi_lt) = scr0[i]'hi_lt := by
  have hq := h.2 i hi_lt hor
  rw [List.getElem?_eq_getElem (h.1.symm ▸ hi_lt), List.getElem?_eq_getElem hi_lt] at hq
  exact Option.some.inj hq

public theorem getElem?_getD_eq {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (d : α) : xs[i]?.getD d = xs[i]'hi := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

/-! ## 4. Shared M8 Scratch Mask Bit-Set C0 Sub-Expression & FrameCalc Lemma -/

/-- Shared M8 C0 sub-expression setting bit `idx` in scratch mask starting at `base`. -/
@[expose] public def m8SetMaskBitVarExpr {τ : List Ty} (pScr : BitVec 64)
    (base idx : BitVec 32) (k : Expr Val Cont τ) : Expr Val Cont τ :=
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var idx, Arg.imm 5, ())⟩ fun p0 =>
  Expr.let_ ⟨OpCode.add i32, (Arg.var base, Arg.var p0.fst, ())⟩ fun p1 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p1.fst, ())⟩ fun p2 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p2.fst, Arg.imm 4, ())⟩ fun p3 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var p3.fst, ())⟩ fun p4 =>
  Expr.let_ ⟨OpCode.lshr i32, (Arg.var idx, Arg.imm 5, ())⟩ fun q0 =>
  Expr.let_ ⟨OpCode.add i32, (Arg.var base, Arg.var q0.fst, ())⟩ fun q1 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var q1.fst, ())⟩ fun q2 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var q2.fst, Arg.imm 4, ())⟩ fun q3 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pScr, Arg.var q3.fst, ())⟩ fun q4 =>
  Expr.load i32 (Arg.var q4.fst) fun ld =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var idx, Arg.imm 31, ())⟩ fun s0 =>
  Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var s0.fst, ())⟩ fun s1 =>
  Expr.let_ ⟨OpCode.or i32, (Arg.var ld, Arg.var s1.fst, ())⟩ fun s2 =>
  Expr.store (Arg.var s2.fst) (Arg.var p4.fst) k

public theorem m8_setMaskBit_var_wp {τ : List Ty} (Γ : Env) (pScr : BitVec 64)
    (scr0 scr : List (BitVec 32)) (R_scr : Mem 64 → Prop) (base idx : BitVec 32)
    (m : Mem 64) (Q : Post τ) (X : XPost) (k : Expr Val Cont τ)
    (hfr0 : ScrFrame scr0 scr 4002 4138) (hsc16 : 16384 ≤ scr0.length)
    (hbase : base = 4002#32 ∨ base = 4066#32) (hidx_lt : idx.toNat < 2001)
    (hm : (array (t := i32) pScr scr ⋆ R_scr) m)
    (hk : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      ScrFrame scr0 scr' 4002 4138 →
      (array (t := i32) pScr scr' ⋆ R_scr) m' →
      wp Γ Q X k m') :
    wp Γ Q X (m8SetMaskBitVarExpr pScr base idx k) m := by
  have hlen : scr.length = scr0.length := hfr0.1
  have hm_idx := m8_mask_idx_lo base idx hbase hidx_lt
  have hz1 : ((base + (idx >>> (5 : Nat))).setWidth 64).toNat =
      base.toNat + idx.toNat / 32 := by
    rw [bv32_setWidth64_toNat]; exact hm_idx.1
  have hz2 : (((base + (idx >>> (5 : Nat))).setWidth 64) * 4#64).toNat / 4 =
      base.toNat + idx.toNat / 32 := by
    have hlt_b : base.toNat + idx.toNat / 32 < 4130 := hm_idx.1 ▸ hm_idx.2.2
    rw [BitVec.toNat_mul, hz1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hoff_lt : (base + (idx >>> (5 : Nat))).toNat < scr.length := by
    have := hm_idx.2.2; omega
  unfold m8SetMaskBitVarExpr
  sym => fsteps_nogrp; ftactic =>
  rename_i m' scr' hscr' _ hm'
  refine hk scr' m' (scrFrame_trans hfr0 (by
    rw [hscr']; exact scrFrame_set hm_idx.2.1 (Nat.lt_trans hm_idx.2.2 (by decide)))) hm'

end LeanQbe.T.Examples.Kissat.Proofs.Gates
