/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Frontend.C0
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Unit Tests for `LoopTactic` v2 (`LeanQbeTest.T.LoopTacticV2Test`)

Exercises `floop_inv`, `fwhile_brk_state`, `fjoin_same`, `fjoin0_same`, `fjoin0!`,
`fjoin_state!`, `fjumps`, and non-defeq `fjump (st := ...)` in both `sym =>` and `by` modes
with `framecalc.check = true` and `<= std3` axioms.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbeTest.T.LoopTacticV2Test

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

c0_decl! loopV2Mod "
void fill_bytes(u8 *a, u8 v, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    a[i] = v;
    i = i + 1ULL;
  }
}

u64 count_nonzero(u8 *a, u64 n) {
  u64 i = 0ULL;
  u64 cnt = 0ULL;
  while (i < n) {
    if (a[i] != (u8)0) {
      cnt = cnt + 1ULL;
    }
    i = i + 1ULL;
  }
  return cnt;
}

u64 scan_or_write_stop(u8 *a, u64 *out, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    if (a[i] == (u8)0xFF) {
      *out = i;
      break;
    }
    a[i] = (u8)0;
    i = i + 1ULL;
  }
  return i;
}

u64 clamp_diff(u64 a, u64 b) {
  u64 r = 0ULL;
  if (a > b) {
    r = a - b;
  } else {
    r = 0ULL;
  }
  return r;
}
"

/-! ## 1. `floop_inv` (heap-mutating, explicit `mo = m ∧ ...`, and pure 1-arg `inv`) -/

theorem fill_bytes_floop_inv (Γ : Env) (X : XPost) (a : BitVec 64) (v : BitVec 8) (n : BitVec 64)
    (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = n.toNat)
    (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ fill_bytes_body (a, v, n, ()) m
      (fun _ m' => ∃ bs' : List UInt8, bs'.length = bs.length ∧ (bytes a bs' ⋆ R) m') X := by
  sym =>
    fsteps_nogrp
    floop_inv
      (inv := fun (i, ()) ml => ∃ bs' : List UInt8,
        bs'.length = bs.length ∧ i.toNat ≤ n.toNat ∧ (bytes a bs' ⋆ R) ml)
      (μ := fun (i, ()) => n.toNat - i.toNat)
    · fsteps
      ftactic => refine ⟨bs, rfl, Nat.zero_le _, hm⟩
    · fsteps_nogrp
      · tactic => bv_omega
      · framecalc
      · framecalc

theorem fill_bytes_floop_inv_autoframe (Γ : Env) (X : XPost)
    (a b1 b2 : BitVec 64) (v : BitVec 8) (n : BitVec 64)
    (bs : List UInt8) (xs1 : List (BitVec 64)) (xs2 : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = n.toNat)
    (hm : (bytes a bs ⋆ array64 b1 xs1 ⋆ array (t := i32) b2 xs2 ⋆ R) m) :
    Func.wp Γ fill_bytes_body (a, v, n, ()) m
      (fun _ m' => ∃ bs' : List UInt8, bs'.length = bs.length ∧
        (bytes a bs' ⋆ array64 b1 xs1 ⋆ array (t := i32) b2 xs2 ⋆ R) m') X := by
  sym =>
    fsteps_nogrp
    -- `inv` mentions ONLY `bytes a bs' ml`; `array64 b1 xs1 ⋆ array b2 xs2 ⋆ R` is auto-framed!
    floop_inv
      (inv := fun (i, ()) ml => ∃ bs' : List UInt8,
        bs'.length = bs.length ∧ i.toNat ≤ n.toNat ∧ bytes a bs' ml)
      (μ := fun (i, ()) => n.toNat - i.toNat)
    · fsteps
      ftactic => refine ⟨bs, rfl, Nat.zero_le _, by fperm hm⟩
    · fsteps_nogrp
      · tactic => bv_omega
      · framecalc
      · framecalc

theorem count_nonzero_floop_inv_subst (Γ : Env) (X : XPost) (a n : BitVec 64)
    (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = n.toNat)
    (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ count_nonzero_body (a, n, ()) m
      (fun r m' => m' = m ∧ r.1.toNat ≤ n.toNat ∧ (bytes a bs ⋆ R) m') X := by
  sym =>
    fsteps_nogrp
    floop_inv
      (inv := fun (i, cnt, ()) mo => mo = m ∧ cnt.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat)
      (μ := fun (i, _, ()) _ => n.toNat - i.toNat)
    · fsteps
      tactic => exact ⟨rfl, Nat.le_refl _, Nat.zero_le _⟩
    · fsteps_nogrp
      fjoin_same (fun c' => c'.toNat ≤ i.toNat + 1)
      · fsteps
        · tactic => bv_omega
        · tactic => exact ⟨rfl, by bv_omega, by bv_omega⟩
      · fsteps_nogrp
        · tactic => bv_omega
        · tactic => omega
      · tactic => exact ⟨rfl, Nat.le_trans (by assumption) (by assumption), hm⟩

theorem count_nonzero_floop_inv_pure_tac (Γ : Env) (X : XPost) (a n : BitVec 64)
    (bs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs.length = n.toNat)
    (hm : (bytes a bs ⋆ R) m) :
    Func.wp Γ count_nonzero_body (a, n, ()) m
      (fun r m' => m' = m ∧ r.1.toNat ≤ n.toNat ∧ (bytes a bs ⋆ R) m') X := by
  unfold Func.wp count_nonzero_body
  floop_inv
    (inv := fun (i, cnt, ()) => cnt.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat)
    (μ := fun (i, _, ()) => n.toNat - i.toNat)
  · sym =>
      fsteps
      tactic => bv_omega
  · sym =>
      fsteps_nogrp
      fjoin_same (fun c' => c'.toNat ≤ i.toNat + 1)
      · fsteps
        · tactic => bv_omega
        · tactic => exact ⟨by bv_omega, by bv_omega⟩
      · fsteps_nogrp
        · tactic => bv_omega
        · tactic => omega
      · tactic => exact ⟨rfl, Nat.le_trans (by assumption) (by assumption), hm⟩

/-! ## 2. `fwhile_brk_state` (bundled state+heap invariants without `R` split) -/

private structure BrkSt where
  idx : BitVec 64
  outV : BitVec 64
  bs : List UInt8

private structure LpSt where
  idx : BitVec 64
  outV : BitVec 64
  bs : List UInt8

theorem scan_or_write_stop_fwhile_brk_state (Γ : Env) (X : XPost) (a out n v0 : BitVec 64)
    (bs0 : List UInt8) (R : Mem 64 → Prop) (m : Mem 64) (hlen : bs0.length = n.toNat)
    (hm : (bytes a bs0 ⋆ cell64 out v0 ⋆ R) m) :
    Func.wp Γ scan_or_write_stop_body (a, out, n, ()) m
      (fun r m' => r.1.toNat ≤ n.toNat ∧
        ∃ (ov : BitVec 64) (bs' : List UInt8),
          bs'.length = bs0.length ∧ (bytes a bs' ⋆ cell64 out ov ⋆ R) m') X := by
  sym =>
    fsteps_nogrp
    fwhile_brk_state
      (projB := fun b : BrkSt => b.idx)
      (invB := fun b mb => b.idx.toNat ≤ n.toNat ∧ b.bs.length = bs0.length ∧
        (bytes a b.bs ⋆ cell64 out b.outV ⋆ R) mb)
      (projL := fun s : LpSt => s.idx)
      (μ := fun s => n.toNat - s.idx.toNat)
      (invL := fun s ml => (bytes a s.bs ⋆ cell64 out s.outV ⋆ R) ml ∧
        s.idx.toNat ≤ n.toNat ∧ s.bs.length = bs0.length)
    · fsteps
      ftactic => refine ⟨by assumption, b.outV, b.bs, by assumption, ?_⟩
      fframe
    · fsteps_nogrp
      · fjump (st := BrkSt.mk s.idx s.idx s.bs)
        ftactic => refine ⟨by assumption, by assumption, ?_⟩
        fframe
      · ftactic => rename_i pk _ _ _
        fjump (st := LpSt.mk (s.idx + 1#64) s.outV pk)
        · tactic => bv_omega
        · ftactic => refine ⟨?_, by bv_omega, by omega⟩
          fframe
      · fjump (st := BrkSt.mk s.idx s.outV s.bs)
        ftactic => refine ⟨by assumption, by assumption, ?_⟩
        fframe
    · fsteps_nogrp
      fjump (st := LpSt.mk 0#64 v0 bs0)
      ftactic => exact ⟨hm, Nat.zero_le _, rfl⟩

/-! ## 3. Unconditional `fjoin_same`, `fjoin0_same`, `fjoin0!`, and auto-`fjump` -/

theorem clamp_diff_uncond_fjoin_same (Γ : Env) (X : XPost) (a b : BitVec 64) (m : Mem 64) :
    Func.wp Γ clamp_diff_body (a, b, ()) m (fun _ m' => m' = m) X := by
  sym =>
    fsteps_nogrp
    fjoin_same
    · fsteps
      tactic => rfl
    · fsteps_nogrp

private def nestedWrapperJoin0Fn (c1 c2 : Bool) (p : Val i64) : Expr Val Cont [] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun () => Expr.store (t := i64) (Arg.imm 7#64) (Arg.var p) (.ret ()))
      Blocks.nil)
    (fun (Jout, ()) =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun () => Expr.jump Jout ()) Blocks.nil)
        (fun (Jin, ()) =>
          Expr.jnz (Arg.var c1)
            (Expr.jnz (Arg.var c2)
              (Expr.store (t := i64) (Arg.imm 3#64) (Arg.var p) (Expr.jump Jin ()))
              (Expr.jump Jin ()))
            (Expr.jump Jin ())))

theorem auto_fjump_wrapper_join0_test (Γ : Env) (X : XPost) (c1 c2 : Bool)
    (p v0 : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64) (hm : (cell64 p v0 ⋆ R) m) :
    wp Γ (fun _ m' => (cell64 p 7#64 ⋆ R) m') X (nestedWrapperJoin0Fn c1 c2 p) m := by
  sym =>
    fjoin0 (fun (v : BitVec 64) m1 => (cell64 p v ⋆ R) m1)
    · fsteps
      fframe
    · -- `fjoin0!` auto-discharges the inner `Blocks.cons (fun () => Expr.jump Jout ())` body!
      fjoin0! (fun (v : BitVec 64) m2 => (cell64 p v ⋆ R) m2)
      fsteps_nogrp
      fjumps

private def stepTwoJumpFn (q : Val i64) (J : Cont [i64]) : Expr Val Cont [] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var q, Arg.imm 1#64, ())⟩ fun (q1, ()) =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var q1, Arg.imm 1#64, ())⟩ fun (q2, ()) =>
  Expr.jump J (Arg.var q2, ())

theorem fjump_nondefeq_arg_test (Γ : Env) (Q : Post []) (X : XPost) (q : BitVec 64)
    (m : Mem 64) (J : Cont [i64])
    (hJ : ∀ (st : BitVec 64 × Nat) m', st.2 = 5 → J (st.1, ()) m') :
    wp Γ Q X (stepTwoJumpFn q J) m := by
  unfold stepTwoJumpFn
  sym =>
    fsteps_nogrp
    fjump (st := (q + 2#64, 5))
    tactic => rfl

-- Verify strictly `<= std3` axioms on every test theorem:
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
    ``fill_bytes_floop_inv,
    ``fill_bytes_floop_inv_autoframe,
    ``count_nonzero_floop_inv_subst,
    ``count_nonzero_floop_inv_pure_tac,
    ``scan_or_write_stop_fwhile_brk_state,
    ``clamp_diff_uncond_fjoin_same,
    ``auto_fjump_wrapper_join0_test,
    ``fjump_nondefeq_arg_test
  ]
