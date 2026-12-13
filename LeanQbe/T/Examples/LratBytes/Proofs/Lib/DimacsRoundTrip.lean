/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Dimacs.RoundTrip
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Pure DIMACS Body Soundness & Encoder Round-Trip (`LratBytes.Proofs.Lib.DimacsRoundTrip`)

Proves `parseBodyPure_sound` and `parseDimacs_encodeDimacs` via `Dimacs.RoundTrip`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open Std Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open scoped LeanQbe.T.FC.Wnf

/-! ## 1. Pure soundness of `parseBodyPure` -/

private theorem parseClausePure_sound_aux {fuel mv poolRem : Nat} {acc : List (BitVec 64)}
    {bs : List UInt8} {clits : List (BitVec 64)} {poolRem' : Nat} {rest' : List UInt8}
    (hmv : mv < dimacsBound) (hacc : ∀ x ∈ acc, IsValidLit mv x)
    (hp : parseClausePure fuel mv poolRem acc bs = some (clits, poolRem', rest')) :
    parseClauseAux fuel mv (acc.map toLiteral) bs = some (toClause clits, rest') ∧
      (∀ x ∈ clits, IsValidLit mv x) := by
  induction fuel generalizing poolRem acc bs with
  | zero => nomatch hp
  | succ fuel ih =>
    cases hsw : skipWsComments bs with
    | nil => rw [parseClausePure_succ_eq, hsw] at hp; nomatch hp
    | cons b rest =>
      by_cases hb45 : b = 45
      · subst hb45; rw [parseClausePure_succ_45 hsw] at hp
        split at hp; · nomatch hp
        rcases hpn : parseNat rest with _ | ⟨v, rest1⟩ <;> rw [hpn] at hp; · nomatch hp
        dsimp only at hp; split at hp; · nomatch hp
        rename_i hnv
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnv
        have hv1 : 1 ≤ v := by wnf_omega
        have hvm : v ≤ mv := by wnf_omega
        have hval : IsValidLit mv (-BitVec.ofNat 64 v) :=
          isValidLit_neg (isValidLit_ofNat hv1 hvm hmv)
        obtain ⟨haux, hclits⟩ := ih (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx; exact hval; exact hacc x hx) hp
        rw [parseClauseAux_succ_45 hsw, hpn]
        simp only [show (1 ≤ v && v ≤ mv) = true by simp [hv1, hvm], ↓reduceIte]
        rw [List.map_cons, toLiteral_neg_ofNat hv1 hvm hmv] at haux; exact ⟨haux, hclits⟩
      · rw [parseClausePure_succ_pos hsw hb45] at hp
        split at hp; · nomatch hp
        rcases hpn : parseNat (b :: rest) with _ | ⟨v, rest1⟩ <;> rw [hpn] at hp; · nomatch hp
        dsimp only at hp
        by_cases hv0 : v = 0
        · subst hv0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hp
          obtain ⟨rfl, _, rfl⟩ := hp
          refine ⟨?_, fun x hx => hacc x (List.mem_reverse.mp hx)⟩
          rw [parseClauseAux_succ_pos hsw hb45, hpn, ← List.map_reverse]; rfl
        · simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hp
          split at hp; · nomatch hp
          have hv1 : 1 ≤ v := by wnf_omega
          have hvm : v ≤ mv := by wnf_omega
          have hval : IsValidLit mv (BitVec.ofNat 64 v) := isValidLit_ofNat hv1 hvm hmv
          obtain ⟨haux, hclits⟩ := ih (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx; exact hval; exact hacc x hx) hp
          rw [parseClauseAux_succ_pos hsw hb45, hpn]
          cases v with
          | zero => exact absurd rfl hv0
          | succ k =>
            simp only [show (1 ≤ k + 1 && k + 1 ≤ mv) = true by simp [hv1, hvm], ↓reduceIte]
            rw [List.map_cons, toLiteral_ofNat hv1 (by wnf_omega)] at haux; exact ⟨haux, hclits⟩

private theorem parseBodyPure_sound_aux {mv k poolRem poolRem' : Nat}
    {revClauses clauses : List (List (BitVec 64))} {bs : List UInt8}
    (hmv : mv < dimacsBound) (hrev : ∀ cl ∈ revClauses, ∀ x ∈ cl, IsValidLit mv x)
    (hbody : parseBodyPure mv k poolRem revClauses bs = some (clauses, poolRem')) :
    (∀ cnf0 : CNF Nat,
      parseClauses mv k (revClauses.reverse.foldl (fun c lits => c.add (toClause lits)) cnf0) bs =
        some (clauses.foldl (fun c lits => c.add (toClause lits)) cnf0)) ∧
    clauses.length = revClauses.length + k ∧
    (∀ cl ∈ clauses, ∀ x ∈ cl, IsValidLit mv x) := by
  induction k generalizing poolRem revClauses bs with
  | zero =>
    rw [parseBodyPure] at hbody
    cases hsw : (skipWsComments bs).isEmpty <;> rw [hsw] at hbody
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbody; cases hbody
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbody; obtain ⟨rfl, _⟩ := hbody
      exact ⟨fun cnf0 => by rw [Dimacs.parseClauses_zero, hsw]; rfl,
        by simp, fun cl hcl => hrev cl (List.mem_reverse.mp hcl)⟩
  | succ k ih =>
    rcases hcl : parseClausePure (bs.length + 1) mv poolRem [] bs with _ | ⟨clits, poolRem1, bs'⟩
    · rw [parseBodyPure, hcl] at hbody; cases hbody
    · rw [parseBodyPure, hcl] at hbody; dsimp only [bind, Option.bind] at hbody
      obtain ⟨hcl_aux, hcl_val⟩ := parseClausePure_sound_aux hmv (by simp) hcl
      have hparse_cl : parseClause mv bs = some (toClause clits, bs') := hcl_aux
      obtain ⟨hcnf_eq, hlen, hval_all⟩ := ih (fun cl hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem; exact hcl_val; exact hrev cl hmem) hbody
      refine ⟨fun cnf0 => ?_, by simp only [hlen, List.length_cons]; wnf_omega, hval_all⟩
      rw [Dimacs.parseClauses_succ, hparse_cl]; dsimp only [Option.bind]
      simpa only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        hcnf_eq cnf0

public theorem parseBodyPure_sound {cnfBytes bodyRest : List UInt8} {mv nc poolInts poolRem' : Nat}
    {clauses : List (List (BitVec 64))} (hhdr : parseHeader cnfBytes = some (mv, nc, bodyRest))
    (hmv : mv < dimacsBound)
    (hbody : parseBodyPure mv nc poolInts [] bodyRest = some (clauses, poolRem')) :
    parseDimacs cnfBytes =
      some (clauses.foldl (fun c lits => c.add (toClause lits)) CNF.empty) ∧
    clauses.length = nc ∧ (∀ cl ∈ clauses, ∀ x ∈ cl, IsValidLit mv x) := by
  obtain ⟨hclauses, hlen, hval⟩ := parseBodyPure_sound_aux hmv (by simp) hbody
  exact ⟨by unfold parseDimacs; rw [hhdr]; exact hclauses CNF.empty, by simpa using hlen, hval⟩

/-! ## 2. DIMACS encoder round-trip (`parseDimacs_encodeDimacs`) -/

/-- Exact round-trip: `parseDimacs (encodeDimacs cnf) = some cnf` for every `ValidDimacsCnf cnf`. -/
public theorem parseDimacs_encodeDimacs {cnf : CNF Nat} (h : ValidDimacsCnf cnf) :
    parseDimacs (encodeDimacs cnf) = some cnf :=
  Dimacs.parseDimacs_encodeDimacs h

end LeanQbe.T.Examples.LratBytes
