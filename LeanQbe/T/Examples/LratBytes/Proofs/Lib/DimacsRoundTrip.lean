/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan

/-!
# Pure DIMACS Body Soundness & Encoder Round-Trip (`LratBytes.Proofs.Lib.DimacsRoundTrip`)

Proves `parseBodyPure_sound` and `parseDimacs_encodeDimacs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open Std Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open Kraken.Bedrock2.Test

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
        dsimp at hp; split at hp; · nomatch hp
        rename_i hnv
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnv
        have hv1 : 1 ≤ v := by omega
        have hvm : v ≤ mv := by omega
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
        dsimp at hp
        by_cases hv0 : v = 0
        · subst hv0; simp at hp; obtain ⟨rfl, _, rfl⟩ := hp
          refine ⟨?_, fun x hx => hacc x (List.mem_reverse.mp hx)⟩
          rw [parseClauseAux_succ_pos hsw hb45, hpn, ← List.map_reverse]; rfl
        · simp only [beq_eq_false_iff_ne.mpr hv0, Bool.false_eq_true, ↓reduceIte] at hp
          split at hp; · nomatch hp
          have hv1 : 1 ≤ v := by omega
          have hvm : v ≤ mv := by omega
          have hval : IsValidLit mv (BitVec.ofNat 64 v) := isValidLit_ofNat hv1 hvm hmv
          obtain ⟨haux, hclits⟩ := ih (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx; exact hval; exact hacc x hx) hp
          rw [parseClauseAux_succ_pos hsw hb45, hpn]
          cases v with
          | zero => exact absurd rfl hv0
          | succ k =>
            simp only [show (1 ≤ k + 1 && k + 1 ≤ mv) = true by simp [hv1, hvm], ↓reduceIte]
            rw [List.map_cons, toLiteral_ofNat hv1 (by omega)] at haux; exact ⟨haux, hclits⟩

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
      exact ⟨fun cnf0 => by rw [parseClauses]; simp only [hsw, ↓reduceIte],
        by simp, fun cl hcl => hrev cl (List.mem_reverse.mp hcl)⟩
  | succ k ih =>
    rcases hcl : parseClausePure (bs.length + 1) mv poolRem [] bs with _ | ⟨clits, poolRem1, bs'⟩
    · rw [parseBodyPure, hcl] at hbody; cases hbody
    · rw [parseBodyPure, hcl] at hbody; dsimp at hbody
      obtain ⟨hcl_aux, hcl_val⟩ := parseClausePure_sound_aux hmv (by simp) hcl
      have hparse_cl : parseClause mv bs = some (toClause clits, bs') := hcl_aux
      obtain ⟨hcnf_eq, hlen, hval_all⟩ := ih (fun cl hmem => by
        rcases List.mem_cons.mp hmem with rfl | hmem; exact hcl_val; exact hrev cl hmem) hbody
      refine ⟨fun cnf0 => ?_, by simp [hlen]; omega, hval_all⟩
      rw [parseClauses, hparse_cl]; grind

public theorem parseBodyPure_sound {cnfBytes bodyRest : List UInt8} {mv nc poolInts poolRem' : Nat}
    {clauses : List (List (BitVec 64))} (hhdr : parseHeader cnfBytes = some (mv, nc, bodyRest))
    (hmv : mv < dimacsBound)
    (hbody : parseBodyPure mv nc poolInts [] bodyRest = some (clauses, poolRem')) :
    parseDimacs cnfBytes =
      some (clauses.foldl (fun c lits => c.add (toClause lits)) CNF.empty) ∧
    clauses.length = nc ∧ (∀ cl ∈ clauses, ∀ x ∈ cl, IsValidLit mv x) := by
  obtain ⟨hclauses, hlen, hval⟩ := parseBodyPure_sound_aux hmv (by simp) hbody
  exact ⟨by unfold parseDimacs; grind, by simpa using hlen, hval⟩

/-! ## 2. DIMACS encoder round-trip (`parseDimacs_encodeDimacs`) -/

private theorem natToBytesAux_succ (fuel n : Nat) (acc : List UInt8) :
    natToBytesAux (fuel + 1) n acc =
      if n < 10 then (48 + n % 10).toUInt8 :: acc
      else natToBytesAux fuel (n / 10) ((48 + n % 10).toUInt8 :: acc) := rfl

private theorem natToBytesAux_acc (fuel n : Nat) (acc : List UInt8) :
    natToBytesAux fuel n acc = natToBytesAux fuel n [] ++ acc := by
  induction fuel generalizing n acc with
  | zero => simp [natToBytesAux]
  | succ fuel ih =>
    rw [natToBytesAux_succ, natToBytesAux_succ]
    by_cases h : n < 10 <;> simp only [h, ↓reduceIte] <;> grind

private theorem natToBytesAux_fuel_irrel {f1 f2 n : Nat} (acc : List UInt8)
    (h1 : n < f1) (h2 : n < f2) : natToBytesAux f1 n acc = natToBytesAux f2 n acc := by
  induction f1 generalizing f2 n acc with
  | zero => omega
  | succ fuel1 ih =>
    cases f2 with
    | zero => omega
    | succ fuel2 =>
      rw [natToBytesAux_succ, natToBytesAux_succ]
      by_cases h : n < 10
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact ih _ (by omega) (by omega)

private theorem natToBytes_lt_10 {n : Nat} (h : n < 10) : natToBytes n = [(48 + n).toUInt8] := by
  unfold natToBytes; rw [natToBytesAux_succ]; simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h]

private theorem natToBytes_ge_10 {n : Nat} (h : 10 ≤ n) :
    natToBytes n = natToBytes (n / 10) ++ [(48 + n % 10).toUInt8] := by
  unfold natToBytes; conv => lhs; rw [natToBytesAux_succ]
  simp only [show ¬ n < 10 by omega, ↓reduceIte]
  rw [natToBytesAux_acc, natToBytesAux_fuel_irrel (f2 := n / 10 + 1) [] (by omega) (by omega)]

private theorem digit_toNat {d : Nat} (hd : d < 10) : ((48 + d).toUInt8).toNat = 48 + d := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : 48 + d < 256)]

private theorem isDimacsDigit_digit {d : Nat} (hd : d < 10) :
    isDimacsDigit ((48 + d).toUInt8) = true := by unfold isDimacsDigit; grind

private theorem isDimacsWs_of_digit {b : UInt8} (hd : isDimacsDigit b = true) :
    isDimacsWs b = false := by have := digit_bounds hd; unfold isDimacsWs; grind

private theorem isDimacsDigit_of_ws {b : UInt8} (hw : isDimacsWs b = true) :
    isDimacsDigit b = false := by
  cases hd : isDimacsDigit b
  · rfl
  · simp [isDimacsWs_of_digit hd] at hw

private theorem ne_99_of_digit {b : UInt8} (hd : isDimacsDigit b = true) : (b == 99) = false := by
  have := digit_bounds hd; grind
private theorem ne_45_of_digit {b : UInt8} (hd : isDimacsDigit b = true) : b ≠ 45 := by
  have := digit_bounds hd; grind

private theorem natToBytes_digits (n : Nat) :
    natToBytes n ≠ [] ∧ ∀ b ∈ natToBytes n, isDimacsDigit b = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [natToBytes_lt_10 h]
      exact ⟨by simp, fun b hb => by rw [List.mem_singleton.mp hb]; exact isDimacsDigit_digit h⟩
    · rw [natToBytes_ge_10 (by omega)]; obtain ⟨_, hdig⟩ := ih (n / 10) (by omega)
      refine ⟨by simp, fun b hb => ?_⟩
      rcases List.mem_append.mp hb with hb | hb
      · exact hdig b hb
      · rw [List.mem_singleton.mp hb]; exact isDimacsDigit_digit (by omega)

private theorem skipWs_natToBytes_append (n : Nat) (tail : List UInt8) :
    skipWs (natToBytes n ++ tail) = natToBytes n ++ tail := by
  obtain ⟨hne, hdig⟩ := natToBytes_digits n
  rcases h : natToBytes n with _ | ⟨b, bs⟩
  · exact absurd h hne
  · rw [List.cons_append, skipWs, isDimacsWs_of_digit (hdig b (by simp [h]))]; rfl

private theorem skipWsComments_natToBytes_append (n : Nat) (tail : List UInt8) :
    skipWsComments (natToBytes n ++ tail) = natToBytes n ++ tail := by
  obtain ⟨hne, hdig⟩ := natToBytes_digits n
  rcases h : natToBytes n with _ | ⟨b, bs⟩
  · exact absurd h hne
  · have hb := hdig b (by simp [h])
    rw [List.cons_append, skipWsComments, skipWsCommentsAux_false_cons,
      isDimacsWs_of_digit hb, ne_99_of_digit hb]
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem parseNat_natToBytes_append {n : Nat} (hn : n < dimacsBound) (tail : List UInt8) :
    parseNat (natToBytes n ++ tail) = parseDigitsAux n tail := by
  induction n using Nat.strongRecOn generalizing tail with
  | ind n ih =>
    by_cases h : n < 10
    · rw [natToBytes_lt_10 h, List.singleton_append, parseNat]
      simp only [isDimacsDigit_digit h, ↓reduceIte, digit_toNat h]; grind
    · rw [natToBytes_ge_10 (by omega), List.append_assoc, List.singleton_append,
        ih (n / 10) (by omega) (by omega)]
      have hd : n % 10 < 10 := by omega
      rw [parseDigitsAux]; simp only [isDimacsDigit_digit hd, ↓reduceIte, digit_toNat hd]; grind

private theorem parseNat_natToBytes_ws {n : Nat} {w : UInt8} {rest : List UInt8}
    (hn : n < dimacsBound) (hw : isDimacsWs w = true) :
    parseNat (natToBytes n ++ w :: rest) = some (n, w :: rest) := by
  rw [parseNat_natToBytes_append hn, parseDigitsAux]; simp [isDimacsDigit_of_ws hw, hw]

private theorem parseHeader_encodeDimacs {cnf : CNF Nat}
    (hmv : cnfMaxVar cnf < dimacsBound) (hnc : cnf.clauses.size < dimacsBound) :
    parseHeader (encodeDimacs cnf) =
      some (cnfMaxVar cnf, cnf.clauses.size,
        10 :: cnf.clauses.toList.flatMap encodeDimacsClause) := by
  unfold encodeDimacs parseHeader; simp only [List.append_assoc, List.cons_append, List.nil_append]
  let body := cnf.clauses.toList.flatMap encodeDimacsClause
  let tail := natToBytes (cnfMaxVar cnf) ++ 32 :: (natToBytes cnf.clauses.size ++ 10 :: body)
  have hws2 : skipWs1 (32 :: tail) = some tail := by
    simp [tail, skipWs1, show isDimacsWs 32 = true by decide, skipWs_natToBytes_append]
  have hp1 := parseNat_natToBytes_ws (rest := natToBytes cnf.clauses.size ++ 10 :: body)
    hmv (by decide : isDimacsWs 32 = true)
  have hws3 : skipWs1 (32 :: (natToBytes cnf.clauses.size ++ 10 :: body)) =
      some (natToBytes cnf.clauses.size ++ 10 :: body) := by
    simp [skipWs1, show isDimacsWs 32 = true by decide, skipWs_natToBytes_append]
  have hp2 := parseNat_natToBytes_ws (rest := body) hnc (by decide : isDimacsWs 10 = true)
  have hsw0 : skipWsComments (112 :: 32 :: 99 :: 110 :: 102 :: 32 :: tail) =
      112 :: 32 :: 99 :: 110 :: 102 :: 32 :: tail := rfl
  have hws1 : skipWs1 (32 :: 99 :: 110 :: 102 :: 32 :: tail) =
      some (99 :: 110 :: 102 :: 32 :: tail) := rfl
  dsimp only [tail] at hsw0 hws1 hws2
  simp [hsw0, hws1, hws2, hp1, hws3, hp2, body]

private theorem foldl_mono_ge {α : Type} (f : Nat → α → Nat) (hf : ∀ m x, m ≤ f m x)
    (xs : List α) (m0 : Nat) : m0 ≤ xs.foldl f m0 := by
  induction xs generalizing m0 with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (hf m0 x) (ih _)

private theorem mem_le_foldl_lit_max {ls : List (Literal Nat)} {l : Literal Nat} (m0 : Nat)
    (hl : l ∈ ls) : l.1 ≤ ls.foldl (fun m' x => Nat.max m' x.1) m0 := by
  induction ls generalizing m0 with
  | nil => nomatch hl
  | cons x ls ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Nat.le_trans (Nat.le_max_right m0 l.1)
        (foldl_mono_ge _ (fun _ _ => Nat.le_max_left _ _) ls _)
    · exact ih _ hl

private theorem mem_le_cnfMaxVar {cnf : CNF Nat} {cl : CNF.Clause Nat} {l : Literal Nat}
    (hcl : cl ∈ cnf.clauses.toList) (hl : l ∈ cl.literals) : l.1 ≤ cnfMaxVar cnf := by
  unfold cnfMaxVar; rw [← Array.foldl_toList]
  suffices ∀ (cls : List (CNF.Clause Nat)) (m0 : Nat), cl ∈ cls →
      l.1 ≤ cls.foldl (fun m c => c.literals.foldl (fun m' x => Nat.max m' x.1) m) m0 from
    this cnf.clauses.toList 0 hcl
  intro cls; induction cls with
  | nil => intro _ h; nomatch h
  | cons c cls ih =>
    intro m0 h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (mem_le_foldl_lit_max m0 hl)
        (foldl_mono_ge _ (fun m c' => foldl_mono_ge _ (fun _ _ => Nat.le_max_left _ _)
          c'.literals m) cls _)
    · exact ih _ h

private theorem parseClauseAux_ws_cons {fuel mv : Nat} {acc : List (Literal Nat)}
    {w : UInt8} {bs : List UInt8} (hw : isDimacsWs w = true) :
    parseClauseAux fuel mv acc (w :: bs) = parseClauseAux fuel mv acc bs := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have hsw : skipWsComments (w :: bs) = skipWsComments bs := by
      rw [skipWsComments, skipWsCommentsAux_false_cons, hw]; simp only [↓reduceIte]; rfl
    rw [parseClauseAux_succ_eq, hsw, ← parseClauseAux_succ_eq]

private theorem parseClause_ws_cons {mv : Nat} {w : UInt8} {bs : List UInt8}
    (hw : isDimacsWs w = true) : parseClause mv (w :: bs) = parseClause mv bs := by
  unfold parseClause; rw [parseClauseAux_ws_cons hw]
  exact parseClauseAux_fuel_irrel (by simp; omega) (by omega)

private theorem encodeDimacsLit_length_ge_2 (l : Literal Nat) : 2 ≤ (encodeDimacsLit l).length := by
  unfold encodeDimacsLit; obtain ⟨hne, _⟩ := natToBytes_digits l.1
  have hpos : 1 ≤ (natToBytes l.1).length := by grind
  cases l.2 <;> simp <;> omega

private theorem parseClauseAux_encodeLits {ls : List (Literal Nat)} {fuel mv : Nat}
    {acc : List (Literal Nat)} {rest : List UInt8}
    (hmv : mv < dimacsBound) (hls : ∀ l ∈ ls, 1 ≤ l.1 ∧ l.1 ≤ mv)
    (hfuel : (ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)).length < fuel) :
    parseClauseAux fuel mv acc (ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)) =
      some (CNF.Clause.ofLiterals (acc.reverse ++ ls), 10 :: rest) := by
  induction ls generalizing fuel acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.append_nil]
      rw [parseClauseAux_succ_pos (h := rfl) (by decide)]; rfl
  | cons l ls ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨v, pol⟩ := l; obtain ⟨hv1, hvm⟩ := hls (v, pol) (by simp)
      have hv_lt : v < dimacsBound := Nat.lt_of_le_of_lt hvm hmv
      have hls' : ∀ x ∈ ls, 1 ≤ x.1 ∧ x.1 ≤ mv := fun x hx => hls x (by simp [hx])
      let tail := ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)
      have hlen_lit := encodeDimacsLit_length_ge_2 (v, pol)
      have hfuel' : tail.length < fuel := by grind
      simp only [List.flatMap_cons, List.append_assoc]
      change parseClauseAux (fuel + 1) mv acc (encodeDimacsLit (v, pol) ++ tail) = _
      have hcond : (1 ≤ v && v ≤ mv) = true := by simp [hv1, hvm]
      have hpn := parseNat_natToBytes_ws (rest := tail) hv_lt (by decide : isDimacsWs 32 = true)
      cases pol with
      | false =>
        rw [show encodeDimacsLit (v, false) ++ tail = 45 :: (natToBytes v ++ 32 :: tail) by
            simp [encodeDimacsLit], parseClauseAux_succ_45 rfl, hpn]
        simp only [hcond, ↓reduceIte]
        rw [parseClauseAux_ws_cons (by decide : isDimacsWs 32 = true), ih hls' hfuel']
        simp [List.reverse_cons]
      | true =>
        rw [show encodeDimacsLit (v, true) ++ tail = natToBytes v ++ 32 :: tail by
          simp [encodeDimacsLit]]
        have hsw := skipWsComments_natToBytes_append v (32 :: tail)
        obtain ⟨hne, hdig⟩ := natToBytes_digits v
        rcases hnb : natToBytes v with _ | ⟨b, bs_v⟩
        · exact absurd hnb hne
        · have hb_ne45 : b ≠ 45 := ne_45_of_digit (hdig b (by simp [hnb]))
          rw [hnb, List.cons_append] at hsw hpn
          rw [List.cons_append, parseClauseAux_succ_pos hsw hb_ne45, hpn]
          cases v with
          | zero => omega
          | succ k =>
            simp only [hcond, ↓reduceIte]
            rw [parseClauseAux_ws_cons (by decide : isDimacsWs 32 = true), ih hls' hfuel']
            simp [List.reverse_cons]

private theorem parseClause_encodeDimacsClause {mv : Nat} {cl : CNF.Clause Nat} {rest : List UInt8}
    (hmv : mv < dimacsBound) (hcl : ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv) :
    parseClause mv (encodeDimacsClause cl ++ rest) = some (cl, 10 :: rest) := by
  unfold parseClause encodeDimacsClause
  rw [List.append_assoc, parseClauseAux_encodeLits hmv hcl (by omega)]; simp

private theorem parseClauses_encodeDimacsClauses {mv : Nat} {cls : List (CNF.Clause Nat)}
    (accCnf : CNF Nat) (hmv : mv < dimacsBound)
    (hcls : ∀ cl ∈ cls, ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv) :
    parseClauses mv cls.length accCnf (10 :: cls.flatMap encodeDimacsClause) =
      some (cls.foldl CNF.add accCnf) := by
  induction cls generalizing accCnf with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil, List.foldl_nil]
    rw [parseClauses]; simp [show skipWsComments [10] = [] from rfl]
  | cons cl cls ih =>
    simp only [List.length_cons, List.flatMap_cons]
    have hpc : parseClause mv (10 :: (encodeDimacsClause cl ++ cls.flatMap encodeDimacsClause)) =
        some (cl, 10 :: cls.flatMap encodeDimacsClause) := by
      rw [parseClause_ws_cons (by decide : isDimacsWs 10 = true)]
      exact parseClause_encodeDimacsClause hmv (fun l hl => hcls cl (by simp) l hl)
    rw [parseClauses, hpc]; grind

private theorem foldl_add_clauses_toList (cls : List (CNF.Clause Nat)) (init : CNF Nat) :
    (cls.foldl CNF.add init).clauses.toList = init.clauses.toList ++ cls := by
  induction cls generalizing init with | nil => simp | cons cl cls ih => simp [CNF.add, ih]

public theorem parseDimacs_encodeDimacs {cnf : CNF Nat} (h : ValidDimacsCnf cnf) :
    parseDimacs (encodeDimacs cnf) = some cnf := by
  obtain ⟨hmv, hnc, hpos⟩ := h; unfold parseDimacs
  rw [parseHeader_encodeDimacs hmv hnc]; dsimp
  rw [show cnf.clauses.size = cnf.clauses.toList.length by simp,
    parseClauses_encodeDimacsClauses CNF.empty hmv
      (fun cl hcl l hl => ⟨hpos cl hcl l hl, mem_le_cnfMaxVar hcl hl⟩)]
  congr 1; rcases cnf with ⟨arr⟩
  rcases hfold : arr.toList.foldl CNF.add CNF.empty with ⟨cs⟩
  have hlist := foldl_add_clauses_toList arr.toList CNF.empty
  rw [hfold] at hlist; simp [CNF.empty] at hlist; exact congrArg CNF.mk hlist

end LeanQbe.T.Examples.LratBytes
