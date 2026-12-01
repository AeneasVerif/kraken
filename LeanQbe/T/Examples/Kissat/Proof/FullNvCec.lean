/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.FullNv
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
import LeanQbe.T.Examples.Kissat.Proof.Spec.SatNv1

/-!
# CEC v2 DIMACS Compatibility & Non-Vacuity Witnesses for Kissat (`Proof.FullNvCec`)

Bridges Kissat's `Spec.Solver.UnitUnsatForced` (`solveBytesSpec`) to the exact ASCII DIMACS byte
format emitted by CEC v2's `cec_write_cone_dimacs` (`"p cnf <nv> <nc>\n"` + 0-based local literal
encoding `loc/2 + 1` with `-` iff `loc % 2 = 1`, zero `Bitblast` imports, `<= std3`, `0 unsafe`):

1. `cec_unit_dimacs_satisfies_unitUnsatForced`: any `cec`-formatted DIMACS stream beginning with
   a complementary unit pair `[l]`, `[l ^^^ 1]` and valid tail satisfies `UnitUnsatForced`
   (forcing `r = 20#64` under `solveBytesSpec`).
2. `kissat_cec_unit_dimacs_nv`: concrete `8,192 B` `Mem 64` non-vacuity witness on
   `cecDimacsHeader 1 2 ++ cecEncodeUnit 0 ++ cecEncodeUnit 1` against `Proof.Full.full_moduleOk`.
3. `cec_cone_dimacs_2gate_unsat` & `cec_cone_dimacs_2gate_not_unitUnsatForced`: analyzes the
   exact 4-var, 7-clause DIMACS emitted by `cec_write_cone_dimacs` for the minimal 2-PI, 2-gate
   miter (`g3 = and(2, 4)`, `g4 = and(3, 6)`, `outs = [(8, 0)]`, `hintsBs = []`). Proves the
   parsed CNF is `Unsat`, AND proves `¬ UnitUnsatTrace` / `¬ UnitUnsatForced` because `n_cone = 2`
   places 6 Tseitin 2/3-literal clauses ahead of the unit target clause `2 0` (so CEC `M2d`/`M2e`
   requires level-0 BCP `Search` completeness to prove `ret = 20` on Kissat for multi-gate cones,
   whereas Kitten enters `kitten_solve` with `incons = 0` and requires `kitten_propagate` BCP).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.FullNvCec

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proof
open LeanQbe.T.Examples.Kissat.Proof.Full

public section

/-! ## 1. Pure CEC-Format ASCII DIMACS Byte Encoder -/

/-- Pure decimal ASCII encoding matching `Bitblast.Ref.Tseitin.natToBytes`. -/
@[expose] def cecNatBytesAux : Nat → Nat → List UInt8
  | 0, n => [(48 + n % 10).toUInt8]
  | fuel + 1, n =>
    if n < 10 then [(48 + n).toUInt8]
    else cecNatBytesAux fuel (n / 10) ++ [(48 + n % 10).toUInt8]

/-- Decimal ASCII representation of `n : Nat` (nonzero length, all bytes `'0'..'9'`). -/
@[expose] def cecNatBytes (n : Nat) : List UInt8 :=
  cecNatBytesAux n n

/-- Exact header emitted by `bv_write_dimacs_hdr(buf, nv, nc)`: `"p cnf <nv> <nc>\n"`. -/
@[expose] def cecDimacsHeader (nv nc : Nat) : List UInt8 :=
  [112, 32, 99, 110, 102, 32] ++ cecNatBytes nv ++ [32] ++ cecNatBytes nc ++ [10]

/-- Exact 0-based local literal encoding emitted by `bv_write_lit(p, loc)`. -/
@[expose] def cecEncodeLit (loc : Nat) : List UInt8 :=
  if loc % 2 == 0 then cecNatBytes (loc / 2 + 1) ++ [32]
  else [45] ++ cecNatBytes (loc / 2 + 1) ++ [32]

/-- Exact clause encoding emitted by `bv_write_lit` + `bv_write_clause_end`. -/
@[expose] def cecEncodeClause (locs : List Nat) : List UInt8 :=
  locs.flatMap cecEncodeLit ++ [48, 10]

/-- Exact 1-literal unit clause emitted by `bv_write_clause_end(bv_write_lit(p, loc))`. -/
@[expose] def cecEncodeUnit (loc : Nat) : List UInt8 :=
  cecEncodeLit loc ++ [48, 10]

private theorem cecNatBytesAux_eq_of_le : ∀ {f1 f2 n : Nat},
    n ≤ f1 → n ≤ f2 → cecNatBytesAux f1 n = cecNatBytesAux f2 n
  | 0, f2, n, hn1, _ => by
    have h0 : n = 0 := by omega
    subst h0
    induction f2 with
    | zero => simp [cecNatBytesAux]
    | succ _ _ => simp [cecNatBytesAux]
  | f1 + 1, 0, n, _, hn2 => by
    have h0 : n = 0 := by omega
    subst h0
    simp [cecNatBytesAux]
  | f1 + 1, f2 + 1, n, hn1, hn2 => by
    unfold cecNatBytesAux
    by_cases h10 : n < 10
    · simp [h10]
    · simp only [h10, ↓reduceIte]
      have hdiv : n / 10 ≤ f1 ∧ n / 10 ≤ f2 := by omega
      rw [cecNatBytesAux_eq_of_le hdiv.1 hdiv.2]

private theorem cecNatBytes_lt10 {n : Nat} (h : n < 10) :
    cecNatBytes n = [(48 + n).toUInt8] := by
  cases n with
  | zero => rfl
  | succ k => simp [cecNatBytes, cecNatBytesAux, h]

private theorem cecNatBytes_ge10 {n : Nat} (h : 10 ≤ n) :
    cecNatBytes n = cecNatBytes (n / 10) ++ [(48 + n % 10).toUInt8] := by
  cases n with
  | zero => omega
  | succ k =>
    have hnk : ¬ (k + 1 < 10) := by omega
    have hstep : cecNatBytesAux (k + 1) (k + 1) =
        cecNatBytesAux k ((k + 1) / 10) ++ [(48 + (k + 1) % 10).toUInt8] := by
      simp [cecNatBytesAux, hnk]
    unfold cecNatBytes
    rw [hstep, cecNatBytesAux_eq_of_le (by omega) (Nat.le_refl _)]

private theorem isDimacsDigit_iff_toNat (b : UInt8) :
    isDimacsDigit b = true ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  unfold isDimacsDigit
  simp only [Bool.and_eq_true, UInt8.le_iff_toNat_le, decide_eq_true_eq]
  rfl

private theorem isDimacsWs_iff_toNat (b : UInt8) :
    isDimacsWs b = true ↔ b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13) := by
  unfold isDimacsWs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, UInt8.le_iff_toNat_le,
    decide_eq_true_eq]
  constructor
  · rintro (rfl | h)
    · left; rfl
    · right; exact h
  · rintro (h | h)
    · left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
    · right; exact h

private theorem cecNatBytes_digits (n : Nat) :
    cecNatBytes n ≠ [] ∧ ∀ b ∈ cecNatBytes n, isDimacsDigit b = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h10 : n < 10
    · rw [cecNatBytes_lt10 h10]
      refine ⟨by simp, fun b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have hbd : 48 + n < 256 := by omega
      rw [isDimacsDigit_iff_toNat]
      simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hbd]
      omega
    · have hn10 : 10 ≤ n := Nat.le_of_not_lt h10
      rw [cecNatBytes_ge10 hn10]
      obtain ⟨_, ihd⟩ := ih (n / 10) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨by simp, fun b hb => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact ihd b hb
      · have hbd : 48 + n % 10 < 256 := by omega
        rw [isDimacsDigit_iff_toNat]
        simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hbd]
        omega

private theorem cecNatBytes_len_pos (n : Nat) : 1 ≤ (cecNatBytes n).length := by
  have ⟨hne, _⟩ := cecNatBytes_digits n
  cases h : cecNatBytes n with
  | nil => exact absurd h hne
  | cons _ _ => simp

private theorem isDimacsWs_false_of_digit {b : UInt8} (hd : isDimacsDigit b = true) :
    isDimacsWs b = false := by
  rw [isDimacsDigit_iff_toNat] at hd
  rw [Bool.eq_false_iff, ne_eq, isDimacsWs_iff_toNat]
  omega

private theorem isDimacsDigit_false_of_ws {b : UInt8} (hw : isDimacsWs b = true) :
    isDimacsDigit b = false := by
  rw [isDimacsWs_iff_toNat] at hw
  rw [Bool.eq_false_iff, ne_eq, isDimacsDigit_iff_toNat]
  omega

private theorem skipWs_cecNatBytes (n : Nat) (rest : List UInt8) :
    skipWs (cecNatBytes n ++ rest) = cecNatBytes n ++ rest := by
  obtain ⟨hne, hdig⟩ := cecNatBytes_digits n
  rcases hnb : cecNatBytes n with _ | ⟨b, bs⟩
  · exact absurd hnb hne
  · have hws : isDimacsWs b = false := isDimacsWs_false_of_digit (hdig b (by simp [hnb]))
    simp [skipWs, hws]

private theorem skipWsComments_cecNatBytes (n : Nat) (rest : List UInt8) :
    skipWsComments (cecNatBytes n ++ rest) = cecNatBytes n ++ rest := by
  obtain ⟨hne, hdig⟩ := cecNatBytes_digits n
  rcases hnb : cecNatBytes n with _ | ⟨b, bs⟩
  · exact absurd hnb hne
  · have hd := hdig b (by simp [hnb])
    have hws := isDimacsWs_false_of_digit hd
    have hne99 : (b == 99) = false := by
      rw [isDimacsDigit_iff_toNat] at hd
      rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hd
    simp [skipWsComments, skipWsCommentsAux, hws, hne99]

private theorem parseDigitsAux_cecNatBytes (n acc : Nat) (tail : List UInt8)
    (hbd : acc * 10 ^ (cecNatBytes n).length + n < dimacsBound) :
    parseDigitsAux acc (cecNatBytes n ++ tail) =
      parseDigitsAux (acc * 10 ^ (cecNatBytes n).length + n) tail := by
  induction n using Nat.strongRecOn generalizing acc tail with
  | ind n ih =>
    by_cases h10 : n < 10
    · rw [cecNatBytes_lt10 h10, List.singleton_append]
      have hlt256 : 48 + n < 256 := by omega
      have hd : isDimacsDigit (48 + n).toUInt8 = true := by
        rw [isDimacsDigit_iff_toNat]
        simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256]; omega
      have hto : (48 + n).toUInt8.toNat - 48 = n := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256]
      have hlen1 : (cecNatBytes n).length = 1 := by
        rw [cecNatBytes_lt10 h10, List.length_singleton]
      have hbd1 : acc * 10 + n < dimacsBound := by
        rw [hlen1, Nat.pow_one] at hbd; exact hbd
      rw [parseDigitsAux]
      simp only [hd, ↓reduceIte, hto, hbd1, List.length_singleton, Nat.pow_one]
    · have hn10 : 10 ≤ n := Nat.le_of_not_lt h10
      rw [cecNatBytes_ge10 hn10, List.append_assoc, List.singleton_append]
      have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      have hpow : 10 ^ ((cecNatBytes (n / 10)).length + 1) =
          10 ^ (cecNatBytes (n / 10)).length * 10 := Nat.pow_succ 10 _
      have hdiv : n / 10 * 10 + n % 10 = n := Nat.div_add_mod' n 10
      have hbd0 : acc * (10 ^ (cecNatBytes (n / 10)).length * 10) + n < dimacsBound := by
        rw [cecNatBytes_ge10 hn10, List.length_append, List.length_singleton, hpow] at hbd
        exact hbd
      rw [← Nat.mul_assoc] at hbd0
      have hbd_tot :
          (acc * 10 ^ (cecNatBytes (n / 10)).length + n / 10) * 10 + n % 10 < dimacsBound := by
        rw [Nat.add_mul, Nat.add_assoc, hdiv]; exact hbd0
      have hbd' : acc * 10 ^ (cecNatBytes (n / 10)).length + n / 10 < dimacsBound := by omega
      rw [ih (n / 10) hlt acc ((48 + n % 10).toUInt8 :: tail) hbd']
      have hlt256 : 48 + n % 10 < 256 := by omega
      have hd : isDimacsDigit (48 + n % 10).toUInt8 = true := by
        rw [isDimacsDigit_iff_toNat]
        simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256]; omega
      have hto : (48 + n % 10).toUInt8.toNat - 48 = n % 10 := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256]
      rw [parseDigitsAux]
      simp only [hd, ↓reduceIte, hto, hbd_tot, List.length_append, List.length_singleton, hpow]
      congr 1; rw [← Nat.mul_assoc, Nat.add_mul, Nat.add_assoc, hdiv]

private theorem parseNat_cecNatBytes_ws (n : Nat) (w : UInt8) (rest : List UInt8)
    (hn : n < dimacsBound) (hw : isDimacsWs w = true) :
    parseNat (cecNatBytes n ++ w :: rest) = some (n, w :: rest) := by
  obtain ⟨hne, hdig⟩ := cecNatBytes_digits n
  rcases hnb : cecNatBytes n with _ | ⟨b0, bs0⟩
  · exact absurd hnb hne
  · have hb0 : isDimacsDigit b0 = true := hdig b0 (by simp [hnb])
    have hb0' := hb0
    rw [isDimacsDigit_iff_toNat] at hb0'
    have hbd0 : b0.toNat - 48 < dimacsBound := by unfold dimacsBound; omega
    have hpn : parseNat (b0 :: (bs0 ++ w :: rest)) =
        parseDigitsAux 0 (b0 :: (bs0 ++ w :: rest)) := by
      rw [parseNat, parseDigitsAux]
      simp only [hb0, ↓reduceIte, Nat.zero_mul, Nat.zero_add, hbd0]
    rw [List.cons_append, hpn, ← List.cons_append, ← hnb,
      parseDigitsAux_cecNatBytes n 0 (w :: rest) (by simpa using hn),
      Nat.zero_mul, Nat.zero_add, parseDigitsAux]
    simp [isDimacsDigit_false_of_ws hw, hw]

private theorem parseHeader_cec (mv nc : Nat) (body : List UInt8)
    (hmv : mv < dimacsBound) (hnc : nc < dimacsBound) :
    parseHeader (cecDimacsHeader mv nc ++ body) = some (mv, nc, 10 :: body) := by
  unfold cecDimacsHeader
  simp only [parseHeader, List.append_assoc, List.cons_append, List.nil_append]
  have hsw0 :
      skipWsComments (112 :: 32 :: 99 :: 110 :: 102 :: 32 ::
        (cecNatBytes mv ++ 32 :: (cecNatBytes nc ++ 10 :: body))) =
      112 :: 32 :: 99 :: 110 :: 102 :: 32 ::
        (cecNatBytes mv ++ 32 :: (cecNatBytes nc ++ 10 :: body)) := rfl
  have hws1 :
      skipWs1 (32 :: 99 :: 110 :: 102 :: 32 ::
        (cecNatBytes mv ++ 32 :: (cecNatBytes nc ++ 10 :: body))) =
      some (99 :: 110 :: 102 :: 32 ::
        (cecNatBytes mv ++ 32 :: (cecNatBytes nc ++ 10 :: body))) := rfl
  have hws2 :
      skipWs1 (32 :: (cecNatBytes mv ++ 32 :: (cecNatBytes nc ++ 10 :: body))) =
      some (cecNatBytes mv ++ 32 :: (cecNatBytes nc ++ 10 :: body)) := by
    simp [skipWs1, show isDimacsWs 32 = true by decide, skipWs_cecNatBytes]
  have hp1 := parseNat_cecNatBytes_ws mv 32 (cecNatBytes nc ++ 10 :: body)
    hmv (by decide : isDimacsWs 32 = true)
  have hws3 :
      skipWs1 (32 :: (cecNatBytes nc ++ 10 :: body)) = some (cecNatBytes nc ++ 10 :: body) := by
    simp [skipWs1, show isDimacsWs 32 = true by decide, skipWs_cecNatBytes]
  have hp2 := parseNat_cecNatBytes_ws nc 10 body hnc (by decide : isDimacsWs 10 = true)
  rw [hsw0]
  simp only [Bind.bind, Option.bind, hws1, hws2, hp1, hws3, hp2]

private theorem parseClauseAux_cons_ws {fuel mv : Nat} {acc : List (Literal Nat)}
    {w : UInt8} {bs : List UInt8} (hw : isDimacsWs w = true) :
    parseClauseAux (fuel + 1) mv acc (w :: bs) = parseClauseAux (fuel + 1) mv acc bs := by
  have hsw : skipWsComments (w :: bs) = skipWsComments bs := by
    simp [skipWsComments, skipWsCommentsAux, hw]
  rw [parseClauseAux, hsw]
  cases h : skipWsComments bs <;> simp [parseClauseAux, h]

private theorem parseClauseAux_pos_step {fuel mv : Nat} {acc : List (Literal Nat)}
    {bs : List UInt8} (b : UInt8) (r : List UInt8) (hsw : skipWsComments bs = b :: r)
    (hb : b ≠ 45) :
    parseClauseAux (fuel + 1) mv acc bs =
      match parseNat (b :: r) with
      | some (0, rest') => some (CNF.Clause.ofLiterals acc.reverse, rest')
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, true) :: acc) rest' else none
      | none => none := by
  rw [parseClauseAux, hsw]
  split
  · next heq => cases heq
  · next heq => exact absurd (List.cons.inj heq).1 hb
  · next heq => obtain ⟨rfl, rfl⟩ := List.cons.inj heq; rfl

private theorem parseClauseAux_neg_step {fuel mv : Nat} {acc : List (Literal Nat)}
    {bs rest : List UInt8} (hsw : skipWsComments bs = 45 :: rest) :
    parseClauseAux (fuel + 1) mv acc bs =
      match parseNat rest with
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, false) :: acc) rest' else none
      | none => none := by
  rw [parseClauseAux, hsw]; rfl

private theorem parseClauseAux_10_cecEncodeUnit {fuel mv loc : Nat} {rest : List UInt8}
    (hmv : mv < dimacsBound) (hloc : loc < 2 * mv) (hfuel : 3 ≤ fuel) :
    parseClauseAux fuel mv [] (10 :: cecEncodeUnit loc ++ rest) =
      some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral loc], 10 :: rest) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  have hws32 : isDimacsWs 32 = true := by decide
  have hws10 : isDimacsWs 10 = true := by decide
  have hge1 : 1 ≤ loc / 2 + 1 := by omega
  have hle_mv : loc / 2 + 1 ≤ mv := by omega
  have hbd_v : loc / 2 + 1 < dimacsBound := by omega
  have hbd_0 : (0 : Nat) < dimacsBound := by unfold dimacsBound; decide
  have hsw_zero : skipWsComments (48 :: 10 :: rest) = 48 :: 10 :: rest := rfl
  have hpn_zero : parseNat (48 :: 10 :: rest) = some (0, 10 :: rest) := by
    have h0 := parseNat_cecNatBytes_ws 0 10 rest hbd_0 hws10
    simpa [cecNatBytes_lt10 (by decide : 0 < 10)] using h0
  have hstep_zero : ∀ acc,
      parseClauseAux (f + 2) mv acc (32 :: 48 :: 10 :: rest) =
        some (CNF.Clause.ofLiterals acc.reverse, 10 :: rest) := fun acc => by
    change parseClauseAux ((f + 1) + 1) mv acc (32 :: 48 :: 10 :: rest) = _
    rw [parseClauseAux_cons_ws hws32]
    change parseClauseAux (f + 1 + 1) mv acc (48 :: 10 :: rest) = _
    rw [parseClauseAux_pos_step 48 (10 :: rest) hsw_zero (by decide), hpn_zero]; rfl
  unfold cecEncodeUnit cecEncodeLit
  by_cases hev : loc % 2 = 0
  · have hbeq : (loc % 2 == 0) = true := beq_iff_eq.mpr hev
    simp only [hbeq, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    rw [parseClauseAux_cons_ws hws10]
    have hsw_v := skipWsComments_cecNatBytes (loc / 2 + 1) (32 :: 48 :: 10 :: rest)
    have hpn_v := parseNat_cecNatBytes_ws (loc / 2 + 1) 32 (48 :: 10 :: rest) hbd_v hws32
    have hlen_p := cecNatBytes_len_pos (loc / 2 + 1)
    rcases hnb : cecNatBytes (loc / 2 + 1) with _ | ⟨b0, bs0⟩
    · simp [hnb] at hlen_p
    · have h45 : b0 ≠ 45 := by
        have hd := (cecNatBytes_digits (loc / 2 + 1)).2 b0 (by simp [hnb])
        rw [isDimacsDigit_iff_toNat] at hd
        intro h; subst h; simp at hd
      have hsw' :
          skipWsComments (b0 :: (bs0 ++ 32 :: 48 :: 10 :: rest)) =
            b0 :: (bs0 ++ 32 :: 48 :: 10 :: rest) := by
        rw [← List.cons_append, ← hnb, hsw_v, hnb]
      change parseClauseAux ((f + 2) + 1) mv [] (b0 :: bs0 ++ 32 :: 48 :: 10 :: rest) = _
      rw [List.cons_append, parseClauseAux_pos_step b0 (bs0 ++ 32 :: 48 :: 10 :: rest) hsw' h45]
      have hbr : b0 :: (bs0 ++ 32 :: 48 :: 10 :: rest) =
          cecNatBytes (loc / 2 + 1) ++ 32 :: 48 :: 10 :: rest := by simp [hnb]
      rw [hbr, hpn_v]
      simp only [hge1, hle_mv, Bool.and_self]
      rw [hstep_zero [(loc / 2 + 1, true)]]
      have hk : kissatLitToDimacsLiteral loc = (loc / 2 + 1, true) := by
        unfold kissatLitToDimacsLiteral litVar litSign; simp [hev]
      simp [hk]
  · have hodd : loc % 2 = 1 := by omega
    have hbeq : (loc % 2 == 0) = false := beq_false_of_ne (by omega)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [parseClauseAux_cons_ws hws10]
    have hsw_45 :
        skipWsComments (45 :: (cecNatBytes (loc / 2 + 1) ++ 32 :: 48 :: 10 :: rest)) =
          45 :: (cecNatBytes (loc / 2 + 1) ++ 32 :: 48 :: 10 :: rest) := by
      simp [skipWsComments, skipWsCommentsAux, show isDimacsWs 45 = false by decide]
    rw [parseClauseAux_neg_step hsw_45]
    rw [parseNat_cecNatBytes_ws (loc / 2 + 1) 32 (48 :: 10 :: rest) hbd_v hws32]
    simp only [hge1, hle_mv, Bool.and_self]
    rw [hstep_zero [(loc / 2 + 1, false)]]
    have hk : kissatLitToDimacsLiteral loc = (loc / 2 + 1, false) := by
      unfold kissatLitToDimacsLiteral litVar litSign; simp [hodd]
    simp [hk]

private theorem parseClause_10_cecEncodeUnit (mv loc : Nat) (rest : List UInt8)
    (hmv : mv < dimacsBound) (hloc : loc < 2 * mv) :
    parseClause mv (10 :: cecEncodeUnit loc ++ rest) =
      some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral loc], 10 :: rest) := by
  unfold parseClause
  have hlen : 3 ≤ (10 :: cecEncodeUnit loc ++ rest).length + 1 := by
    unfold cecEncodeUnit cecEncodeLit
    split <;> simp <;> omega
  exact parseClauseAux_10_cecEncodeUnit hmv hloc hlen

private theorem parseClauseAux_mono : ∀ {f1 f2 mv : Nat} {acc : List (Literal Nat)}
    {bs : List UInt8} {res : CNF.Clause Nat × List UInt8},
    f1 ≤ f2 → parseClauseAux f1 mv acc bs = some res →
    parseClauseAux f2 mv acc bs = some res
  | 0, _, _, _, _, _, _, h1 => by simp [parseClauseAux] at h1
  | _ + 1, 0, _, _, _, _, hle, _ => by omega
  | f1 + 1, f2 + 1, mv, acc, bs, res, hle, h1 => by
    cases hsw : skipWsComments bs with
    | nil => rw [parseClauseAux, hsw] at h1; simp at h1
    | cons b r =>
      by_cases hb : b = 45
      · subst hb
        rw [parseClauseAux_neg_step hsw] at h1 ⊢
        cases hpn : parseNat r with
        | none => simp [hpn] at h1
        | some vr =>
          simp only [hpn] at h1 ⊢
          split at h1
          · next hc =>
            rw [ite_eq_left hc]
            exact parseClauseAux_mono (f1 := f1) (f2 := f2) (Nat.le_of_succ_le_succ hle) h1
          · simp at h1
      · rw [parseClauseAux_pos_step b r hsw hb] at h1 ⊢
        cases hpn : parseNat (b :: r) with
        | none => simp [hpn] at h1
        | some vr =>
          rcases vr with ⟨v, r'⟩
          cases v with
          | zero => simp [hpn] at h1 ⊢; exact h1
          | succ v' =>
            simp only [hpn] at h1 ⊢
            split at h1
            · next hc =>
              rw [ite_eq_left hc]
              exact parseClauseAux_mono (f1 := f1) (f2 := f2) (Nat.le_of_succ_le_succ hle) h1
            · simp at h1

private theorem parseClause_10_cons_some {mv : Nat} {bs : List UInt8}
    {res : CNF.Clause Nat × List UInt8} (h : parseClause mv bs = some res) :
    parseClause mv (10 :: bs) = some res := by
  unfold parseClause at h ⊢
  have hws10 : isDimacsWs 10 = true := by decide
  have hsw : skipWsComments (10 :: bs) = skipWsComments bs := by
    simp [skipWsComments, skipWsCommentsAux, hws10]
  cases hsc : skipWsComments bs with
  | nil => rw [parseClauseAux, hsc] at h; simp at h
  | cons b r =>
    have hsc' : skipWsComments (10 :: bs) = b :: r := hsw.trans hsc
    by_cases hb : b = 45
    · subst hb
      rw [parseClauseAux_neg_step hsc] at h
      rw [parseClauseAux_neg_step hsc']
      cases hpn : parseNat r with
      | none => simp [hpn] at h
      | some vr =>
        simp only [hpn] at h ⊢
        split at h
        · next hc =>
          rw [ite_eq_left hc]
          exact parseClauseAux_mono (f1 := bs.length) (f2 := bs.length + 1) (Nat.le_succ _) h
        · simp at h
    · rw [parseClauseAux_pos_step b r hsc hb] at h
      rw [parseClauseAux_pos_step b r hsc' hb]
      cases hpn : parseNat (b :: r) with
      | none => simp [hpn] at h
      | some vr =>
        rcases vr with ⟨v, r'⟩
        cases v with
        | zero => simp [hpn] at h ⊢; exact h
        | succ v' =>
          simp only [hpn] at h ⊢
          split at h
          · next hc =>
            rw [ite_eq_left hc]
            exact parseClauseAux_mono (f1 := bs.length) (f2 := bs.length + 1) (Nat.le_succ _) h
          · simp at h

private theorem parseClauses_10_cons_some {mv : Nat} : ∀ (k : Nat) (acc : CNF Nat)
    (bs : List UInt8) (cnf : CNF Nat),
    parseClauses mv k acc bs = some cnf → parseClauses mv k acc (10 :: bs) = some cnf
  | 0, acc, bs, cnf, h => by
    unfold parseClauses at h ⊢
    have hws10 : isDimacsWs 10 = true := by decide
    have hsw : skipWsComments (10 :: bs) = skipWsComments bs := by
      simp [skipWsComments, skipWsCommentsAux, hws10]
    rwa [hsw]
  | k + 1, acc, bs, cnf, h => by
    unfold parseClauses at h ⊢
    cases hpc : parseClause mv bs with
    | none => simp [hpc] at h
    | some cr =>
      simp only [hpc, Bind.bind, Option.bind] at h
      rw [parseClause_10_cons_some hpc]
      exact h

/-! ## 2. `cec_write_cone_dimacs` Format Compatibility vs `UnitUnsatForced` -/

/-- Exact compatibility bridge (`cec_unit_dimacs_satisfies_unitUnsatForced`):
any DIMACS byte stream formatted with `cec_write_cone_dimacs` header + 0-based local literals
(`cecDimacsHeader mv nc ++ cecEncodeUnit l ++ cecEncodeUnit (l ^^^ 1) ++ tail`) with valid
workspace and parseable tail satisfies `Solver.UnitUnsatForced` (forcing `r = 20#64` under
`solveBytesSpec`). -/
theorem cec_unit_dimacs_satisfies_unitUnsatForced
    {mv nc l : Nat} {tail : List UInt8} {cnf : CNF Nat}
    {cnf_ptr work_ptr fuel : BitVec 64} {wlen : Nat}
    (hmv_bd : mv < dimacsBound)
    (hnc_ge : 2 ≤ nc) (hnc_bd : nc < dimacsBound) (hl : l < 2 * mv)
    (hptr1 : cnf_ptr ≠ 0#64) (hptr2 : work_ptr ≠ 0#64) (hfuel : 0 < fuel.toNat)
    (hwlen : fullM6ExtBytes + fullFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen)
    (htail : parseClauses mv (nc - 2) CNF.empty tail = some cnf) :
    UnitUnsatForced
      (cecDimacsHeader mv nc ++ cecEncodeUnit l ++ cecEncodeUnit (l ^^^ 1) ++ tail)
      cnf_ptr work_ptr fuel wlen := by
  let pre := [112, 32, 99, 110, 102, 32] ++ cecNatBytes mv ++ [32] ++ cecNatBytes nc
  let cnfBytes := cecDimacsHeader mv nc ++ cecEncodeUnit l ++ cecEncodeUnit (l ^^^ 1) ++ tail
  have hdrop :
      cnfBytes.drop pre.length =
        10 :: (cecEncodeUnit l ++ cecEncodeUnit (l ^^^ 1) ++ tail) := by
    have hsplit :
        cnfBytes = pre ++ (10 :: (cecEncodeUnit l ++ cecEncodeUnit (l ^^^ 1) ++ tail)) := by
      dsimp only [cnfBytes, pre, cecDimacsHeader]
      simp [List.append_assoc]
    rw [hsplit, List.drop_left]
  have hi0_le : pre.length ≤ cnfBytes.length := by
    rw [show cnfBytes = pre ++ (10 :: (cecEncodeUnit l ++ cecEncodeUnit (l ^^^ 1) ++ tail)) by
      dsimp only [cnfBytes, pre, cecDimacsHeader]; simp [List.append_assoc]]
    simp
  refine ⟨mv, nc, pre.length, hptr1, hptr2, hfuel, hwlen, hi0_le, ?_, ?_⟩
  · rw [hdrop]
    have hh := parseHeader_cec mv nc (cecEncodeUnit l ++ cecEncodeUnit (l ^^^ 1) ++ tail)
      hmv_bd hnc_bd
    simpa [cnfBytes, List.append_assoc] using hh
  · rw [hdrop]
    have hcl1 :
        parseClause mv (10 :: (cecEncodeUnit l ++ cecEncodeUnit (l ^^^ 1) ++ tail)) =
          some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral l],
            10 :: (cecEncodeUnit (l ^^^ 1) ++ tail)) := by
      simpa [List.cons_append, List.append_assoc] using
        parseClause_10_cecEncodeUnit mv l (cecEncodeUnit (l ^^^ 1) ++ tail) hmv_bd hl
    have hxor_lt : l ^^^ 1 < 2 * mv := by
      have hln := litNeg_eq l
      unfold litNeg at hln
      rcases Nat.mod_two_eq_zero_or_one l with hm | hm
      · simp [hm] at hln; omega
      · simp [hm] at hln; omega
    have hcl2 :
        parseClause mv (10 :: (cecEncodeUnit (l ^^^ 1) ++ tail)) =
          some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral (l ^^^ 1)], 10 :: tail) := by
      simpa [List.cons_append, List.append_assoc] using
        parseClause_10_cecEncodeUnit mv (l ^^^ 1) tail hmv_bd hxor_lt
    have hvals_l : (List.replicate (2 * mv) 0#8)[l]?.getD 0#8 = 0#8 := by
      rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hl),
        List.getElem_replicate]; rfl
    have hvals_xor :
        (((List.replicate (2 * mv) 0#8).set l 1#8).set (l ^^^ 1) 0xFF#8)[l ^^^ 1]?.getD 0#8 =
          0xFF#8 := by
      rw [List.getElem?_set_self
        (by rw [List.length_set, List.length_replicate]; exact hxor_lt)]; rfl
    have hnc_eq : nc = (nc - 2) + 1 + 1 := by omega
    rw [hnc_eq]
    refine UnitUnsatTrace.step hl hcl1 hvals_l ?_
    refine UnitUnsatTrace.conflict hxor_lt hcl2 hvals_xor ?_
    exact ⟨cnf, parseClauses_10_cons_some (nc - 2) CNF.empty tail cnf htail⟩

/-- Concrete `8,192 B` `Mem 64` Kissat non-vacuity witness on CEC-formatted unit contradiction
`cecDimacsHeader 1 2 ++ cecEncodeUnit 0 ++ cecEncodeUnit 1` (`"p cnf 1 2\n1 0\n-1 0\n"`)
inside `Proof.Full.fullEnv` (`418` fns, `XPost := False`). -/
theorem kissat_cec_unit_dimacs_nv :
    let bs := cecDimacsHeader 1 2 ++ cecEncodeUnit 0 ++ cecEncodeUnit 1
    bs = nvM6UnsatBytes ∧
    UnitUnsatForced bs nvM6CnfPtr nvM6UnsatWorkPtr 16#64 nvM6WorkLen ∧
    Func.wp fullEnv Src.Search.kissat_solve_bytes_body
      (nvM6CnfPtr, BitVec.ofNat 64 bs.length, nvM6UnsatWorkPtr, BitVec.ofNat 64 nvM6WorkLen,
        16#64, ())
      nvM6UnsatInitMem
      (fun (r, ()) m' =>
        r = 20#64 ∧ nvM6UnsatCnf.Unsat ∧
        (bytes nvM6CnfPtr bs ⋆ region nvM6UnsatWorkPtr nvM6WorkLen) m')
      (fun _ _ _ _ => False) := by
  have heq : cecDimacsHeader 1 2 ++ cecEncodeUnit 0 ++ cecEncodeUnit 1 = nvM6UnsatBytes := rfl
  refine ⟨heq, ?_, ?_⟩
  · have huf := cec_unit_dimacs_satisfies_unitUnsatForced (mv := 1) (nc := 2) (l := 0) (tail := [])
      (cnf := CNF.empty) (cnf_ptr := nvM6CnfPtr) (work_ptr := nvM6UnsatWorkPtr) (fuel := 16#64)
      (wlen := nvM6WorkLen) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) Proof.Spec.nvM6_unsat_bound rfl
    simpa only [List.append_nil, show (0 : Nat) ^^^ 1 = 1 from rfl] using huf
  · rw [heq]; exact FullNv.full_unsat_nv

/-! ## 3. Exact 2-Gate Equivalent Miter DIMACS & Gap Analysis for `cec_write_cone_dimacs` -/

/-- Exact 4-var 7-clause ASCII DIMACS bytes emitted by `cec_write_cone_dimacs` on the minimal
2-PI, 2-gate equivalent miter (`g3 = and(2, 4)`, `g4 = and(3, 6)`, `outs = [(8, 0)]`,
`hintsBs = []`): `"p cnf 4 7\n-1 3 0\n-1 4 0\n1 -3 -4 0\n-2 -3 0\n-2 1 0\n2 3 -1 0\n2 0\n"`. -/
@[expose] def cec2GateDimacsBytes : List UInt8 :=
  cecDimacsHeader 4 7 ++
  cecEncodeClause [1, 4] ++
  cecEncodeClause [1, 6] ++
  cecEncodeClause [0, 5, 7] ++
  cecEncodeClause [3, 5] ++
  cecEncodeClause [3, 0] ++
  cecEncodeClause [2, 4, 1] ++
  cecEncodeUnit 2

/-- Parsed 7-clause Tseitin `CNF Nat` for `cec2GateDimacsBytes`. -/
@[expose] def cec2GateCnf : CNF Nat :=
  ((((((CNF.empty.add (CNF.Clause.ofLiterals [(1, false), (3, true)])).add
    (CNF.Clause.ofLiterals [(1, false), (4, true)])).add
    (CNF.Clause.ofLiterals [(1, true), (3, false), (4, false)])).add
    (CNF.Clause.ofLiterals [(2, false), (3, false)])).add
    (CNF.Clause.ofLiterals [(2, false), (1, true)])).add
    (CNF.Clause.ofLiterals [(2, true), (3, true), (1, false)])).add
    (CNF.Clause.ofLiterals [(2, true)])

/-- The exact 2-gate miter DIMACS emitted by `cec_write_cone_dimacs` parses to an UNSAT CNF. -/
theorem cec_cone_dimacs_2gate_unsat :
    parseDimacs cec2GateDimacsBytes = some cec2GateCnf ∧ cec2GateCnf.Unsat := by
  refine ⟨rfl, ?_⟩
  rw [CNF.unsat_iff_not_sat]
  intro α hsat
  unfold cec2GateCnf at hsat
  simp only [CNF.sat_add, CNF.sat_empty, and_true] at hsat
  rcases hsat with ⟨hc7, hc6, hc5, hc4, hc3, hc2, hc1⟩
  have h2 : α 2 = true := by
    rw [CNF.Clause.sat_iff_exists_mem_eq] at hc7
    obtain ⟨⟨v, p⟩, hm, he⟩ := hc7
    rw [← CNF.Clause.mem_literals_iff] at hm; simp at hm
    rcases hm with ⟨rfl, rfl⟩; exact he
  have h3 : α 3 = false := by
    rw [CNF.Clause.sat_iff_exists_mem_eq] at hc4
    obtain ⟨⟨v, p⟩, hm, he⟩ := hc4
    rw [← CNF.Clause.mem_literals_iff] at hm; simp at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h2 (by simp [he])
    · exact he
  have h1 : α 1 = true := by
    rw [CNF.Clause.sat_iff_exists_mem_eq] at hc5
    obtain ⟨⟨v, p⟩, hm, he⟩ := hc5
    rw [← CNF.Clause.mem_literals_iff] at hm; simp at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h2 (by simp [he])
    · exact he
  rw [CNF.Clause.sat_iff_exists_mem_eq] at hc1
  obtain ⟨⟨v, p⟩, hm, he⟩ := hc1
  rw [← CNF.Clause.mem_literals_iff] at hm; simp at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd h1 (by simp [he])
  · exact absurd h3 (by simp [he])

/-- Negative witness for Kissat's current `UnitUnsatTrace` on real multi-gate
`cec_write_cone_dimacs` output: clause 0 of `cec2GateDimacsBytes` has 2 literals (`"-1 3 0"`),
so `UnitUnsatTrace` does not hold even though `cec2GateCnf` is UNSAT by level-0 BCP. -/
theorem cec_cone_dimacs_2gate_not_unitUnsatTrace :
    parseHeader cec2GateDimacsBytes = some (4, 7, cec2GateDimacsBytes.drop 9) ∧
    ¬ UnitUnsatTrace 4 (List.replicate 8 0#8) (cec2GateDimacsBytes.drop 9) 7 := by
  refine ⟨rfl, fun htr => ?_⟩
  have hcl0 :
      parseClause 4 (cec2GateDimacsBytes.drop 9) =
        some (CNF.Clause.ofLiterals [(1, false), (3, true)], cec2GateDimacsBytes.drop 16) := rfl
  cases htr with
  | conflict _ hpc _ _ =>
    rw [hcl0] at hpc
    have hcl := (Prod.mk.inj (Option.some.inj hpc)).1
    have hlen : (CNF.Clause.ofLiterals [(1, false), (3, true)]).literals.length =
        (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral _]).literals.length :=
      congrArg (fun c : CNF.Clause Nat => c.literals.length) hcl
    simp at hlen
  | step _ hpc _ _ =>
    rw [hcl0] at hpc
    have hcl := (Prod.mk.inj (Option.some.inj hpc)).1
    have hlen : (CNF.Clause.ofLiterals [(1, false), (3, true)]).literals.length =
        (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral _]).literals.length :=
      congrArg (fun c : CNF.Clause Nat => c.literals.length) hcl
    simp at hlen

/-- Corollary: `UnitUnsatForced` is false on `cec2GateDimacsBytes` for all pointers/fuel/wlen,
showing CEC `M2d`/`M2e` needs level-0 BCP `Search` completeness on Kissat to force `ret = 20` on
multi-gate Tseitin miters (`n_cone ≥ 1`), not `UnitUnsatForced` alone. -/
theorem cec_cone_dimacs_2gate_not_unitUnsatForced
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) :
    ¬ UnitUnsatForced cec2GateDimacsBytes cnf_ptr work_ptr fuel wlen := by
  rintro ⟨mv, nc, i0, _, _, _, _, _, hhdr, htr⟩
  have hh0 : parseHeader cec2GateDimacsBytes = some (4, 7, cec2GateDimacsBytes.drop 9) := rfl
  rw [hh0] at hhdr
  have hp := Prod.mk.inj (Option.some.inj hhdr)
  have hmv : mv = 4 := hp.1.symm
  have hp2 := Prod.mk.inj hp.2
  have hnc : nc = 7 := hp2.1.symm
  have hdrop : cec2GateDimacsBytes.drop i0 = cec2GateDimacsBytes.drop 9 := hp2.2.symm
  have htr' : UnitUnsatTrace 4 (List.replicate 8 0#8) (cec2GateDimacsBytes.drop 9) 7 := by
    rwa [hmv, hnc, hdrop] at htr
  exact cec_cone_dimacs_2gate_not_unitUnsatTrace.2 htr'

end
end LeanQbe.T.Examples.Kissat.Proof.FullNvCec