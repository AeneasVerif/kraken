/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Sat.CNF
public import LeanQbe.T.Examples.Bitblast.Ref.Tseitin
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
public import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs

/-!
# DIMACS Byte-Count & Render/Parse Round-Trip Bridge (`Cec.Proofs.ConeSat.DimacsBridge`)

Bridges `Cec.Spec.ConeSat` (`decLenNat`, `litBytesNat`, `coneDimacsLenNat`, `coneCnfClauses1`,
`coneCnf1`) to `Bitblast.Proofs.Tseitin` (`natToBytes`, `encodeDimacsLit`, `encodeDimacsClause`)
and `Kissat.Ref.parseDimacs`:
- `decLenNat_eq_natToBytes_length`, `litBytesNat_eq_encodeDimacsLit_length`,
  `litToDimacs_ofNat`, `andGateClauses1_encode`, `targetClauses1_encode`
- `coneDimacsLenNat_eq_encode_length` (for `cec_cone_dimacs_bytes` & `cec_write_cone_dimacs`)
- `parseDimacs_of_clauses_with_mv` (`m6`: `Kissat.Ref.parseDimacs` round-trip for explicit
  header variable count `nv ≥ maxVar`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.Sat
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat

/-! ## 1. Length & Byte-Serialization Equalities -/

public theorem decLenNat_eq_natToBytes_length (n : Nat) :
    decLenNat n = (natToBytes n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold decLenNat
    by_cases h10 : n < 10
    · simp only [h10, ↓reduceIte, natToBytes_lt_10 h10, List.length_singleton]
    · simp only [h10, ↓reduceIte, natToBytes_ge_10 (Nat.le_of_not_lt h10),
        List.length_append, List.length_singleton]
      rw [ih (n / 10) (Nat.div_lt_self (by omega) (by decide)), Nat.add_comm]

public theorem litToDimacs_ofNat {loc : Nat} (hloc : loc < 2 ^ 32) :
    litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 loc)) = dimacsLitOf0 loc := by
  unfold litToDimacs dimacsLitOf0
  have hto : (UInt32.ofBitVec (BitVec.ofNat 32 loc)).toNat = loc := by
    change (BitVec.ofNat 32 loc).toNat = loc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloc]
  have hlsr : (UInt32.ofBitVec (BitVec.ofNat 32 loc) >>> 1).toNat = loc / 2 := by
    rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by decide : 1 < 32), Nat.shiftRight_eq_div_pow, Nat.pow_one, hto]
  have hand : (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& 1 == 0) = (loc % 2 == 0) := by
    have ha : (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32)).toNat = loc % 2 := by
      rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, hto]
    rcases Nat.mod_two_eq_zero_or_one loc with hm | hm
    · have hz : UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32) = 0 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32)).toNat = 0
        rw [ha, hm]
      rw [hz, hm]; decide
    · have h1 : UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32) = 1 := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt32.ofBitVec (BitVec.ofNat 32 loc) &&& (1 : UInt32)).toNat = 1
        rw [ha, hm]
      rw [h1, hm]; decide
  rw [hlsr, hand]

public theorem litBytesNat_eq_encodeDimacsLit_length (loc : Nat) :
    litBytesNat loc = (encodeDimacsLit (dimacsLitOf0 loc)).length := by
  unfold litBytesNat encodeDimacsLit dimacsLitOf0
  rw [decLenNat_eq_natToBytes_length (loc / 2 + 1)]
  rcases Nat.mod_two_eq_zero_or_one loc with hm | hm
  · simp [hm]
  · simp [hm]; omega

public theorem encodeDimacsLit_length_bv_loc (loc : Nat) (hloc : loc < 2 ^ 32) :
    (encodeDimacsLit (litToDimacs (UInt32.ofBitVec (BitVec.ofNat 32 loc)))).length =
      litBytesNat loc := by
  rw [litToDimacs_ofNat hloc, litBytesNat_eq_encodeDimacsLit_length]

public theorem andGateClauses1_encode (o a b : Nat) :
    (andGateClauses1 o a b).flatMap encodeDimacsClause =
      (encodeDimacsLit (dimacsLitOf0 (o ^^^ 1)) ++ encodeDimacsLit (dimacsLitOf0 a) ++
        [asciiZero, asciiNewline]) ++
      (encodeDimacsLit (dimacsLitOf0 (o ^^^ 1)) ++ encodeDimacsLit (dimacsLitOf0 b) ++
        [asciiZero, asciiNewline]) ++
      (encodeDimacsLit (dimacsLitOf0 o) ++ encodeDimacsLit (dimacsLitOf0 (a ^^^ 1)) ++
        encodeDimacsLit (dimacsLitOf0 (b ^^^ 1)) ++ [asciiZero, asciiNewline]) := by
  simp only [andGateClauses1, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encodeDimacsClause_ofLiterals, List.append_assoc]

public theorem targetClauses1_encode (tl rl rhs : Nat) :
    (targetClauses1 tl rl rhs).flatMap encodeDimacsClause =
      if rhs ≤ 1 then
        encodeDimacsLit (dimacsLitOf0 (tl ^^^ (rhs % 2))) ++ [asciiZero, asciiNewline]
      else
        (encodeDimacsLit (dimacsLitOf0 tl) ++ encodeDimacsLit (dimacsLitOf0 rl) ++
          [asciiZero, asciiNewline]) ++
        (encodeDimacsLit (dimacsLitOf0 (tl ^^^ 1)) ++ encodeDimacsLit (dimacsLitOf0 (rl ^^^ 1)) ++
          [asciiZero, asciiNewline]) := by
  unfold targetClauses1
  split <;> simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encodeDimacsClause_ofLiterals, List.append_assoc]

public theorem coneDimacsHdr_length (nv nc : Nat) :
    (dimacsHeaderPrefix ++ natToBytes nv ++ [asciiSpace] ++
      natToBytes nc ++ [asciiNewline]).length =
      8 + decLenNat nv + decLenNat nc := by
  simp only [List.length_append, List.length_cons, List.length_nil,
    decLenNat_eq_natToBytes_length]
  have hpfx : dimacsHeaderPrefix.length = 6 := rfl
  omega

public theorem coneDimacsLenNat_eq_encode_length
    (newW : List (BitVec 64)) (n2l cone : List (BitVec 32))
    (lhs rhs : UInt32) (nCone nv : Nat) :
    coneDimacsLenNat newW n2l cone lhs rhs nCone nv =
      (dimacsHeaderPrefix ++ natToBytes nv ++ [asciiSpace] ++
        natToBytes (3 * nCone + (if rhs.toNat ≤ 1 then 1 else 2)) ++ [asciiNewline] ++
        (coneCnfClauses1 newW n2l cone lhs rhs nCone).flatMap encodeDimacsClause).length := by
  unfold coneDimacsLenNat coneCnfClauses1
  rw [List.length_append, coneDimacsHdr_length, List.flatMap_append, List.length_append]
  have hgates :
      (List.range nCone).foldl (fun acc i =>
        let nd := (cone[i]?.getD 0#32).toNat
        let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
        let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
        let aLoc := (mapLocalLit n2l l0).toNat
        let bLoc := (mapLocalLit n2l l1).toNat
        acc +
          litBytesNat (oLoc ^^^ 1) + litBytesNat aLoc + 2 +
          litBytesNat (oLoc ^^^ 1) + litBytesNat bLoc + 2 +
          litBytesNat oLoc + litBytesNat (aLoc ^^^ 1) + litBytesNat (bLoc ^^^ 1) + 2) 0 =
      (((List.range nCone).flatMap (fun i =>
        let nd := (cone[i]?.getD 0#32).toNat
        let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
        let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
        let aLoc := (mapLocalLit n2l l0).toNat
        let bLoc := (mapLocalLit n2l l1).toNat
        andGateClauses1 oLoc aLoc bLoc)).flatMap encodeDimacsClause).length := by
    suffices hgen : ∀ (xs : List Nat) (acc : Nat),
        xs.foldl (fun a i =>
          let nd := (cone[i]?.getD 0#32).toNat
          let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
          let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
          let aLoc := (mapLocalLit n2l l0).toNat
          let bLoc := (mapLocalLit n2l l1).toNat
          a +
            litBytesNat (oLoc ^^^ 1) + litBytesNat aLoc + 2 +
            litBytesNat (oLoc ^^^ 1) + litBytesNat bLoc + 2 +
            litBytesNat oLoc + litBytesNat (aLoc ^^^ 1) + litBytesNat (bLoc ^^^ 1) + 2) acc =
        acc + ((xs.flatMap (fun i =>
          let nd := (cone[i]?.getD 0#32).toNat
          let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
          let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
          let aLoc := (mapLocalLit n2l l0).toNat
          let bLoc := (mapLocalLit n2l l1).toNat
          andGateClauses1 oLoc aLoc bLoc)).flatMap encodeDimacsClause).length from by
      simpa using hgen (List.range nCone) 0
    intro xs acc
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.flatMap_cons, List.flatMap_append, List.length_append]
      rw [ih]
      dsimp only
      have hgate_len : ((andGateClauses1
          (((n2l[(cone[x]?.getD 0#32).toNat]?.getD 0#32).toNat) * 2)
          (mapLocalLit n2l
            (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).1).toNat
          (mapLocalLit n2l
            (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).2).toNat).flatMap
            encodeDimacsClause).length =
          litBytesNat ((((n2l[(cone[x]?.getD 0#32).toNat]?.getD 0#32).toNat) * 2) ^^^ 1) +
            litBytesNat (mapLocalLit n2l
              (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).1).toNat + 2 +
          litBytesNat ((((n2l[(cone[x]?.getD 0#32).toNat]?.getD 0#32).toNat) * 2) ^^^ 1) +
            litBytesNat (mapLocalLit n2l
              (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).2).toNat + 2 +
          litBytesNat (((n2l[(cone[x]?.getD 0#32).toNat]?.getD 0#32).toNat) * 2) +
            litBytesNat ((mapLocalLit n2l
              (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).1).toNat ^^^ 1) +
            litBytesNat ((mapLocalLit n2l
              (decodeGate64 (newW[(cone[x]?.getD 0#32).toNat]?.getD 0#64)).2).toNat ^^^ 1) + 2 := by
        rw [andGateClauses1_encode]
        simp only [List.length_append, List.length_cons, List.length_nil,
          litBytesNat_eq_encodeDimacsLit_length]
        omega
      rw [hgate_len]
      omega
  rw [hgates, targetClauses1_encode]
  by_cases hr1 : rhs.toNat ≤ 1
  · simp only [hr1, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      litBytesNat_eq_encodeDimacsLit_length]
    omega
  · simp only [hr1, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      litBytesNat_eq_encodeDimacsLit_length]
    omega

/-! ## 2. `Kissat.Ref.parseDimacs` Round-Trip for Arbitrary `nv ≥ maxVar` (`m6`) -/

private theorem isDimacsDigit_iff_toNat (b : UInt8) :
    Kissat.Ref.isDimacsDigit b = true ↔ 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  change (decide ((48 : UInt8) ≤ b) && decide (b ≤ (57 : UInt8))) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl

private theorem isDimacsWs_iff_toNat (b : UInt8) :
    Kissat.Ref.isDimacsWs b = true ↔ b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13) := by
  change (b == (32 : UInt8) || (decide ((9 : UInt8) ≤ b) && decide (b ≤ (13 : UInt8)))) = true ↔ _
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    · exact Or.inr ⟨h1, h2⟩

private theorem natToBytes_digits (n : Nat) :
    natToBytes n ≠ [] ∧ ∀ b ∈ natToBytes n, Kissat.Ref.isDimacsDigit b = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h10 : n < 10
    · rw [natToBytes_lt_10 h10]
      refine ⟨by simp, fun b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rw [isDimacsDigit_iff_toNat]
      have hlt : 48 + n < 256 := by omega
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
      omega
    · rw [natToBytes_ge_10 (Nat.le_of_not_lt h10)]
      have ⟨hne, hdig⟩ := ih (n / 10) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨by simp, fun b hb => ?_⟩
      rcases List.mem_append.mp hb with h1 | h2
      · exact hdig b h1
      · simp only [List.mem_singleton] at h2; subst h2
        rw [isDimacsDigit_iff_toNat]
        have hlt : 48 + n % 10 < 256 := by omega
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
        omega

private theorem digit_ne_45 {b : UInt8} (hd : Kissat.Ref.isDimacsDigit b = true) : b ≠ 45 := by
  rw [isDimacsDigit_iff_toNat] at hd
  intro h; subst h; simp at hd

private theorem isDimacsDigit_of_ws {w : UInt8} (hw : Kissat.Ref.isDimacsWs w = true) :
    Kissat.Ref.isDimacsDigit w = false := by
  rw [isDimacsWs_iff_toNat] at hw
  rw [Bool.eq_false_iff, ne_eq, isDimacsDigit_iff_toNat]
  omega

private theorem isDimacsWs_of_digit {b : UInt8} (hd : Kissat.Ref.isDimacsDigit b = true) :
    Kissat.Ref.isDimacsWs b = false := by
  rw [isDimacsDigit_iff_toNat] at hd
  rw [Bool.eq_false_iff, ne_eq, isDimacsWs_iff_toNat]
  omega

private theorem skipWs_natToBytes_append (n : Nat) (rest : List UInt8) :
    Kissat.Ref.skipWs (natToBytes n ++ rest) = natToBytes n ++ rest := by
  obtain ⟨hne, hdig⟩ := natToBytes_digits n
  rcases hnb : natToBytes n with _ | ⟨b, bs⟩
  · exact absurd hnb hne
  · have hb : Kissat.Ref.isDimacsWs b = false :=
      isDimacsWs_of_digit (hdig b (by simp [hnb]))
    simp [Kissat.Ref.skipWs, hb]

private theorem skipWsComments_natToBytes_append (n : Nat) (rest : List UInt8) :
    Kissat.Ref.skipWsComments (natToBytes n ++ rest) = natToBytes n ++ rest := by
  obtain ⟨hne, hdig⟩ := natToBytes_digits n
  rcases hnb : natToBytes n with _ | ⟨b, bs⟩
  · exact absurd hnb hne
  · have hd := hdig b (by simp [hnb])
    have hws : Kissat.Ref.isDimacsWs b = false := isDimacsWs_of_digit hd
    have hne99 : (b == 99) = false := by
      simp [Kissat.Ref.isDimacsDigit] at hd
      rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hd
    simp [Kissat.Ref.skipWsComments, Kissat.Ref.skipWsCommentsAux, hws, hne99]

private theorem parseDigitsAux_natToBytes_append (n acc : Nat) (tail : List UInt8)
    (hbd : acc * 10 ^ (natToBytes n).length + n < Kissat.Ref.dimacsBound) :
    Kissat.Ref.parseDigitsAux acc (natToBytes n ++ tail) =
      Kissat.Ref.parseDigitsAux (acc * 10 ^ (natToBytes n).length + n) tail := by
  induction n using Nat.strongRecOn generalizing acc tail with
  | ind n ih =>
    by_cases h10 : n < 10
    · rw [natToBytes_lt_10 h10, List.singleton_append]
      have hd : Kissat.Ref.isDimacsDigit (48 + n).toUInt8 = true := by
        rw [isDimacsDigit_iff_toNat]
        have hlt256 : 48 + n < 256 := by omega
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256]
        omega
      have hto : (48 + n).toUInt8.toNat - 48 = n := by
        have : (48 + n) < 256 := by omega
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt this]
      have hbd1 : acc * 10 + n < Kissat.Ref.dimacsBound := by
        have hlen1 : (natToBytes n).length = 1 := by
          rw [natToBytes_lt_10 h10, List.length_singleton]
        rw [hlen1, Nat.pow_one] at hbd
        exact hbd
      rw [Kissat.Ref.parseDigitsAux]
      simp only [hd, ↓reduceIte, hto, hbd1, List.length_singleton, Nat.pow_one]
    · have hn10 : 10 ≤ n := Nat.le_of_not_lt h10
      rw [natToBytes_ge_10 hn10, List.append_assoc, List.singleton_append]
      have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      have hpow : 10 ^ ((natToBytes (n / 10)).length + 1) =
          10 ^ (natToBytes (n / 10)).length * 10 := Nat.pow_succ 10 _
      have hdiv : n / 10 * 10 + n % 10 = n := Nat.div_add_mod' n 10
      have hbd0 : acc * (10 ^ (natToBytes (n / 10)).length * 10) + n <
          Kissat.Ref.dimacsBound := by
        rw [natToBytes_ge_10 hn10, List.length_append, List.length_singleton, hpow] at hbd
        exact hbd
      rw [← Nat.mul_assoc] at hbd0
      have hbd_tot : (acc * 10 ^ (natToBytes (n / 10)).length + n / 10) * 10 + n % 10 <
          Kissat.Ref.dimacsBound := by
        rw [Nat.add_mul, Nat.add_assoc, hdiv]
        exact hbd0
      have hbd' : acc * 10 ^ (natToBytes (n / 10)).length + n / 10 < Kissat.Ref.dimacsBound := by
        omega
      rw [ih (n / 10) hlt acc ((48 + n % 10).toUInt8 :: tail) hbd']
      have hd : Kissat.Ref.isDimacsDigit (48 + n % 10).toUInt8 = true := by
        rw [isDimacsDigit_iff_toNat]
        have hlt256 : 48 + n % 10 < 256 := by omega
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256]
        omega
      have hto : (48 + n % 10).toUInt8.toNat - 48 = n % 10 := by
        have : (48 + n % 10) < 256 := by omega
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt this]
      rw [Kissat.Ref.parseDigitsAux]
      simp only [hd, ↓reduceIte, hto, hbd_tot, List.length_append,
        List.length_singleton, hpow]
      congr 1
      rw [← Nat.mul_assoc, Nat.add_mul, Nat.add_assoc, hdiv]

private theorem parseNat_eq_parseDigitsAux0 {b : UInt8} (bs : List UInt8)
    (hb : Kissat.Ref.isDimacsDigit b = true) :
    Kissat.Ref.parseNat (b :: bs) = Kissat.Ref.parseDigitsAux 0 (b :: bs) := by
  have hb' : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := (isDimacsDigit_iff_toNat b).mp hb
  have hbd : b.toNat - 48 < Kissat.Ref.dimacsBound := by
    have : Kissat.Ref.dimacsBound = 2 ^ 28 := rfl; omega
  rw [Kissat.Ref.parseNat, Kissat.Ref.parseDigitsAux]
  simp only [hb, ↓reduceIte, Nat.zero_mul, Nat.zero_add, hbd]

private theorem parseNat_natToBytes_ws (n : Nat) (w : UInt8) (rest : List UInt8)
    (hn : n < Kissat.Ref.dimacsBound) (hw : Kissat.Ref.isDimacsWs w = true) :
    Kissat.Ref.parseNat (natToBytes n ++ w :: rest) = some (n, w :: rest) := by
  obtain ⟨hne, hdig⟩ := natToBytes_digits n
  rcases hnb : natToBytes n with _ | ⟨b0, bs0⟩
  · exact absurd hnb hne
  · have hb0 : Kissat.Ref.isDimacsDigit b0 = true := hdig b0 (by simp [hnb])
    rw [List.cons_append, parseNat_eq_parseDigitsAux0 _ hb0, ← List.cons_append, ← hnb]
    rw [parseDigitsAux_natToBytes_append n 0 (w :: rest) (by simpa using hn)]
    rw [Nat.zero_mul, Nat.zero_add, Kissat.Ref.parseDigitsAux]
    simp [isDimacsDigit_of_ws hw, hw]

private theorem parseHeader_coneHdr (nv nc : Nat) (body : List UInt8)
    (hnv : nv < Kissat.Ref.dimacsBound) (hnc : nc < Kissat.Ref.dimacsBound) :
    Kissat.Ref.parseHeader
      (dimacsHeaderPrefix ++ natToBytes nv ++ [asciiSpace] ++ natToBytes nc ++
        [asciiNewline] ++ body) =
      some (nv, nc, 10 :: body) := by
  rw [show dimacsHeaderPrefix = [112, 32, 99, 110, 102, 32] from rfl,
    show asciiSpace = 32 from rfl, show asciiNewline = 10 from rfl]
  simp only [Kissat.Ref.parseHeader, List.append_assoc, List.cons_append, List.nil_append]
  have hsw0 : Kissat.Ref.skipWsComments
      (112 :: 32 :: 99 :: 110 :: 102 :: 32 ::
        (natToBytes nv ++ 32 :: (natToBytes nc ++ 10 :: body))) =
      112 :: 32 :: 99 :: 110 :: 102 :: 32 ::
        (natToBytes nv ++ 32 :: (natToBytes nc ++ 10 :: body)) := rfl
  have hws1 : Kissat.Ref.skipWs1
      (32 :: 99 :: 110 :: 102 :: 32 ::
        (natToBytes nv ++ 32 :: (natToBytes nc ++ 10 :: body))) =
      some (99 :: 110 :: 102 :: 32 ::
        (natToBytes nv ++ 32 :: (natToBytes nc ++ 10 :: body))) := rfl
  have hws2 : Kissat.Ref.skipWs1
      (32 :: (natToBytes nv ++ 32 :: (natToBytes nc ++ 10 :: body))) =
      some (natToBytes nv ++ 32 :: (natToBytes nc ++ 10 :: body)) := by
    simp [Kissat.Ref.skipWs1, show Kissat.Ref.isDimacsWs 32 = true by decide,
      skipWs_natToBytes_append]
  have hp1 := parseNat_natToBytes_ws nv 32 (natToBytes nc ++ 10 :: body)
    hnv (by decide : Kissat.Ref.isDimacsWs 32 = true)
  have hws3 : Kissat.Ref.skipWs1 (32 :: (natToBytes nc ++ 10 :: body)) =
      some (natToBytes nc ++ 10 :: body) := by
    simp [Kissat.Ref.skipWs1, show Kissat.Ref.isDimacsWs 32 = true by decide,
      skipWs_natToBytes_append]
  have hp2 := parseNat_natToBytes_ws nc 10 body
    hnc (by decide : Kissat.Ref.isDimacsWs 10 = true)
  rw [hsw0]
  simp only [Bind.bind, Option.bind, hws1, hws2, hp1, hws3, hp2]

private theorem skipWsComments_cons_ws {w : UInt8} {bs : List UInt8}
    (hw : Kissat.Ref.isDimacsWs w = true) :
    Kissat.Ref.skipWsComments (w :: bs) = Kissat.Ref.skipWsComments bs := by
  simp [Kissat.Ref.skipWsComments, Kissat.Ref.skipWsCommentsAux, hw]

private theorem parseClauseAux_cons_ws {fuel mv : Nat} {acc : List (Literal Nat)}
    {w : UInt8} {bs : List UInt8} (hw : Kissat.Ref.isDimacsWs w = true) :
    Kissat.Ref.parseClauseAux (fuel + 1) mv acc (w :: bs) =
      Kissat.Ref.parseClauseAux (fuel + 1) mv acc bs := by
  rw [Kissat.Ref.parseClauseAux, skipWsComments_cons_ws hw]
  cases hsw : Kissat.Ref.skipWsComments bs <;> simp [Kissat.Ref.parseClauseAux, hsw]

private theorem encodeDimacsLit_len_ge2 (l : Literal Nat) : 2 ≤ (encodeDimacsLit l).length := by
  unfold encodeDimacsLit
  have hp := natToBytes_length_pos l.1
  cases l.2 <;> simp <;> omega

private theorem parseClauseAux_encodeLits {ls : List (Literal Nat)} {fuel mv : Nat}
    {acc : List (Literal Nat)} {rest : List UInt8}
    (hmv : mv < Kissat.Ref.dimacsBound) (hls : ∀ l ∈ ls, 1 ≤ l.1 ∧ l.1 ≤ mv)
    (hfuel : (ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)).length < fuel) :
    Kissat.Ref.parseClauseAux fuel mv acc
        (ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)) =
      some (CNF.Clause.ofLiterals (acc.reverse ++ ls), 10 :: rest) := by
  induction ls generalizing fuel acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.flatMap_nil, List.nil_append, List.cons_append, List.append_nil]
      rw [show asciiZero = 48 from rfl, show asciiNewline = 10 from rfl]
      have hsw0 : Kissat.Ref.skipWsComments (48 :: 10 :: rest) = 48 :: 10 :: rest := rfl
      have hpn0 : Kissat.Ref.parseNat (48 :: 10 :: rest) = some (0, 10 :: rest) := rfl
      rw [Kissat.Ref.parseClauseAux, hsw0]
      split
      · next h => cases h
      · next h => cases h
      · next h => cases h; rw [hpn0]; simp
  | cons l ls ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨v, pol⟩ := l
      obtain ⟨hv1, hvm⟩ := hls (v, pol) (by simp)
      have hv_lt : v < Kissat.Ref.dimacsBound := Nat.lt_of_le_of_lt hvm hmv
      have hls' : ∀ x ∈ ls, 1 ≤ x.1 ∧ x.1 ≤ mv := fun x hx => hls x (by simp [hx])
      let tail := ls.flatMap encodeDimacsLit ++ ([asciiZero, asciiNewline] ++ rest)
      have hlen_lit := encodeDimacsLit_len_ge2 (v, pol)
      have hfuel' : tail.length < fuel := by
        have hlen_full : (((v, pol) :: ls).flatMap encodeDimacsLit ++
            ([asciiZero, asciiNewline] ++ rest)).length =
            (encodeDimacsLit (v, pol)).length + tail.length := by
          dsimp only [tail]
          simp [List.flatMap_cons, List.append_assoc]
        omega
      have hcond : (1 ≤ v && v ≤ mv) = true := by simp [hv1, hvm]
      have hpn := parseNat_natToBytes_ws v 32 tail hv_lt
        (by decide : Kissat.Ref.isDimacsWs 32 = true)
      simp only [List.flatMap_cons, List.append_assoc]
      change Kissat.Ref.parseClauseAux (fuel + 1) mv acc
        (encodeDimacsLit (v, pol) ++ tail) = _
      cases pol with
      | false =>
        have henc : encodeDimacsLit (v, false) ++ tail = 45 :: (natToBytes v ++ 32 :: tail) := by
          simp [encodeDimacsLit, asciiMinus, asciiSpace]
        rw [henc, Kissat.Ref.parseClauseAux]
        have hsw45 : Kissat.Ref.skipWsComments (45 :: (natToBytes v ++ 32 :: tail)) =
            45 :: (natToBytes v ++ 32 :: tail) := rfl
        rw [hsw45]
        simp only [hpn, hcond, ↓reduceIte]
        cases fuel with
        | zero => omega
        | succ fuel' =>
          rw [parseClauseAux_cons_ws (by decide : Kissat.Ref.isDimacsWs 32 = true)]
          rw [ih hls' hfuel']
          simp [List.reverse_cons, List.append_assoc]
      | true =>
        have henc : encodeDimacsLit (v, true) ++ tail = natToBytes v ++ 32 :: tail := by
          simp [encodeDimacsLit, asciiSpace]
        rw [henc]
        have hsw := skipWsComments_natToBytes_append v (32 :: tail)
        obtain ⟨hne, hdig⟩ := natToBytes_digits v
        rcases hnb : natToBytes v with _ | ⟨b, bs_v⟩
        · exact absurd hnb hne
        · have hb_ne45 : b ≠ 45 := digit_ne_45 (hdig b (by simp [hnb]))
          rw [hnb, List.cons_append] at hsw hpn
          rw [List.cons_append, Kissat.Ref.parseClauseAux, hsw]
          split
          · next heq => exact absurd heq (by simp)
          · next heq =>
            cases heq
            exact absurd rfl hb_ne45
          · next heq =>
            cases heq
            rw [hpn]
            cases v with
            | zero => omega
            | succ k =>
              simp only [hcond, ↓reduceIte]
              cases fuel with
              | zero => omega
              | succ fuel' =>
                rw [parseClauseAux_cons_ws (by decide : Kissat.Ref.isDimacsWs 32 = true)]
                rw [ih hls' hfuel']
                simp [List.reverse_cons, List.append_assoc]

private theorem parseClauses_encodeDimacsClauses {mv : Nat} {cls : List (CNF.Clause Nat)}
    (accCnf : CNF Nat) (hmv : mv < Kissat.Ref.dimacsBound)
    (hcls : ∀ cl ∈ cls, ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv) :
    Kissat.Ref.parseClauses mv cls.length accCnf (10 :: cls.flatMap encodeDimacsClause) =
      some (cls.foldl CNF.add accCnf) := by
  induction cls generalizing accCnf with
  | nil =>
    simp only [List.length_nil, List.flatMap_nil, List.foldl_nil]
    rw [Kissat.Ref.parseClauses]
    simp [show Kissat.Ref.skipWsComments [10] = [] from rfl]
  | cons cl cls ih =>
    simp only [List.length_cons, List.flatMap_cons]
    have hpc : Kissat.Ref.parseClause mv
        (10 :: (encodeDimacsClause cl ++ cls.flatMap encodeDimacsClause)) =
        some (cl, 10 :: cls.flatMap encodeDimacsClause) := by
      unfold Kissat.Ref.parseClause
      rw [parseClauseAux_cons_ws (by decide : Kissat.Ref.isDimacsWs 10 = true)]
      have hlen : (cl.literals.flatMap encodeDimacsLit ++
          ([asciiZero, asciiNewline] ++ cls.flatMap encodeDimacsClause)).length <
          (10 :: (encodeDimacsClause cl ++ cls.flatMap encodeDimacsClause)).length + 1 := by
        unfold encodeDimacsClause
        simp only [List.length_cons, List.length_append]
        omega
      have henc_cl : encodeDimacsClause cl ++ cls.flatMap encodeDimacsClause =
          cl.literals.flatMap encodeDimacsLit ++
            ([asciiZero, asciiNewline] ++ cls.flatMap encodeDimacsClause) := by
        unfold encodeDimacsClause; rw [List.append_assoc]
      rw [show Kissat.Ref.parseClauseAux
          ((10 :: (encodeDimacsClause cl ++ cls.flatMap encodeDimacsClause)).length + 1) mv []
          (encodeDimacsClause cl ++ cls.flatMap encodeDimacsClause) =
          Kissat.Ref.parseClauseAux
          ((10 :: (encodeDimacsClause cl ++ cls.flatMap encodeDimacsClause)).length + 1) mv []
          (cl.literals.flatMap encodeDimacsLit ++
            ([asciiZero, asciiNewline] ++ cls.flatMap encodeDimacsClause))
        from congrArg _ henc_cl]
      rw [parseClauseAux_encodeLits (acc := []) hmv (fun l hl => hcls cl (by simp) l hl) hlen]
      simp
    rw [Kissat.Ref.parseClauses]
    simp only [Bind.bind, Option.bind, hpc]
    exact ih (accCnf.add cl) (fun c hc l hl => hcls c (by simp [hc]) l hl)

public theorem parseDimacs_coneCnf1
    (nv : Nat) (cls : List (CNF.Clause Nat))
    (hnv : nv < Kissat.Ref.dimacsBound)
    (hnc : cls.length < Kissat.Ref.dimacsBound)
    (hcls : ∀ cl ∈ cls, ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ nv) :
    Kissat.Ref.parseDimacs
      (dimacsHeaderPrefix ++ natToBytes nv ++ [asciiSpace] ++
        natToBytes cls.length ++ [asciiNewline] ++
        cls.flatMap encodeDimacsClause) =
      some (cls.foldl CNF.add CNF.empty) := by
  unfold Kissat.Ref.parseDimacs
  rw [parseHeader_coneHdr nv cls.length (cls.flatMap encodeDimacsClause) hnv hnc]
  exact parseClauses_encodeDimacsClauses CNF.empty hnv hcls

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
