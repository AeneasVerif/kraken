/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.Base

/-!
# Shared Pure Helper Lemmas for `Proofs.Dimacs` (`Proofs.Dimacs.Basic`)

Pure BitVec, byte-decoding, parser-bound, and model-checker lemmas used across the
per-function WP proofs in `Proofs/Dimacs/*.lean` (zero `Src.*` imports, zero `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open Std.Sat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Dimacs

/-! ## 1. BitVec, `UInt8`, and cursor arithmetic helpers -/

public theorem u8_toBitVec_zext64 (b : UInt8) :
    b.toBitVec.setWidth 64 = BitVec.ofNat 64 b.toNat := by grind

private theorem u8_toBitVec_zext32 (b : UInt8) :
    b.toBitVec.setWidth 32 = BitVec.ofNat 32 b.toNat := by grind

public theorem u8_toBitVec_toNat (b : UInt8) : b.toBitVec.toNat = b.toNat :=
  UInt8.toNat_toBitVec b

private theorem u8_le_iff_toNat {a b : UInt8} : (a ≤ b) ↔ a.toNat ≤ b.toNat := Iff.rfl

private theorem bv64_u8_eq {b k : UInt8} :
    BitVec.ofNat 64 b.toNat = BitVec.ofNat 64 k.toNat ↔ b = k := by grind

private theorem bv32_u8_eq {b k : UInt8} :
    BitVec.ofNat 32 b.toNat = BitVec.ofNat 32 k.toNat ↔ b = k := by grind

public theorem bv64_add1_eq_add_succ {base : BitVec 64} {k : Nat} :
    base + BitVec.ofNat 64 k + 1#64 = base + BitVec.ofNat 64 (k + 1) := by
  grind

public theorem isWsWord_ofUInt8 (b : UInt8) :
    isWsWord (BitVec.ofNat 64 b.toNat) = isDimacsWs b := by
  unfold isWsWord isDimacsWs; grind [BitVec.ule]

public theorem isDigitWord_ofUInt8 (b : UInt8) :
    isDigitWord (BitVec.ofNat 64 b.toNat) = isDimacsDigit b := by
  unfold isDigitWord isDimacsDigit; grind [BitVec.ule]

public theorem i8_sext32_sgt_zero (b : UInt8) :
    (0#32).slt (b.toBitVec.signExtend 32) = i8BytePos b := by
  grind [i8BytePos, BitVec.slt]

public theorem i8_sext32_slt_zero (b : UInt8) :
    (b.toBitVec.signExtend 32).slt 0#32 = i8ByteNeg b := by
  grind [i8ByteNeg, BitVec.slt]

private theorem bv64_add_ofNat_toNat {base : BitVec 64} {n : Nat}
    (h : base.toNat + n < 2 ^ 64) :
    (base + BitVec.ofNat 64 n).toNat = base.toNat + n := by
  grind

private theorem cursor_ult_eq {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 i).ult (base + BitVec.ofNat 64 n) = decide (i < n) := by
  grind [BitVec.ult]

private theorem cursor_ule_rev_eq {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 n).ule (base + BitVec.ofNat 64 i) = decide (i = n) := by
  grind [BitVec.ule]

private theorem cursor_sub_eq {base : BitVec 64} {i n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (base + BitVec.ofNat 64 n) - (base + BitVec.ofNat 64 i) = BitVec.ofNat 64 (n - i) := by
  grind

public theorem cursor_lt_of_mod_lt {base : BitVec 64} {k n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hk : k ≤ n)
    (hlt : (base.toNat + k) % 2 ^ 64 < (base.toNat + n) % 2 ^ 64) : k < n := by
  let _ := hfit; grind

public theorem cursor_eq_of_not_mod_lt {base : BitVec 64} {k n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hk : k ≤ n)
    (hle : ¬(base.toNat + k) % 2 ^ 64 < (base.toNat + n) % 2 ^ 64) : k = n := by
  grind

public theorem cursor_eq_of_mod_le {base cur : BitVec 64} {k n : Nat}
    (hcur : cur = base + BitVec.ofNat 64 k) (hfit : base.toNat + n < 2 ^ 64) (hk : k ≤ n)
    (hle : (base.toNat + n) % 2 ^ 64 ≤ cur.toNat) : k = n := by
  grind

public theorem cursor_lt_of_not_mod_le {base cur : BitVec 64} {k n : Nat}
    (hcur : cur = base + BitVec.ofNat 64 k) (hfit : base.toNat + n < 2 ^ 64) (hk : k ≤ n)
    (hlt : ¬(base.toNat + n) % 2 ^ 64 ≤ cur.toNat) : k < n := by
  grind

public theorem cursor_eq_of_mod_le_nat {base : BitVec 64} {k n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hk : k ≤ n)
    (hle : (base.toNat + n) % 2 ^ 64 ≤ (base.toNat + k) % 2 ^ 64) : k = n := by
  grind

public theorem cursor_lt_of_not_mod_le_nat {base : BitVec 64} {k n : Nat}
    (hfit : base.toNat + n < 2 ^ 64) (hk : k ≤ n)
    (hlt : ¬(base.toNat + n) % 2 ^ 64 ≤ (base.toNat + k) % 2 ^ 64) : k < n := by
  let _ := hfit; grind

public theorem drop_eq_cons_of_lt {α : Type _} {bs : List α} {i : Nat} (hi : i < bs.length) :
    bs.drop i = bs[i] :: bs.drop (i + 1) := by
  simp

public theorem bv_encode_neg_lit (v : Nat) (hv1 : 1 ≤ v) (hv : v < dimacsBound) :
    ((BitVec.ofNat 64 v - 1#64) <<< (1 : Nat)) ||| 1#64 =
      BitVec.ofNat 64 (mkLit (v - 1) false) := by
  unfold dimacsBound mkLit at *
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem bv_encode_pos_lit (v : Nat) (hv1 : 1 ≤ v) (hv : v < dimacsBound) :
    (BitVec.ofNat 64 v - 1#64) <<< (1 : Nat) = BitVec.ofNat 64 (mkLit (v - 1) true) := by
  unfold dimacsBound mkLit at *; grind

public theorem bv_lit_var_addr {l : Nat} (hl : l < 2 * dimacsBound) :
    ((BitVec.ofNat 64 l >>> (1 : Nat)) <<< (1 : Nat)) = BitVec.ofNat 64 (2 * litVar l) := by
  unfold dimacsBound litVar at *; grind

public theorem bv_lit_sign_zero_iff {l : Nat} (hl : l < 2 * dimacsBound) :
    (BitVec.ofNat 64 l &&& 1#64 = 0#64) ↔ litSign l = false := by
  unfold dimacsBound litSign at *; grind

/-! ## 2. Pure DIMACS parser bounds & stepping helpers -/

private theorem dimacs_isDimacsWs_eq : Dimacs.isDimacsWs = isDimacsWs := rfl
private theorem dimacs_isDimacsDigit_eq : Dimacs.isDimacsDigit = isDimacsDigit := rfl
private theorem dimacs_dimacsBound_eq : Dimacs.dimacsBound = dimacsBound := rfl
private theorem dimacs_skipWsComments_eq : Dimacs.skipWsComments = skipWsComments := rfl
private theorem dimacs_parseNat_eq : Dimacs.parseNat = parseNat := rfl

private theorem skipWsCommentsAux_true_cons (c : UInt8) (bs : List UInt8) :
    skipWsCommentsAux true (c :: bs) =
      if c = 10 then skipWsCommentsAux false bs else skipWsCommentsAux true bs := by
  by_cases h : c = 10
  · subst h; rfl
  · simp only [h, ↓reduceIte]; dsimp only [skipWsCommentsAux]
    rw [Dimacs.skipWsCommentsAux.eq_3]; exact h

private theorem skipWsCommentsAux_false_cons (b : UInt8) (bs : List UInt8) :
    skipWsCommentsAux false (b :: bs) =
      if isDimacsWs b then skipWsCommentsAux false bs
      else if b == 99 then skipWsCommentsAux true bs else b :: bs := rfl

private theorem skipWsCommentsAux_length_le (inC : Bool) (bs : List UInt8) :
    (skipWsCommentsAux inC bs).length ≤ bs.length := by
  induction bs generalizing inC with
  | nil => cases inC <;> simp [skipWsCommentsAux, Dimacs.skipWsCommentsAux]
  | cons b bs ih =>
    cases inC
    · rw [skipWsCommentsAux_false_cons]; grind
    · rw [skipWsCommentsAux_true_cons]; split <;> exact Nat.le_trans (ih _) (by simp)

private theorem skipWsComments_length_le (bs : List UInt8) :
    (skipWsComments bs).length ≤ bs.length :=
  skipWsCommentsAux_length_le false bs

public theorem skipWsComments_drop_ws {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hws : isDimacsWs bs[k] = true) :
    skipWsComments (bs.drop (k + 1)) = skipWsComments (bs.drop k) := by
  rw [drop_eq_cons_of_lt hk]
  simp only [skipWsComments, skipWsCommentsAux_false_cons, hws, ↓reduceIte]

public theorem skipWsComments_drop_comment {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hc : bs[k] = 99) :
    skipWsCommentsAux true (bs.drop (k + 1)) = skipWsComments (bs.drop k) := by
  rw [drop_eq_cons_of_lt hk]
  have hnw : isDimacsWs 99 = false := by decide
  simp only [skipWsComments, skipWsCommentsAux_false_cons, hc, hnw, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte]

public theorem skipWsComments_drop_stop {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hnw : isDimacsWs bs[k] = false) (hnc : bs[k] ≠ 99) :
    skipWsComments (bs.drop k) = bs.drop k := by
  unfold skipWsComments
  rw [drop_eq_cons_of_lt hk, skipWsCommentsAux_false_cons, hnw]
  simp [hnc]

public theorem skipWsCommentsAux_true_step {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    (if bs[k] = 10 then skipWsComments (bs.drop (k + 1))
      else skipWsCommentsAux true (bs.drop (k + 1))) =
    skipWsCommentsAux true (bs.drop k) := by
  rw [drop_eq_cons_of_lt hk]
  by_cases h10 : bs[k] = 10
  · simp only [h10, ↓reduceIte]; rfl
  · simp only [h10, ↓reduceIte]; symm
    dsimp only [skipWsCommentsAux]; exact Dimacs.skipWsCommentsAux.eq_3 _ _ h10

public theorem skipWsCommentsAux_true_eof {bs : List UInt8} {k : Nat} (hk : k = bs.length) :
    skipWsCommentsAux true (bs.drop k) = [] := by
  subst hk; simp [skipWsCommentsAux, Dimacs.skipWsCommentsAux]

public theorem skipWsComments_eof {bs : List UInt8} {k : Nat} (hk : k = bs.length) :
    skipWsComments (bs.drop k) = [] := by
  subst hk; simp [skipWsComments, skipWsCommentsAux, Dimacs.skipWsCommentsAux]

public theorem skipWs_eof {bs : List UInt8} {k : Nat} (hk : k = bs.length) :
    skipWs (bs.drop k) = [] := by
  subst hk; simp [skipWs, Dimacs.skipWs]

public theorem skipWs_drop_ws {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hws : isDimacsWs bs[k] = true) :
    skipWs (bs.drop (k + 1)) = skipWs (bs.drop k) := by
  rw [drop_eq_cons_of_lt hk]
  simp [skipWs, Dimacs.skipWs, dimacs_isDimacsWs_eq, hws]

public theorem skipWs_drop_stop {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hnw : isDimacsWs bs[k] = false) :
    skipWs (bs.drop k) = bs.drop k := by
  rw [drop_eq_cons_of_lt hk]
  simp [skipWs, Dimacs.skipWs, dimacs_isDimacsWs_eq, hnw]

public theorem skipWs1_eof {bs : List UInt8} {k : Nat} (hk : k = bs.length) :
    skipWs1 (bs.drop k) = none := by
  subst hk; simp [skipWs1]

public theorem skipWs1_cons_ws {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hws : isDimacsWs bs[k] = true) :
    skipWs1 (bs.drop k) = some (skipWs (bs.drop (k + 1))) := by
  rw [drop_eq_cons_of_lt hk]; simp [skipWs1, hws]

public theorem skipWs1_cons_nonws {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hnw : isDimacsWs bs[k] = false) :
    skipWs1 (bs.drop k) = none := by
  rw [drop_eq_cons_of_lt hk]; simp [skipWs1, hnw]

public theorem parseDigitsAux_eof {acc : Nat} {bs : List UInt8} {k : Nat} (hk : k = bs.length) :
    parseDigitsAux acc (bs.drop k) = some (acc, []) := by
  subst hk; simp [parseDigitsAux, Dimacs.parseDigitsAux]

public theorem parseDigitsAux_digit_step {acc : Nat} {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hd : isDimacsDigit bs[k] = true) :
    parseDigitsAux acc (bs.drop k) =
      if acc * 10 + (bs[k].toNat - 48) < dimacsBound then
        parseDigitsAux (acc * 10 + (bs[k].toNat - 48)) (bs.drop (k + 1))
      else none := by
  rw [drop_eq_cons_of_lt hk]; dsimp only [parseDigitsAux]
  rw [Dimacs.parseDigitsAux.eq_2, dimacs_isDimacsDigit_eq, dimacs_dimacsBound_eq]
  simp [hd]

public theorem parseDigitsAux_ws_stop {acc : Nat} {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hd : isDimacsDigit bs[k] = false) (hws : isDimacsWs bs[k] = true) :
    parseDigitsAux acc (bs.drop k) = some (acc, bs.drop k) := by
  rw [drop_eq_cons_of_lt hk]
  simp [parseDigitsAux, Dimacs.parseDigitsAux, dimacs_isDimacsDigit_eq, dimacs_isDimacsWs_eq,
    hd, hws]

public theorem parseDigitsAux_other_fail {acc : Nat} {bs : List UInt8} {k : Nat}
    (hk : k < bs.length) (hd : isDimacsDigit bs[k] = false) (hnw : isDimacsWs bs[k] = false) :
    parseDigitsAux acc (bs.drop k) = none := by
  rw [drop_eq_cons_of_lt hk]
  simp [parseDigitsAux, Dimacs.parseDigitsAux, dimacs_isDimacsDigit_eq, dimacs_isDimacsWs_eq,
    hd, hnw]

public theorem bv64_digit_sub48 (b : UInt8) (hd : isDimacsDigit b = true) :
    BitVec.ofNat 64 b.toNat - 48#64 = BitVec.ofNat 64 (b.toNat - 48) := by
  unfold isDimacsDigit at hd; grind

public theorem bv64_acc_step (acc : Nat) (b : UInt8) (ha : acc < dimacsBound)
    (hd : isDimacsDigit b = true) :
    BitVec.ofNat 64 acc * 10#64 + (BitVec.ofNat 64 b.toNat - 48#64) =
      BitVec.ofNat 64 (acc * 10 + (b.toNat - 48)) := by
  unfold dimacsBound isDimacsDigit at *; grind

public theorem bv64_acc_ge_bound {acc : Nat} {b : UInt8} (ha : acc < dimacsBound)
    (hd : isDimacsDigit b = true)
    (hge : BitVec.toNat (268435456 : BitVec 64) ≤
      (acc % 2 ^ 64 * BitVec.toNat (10 : BitVec 64) +
        (2 ^ 64 - BitVec.toNat (48 : BitVec 64) + b.toNat)) % 2 ^ 64) :
    ¬acc * 10 + (b.toNat - 48) < dimacsBound := by
  let _ := ha; unfold dimacsBound isDimacsDigit at *; grind

public theorem bv64_acc_lt_bound {acc : Nat} {b : UInt8} (ha : acc < dimacsBound)
    (hd : isDimacsDigit b = true)
    (hlt : ¬BitVec.toNat (268435456 : BitVec 64) ≤
      (acc % 2 ^ 64 * BitVec.toNat (10 : BitVec 64) +
        (2 ^ 64 - BitVec.toNat (48 : BitVec 64) + b.toNat)) % 2 ^ 64) :
    acc * 10 + (b.toNat - 48) < dimacsBound := by
  unfold dimacsBound isDimacsDigit at *; grind

public def parseHeaderAfterP (bs1 : List UInt8) : Option (Nat × Nat × List UInt8) := do
  let bs2 ← skipWs1 bs1
  match bs2 with
  | 99 :: 110 :: 102 :: bs3 =>
    let bs4 ← skipWs1 bs3
    let (mv, bs5) ← parseNat bs4
    let bs6 ← skipWs1 bs5
    let (nc, bs7) ← parseNat bs6
    some (mv, nc, bs7)
  | _ => none

public theorem parseHeader_of_sw_nil {bs : List UInt8} (h : skipWsComments bs = []) :
    parseHeader bs = none := by
  simp [parseHeader, h]

public theorem parseHeader_of_sw_ne112 {bs rest : List UInt8} {b : UInt8}
    (h : skipWsComments bs = b :: rest) (hne : b ≠ 112) :
    parseHeader bs = none := by
  simp [parseHeader, h, hne]

public theorem parseHeader_of_sw_112 {bs rest : List UInt8}
    (h : skipWsComments bs = 112 :: rest) :
    parseHeader bs = parseHeaderAfterP rest := by
  simp [parseHeader, parseHeaderAfterP, h]; rfl

public theorem parseHeaderAfterP_of_none {bs1 : List UInt8} (h1 : skipWs1 bs1 = none) :
    parseHeaderAfterP bs1 = none := by
  simp [parseHeaderAfterP, h1]

public theorem parseHeaderAfterP_of_short {bs1 bs2 : List UInt8} (h1 : skipWs1 bs1 = some bs2)
    (hs : bs2.length < 3) :
    parseHeaderAfterP bs1 = none := by
  rcases bs2 with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [parseHeaderAfterP, h1]
  · simp [parseHeaderAfterP, h1]
  · simp [parseHeaderAfterP, h1]
  · simp at hs; omega

public theorem parseHeaderAfterP_of_ne {bs1 bs3 : List UInt8} {a b c : UInt8}
    (h1 : skipWs1 bs1 = some (a :: b :: c :: bs3)) (hne : a ≠ 99 ∨ b ≠ 110 ∨ c ≠ 102) :
    parseHeaderAfterP bs1 = none := by
  simp only [parseHeaderAfterP, h1, bind, Option.bind]
  rcases hne with h | h | h <;> simp [h]

private theorem parseHeaderAfterP_of_cnf {bs1 bs3 : List UInt8}
    (h1 : skipWs1 bs1 = some (99 :: 110 :: 102 :: bs3)) :
    parseHeaderAfterP bs1 = (do
      let bs4 ← skipWs1 bs3
      let (mv, bs5) ← parseNat bs4
      let bs6 ← skipWs1 bs5
      let (nc, bs7) ← parseNat bs6
      some (mv, nc, bs7)) := by
  simp [parseHeaderAfterP, h1]

public theorem parseHeaderAfterP_cnf_ws2_none {bs1 bs3 : List UInt8}
    (h1 : skipWs1 bs1 = some (99 :: 110 :: 102 :: bs3))
    (h2 : skipWs1 bs3 = none) :
    parseHeaderAfterP bs1 = none := by
  simp [parseHeaderAfterP, h1, h2]

public theorem parseHeaderAfterP_cnf_nat1_none {bs1 bs3 bs4 : List UInt8}
    (h1 : skipWs1 bs1 = some (99 :: 110 :: 102 :: bs3))
    (h2 : skipWs1 bs3 = some bs4)
    (h3 : parseNat bs4 = none) :
    parseHeaderAfterP bs1 = none := by
  simp [parseHeaderAfterP, h1, h2, h3]

public theorem parseHeaderAfterP_cnf_ws3_none {bs1 bs3 bs4 bs5 : List UInt8} {mv : Nat}
    (h1 : skipWs1 bs1 = some (99 :: 110 :: 102 :: bs3))
    (h2 : skipWs1 bs3 = some bs4)
    (h3 : parseNat bs4 = some (mv, bs5))
    (h4 : skipWs1 bs5 = none) :
    parseHeaderAfterP bs1 = none := by
  simp [parseHeaderAfterP, h1, h2, h3, h4]

public theorem parseHeaderAfterP_cnf_nat2_none {bs1 bs3 bs4 bs5 bs6 : List UInt8} {mv : Nat}
    (h1 : skipWs1 bs1 = some (99 :: 110 :: 102 :: bs3))
    (h2 : skipWs1 bs3 = some bs4)
    (h3 : parseNat bs4 = some (mv, bs5))
    (h4 : skipWs1 bs5 = some bs6)
    (h5 : parseNat bs6 = none) :
    parseHeaderAfterP bs1 = none := by
  simp [parseHeaderAfterP, h1, h2, h3, h4, h5]

public theorem parseHeaderAfterP_cnf_some {bs1 bs3 bs4 bs5 bs6 bs7 : List UInt8} {mv nc : Nat}
    (h1 : skipWs1 bs1 = some (99 :: 110 :: 102 :: bs3))
    (h2 : skipWs1 bs3 = some bs4)
    (h3 : parseNat bs4 = some (mv, bs5))
    (h4 : skipWs1 bs5 = some bs6)
    (h5 : parseNat bs6 = some (nc, bs7)) :
    parseHeaderAfterP bs1 = some (mv, nc, bs7) := by
  simp [parseHeaderAfterP, h1, h2, h3, h4, h5]

private theorem skipWsComments_drop_idx {bs : List UInt8} {i0 j : Nat}
    (hdrop : bs.drop j = skipWsComments (bs.drop i0))
    (hj : j ≤ bs.length) :
    j = bs.length - (skipWsComments (bs.drop i0)).length := by
  have := congrArg List.length hdrop; grind

private theorem parseDigitsAux_lt_bound {acc : Nat} {bs : List UInt8} {v : Nat}
    {rest : List UInt8}
    (hacc : acc < dimacsBound) (h : parseDigitsAux acc bs = some (v, rest)) :
    v < dimacsBound := by
  induction bs generalizing acc with
  | nil => simp [parseDigitsAux, Dimacs.parseDigitsAux] at h; obtain ⟨rfl, _⟩ := h; exact hacc
  | cons b bs ih =>
    dsimp only [parseDigitsAux] at h
    rw [Dimacs.parseDigitsAux.eq_2, dimacs_isDimacsDigit_eq, dimacs_isDimacsWs_eq,
      dimacs_dimacsBound_eq] at h
    by_cases hd : isDimacsDigit b
    · simp only [hd, ↓reduceIte] at h; split at h
      · exact ih ‹_› h
      · cases h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h; obtain ⟨rfl, _⟩ := h; exact hacc
      · cases h

private theorem parseNat_lt_bound {bs : List UInt8} {v : Nat} {rest : List UInt8}
    (h : parseNat bs = some (v, rest)) : v < dimacsBound := by
  cases bs with
  | nil => nomatch h
  | cons b bs =>
    simp only [parseNat] at h
    by_cases hd : isDimacsDigit b
    · simp only [hd, ↓reduceIte] at h
      have := b.toNat_lt
      exact parseDigitsAux_lt_bound (by unfold dimacsBound; omega) h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      nomatch h

private theorem parseDigitsAux_length_le {acc : Nat} {bs : List UInt8} {v : Nat}
    {rest : List UInt8} (h : parseDigitsAux acc bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  induction bs generalizing acc with
  | nil =>
    simp [parseDigitsAux, Dimacs.parseDigitsAux] at h
    obtain ⟨_, rfl⟩ := h; exact Nat.le_refl _
  | cons b bs ih =>
    dsimp only [parseDigitsAux] at h
    rw [Dimacs.parseDigitsAux.eq_2, dimacs_isDimacsDigit_eq, dimacs_isDimacsWs_eq] at h
    by_cases hd : isDimacsDigit b
    · simp only [hd, ↓reduceIte] at h; split at h
      · exact Nat.le_trans (ih h) (Nat.le_succ _)
      · cases h
    · by_cases hws : isDimacsWs b <;>
        simp only [hd, hws, Bool.false_eq_true, ↓reduceIte] at h <;> cases h; exact Nat.le_refl _

private theorem parseNat_length_lt {bs : List UInt8} {v : Nat} {rest : List UInt8}
    (h : parseNat bs = some (v, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => nomatch h
  | cons b bs =>
    simp only [parseNat] at h
    split at h
    · have hle := parseDigitsAux_length_le h; simp only [List.length_cons]; omega
    · nomatch h

private theorem nextLitPure_endClause_length_lt {mv : Nat} {bs rest : List UInt8}
    (h : nextLitPure mv bs = .endClause rest) : rest.length < bs.length := by
  unfold nextLitPure at h
  have hsw_len := skipWsComments_length_le bs
  cases hsw : skipWsComments bs with
  | nil => rw [hsw] at h; cases h
  | cons b tail =>
    rw [hsw] at h hsw_len
    by_cases hb : b = 45
    · simp only [hb, beq_self_eq_true, ↓reduceIte] at h
      cases hpn : parseNat tail with
      | none => rw [hpn] at h; cases h
      | some p =>
        rcases p with ⟨v, rest'⟩; rw [hpn] at h; dsimp only at h
        by_cases hc : (1 ≤ v && v ≤ mv) = true <;> simp [hc] at h
    · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte] at h
      cases hpn : parseNat (b :: tail) with
      | none => rw [hpn] at h; cases h
      | some p =>
        rcases p with ⟨v, rest'⟩; rw [hpn] at h
        cases v with
        | zero =>
          simp only [NextLitRes.endClause.injEq] at h; subst h
          have hlt := parseNat_length_lt hpn
          omega
        | succ k => by_cases hc : k + 1 ≤ mv <;> simp [hc] at h

public theorem nextLitPure_lit_bounds {mv l : Nat} {bs rest : List UInt8}
    (h : nextLitPure mv bs = .lit l rest) :
    l < 2 * mv ∧ l < 2 * dimacsBound ∧ rest.length < bs.length := by
  unfold nextLitPure at h
  have hsw_len := skipWsComments_length_le bs
  cases hsw : skipWsComments bs with
  | nil => rw [hsw] at h; cases h
  | cons b tail =>
    rw [hsw] at h hsw_len
    by_cases hb : b = 45
    · simp only [hb, beq_self_eq_true, ↓reduceIte] at h
      cases hpn : parseNat tail with
      | none => rw [hpn] at h; cases h
      | some p =>
        rcases p with ⟨v, rest'⟩; rw [hpn] at h; dsimp only at h
        by_cases hc : (1 ≤ v && v ≤ mv) = true
        · simp only [hc, ↓reduceIte, NextLitRes.lit.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hvlt := parseNat_lt_bound hpn
          have hlen := parseNat_length_lt hpn
          simp only [mkLit, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hsw_len ⊢
          omega
        · simp [Bool.eq_false_iff.mpr hc] at h
    · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte] at h
      cases hpn : parseNat (b :: tail) with
      | none => rw [hpn] at h; cases h
      | some p =>
        rcases p with ⟨v, rest'⟩; rw [hpn] at h
        cases v with
        | zero => cases h
        | succ k =>
          by_cases hle : k + 1 ≤ mv
          · simp only [hle, ↓reduceIte, NextLitRes.lit.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hvlt := parseNat_lt_bound hpn
            have hlen := parseNat_length_lt hpn
            simp only [mkLit, ↓reduceIte] at ⊢
            omega
          · simp [hle] at h

private theorem parseClauseAux_succ_pos' {fuel mv : Nat} {acc : List (Literal Nat)}
    {b : UInt8} {bs tail : List UInt8} (hsw : skipWsComments bs = b :: tail) (hb : b ≠ 45) :
    parseClauseAux (fuel + 1) mv acc bs =
      match parseNat (b :: tail) with
      | some (0, rest') => some (CNF.Clause.ofLiterals acc.reverse, rest')
      | some (v, rest') =>
        if 1 ≤ v && v ≤ mv then parseClauseAux fuel mv ((v, true) :: acc) rest' else none
      | none => none := by
  have := hb
  dsimp only [parseClauseAux]
  rw [Dimacs.parseClauseAux.eq_2, dimacs_skipWsComments_eq, dimacs_parseNat_eq, hsw]
  split
  · cases ‹_ = []›
  · exact absurd (List.cons.inj ‹_›).1 hb
  · cases ‹b :: tail = _ :: _›; rfl

public theorem parseClauseAux_eq_nextLitPure (fuel mv : Nat) (acc : List (Literal Nat))
    (bs : List UInt8) :
    parseClauseAux (fuel + 1) mv acc bs =
      match nextLitPure mv bs with
      | .err => none
      | .endClause rest' => some (CNF.Clause.ofLiterals acc.reverse, rest')
      | .lit l rest' => parseClauseAux fuel mv (kissatLitToDimacsLiteral l :: acc) rest' := by
  cases hsw : skipWsComments bs with
  | nil =>
    dsimp only [parseClauseAux]
    simp [Dimacs.parseClauseAux, dimacs_skipWsComments_eq, nextLitPure, hsw]
  | cons b tail =>
    by_cases hb : b = 45
    · subst hb
      dsimp only [parseClauseAux]
      rw [Dimacs.parseClauseAux.eq_2, dimacs_skipWsComments_eq, dimacs_parseNat_eq, hsw]
      simp only [nextLitPure, hsw, beq_self_eq_true, ↓reduceIte]
      cases hpn : parseNat tail with
      | none => rfl
      | some p =>
        rcases p with ⟨v, rest'⟩
        by_cases hcond : (1 ≤ v && v ≤ mv) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hlit : kissatLitToDimacsLiteral (mkLit (v - 1) false) = (v, false) := by
            simp [kissatLitToDimacsLiteral, litVar, litSign, mkLit]; omega
          rw [hlit]
        · have hf : (1 ≤ v && v ≤ mv) = false := Bool.eq_false_iff.mpr hcond
          simp [hf]
    · rw [parseClauseAux_succ_pos' hsw hb]
      simp only [nextLitPure, hsw, beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, ↓reduceIte]
      cases hpn : parseNat (b :: tail) with
      | none => rfl
      | some p =>
        rcases p with ⟨v, rest'⟩
        cases v with
        | zero => rfl
        | succ k =>
          by_cases hle : k + 1 ≤ mv
          · have hlit : kissatLitToDimacsLiteral (mkLit k true) = (k + 1, true) := by
              simp [kissatLitToDimacsLiteral, litVar, litSign, mkLit]
            simp only [hle, Nat.succ_le_succ_iff, Nat.zero_le, Bool.true_and,
              Nat.add_sub_cancel, decide_true, ↓reduceIte, hlit]
          · simp [hle]

public theorem parseClauseAux_fuel_irrel {f1 f2 mv : Nat} {acc : List (Literal Nat)}
    {bs : List UInt8} (h1 : bs.length < f1) (h2 : bs.length < f2) :
    parseClauseAux f1 mv acc bs = parseClauseAux f2 mv acc bs := by
  induction f1 generalizing f2 acc bs with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      rw [parseClauseAux_eq_nextLitPure, parseClauseAux_eq_nextLitPure]
      cases hn : nextLitPure mv bs with
      | err => rfl
      | endClause rest' => rfl
      | lit l rest' =>
        have ⟨_, _, hlt⟩ := nextLitPure_lit_bounds hn
        exact ih (by omega) (by omega)

private theorem parseClauseAux_vars_pos {fuel mv : Nat} {acc : List (Literal Nat)}
    {bs : List UInt8}
    {cl : CNF.Clause Nat} {rest : List UInt8}
    (hacc : ∀ lit ∈ acc, 1 ≤ lit.1) (h : parseClauseAux fuel mv acc bs = some (cl, rest)) :
    ∀ lit ∈ cl.literals, 1 ≤ lit.1 := by
  induction fuel generalizing acc bs with
  | zero => simp [parseClauseAux, Dimacs.parseClauseAux] at h
  | succ f ih =>
    rw [parseClauseAux_eq_nextLitPure] at h
    cases hn : nextLitPure mv bs <;>
      grind [kissatLitToDimacsLiteral, CNF.Clause.literals_ofLiterals]

public theorem checkClauseValsAux_fuel_irrel {f1 f2 mv : Nat} {valsBytes : List UInt8}
    {sat : Bool}
    {bs : List UInt8} (h1 : bs.length < f1) (h2 : bs.length < f2) :
    checkClauseValsAux f1 mv valsBytes sat bs = checkClauseValsAux f2 mv valsBytes sat bs := by
  induction f1 generalizing f2 sat bs with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [checkClauseValsAux]
      cases hn : nextLitPure mv bs with
      | err => rfl
      | endClause rest => rfl
      | lit l rest =>
        have ⟨_, _, hlt⟩ := nextLitPure_lit_bounds hn
        exact ih (by omega) (by omega)

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
