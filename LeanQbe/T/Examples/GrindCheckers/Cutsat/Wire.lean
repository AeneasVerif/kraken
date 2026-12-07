/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Int.Linear
public import LeanQbe.T.Logic.Arith
public import LeanQbe.T.Native.NatBytes

/-!
# `LIA1` Binary Wire Format & Linear Kernel Denotation (`GrindCheckers.Cutsat.Wire`)

Defines the 64-bit aligned `LIA1` wire format for Linear Integer Arithmetic (`Int`) problems
(`probBA`) and opaque step-replay certificates (`certBA`), plus the strictly linear kernel
denotations `probHypsImpK` and `probHypsHoldK` written with `Nat.rec` / `Bool.rec` and
`Nat.shiftRight` / `Nat.land` only (zero `match`, zero `ite`, zero `Prod`).

`probBA` layout (little-endian `u64` words):
- `w[0]`: `LIA_PROB_MAGIC | (n_vars << 32)` where `LIA_PROB_MAGIC = 0x3141494C` (`'LIA1'`)
- `w[1]`: `n_hyps`
- For each hypothesis `i ∈ [0, n_hyps)`:
  - `hw0`: `kind | (n_terms << 8)` (`0 = LE`, `1 = EQ`, `2 = DVD`)
  - `hw1`: `const` (two's-complement `i64`)
  - `hw2`: `div` (`u64`, `> 0` for `DVD`, `0` for `LE`/`EQ`)
  - `n_terms` pairs `(var : u64, coeff : i64)` (16 B each; `var` in low word to avoid `Nat` hash
    collisions in the Lean kernel).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open LeanQbe.T LeanQbe.T.Native
open Int.Internal.Linear (Context Poly)

/-! ## 1. Wire Constants -/

/-- Magic number `'LIA1'` (little-endian) for `probBA`. -/
@[expose] public def LIA_PROB_MAGIC : Nat := 0x3141494C

/-- Magic number `'LIAC'` (little-endian) for `certBA`. -/
@[expose] public def LIA_CERT_MAGIC : Nat := 0x4341494C

/-- Constraint kind tags in `LIA1`. -/
@[expose] public def KIND_LE : Nat := 0
@[expose] public def KIND_EQ : Nat := 1
@[expose] public def KIND_DVD : Nat := 2

/-- Certificate step opcodes in `LIAC`. -/
@[expose] public def OP_FARKAS : Nat := 1
@[expose] public def OP_CEIL_DIV : Nat := 2
@[expose] public def OP_DVD_COMB : Nat := 3
@[expose] public def OP_DVD_TIGHT : Nat := 4
@[expose] public def OP_BRANCH : Nat := 5
@[expose] public def OP_UNSAT : Nat := 6

/-- Bitmask `2^64 - 1`. -/
@[expose] public def mask64 : Nat := 18446744073709551615

/-! ## 2. Kernel-Fast Linear Denotation (`denoteLiaK` / `probHypsImpK` / `probHypsHoldK`) -/

/-- Two's-complement `i64` decoding of a 64-bit natural word `w < 2^64`. -/
@[expose] public noncomputable def coefK (w : Nat) : Int :=
  Bool.rec (Int.negSucc (Nat.sub 18446744073709551615 w)) (Int.ofNat w)
    (Nat.blt w 9223372036854775808)

/-- Continuation-passing linear evaluator of `nTerms` `(var, coeff)` 128-bit records plus constant
`c` over `ctx : Int.Internal.Linear.Context`. Pure `Nat.rec`, zero `Prod`, matching
`Int.Internal.Linear.Poly.denote` shape `a₀ * x₀ + (a₁ * x₁ + ... + c)`. -/
@[expose] public noncomputable def evalTermsK (ctx : Context) (c : Int) (nTerms : Nat) :
    Nat → (Int → Nat → Prop) → Prop :=
  Nat.rec
    (fun r k => k c r)
    (fun _ ih r k =>
      ih (Nat.shiftRight r 128) (fun restVal r' =>
        k (coefK (Nat.land (Nat.shiftRight r 64) mask64) *
            ctx.get (Nat.land r mask64) + restVal) r'))
    nTerms

/-- Atomic proposition for one decoded hypothesis (`LE`: `v ≤ 0`, `EQ`: `v = 0`,
`DVD`: `(d : Int) ∣ v`). Pure `Bool.rec` on `Nat.beq`. -/
@[expose] public noncomputable def hypAtomK (kind div : Nat) (val : Int) : Prop :=
  Bool.rec
    (Bool.rec ((Int.ofNat div) ∣ val) (val = 0) (Nat.beq kind 1))
    (val ≤ 0)
    (Nat.beq kind 0)

/-- Kernel-fast implication chain `H₀ → H₁ → ... → H_{nHyps-1} → goal` over the `Nat` stream `r`
starting at hypothesis `0`. -/
@[expose] public noncomputable def hypsImpK (ctx : Context) (nHyps : Nat) :
    Nat → Prop → Prop :=
  Nat.rec
    (fun _ goal => goal)
    (fun _ ih r goal =>
      evalTermsK ctx
        (coefK (Nat.land (Nat.shiftRight r 64) mask64))
        (Nat.shiftRight (Nat.land r mask64) 8)
        (Nat.shiftRight r 192)
        (fun val r' =>
          hypAtomK (Nat.land (Nat.land r mask64) 255)
            (Nat.land (Nat.shiftRight r 128) mask64) val →
          ih r' goal))
    nHyps

/-- Kernel-fast conjunction `H₀ ∧ H₁ ∧ ... ∧ True` over the `Nat` stream `r`. -/
@[expose] public noncomputable def hypsHoldK (ctx : Context) (nHyps : Nat) :
    Nat → Prop :=
  Nat.rec
    (fun _ => True)
    (fun _ ih r =>
      evalTermsK ctx
        (coefK (Nat.land (Nat.shiftRight r 64) mask64))
        (Nat.shiftRight (Nat.land r mask64) 8)
        (Nat.shiftRight r 192)
        (fun val r' =>
          hypAtomK (Nat.land (Nat.land r mask64) 255)
            (Nat.land (Nat.shiftRight r 128) mask64) val ∧
          ih r'))
    nHyps

/-- Top-level kernel-fast implication denotation of an encoded `LIA1` problem literal `probN`. -/
@[expose] public noncomputable def probHypsImpK (ctx : Context) (probN : Nat)
    (goal : Prop) : Prop :=
  hypsImpK ctx (Nat.land (Nat.shiftRight probN 64) mask64) (Nat.shiftRight probN 128) goal

/-- Top-level kernel-fast conjunction denotation of an encoded `LIA1` problem literal `probN`. -/
@[expose] public noncomputable def probHypsHoldK (ctx : Context) (probN : Nat) : Prop :=
  hypsHoldK ctx (Nat.land (Nat.shiftRight probN 64) mask64) (Nat.shiftRight probN 128)

/-! ## 3. Structured Word-Stream Specification & Agreement Proofs -/

/-- Decoded hypothesis in structured form. -/
public structure LiaHyp where
  kind : Nat
  div : Nat
  const : Int
  terms : List (Nat × Int)
  deriving Repr, DecidableEq

/-- Structured evaluation of a `LiaHyp` matching `Int.Internal.Linear.Poly.denote`. -/
@[expose] public def evalTermsList (ctx : Context) (c : Int) : List (Nat × Int) → Int
  | [] => c
  | (v, k) :: rest => k * ctx.get v + evalTermsList ctx c rest

/-- Convert a `LiaHyp` directly to `Int.Internal.Linear.Poly`. -/
@[expose] public def LiaHyp.toPoly (h : LiaHyp) : Poly :=
  h.terms.foldr (fun (v, k) acc => Poly.add k v acc) (Poly.num h.const)

public theorem LiaHyp.toPoly_denote (ctx : Context) (h : LiaHyp) :
    h.toPoly.denote ctx = evalTermsList ctx h.const h.terms := by
  unfold LiaHyp.toPoly
  induction h.terms with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨v, k⟩
    simp only [List.foldr_cons, Poly.denote, evalTermsList, ih]; rfl

/-- Semantic satisfaction of a structured `LiaHyp` under `ctx`. -/
@[expose] public def LiaHyp.holds (ctx : Context) (h : LiaHyp) : Prop :=
  let val := evalTermsList ctx h.const h.terms
  if h.kind = 0 then val ≤ 0
  else if h.kind = 1 then val = 0
  else (Int.ofNat h.div) ∣ val

/-- `coefK` agrees with `BitVec.toInt` on every 64-bit word. -/
public theorem coefK_toNat (w : BitVec 64) : coefK w.toNat = w.toInt := by
  unfold coefK
  have hlt : w.toNat < 2 ^ 64 := w.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  cases h : Nat.blt w.toNat 9223372036854775808 with
  | true =>
    have hw : w.toNat < 9223372036854775808 := Nat.blt_eq.mp h
    have h2 : 2 * w.toNat < 2 ^ 64 := by omega
    simp [h2]
  | false =>
    have hw : ¬ w.toNat < 9223372036854775808 := by
      intro hc
      have : Nat.blt w.toNat 9223372036854775808 = true := Nat.blt_eq.mpr hc
      rw [h] at this; cases this
    have h2 : ¬ 2 * w.toNat < 2 ^ 64 := by omega
    simp only [h2, ↓reduceIte]
    change Int.negSucc (18446744073709551615 - w.toNat) = (w.toNat : Int) - (2 ^ 64 : Nat)
    omega

/-- `hypAtomK` agrees with `LiaHyp.holds` on the evaluated polynomial value. -/
public theorem hypAtomK_iff (kind div : Nat) (val : Int) :
    hypAtomK kind div val ↔
      (if kind = 0 then val ≤ 0 else if kind = 1 then val = 0 else (Int.ofNat div) ∣ val) := by
  unfold hypAtomK
  cases h0 : Nat.beq kind 0 with
  | true =>
    have hk : kind = 0 := Nat.eq_of_beq_eq_true h0
    subst hk; simp
  | false =>
    have hk0 : kind ≠ 0 := fun hc => by subst hc; simp at h0
    cases h1 : Nat.beq kind 1 with
    | true =>
      have hk : kind = 1 := Nat.eq_of_beq_eq_true h1
      subst hk; simp
    | false =>
      have hk1 : kind ≠ 1 := fun hc => by subst hc; simp at h1
      simp [hk0, hk1]

/-! ## 4. Word-Array Stream Extraction Helpers (`limbsVal` ↔ `Nat.shiftRight` / `Nat.land`) -/

public theorem land_mask64 (x : Nat) : Nat.land x mask64 = x % 2 ^ 64 := by
  have hm : mask64 = 2 ^ 64 - 1 := by decide
  rw [hm]
  exact Nat.and_two_pow_sub_one_eq_mod x 64

public theorem shiftRight_eq_div (x k : Nat) : Nat.shiftRight x k = x / 2 ^ k := by
  exact Nat.shiftRight_eq_div_pow x k

public theorem limbsVal_drop_shift (ws : List (BitVec 64)) (k : Nat) :
    Nat.shiftRight (limbsVal ws) (64 * k) = limbsVal (ws.drop k) := by
  induction k generalizing ws with
  | zero => simp [Nat.shiftRight]
  | succ k ih =>
    cases ws with
    | nil =>
      rw [shiftRight_eq_div]
      simp [limbsVal]
    | cons w rest =>
      rw [shiftRight_eq_div]
      have hpow : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have h1 : limbsVal (w :: rest) / 2 ^ 64 = limbsVal rest := by
        change (w.toNat + 2 ^ 64 * limbsVal rest) / 2 ^ 64 = limbsVal rest
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt w.isLt, Nat.zero_add]
      rw [h1, ← shiftRight_eq_div, ih]
      rfl

public theorem limbsVal_head_land (w : BitVec 64) (rest : List (BitVec 64)) :
    Nat.land (limbsVal (w :: rest)) mask64 = w.toNat := by
  rw [land_mask64]
  change (w.toNat + 2 ^ 64 * limbsVal rest) % 2 ^ 64 = w.toNat
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]

public theorem limbsVal_word_at (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    Nat.land (Nat.shiftRight (limbsVal ws) (64 * i)) mask64 = (ws[i]'hi).toNat := by
  rw [limbsVal_drop_shift]
  have hcons : ws.drop i = (ws[i]'hi) :: ws.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hcons, limbsVal_head_land]

/-- Drop `k` words from a `Nat` stream (`shiftRight` by `64 * k`). -/
public theorem shiftRight_add (x a b : Nat) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (a + b) := by
  rw [shiftRight_eq_div, shiftRight_eq_div, shiftRight_eq_div, Nat.div_div_eq_div_mul,
    ← Nat.pow_add]

/-- Parse `nTerms` `(var, coeff)` pairs from `ws` starting at word index `off`. -/
@[expose] public def parseTermsW (ws : List (BitVec 64)) :
    Nat → Nat → List (Nat × Int)
  | _, 0 => []
  | off, n + 1 =>
    let v := (ws.getD off 0#64).toNat
    let c := (ws.getD (off + 1) 0#64).toInt
    (v, c) :: parseTermsW ws (off + 2) n

/-- `evalTermsK` at any `r` whose low `ws.length - off` words match `ws.drop off` computes
`evalTermsList` of `parseTermsW` and passes a tail `r'` whose low `ws.length - (off + 2 * nTerms)`
words match `ws.drop (off + 2 * nTerms)`. -/
public theorem evalTermsK_of_mod (ctx : Context) (c : Int) (ws : List (BitVec 64))
    (nTerms off : Nat) (hbound : off + 2 * nTerms ≤ ws.length)
    (r : Nat) (hmod : r % 2 ^ (64 * (ws.length - off)) = limbsVal (ws.drop off))
    (k : Int → Nat → Prop) :
    evalTermsK ctx c nTerms r k ↔
      k (evalTermsList ctx c (parseTermsW ws off nTerms)) (Nat.shiftRight r (128 * nTerms)) := by
  induction nTerms generalizing off r k with
  | zero =>
    show k c r ↔ k c (r >>> 0)
    simp [Nat.shiftRight_zero]
  | succ n ih =>
    have hv : off < ws.length := by omega
    have hc : off + 1 < ws.length := by omega
    have hdrop0 : ws.drop off = (ws[off]'hv) :: (ws[off + 1]'hc) :: ws.drop (off + 2) := by
      rw [List.drop_eq_getElem_cons hv, List.drop_eq_getElem_cons hc]
    have hw0 : Nat.land r mask64 = (ws[off]'hv).toNat := by
      rw [land_mask64, ← Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - off)
        by omega)), hmod, hdrop0, ← land_mask64, limbsVal_head_land]
    have hsh64 : Nat.land (Nat.shiftRight r 64) mask64 = (ws[off + 1]'hc).toNat := by
      rw [land_mask64, shiftRight_eq_div]
      have hpow : 2 ^ (64 * (ws.length - off)) = 2 ^ 64 * 2 ^ (64 * (ws.length - (off + 1))) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (r / 2 ^ 64) % 2 ^ (64 * (ws.length - (off + 1))) =
          limbsVal (ws.drop (off + 1)) := by
        rw [← Nat.mod_mul_right_div_self, ← hpow, hmod]
        have hs := limbsVal_drop_shift (ws.drop off) 1
        rw [shiftRight_eq_div] at hs
        simpa [List.drop_drop, Nat.add_comm] using hs
      rw [← Nat.mod_mod_of_dvd (r / 2 ^ 64)
        (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - (off + 1)) by omega)), hdiv,
        List.drop_eq_getElem_cons hc, ← land_mask64, limbsVal_head_land]
    have hmod2 : (Nat.shiftRight r 128) % 2 ^ (64 * (ws.length - (off + 2))) =
        limbsVal (ws.drop (off + 2)) := by
      rw [shiftRight_eq_div]
      have hpow : 2 ^ (64 * (ws.length - off)) = 2 ^ 128 * 2 ^ (64 * (ws.length - (off + 2))) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [← Nat.mod_mul_right_div_self, ← hpow, hmod]
      have hs := limbsVal_drop_shift (ws.drop off) 2
      rw [shiftRight_eq_div] at hs
      simpa [List.drop_drop, Nat.add_comm] using hs
    change evalTermsK ctx c n (Nat.shiftRight r 128)
      (fun restVal r' => k (coefK (Nat.land (Nat.shiftRight r 64) mask64) *
        ctx.get (Nat.land r mask64) + restVal) r') ↔ _
    rw [hw0, hsh64, coefK_toNat]
    rw [ih (off + 2) (by omega) (Nat.shiftRight r 128) hmod2]
    have hget0 : ws.getD off 0#64 = ws[off]'hv := by simp [List.getD_eq_getElem?_getD, hv]
    have hget1 : ws.getD (off + 1) 0#64 = ws[off + 1]'hc := by
      simp [List.getD_eq_getElem?_getD, hc]
    rw [shiftRight_add, show 128 + 128 * n = 128 * (n + 1) by omega]
    simp only [parseTermsW, evalTermsList, hget0, hget1]

/-- Parse `nHyps` hypotheses from `ws` starting at word index `off`, returning `none` if out of
bounds or malformed (`kind > 2`, or `kind = 2 ∧ div = 0`, or `var ≥ nVars`). -/
@[expose] public def parseHypsW (ws : List (BitVec 64)) (nVars : Nat) :
    Nat → Nat → Option (List LiaHyp × Nat)
  | off, 0 => some ([], off)
  | off, n + 1 =>
    if off + 3 ≤ ws.length then
      let hw0 := (ws.getD off 0#64).toNat
      let kind := hw0 % 256
      let nTerms := hw0 / 256
      let c := (ws.getD (off + 1) 0#64).toInt
      let d := (ws.getD (off + 2) 0#64).toNat
      if kind ≤ 2 ∧ (kind = 2 → 0 < d) ∧ off + 3 + 2 * nTerms ≤ ws.length then
        let terms := parseTermsW ws (off + 3) nTerms
        if terms.all (fun p => decide (p.1 < nVars)) then
          match parseHypsW ws nVars (off + 3 + 2 * nTerms) n with
          | some (rest, endOff) => some (⟨kind, d, c, terms⟩ :: rest, endOff)
          | none => none
        else none
      else none
    else none

/-- Parse an entire `LIA1` word buffer `ws`. -/
@[expose] public def parseProbW (ws : List (BitVec 64)) : Option (Nat × List LiaHyp) :=
  if 2 ≤ ws.length then
    let w0 := (ws.getD 0 0#64).toNat
    let magic := w0 % 2 ^ 32
    let nVars := w0 / 2 ^ 32
    let nHyps := (ws.getD 1 0#64).toNat
    if magic = LIA_PROB_MAGIC then
      match parseHypsW ws nVars 2 nHyps with
      | some (hyps, _) => some (nVars, hyps)
      | none => none
    else none
  else none

private theorem shiftRight_mod_limbsVal (ws : List (BitVec 64)) (off k r : Nat)
    (hk : off + k ≤ ws.length)
    (hmod : r % 2 ^ (64 * (ws.length - off)) = limbsVal (ws.drop off)) :
    (Nat.shiftRight r (64 * k)) % 2 ^ (64 * (ws.length - (off + k))) =
      limbsVal (ws.drop (off + k)) := by
  rw [shiftRight_eq_div]
  have hpow : 2 ^ (64 * (ws.length - off)) =
      2 ^ (64 * k) * 2 ^ (64 * (ws.length - (off + k))) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [← Nat.mod_mul_right_div_self, ← hpow, hmod]
  have hs := limbsVal_drop_shift (ws.drop off) k
  rw [shiftRight_eq_div] at hs
  simpa [List.drop_drop, Nat.add_comm] using hs

/-- Bridge between `hypsImpK` (at any `r` agreeing with `ws.drop off` on its low words, including
`SizedBytes.n`!) and `parseHypsW`. -/
public theorem hypsImpK_of_parseHypsW_mod (ctx : Context) (ws : List (BitVec 64)) (nVars : Nat) :
    ∀ (nHyps off : Nat) (hyps : List LiaHyp) (endOff : Nat) (goal : Prop) (r : Nat),
      parseHypsW ws nVars off nHyps = some (hyps, endOff) →
      r % 2 ^ (64 * (ws.length - off)) = limbsVal (ws.drop off) →
      (hypsImpK ctx nHyps r goal ↔ ((∀ h ∈ hyps, h.holds ctx) → goal))
  | 0, _, hyps, _, goal, _, hp, _ => by
    simp only [parseHypsW, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    show goal ↔ ((∀ h ∈ ([] : List LiaHyp), h.holds ctx) → goal)
    simp
  | n + 1, off, hyps, endOff, goal, r, hp, hmod => by
    unfold parseHypsW at hp
    split at hp
    · rename_i h3
      dsimp only at hp
      split at hp
      · rename_i hcond
        rcases hcond with ⟨_, _, hbound⟩
        split at hp
        · cases hrec : parseHypsW ws nVars
              (off + 3 + 2 * ((ws.getD off 0#64).toNat / 256)) n with
          | none => rw [hrec] at hp; cases hp
          | some pair =>
            rcases pair with ⟨rest, eOff⟩
            rw [hrec] at hp
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, _⟩
            have h0 : off < ws.length := by omega
            have h1 : off + 1 < ws.length := by omega
            have h2 : off + 2 < ws.length := by omega
            have hget0 : ws.getD off 0#64 = ws[off]'h0 := by
              simp [List.getD_eq_getElem?_getD, h0]
            have hget1 : ws.getD (off + 1) 0#64 = ws[off + 1]'h1 := by
              simp [List.getD_eq_getElem?_getD, h1]
            have hget2 : ws.getD (off + 2) 0#64 = ws[off + 2]'h2 := by
              simp [List.getD_eq_getElem?_getD, h2]
            have hw0 : Nat.land r mask64 = (ws[off]'h0).toNat := by
              rw [land_mask64, ← Nat.mod_mod_of_dvd r
                (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - off) by omega)),
                hmod, List.drop_eq_getElem_cons h0, ← land_mask64, limbsVal_head_land]
            have hmod1 := shiftRight_mod_limbsVal ws off 1 r (by omega) hmod
            have hw1 : Nat.land (Nat.shiftRight r 64) mask64 = (ws[off + 1]'h1).toNat := by
              rw [land_mask64, ← Nat.mod_mod_of_dvd (Nat.shiftRight r 64)
                (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - (off + 1)) by omega)),
                hmod1, List.drop_eq_getElem_cons h1, ← land_mask64, limbsVal_head_land]
            have hmod2 := shiftRight_mod_limbsVal ws off 2 r (by omega) hmod
            have hw2 : Nat.land (Nat.shiftRight r 128) mask64 = (ws[off + 2]'h2).toNat := by
              rw [land_mask64, ← Nat.mod_mod_of_dvd (Nat.shiftRight r 128)
                (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - (off + 2)) by omega)),
                hmod2, List.drop_eq_getElem_cons h2, ← land_mask64, limbsVal_head_land]
            have hmod3 := shiftRight_mod_limbsVal ws off 3 r (by omega) hmod
            have hkind : Nat.land (ws[off]'h0).toNat 255 = (ws[off]'h0).toNat % 256 := by
              exact Nat.and_two_pow_sub_one_eq_mod _ 8
            have hnt : Nat.shiftRight (ws[off]'h0).toNat 8 = (ws[off]'h0).toNat / 256 := by
              rw [shiftRight_eq_div]
            change evalTermsK ctx (coefK (Nat.land (Nat.shiftRight r 64) mask64))
              (Nat.shiftRight (Nat.land r mask64) 8) (Nat.shiftRight r 192) _ ↔ _
            rw [hw0, hw1, hw2, coefK_toNat, hkind, hnt]
            let nT := (ws[off]'h0).toNat / 256
            have hbT : off + 3 + 2 * nT ≤ ws.length := by rw [hget0] at hbound; exact hbound
            rw [evalTermsK_of_mod ctx _ ws nT (off + 3) hbT (Nat.shiftRight r 192) hmod3]
            rw [hypAtomK_iff, shiftRight_add]
            have hmodNext :
                (Nat.shiftRight r (192 + 128 * nT)) % 2 ^ (64 * (ws.length - (off + 3 + 2 * nT))) =
                limbsVal (ws.drop (off + 3 + 2 * nT)) := by
              have hsh : 192 + 128 * nT = 64 * (3 + 2 * nT) := by omega
              rw [hsh]
              simpa [Nat.add_assoc] using
                shiftRight_mod_limbsVal ws off (3 + 2 * nT) r (by omega) hmod
            have hrec' : parseHypsW ws nVars (off + 3 + 2 * nT) n = some (rest, eOff) := by
              simpa only [nT, ← hget0] using hrec
            have ih := hypsImpK_of_parseHypsW_mod ctx ws nVars n
              (off + 3 + 2 * nT) rest eOff goal (Nat.shiftRight r (192 + 128 * nT))
              hrec' hmodNext
            change (_ → hypsImpK ctx n (Nat.shiftRight r (192 + 128 * nT)) goal) ↔ _
            rw [ih]
            simp only [hget0, hget1, hget2, LiaHyp.holds, List.mem_cons, forall_eq_or_imp, nT]
            exact ⟨fun f ⟨hHead, hRest⟩ => f hHead hRest,
              fun f hHead hRest => f ⟨hHead, hRest⟩⟩
        · cases hp
      · cases hp
    · cases hp

/-- Bridge between `hypsHoldK` (at any `r` agreeing with `ws.drop off` on low words) and
`parseHypsW`. -/
public theorem hypsHoldK_of_parseHypsW_mod (ctx : Context) (ws : List (BitVec 64)) (nVars : Nat) :
    ∀ (nHyps off : Nat) (hyps : List LiaHyp) (endOff : Nat) (r : Nat),
      parseHypsW ws nVars off nHyps = some (hyps, endOff) →
      r % 2 ^ (64 * (ws.length - off)) = limbsVal (ws.drop off) →
      (hypsHoldK ctx nHyps r ↔ ∀ h ∈ hyps, h.holds ctx)
  | 0, _, hyps, _, _, hp, _ => by
    simp only [parseHypsW, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    show True ↔ ∀ h ∈ ([] : List LiaHyp), h.holds ctx
    simp
  | n + 1, off, hyps, endOff, r, hp, hmod => by
    unfold parseHypsW at hp
    split at hp
    · rename_i h3
      dsimp only at hp
      split at hp
      · rename_i hcond
        rcases hcond with ⟨_, _, hbound⟩
        split at hp
        · cases hrec : parseHypsW ws nVars
              (off + 3 + 2 * ((ws.getD off 0#64).toNat / 256)) n with
          | none => rw [hrec] at hp; cases hp
          | some pair =>
            rcases pair with ⟨rest, eOff⟩
            rw [hrec] at hp
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, _⟩
            have h0 : off < ws.length := by omega
            have h1 : off + 1 < ws.length := by omega
            have h2 : off + 2 < ws.length := by omega
            have hget0 : ws.getD off 0#64 = ws[off]'h0 := by
              simp [List.getD_eq_getElem?_getD, h0]
            have hget1 : ws.getD (off + 1) 0#64 = ws[off + 1]'h1 := by
              simp [List.getD_eq_getElem?_getD, h1]
            have hget2 : ws.getD (off + 2) 0#64 = ws[off + 2]'h2 := by
              simp [List.getD_eq_getElem?_getD, h2]
            have hw0 : Nat.land r mask64 = (ws[off]'h0).toNat := by
              rw [land_mask64, ← Nat.mod_mod_of_dvd r
                (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - off) by omega)),
                hmod, List.drop_eq_getElem_cons h0, ← land_mask64, limbsVal_head_land]
            have hmod1 := shiftRight_mod_limbsVal ws off 1 r (by omega) hmod
            have hw1 : Nat.land (Nat.shiftRight r 64) mask64 = (ws[off + 1]'h1).toNat := by
              rw [land_mask64, ← Nat.mod_mod_of_dvd (Nat.shiftRight r 64)
                (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - (off + 1)) by omega)),
                hmod1, List.drop_eq_getElem_cons h1, ← land_mask64, limbsVal_head_land]
            have hmod2 := shiftRight_mod_limbsVal ws off 2 r (by omega) hmod
            have hw2 : Nat.land (Nat.shiftRight r 128) mask64 = (ws[off + 2]'h2).toNat := by
              rw [land_mask64, ← Nat.mod_mod_of_dvd (Nat.shiftRight r 128)
                (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - (off + 2)) by omega)),
                hmod2, List.drop_eq_getElem_cons h2, ← land_mask64, limbsVal_head_land]
            have hmod3 := shiftRight_mod_limbsVal ws off 3 r (by omega) hmod
            have hkind : Nat.land (ws[off]'h0).toNat 255 = (ws[off]'h0).toNat % 256 := by
              exact Nat.and_two_pow_sub_one_eq_mod _ 8
            have hnt : Nat.shiftRight (ws[off]'h0).toNat 8 = (ws[off]'h0).toNat / 256 := by
              rw [shiftRight_eq_div]
            change evalTermsK ctx (coefK (Nat.land (Nat.shiftRight r 64) mask64))
              (Nat.shiftRight (Nat.land r mask64) 8) (Nat.shiftRight r 192) _ ↔ _
            rw [hw0, hw1, hw2, coefK_toNat, hkind, hnt]
            let nT := (ws[off]'h0).toNat / 256
            have hbT : off + 3 + 2 * nT ≤ ws.length := by rw [hget0] at hbound; exact hbound
            rw [evalTermsK_of_mod ctx _ ws nT (off + 3) hbT (Nat.shiftRight r 192) hmod3]
            rw [hypAtomK_iff, shiftRight_add]
            have hmodNext :
                (Nat.shiftRight r (192 + 128 * nT)) % 2 ^ (64 * (ws.length - (off + 3 + 2 * nT))) =
                limbsVal (ws.drop (off + 3 + 2 * nT)) := by
              have hsh : 192 + 128 * nT = 64 * (3 + 2 * nT) := by omega
              rw [hsh]
              simpa [Nat.add_assoc] using
                shiftRight_mod_limbsVal ws off (3 + 2 * nT) r (by omega) hmod
            have hrec' : parseHypsW ws nVars (off + 3 + 2 * nT) n = some (rest, eOff) := by
              simpa only [nT, ← hget0] using hrec
            have ih := hypsHoldK_of_parseHypsW_mod ctx ws nVars n
              (off + 3 + 2 * nT) rest eOff (Nat.shiftRight r (192 + 128 * nT))
              hrec' hmodNext
            change (_ ∧ hypsHoldK ctx n (Nat.shiftRight r (192 + 128 * nT))) ↔ _
            rw [ih]
            simp only [hget0, hget1, hget2, LiaHyp.holds, List.mem_cons, forall_eq_or_imp, nT]
        · cases hp
      · cases hp
    · cases hp

/-- Top-level `probHypsImpK` bridge on any `probN` agreeing with `limbsVal ws` modulo
`2 ^ (64 * ws.length)` (covers both raw `limbsVal ws` and `SizedBytes.n`!). -/
public theorem probHypsImpK_of_parseProbW_mod (ctx : Context) (ws : List (BitVec 64))
    (nVars : Nat) (hyps : List LiaHyp) (goal : Prop) (probN : Nat)
    (hp : parseProbW ws = some (nVars, hyps))
    (hmod : probN % 2 ^ (64 * ws.length) = limbsVal ws) :
    probHypsImpK ctx probN goal ↔ ((∀ h ∈ hyps, h.holds ctx) → goal) := by
  unfold parseProbW at hp
  split at hp
  · rename_i h2
    dsimp only at hp
    split at hp
    · cases hph : parseHypsW ws ((ws.getD 0 0#64).toNat / 2 ^ 32) 2 (ws.getD 1 0#64).toNat with
      | none => rw [hph] at hp; cases hp
      | some pair =>
        rcases pair with ⟨hyps', endOff⟩
        rw [hph] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        unfold probHypsImpK
        have hmod0 : probN % 2 ^ (64 * (ws.length - 0)) = limbsVal (ws.drop 0) := by
          simpa using hmod
        have hmod1 := shiftRight_mod_limbsVal ws 0 1 probN (by omega) hmod0
        have hw1 : Nat.land (Nat.shiftRight probN 64) mask64 = (ws[1]'(by omega)).toNat := by
          rw [land_mask64, ← Nat.mod_mod_of_dvd (Nat.shiftRight probN 64)
            (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - 1) by omega)),
            hmod1, List.drop_eq_getElem_cons (by omega), ← land_mask64, limbsVal_head_land]
        have hget1 : ws.getD 1 0#64 = ws[1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show 1 < ws.length by omega]
        have hmod2 := shiftRight_mod_limbsVal ws 0 2 probN (by omega) hmod0
        rw [hw1, ← hget1]
        exact hypsImpK_of_parseHypsW_mod ctx ws _ _ 2 hyps' endOff goal
          (Nat.shiftRight probN 128) hph hmod2
    · cases hp
  · cases hp

/-- Top-level `probHypsHoldK` bridge on any `probN` agreeing with `limbsVal ws` modulo
`2 ^ (64 * ws.length)`. -/
public theorem probHypsHoldK_of_parseProbW_mod (ctx : Context) (ws : List (BitVec 64))
    (nVars : Nat) (hyps : List LiaHyp) (probN : Nat)
    (hp : parseProbW ws = some (nVars, hyps))
    (hmod : probN % 2 ^ (64 * ws.length) = limbsVal ws) :
    probHypsHoldK ctx probN ↔ ∀ h ∈ hyps, h.holds ctx := by
  unfold parseProbW at hp
  split at hp
  · rename_i h2
    dsimp only at hp
    split at hp
    · cases hph : parseHypsW ws ((ws.getD 0 0#64).toNat / 2 ^ 32) 2 (ws.getD 1 0#64).toNat with
      | none => rw [hph] at hp; cases hp
      | some pair =>
        rcases pair with ⟨hyps', endOff⟩
        rw [hph] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        unfold probHypsHoldK
        have hmod0 : probN % 2 ^ (64 * (ws.length - 0)) = limbsVal (ws.drop 0) := by
          simpa using hmod
        have hmod1 := shiftRight_mod_limbsVal ws 0 1 probN (by omega) hmod0
        have hw1 : Nat.land (Nat.shiftRight probN 64) mask64 = (ws[1]'(by omega)).toNat := by
          rw [land_mask64, ← Nat.mod_mod_of_dvd (Nat.shiftRight probN 64)
            (Nat.pow_dvd_pow 2 (show 64 ≤ 64 * (ws.length - 1) by omega)),
            hmod1, List.drop_eq_getElem_cons (by omega), ← land_mask64, limbsVal_head_land]
        have hget1 : ws.getD 1 0#64 = ws[1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show 1 < ws.length by omega]
        have hmod2 := shiftRight_mod_limbsVal ws 0 2 probN (by omega) hmod0
        rw [hw1, ← hget1]
        exact hypsHoldK_of_parseHypsW_mod ctx ws _ _ 2 hyps' endOff
          (Nat.shiftRight probN 128) hph hmod2
    · cases hp
  · cases hp

end LeanQbe.T.Examples.GrindCheckers.Cutsat
