module

/-!
# `PolyDenote.Wire`: the W16 polynomial wire format and its kernel-fast denotation

A polynomial is a byte string of `16 * R` bytes, i.e. `R` records of two little-endian `u64` words:

| word | bytes  | contents                                                                    |
|------|--------|-----------------------------------------------------------------------------|
| 0    | 0..7   | monomial: 4 slots of 16 bits; slot `j` = `var + 256 * pow` at bits `16j..`  |
| 1    | 8..15  | coefficient: two's-complement `i64`                                         |

A monomial is the product of its slots, read from slot 0 up to the first slot whose `pow` is `0`.
The polynomial is the sum of its records. If the last record has the empty monomial it is the
constant term (`Poly.num k`).

The kernel never sees the bytes as a `ByteArray`. It sees them as one `Nat` literal `n`, the
little-endian value of the byte string (`SizedBytes` in `LeanQbe.T.Native.NatBytes`), and a record
count. `denoteK ctx count n` reads record `i` with `Nat.land`/`Nat.shiftRight`, which the kernel
evaluates with GMP, and is written with `Nat.rec`/`Bool.rec` only.

* `polyOf count n : Poly` is the specification: the structured `Lean.Grind.CommRing.Poly`.
* `denoteK ctx count n` reduces to the same term as `(polyOf count n).denote ctx`
  (`denoteK_eq`), and `denoteK' ctx count n` to the same term as `(polyOf count n).denote' ctx`
  (`denoteK'_eq`).
-/

set_option autoImplicit false

@[expose] public section

namespace PolyDenote

open Lean.Grind Lean.Grind.CommRing

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. Specification: bytes (as a `Nat`) to `Poly` -/

/-- Signed value of the two's-complement word `w < 2 ^ 64`. -/
noncomputable def coefK (w : Nat) : Int :=
  Bool.rec (Int.negSucc (Nat.sub 18446744073709551615 w)) (Int.ofNat w)
    (Nat.blt w 9223372036854775808)

/-- Variable of the first slot of the monomial word `w`. -/
abbrev slotVar (w : Nat) : Nat := Nat.land w 255

/-- Power of the first slot of the monomial word `w`. -/
abbrev slotPow (w : Nat) : Nat := Nat.land (Nat.shiftRight w 8) 255

/-- The monomial of the word `w`: at most `fuel` slots, up to the first slot of power `0`. -/
noncomputable def monOf : Nat → Nat → Mon
  | 0, _ => .unit
  | fuel + 1, w =>
    bif Nat.beq (slotPow w) 0 then .unit
    else .mult ⟨slotVar w, slotPow w⟩ (monOf fuel (Nat.shiftRight w 16))

/-- Monomial word of the record `t` (its low 64 bits). -/
abbrev recMonWord (t : Nat) : Nat := Nat.land t 18446744073709551615

/-- Coefficient word of the record `t < 2 ^ 128` (its high 64 bits). -/
abbrev recCoefWord (t : Nat) : Nat := Nat.shiftRight t 64

/-- First record of the stream `r` (its low 128 bits). -/
abbrev headRec (r : Nat) : Nat := Nat.land r 340282366920938463463374607431768211455

/-- The stream `r` without its first record. -/
abbrev tailRecs (r : Nat) : Nat := Nat.shiftRight r 128

/-- The polynomial of the first `count` records of the stream `r`. -/
noncomputable def polyOf : Nat → Nat → Poly
  | 0, _ => .num 0
  | 1, r =>
    bif Nat.beq (slotPow (recMonWord (headRec r))) 0 then .num (coefK (recCoefWord (headRec r)))
    else .add (coefK (recCoefWord (headRec r))) (monOf 4 (recMonWord (headRec r))) (.num 0)
  | count + 2, r =>
    .add (coefK (recCoefWord (headRec r))) (monOf 4 (recMonWord (headRec r)))
      (polyOf (count + 1) (tailRecs r))

/-! ## 2. Kernel-fast denotation, in `Poly.denote` shape -/

variable {α : Type}

/-- `x` or `x ^ p`: `Power.denote` for `p ≠ 0`. -/
noncomputable def powK [Semiring α] (ctx : Context α) (v p : Nat) : α :=
  Bool.rec (ctx.get v ^ p) (ctx.get v) (Nat.beq p 1)

/-- `Mon.denote` of `monOf fuel w`: `p₁ * (p₂ * (… * 1))`. -/
noncomputable def monK [Semiring α] (ctx : Context α) (fuel : Nat) : Nat → α :=
  Nat.rec (fun _ => 1)
    (fun _ ih w =>
      Bool.rec (powK ctx (slotVar w) (slotPow w) * ih (Nat.shiftRight w 16)) 1
        (Nat.beq (slotPow w) 0))
    fuel

/-- One record `t` in front of `rest`: `k • m + rest`. -/
noncomputable def termK [Ring α] (ctx : Context α) (t : Nat) (rest : α) : α :=
  coefK (recCoefWord t) • monK ctx 4 (recMonWord t) + rest

/-- The last record `t`: a constant `↑k`, or `k • m + ↑0`. -/
noncomputable def lastK [Ring α] (ctx : Context α) (t : Nat) : α :=
  Bool.rec (termK ctx t (Int.cast (0 : Int))) (Int.cast (coefK (recCoefWord t)))
    (Nat.beq (slotPow (recMonWord t)) 0)

/-- Denotation of the first `c + 1` records of the stream. -/
noncomputable def loopK [Ring α] (ctx : Context α) (c : Nat) : Nat → α :=
  Nat.rec (fun r => lastK ctx (headRec r))
    (fun _ ih r => termK ctx (headRec r) (ih (tailRecs r)))
    c

/-- Denotation of the first `count` records of the stream `n`, in the shape of `Poly.denote`. -/
noncomputable def denoteK [Ring α] (ctx : Context α) (count n : Nat) : α :=
  Nat.rec (Int.cast (0 : Int)) (fun c _ => loopK ctx c n) count

/-! ## 3. Kernel-fast denotation, in `Poly.denote'` shape -/

/-- `Mon.denote'.go` of `monOf fuel w`: `((acc * p₁) * p₂) * …`. -/
noncomputable def monGoK [Semiring α] (ctx : Context α) (fuel : Nat) : Nat → α → α :=
  Nat.rec (fun _ acc => acc)
    (fun _ ih w acc =>
      Bool.rec (ih (Nat.shiftRight w 16) (acc * powK ctx (slotVar w) (slotPow w))) acc
        (Nat.beq (slotPow w) 0))
    fuel

/-- `Mon.denote'` of `monOf (fuel + 1) w`. -/
noncomputable def monK' [Semiring α] (ctx : Context α) (fuel : Nat) (w : Nat) : α :=
  Bool.rec (monGoK ctx fuel (Nat.shiftRight w 16) (powK ctx (slotVar w) (slotPow w))) 1
    (Nat.beq (slotPow w) 0)

/-- `denoteTerm` of the record `t`: `m` if the coefficient is `1`, else `k • m`. -/
noncomputable def termK' [Ring α] (ctx : Context α) (t : Nat) : α :=
  Bool.rec (coefK (recCoefWord t) • monK' ctx 3 (recMonWord t)) (monK' ctx 3 (recMonWord t))
    (Nat.beq (recCoefWord t) 1)

/-- `Poly.denote'.go` on the last record `t`. -/
noncomputable def lastGoK [Ring α] (ctx : Context α) (t : Nat) (acc : α) : α :=
  Bool.rec (acc + termK' ctx t)
    (Bool.rec (acc + Int.cast (coefK (recCoefWord t))) acc (Nat.beq (recCoefWord t) 0))
    (Nat.beq (slotPow (recMonWord t)) 0)

/-- `Poly.denote'.go` on the first `c + 1` records of the stream. -/
noncomputable def goK [Ring α] (ctx : Context α) (c : Nat) : Nat → α → α :=
  Nat.rec (fun r acc => lastGoK ctx (headRec r) acc)
    (fun _ ih r acc => ih (tailRecs r) (acc + termK' ctx (headRec r)))
    c

/-- Denotation of the first `count` records of the stream `n`, in the shape of `Poly.denote'`. -/
noncomputable def denoteK' [Ring α] (ctx : Context α) (count n : Nat) : α :=
  Nat.rec (Int.cast (0 : Int))
    (fun c _ =>
      Nat.rec
        (Bool.rec (termK' ctx (headRec n)) (Int.cast (coefK (recCoefWord (headRec n))))
          (Nat.beq (slotPow (recMonWord (headRec n))) 0))
        (fun c' _ => goK ctx c' (tailRecs n) (termK' ctx (headRec n)))
        c)
    count

/-! ## 4. The kernel-fast denotations agree with `Poly.denote` and `Poly.denote'` -/

theorem powK_eq [Semiring α] (ctx : Context α) (v p : Nat) (hp : Nat.beq p 0 = false) :
    powK ctx v p = Power.denote ctx ⟨v, p⟩ := by
  match p, hp with
  | 1, _ => rfl
  | _ + 2, _ => rfl

theorem monK_eq [Semiring α] (ctx : Context α) (fuel w : Nat) :
    monK ctx fuel w = (monOf fuel w).denote ctx := by
  induction fuel generalizing w with
  | zero => rfl
  | succ fuel ih =>
    show @Bool.rec (fun _ => α)
      (powK ctx (slotVar w) (slotPow w) * monK ctx fuel (Nat.shiftRight w 16)) 1
      (Nat.beq (slotPow w) 0) = _
    unfold monOf
    cases h : Nat.beq (slotPow w) 0
    · show _ * _ = Power.denote ctx _ * Mon.denote ctx _
      rw [powK_eq ctx _ _ h, ih]
    · rfl

theorem loopK_eq [Ring α] (ctx : Context α) (c r : Nat) :
    loopK ctx c r = (polyOf (c + 1) r).denote ctx := by
  induction c generalizing r with
  | zero =>
    show @Bool.rec (fun _ => α) (termK ctx (headRec r) (Int.cast (0 : Int))) _
      (Nat.beq (slotPow (recMonWord (headRec r))) 0) = _
    unfold polyOf
    cases Nat.beq (slotPow (recMonWord (headRec r))) 0
    · show _ • monK ctx 4 _ + _ = _ • Mon.denote ctx _ + _
      rw [monK_eq]; rfl
    · rfl
  | succ c ih =>
    show _ • monK ctx 4 _ + loopK ctx c (tailRecs r) = _ • Mon.denote ctx _ + Poly.denote ctx _
    rw [monK_eq, ih]

/-- `denoteK` is `Poly.denote` of the decoded polynomial. -/
theorem denoteK_eq [Ring α] (ctx : Context α) (count n : Nat) :
    denoteK ctx count n = (polyOf count n).denote ctx := by
  cases count with
  | zero => rfl
  | succ c => exact loopK_eq ctx c n

theorem monGoK_eq [Semiring α] (ctx : Context α) (fuel w : Nat) (acc : α) :
    monGoK ctx fuel w acc = Mon.denote'.go ctx (monOf fuel w) acc := by
  induction fuel generalizing w acc with
  | zero => rfl
  | succ fuel ih =>
    show @Bool.rec (fun _ => α)
      (monGoK ctx fuel (Nat.shiftRight w 16) (acc * powK ctx (slotVar w) (slotPow w)))
      acc (Nat.beq (slotPow w) 0) = _
    unfold monOf
    cases h : Nat.beq (slotPow w) 0
    · show _ = Mon.denote'.go ctx _ (acc * Power.denote ctx _)
      rw [ih, powK_eq ctx _ _ h]
    · rfl

theorem monK'_eq [Semiring α] (ctx : Context α) (fuel w : Nat) :
    monK' ctx fuel w = (monOf (fuel + 1) w).denote' ctx := by
  unfold monK' monOf
  cases h : Nat.beq (slotPow w) 0
  · show _ = Mon.denote'.go ctx _ (Power.denote ctx _)
    rw [monGoK_eq, powK_eq ctx _ _ h]
  · rfl

theorem coefK_beq_one (w : Nat) : (coefK w == 1) = Nat.beq w 1 := by
  unfold coefK
  cases h : Nat.blt w 9223372036854775808
  · have h1 : ¬ w < 9223372036854775808 := fun hlt => by
      have h2 : Nat.blt w 9223372036854775808 = true := by rw [Nat.blt_eq]; exact hlt
      rw [h] at h2; cases h2
    have h2 : Nat.beq w 1 = false := by
      cases h3 : Nat.beq w 1
      · rfl
      · have := Nat.eq_of_beq_eq_true h3; omega
    rw [h2]; rfl
  · show (Int.ofNat w == 1) = _
    cases h3 : Nat.beq w 1
    · have h4 : w ≠ 1 := fun h5 => by rw [h5] at h3; cases h3
      have h5 : Int.ofNat w ≠ 1 := fun h6 => h4 (Int.ofNat.inj h6)
      simpa using h5
    · rw [Nat.eq_of_beq_eq_true h3]; rfl

theorem termK'_eq [Ring α] (ctx : Context α) (t : Nat) :
    termK' ctx t = denoteTerm ctx (coefK (recCoefWord t)) (monOf 4 (recMonWord t)) := by
  unfold termK' denoteTerm
  rw [coefK_beq_one, monK'_eq]
  cases Nat.beq (recCoefWord t) 1 <;> rfl

theorem coefK_eq_zero (w : Nat) (h : Nat.beq w 0 = true) : coefK w = 0 := by
  rw [Nat.eq_of_beq_eq_true h]; rfl

theorem coefK_ne_zero (w : Nat) (h : Nat.beq w 0 = false) : coefK w ≠ 0 := by
  have hw : w ≠ 0 := fun h1 => by rw [h1] at h; cases h
  unfold coefK
  cases Nat.blt w 9223372036854775808
  · exact fun h1 => Int.noConfusion h1
  · exact fun h1 => hw (Int.ofNat.inj h1)

theorem denote'_go_num [Ring α] (ctx : Context α) (k : Int) (acc : α) (hk : k ≠ 0) :
    Poly.denote'.go ctx (.num k) acc = acc + Int.cast k := by
  match k, hk with
  | .ofNat 0, h => exact absurd rfl h
  | .ofNat (_ + 1), _ => rfl
  | .negSucc _, _ => rfl

theorem goK_eq [Ring α] (ctx : Context α) (c r : Nat) (acc : α) :
    goK ctx c r acc = Poly.denote'.go ctx (polyOf (c + 1) r) acc := by
  induction c generalizing r acc with
  | zero =>
    show @Bool.rec (fun _ => α) (acc + termK' ctx (headRec r))
      (@Bool.rec (fun _ => α) (acc + Int.cast (coefK (recCoefWord (headRec r)))) acc
        (Nat.beq (recCoefWord (headRec r)) 0))
      (Nat.beq (slotPow (recMonWord (headRec r))) 0) = _
    unfold polyOf
    cases Nat.beq (slotPow (recMonWord (headRec r))) 0
    · show _ = Poly.denote'.go ctx (.num 0) (acc + denoteTerm ctx _ _)
      rw [termK'_eq]; rfl
    · cases h : Nat.beq (recCoefWord (headRec r)) 0
      · show _ = Poly.denote'.go ctx (.num (coefK (recCoefWord (headRec r)))) acc
        rw [denote'_go_num ctx _ acc (coefK_ne_zero _ h)]
      · show acc = Poly.denote'.go ctx (.num (coefK (recCoefWord (headRec r)))) acc
        rw [coefK_eq_zero _ h]; rfl
  | succ c ih =>
    show goK ctx c (tailRecs r) (acc + termK' ctx (headRec r)) =
      Poly.denote'.go ctx (polyOf (c + 1) (tailRecs r)) (acc + denoteTerm ctx _ _)
    rw [ih, termK'_eq]

/-- `denoteK'` is `Poly.denote'` of the decoded polynomial. -/
theorem denoteK'_eq [Ring α] (ctx : Context α) (count n : Nat) :
    denoteK' ctx count n = (polyOf count n).denote' ctx := by
  match count with
  | 0 => rfl
  | 1 =>
    show @Bool.rec (fun _ => α) (termK' ctx (headRec n)) _
      (Nat.beq (slotPow (recMonWord (headRec n))) 0) = _
    unfold polyOf
    cases Nat.beq (slotPow (recMonWord (headRec n))) 0
    · show _ = Poly.denote'.go ctx (.num 0) (denoteTerm ctx _ _)
      rw [termK'_eq]; rfl
    · rfl
  | c + 2 =>
    show goK ctx c (tailRecs n) (termK' ctx (headRec n)) =
      Poly.denote'.go ctx (polyOf (c + 1) (tailRecs n)) (denoteTerm ctx _ _)
    rw [goK_eq, termK'_eq]

/-- Both shapes denote the same ring element. -/
theorem denoteK'_eq_denoteK [Ring α] (ctx : Context α) (count n : Nat) :
    denoteK' ctx count n = denoteK ctx count n := by
  rw [denoteK'_eq, denoteK_eq, Poly.denote'_eq_denote]

end PolyDenote
