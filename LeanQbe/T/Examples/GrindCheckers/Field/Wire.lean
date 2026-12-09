/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Grind.FieldNormNum
public import Init.Grind.Ring.FieldSolver
public import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
import LeanQbe.T.FlatLemmas

/-!
# `GrindCheckers.Field.Wire`: `FRAT1` Wire Format & Kernel-Fast Field Denotation

Defines the compact 64-bit aligned `FRAT1` binary wire format (empty certificate `certBA`),
its pure Lean `Rat` / `PolyQ` reference evaluators, its GMP-fast kernel denotations (`Nat.rec` +
`Bool.rec` + `Nat.land`/`Nat.shiftRight`), and soundness bridges to `[Lean.Grind.Field α]`
`[Lean.Grind.IsCharP α 0]` (`<= std3`).

Modes (`w[0]` magic):
* Mode 0 (`fratMagicRpn = 0x0000000154415246`): Direct RPN rational expression equality
  `(lhs, rhs)` supporting `add`, `sub`, `mul`, `div`, `inv`, `neg`, `npow`, `zpow`, `nat_imm`,
  `nat_bn`, `int_imm`, `rat_bn`.
* Mode 1 (`fratMagicPolyQ = 0x0001000154415246`): `PolyQ` multivariate common-denominator
  polynomial equality `P_L / den_L = P_R / den_R` over W16 `(mon, coef)` records.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Field.Wire

open Lean.Grind Lean.Grind.CommRing Lean.Grind.Field.NormNum LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Common
export Common (mask64 i64WordK signedMagK i64WordK_eq signedMagK_eq)

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-! ## 1. Magic Headers, Word Constants & Kernel Primitives -/

/-- Mode-0 `FRAT1` magic (`version = 1`, `mode = 0` RPN rational equality). -/
@[expose] public def fratMagicRpn : Nat := 0x0000000154415246

/-- Mode-1 `FRAT1` magic (`version = 1`, `mode = 1` PolyQ common-denominator equality). -/
@[expose] public def fratMagicPolyQ : Nat := 0x0001000154415246

/-- Extract low `k` `64`-bit little-endian words as one `Nat` via a single GMP mask. -/
public abbrev lowWordsK (s k : Nat) : Nat :=
  Nat.land s (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 k)) 1)

private theorem lowWordsK_eq_mod (s k : Nat) :
    lowWordsK s k = s % 2 ^ (64 * k) := by
  unfold lowWordsK
  have hsh : Nat.shiftLeft 1 (64 * k) = 2 ^ (64 * k) := by
    change 1 <<< (64 * k) = 2 ^ (64 * k)
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  change s &&& (Nat.shiftLeft 1 (64 * k) - 1) = s % 2 ^ (64 * k)
  rw [hsh]
  exact Nat.and_two_pow_sub_one_eq_mod s (64 * k)

private theorem land_mask64_eq_mod (s : Nat) :
    s &&& mask64 = s % 2 ^ 64 :=
  Common.land_mask64 s

private theorem land_mask64_lt (x : Nat) : x &&& mask64 < 2 ^ 64 := by
  rw [land_mask64_eq_mod]
  exact Nat.mod_lt x (by decide)

/-! ## 2. Mode 0: Kernel-Fast RPN Field Denotation (`Nat.rec` / `Bool.rec` / `List.rec`) -/

section RpnDenote

variable {α : Type} [Field α]

/-- Pop two elements `(b :: a :: rest)` and apply binary field op `f a b`, keeping `rest`. -/
@[expose] public noncomputable def pop2K (f : α → α → α) (stk : List α) : List α :=
  List.rec stk (fun b bs _ => List.rec stk (fun a rest _ => f a b :: rest) bs) stk

/-- Pop one element `(a :: rest)` and apply unary field op `f a`, keeping `rest`. -/
@[expose] public noncomputable def pop1K (f : α → α) (stk : List α) : List α :=
  List.rec stk (fun a rest _ => f a :: rest) stk

/-- Extract stack top (default `0`). -/
@[expose] public noncomputable def head0K (stk : List α) : α :=
  List.rec 0 (fun a _ _ => a) stk

/-- One RPN step on `(stream, stk)`, passing `(nextStream, nextStk)` to continuation `k`. -/
@[expose] public noncomputable def stepRpnContK (s : Nat) (stk : List α)
    (k : Nat → List α → α) : α :=
  let w := Nat.land s mask64
  let tag := Nat.land w 255
  let s1 := Nat.shiftRight s 64
  Bool.rec
    -- tag >= 8
    (Bool.rec
      -- tag >= 10
      (Bool.rec
        -- 11: OP_RAT_BN
        (let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 8) 1) 1
         let nl := Nat.land (Nat.shiftRight w 16) 65535
         let dl := Nat.land (Nat.shiftRight w 32) 65535
         let nNat := lowWordsK s1 nl
         let s2 := Nat.shiftRight s1 (Nat.mul 64 nl)
         let dNat := lowWordsK s2 dl
         let z := signedMagK isNeg nNat
         k (Nat.shiftRight s2 (Nat.mul 64 dl))
           (((IntCast.intCast z : α) / (NatCast.natCast dNat : α)) :: stk))
        -- 10: OP_INT_IMM
        (let isNeg := Nat.beq (Nat.land (Nat.shiftRight w 8) 1) 1
         let mag := Nat.shiftRight w 9
         let z := signedMagK isNeg mag
         k s1 ((IntCast.intCast z : α) :: stk))
        (Nat.beq tag 10))
      -- tag 8 or 9
      (Bool.rec
        -- 9: OP_NAT_BN
        (let nl := Nat.land (Nat.shiftRight w 8) 65535
         let v := lowWordsK s1 nl
         k (Nat.shiftRight s1 (Nat.mul 64 nl)) ((OfNat.ofNat v : α) :: stk))
        -- 8: OP_NAT_IMM
        (k s1 ((OfNat.ofNat (Nat.shiftRight w 8) : α) :: stk))
        (Nat.beq tag 8))
      (Nat.blt tag 10))
    -- tag < 8
    (Bool.rec
      -- tag >= 4
      (Bool.rec
        -- 6 or 7
        (let ew := Nat.land s1 mask64
         let s2 := Nat.shiftRight s1 64
         Bool.rec
           (k s2 (pop1K (fun a => a ^ i64WordK ew) stk))
           (k s2 (pop1K (fun a => a ^ ew) stk))
           (Nat.beq tag 6))
        -- 4 or 5
        (Bool.rec
          (k s1 (pop1K Neg.neg stk))
          (k s1 (pop1K Inv.inv stk))
          (Nat.beq tag 4))
        (Nat.blt tag 6))
      -- tag < 4
      (Bool.rec
        -- 2 or 3
        (Bool.rec
          (k s1 (pop2K (· / ·) stk))
          (k s1 (pop2K (· * ·) stk))
          (Nat.beq tag 2))
        -- 0 or 1
        (Bool.rec
          (k s1 (pop2K (· - ·) stk))
          (k s1 (pop2K (· + ·) stk))
          (Nat.beq tag 0))
        (Nat.blt tag 2))
      (Nat.blt tag 4))
    (Nat.blt tag 8)

/-- Linear CPS RPN evaluator using `Nat.rec` (`O(ops)` kernel steps). -/
@[expose] public noncomputable def evalRpnK (ops stream : Nat) : α :=
  Nat.rec (fun _ stk => head0K stk) (fun _ ih s stk => stepRpnContK s stk ih) ops stream []

/-- Decode header word `1`: `lhs_ops` from `FRAT1` Mode-0 encoding `n`. -/
public abbrev rpnLhsOpsK (n : Nat) : Nat :=
  Nat.land (Nat.shiftRight n 64) mask64

/-- Decode header word `2`: `lhs_words` from `FRAT1` Mode-0 encoding `n`. -/
public abbrev rpnLhsWordsK (n : Nat) : Nat :=
  Nat.land (Nat.shiftRight n 128) mask64

/-- Decode header word `3`: `rhs_ops` from `FRAT1` Mode-0 encoding `n`. -/
public abbrev rpnRhsOpsK (n : Nat) : Nat :=
  Nat.land (Nat.shiftRight n 192) mask64

/-- Kernel-fast LHS denotation for a Mode-0 `FRAT1` buffer encoded as `Nat` literal `n`. -/
@[expose] public noncomputable def denoteRpnLhsK (n : Nat) : α :=
  evalRpnK (rpnLhsOpsK n) (Nat.shiftRight n 256)

/-- Kernel-fast RHS denotation for a Mode-0 `FRAT1` buffer encoded as `Nat` literal `n`. -/
@[expose] public noncomputable def denoteRpnRhsK (n : Nat) : α :=
  evalRpnK (rpnRhsOpsK n) (Nat.shiftRight n (Nat.add 256 (Nat.mul 64 (rpnLhsWordsK n))))

end RpnDenote

/-! ## 3. Pure `Rat` Reference Specification & Exact Soundness Bridge -/

/-- Exact `Rat` evaluation of one RPN instruction word stream with word-budget checking. -/
@[expose] public def stepRpnRat (rem s : Nat) (stk : List Rat) : Option (Nat × Nat × List Rat) :=
  if rem < 1 then none else
  let w := s &&& mask64
  let tag := w &&& 255
  let s1 := s >>> 64
  let rem1 := rem - 1
  match tag with
  | 0 => match stk with
    | b :: a :: rest => some (rem1, s1, (a + b) :: rest)
    | _ => none
  | 1 => match stk with
    | b :: a :: rest => some (rem1, s1, (a - b) :: rest)
    | _ => none
  | 2 => match stk with
    | b :: a :: rest => some (rem1, s1, (a * b) :: rest)
    | _ => none
  | 3 => match stk with
    | b :: a :: rest => if b == 0 then none else some (rem1, s1, (a / b) :: rest)
    | _ => none
  | 4 => match stk with
    | a :: rest => if a == 0 then none else some (rem1, s1, a⁻¹ :: rest)
    | _ => none
  | 5 => match stk with
    | a :: rest => some (rem1, s1, (-a) :: rest)
    | _ => none
  | 6 =>
    if rem1 < 1 then none else
    let ew := s1 &&& mask64
    let s2 := s1 >>> 64
    match stk with
    | a :: rest => some (rem1 - 1, s2, (a ^ ew) :: rest)
    | _ => none
  | 7 =>
    if rem1 < 1 then none else
    let ew := s1 &&& mask64
    let z : Int := (BitVec.ofNat 64 ew).toInt
    let s2 := s1 >>> 64
    match stk with
    | a :: rest =>
      if z < 0 && a == 0 then none else some (rem1 - 1, s2, (a ^ z) :: rest)
    | _ => none
  | 8 =>
    let val := w >>> 8
    some (rem1, s1, (val : Rat) :: stk)
  | 9 =>
    if (w >>> 24) ≠ 0 then none else
    let nl := (w >>> 8) &&& 65535
    if rem1 < nl then none else
    let val := s1 % 2 ^ (64 * nl)
    some (rem1 - nl, s1 >>> (64 * nl), (val : Rat) :: stk)
  | 10 =>
    let isNeg := ((w >>> 8) &&& 1) == 1
    let mag := w >>> 9
    let z : Int := if isNeg then -(mag : Int) else (mag : Int)
    some (rem1, s1, (z : Rat) :: stk)
  | 11 =>
    if (w >>> 48) ≠ 0 then none else
    let isNeg := ((w >>> 8) &&& 1) == 1
    let nl := (w >>> 16) &&& 65535
    let dl := (w >>> 32) &&& 65535
    if dl == 0 || rem1 < nl + dl then none else
    let nNat := s1 % 2 ^ (64 * nl)
    let s2 := s1 >>> (64 * nl)
    let dNat := s2 % 2 ^ (64 * dl)
    if dNat == 0 then none else
    let z : Int := if isNeg then -(nNat : Int) else (nNat : Int)
    some (rem1 - (nl + dl), s2 >>> (64 * dl), ((z : Rat) / (dNat : Rat)) :: stk)
  | _ => none

/-- Multi-step `Rat` RPN evaluator requiring exact word budget exhaustion & singleton stack. -/
@[expose] public def runRpnRat : Nat → Nat → Nat → List Rat → Option Rat
  | 0, rem, _, stk =>
    if rem == 0 then
      match stk with
      | [q] => some q
      | _ => none
    else none
  | ops + 1, rem, s, stk =>
    match stepRpnRat rem s stk with
    | some (rem', s', stk') => runRpnRat ops rem' s' stk'
    | none => none

/-- Exact specification predicate for Mode-0 `FRAT1` problem byte list `bs`. -/
@[expose] public def validFratRpnEq (bs : List UInt8) : Prop :=
  bs.length % 8 = 0 ∧ 32 ≤ bs.length ∧
  let n := littleEndian bs
  let totalWords := bs.length / 8
  let magic := n &&& mask64
  let lhsOps := (n >>> 64) &&& mask64
  let lhsWords := (n >>> 128) &&& mask64
  let rhsOps := (n >>> 192) &&& mask64
  magic = fratMagicRpn ∧
  1 ≤ lhsOps ∧ 1 ≤ rhsOps ∧
  1 ≤ lhsWords ∧ 4 + lhsWords < totalWords ∧
  ∃ qL qR : Rat,
    runRpnRat lhsOps lhsWords (n >>> 256) [] = some qL ∧
    runRpnRat rhsOps (totalWords - 4 - lhsWords) (n >>> (256 + 64 * lhsWords)) [] = some qR ∧
    qL = qR

private theorem opt_ite_none_ne {α : Type} {p : Prop} [Decidable p] {a : Option α} {x : α}
    (h : (if p then none else a) = some x) : ¬ p ∧ a = some x := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩

private theorem opt_ite_none_eq {α : Type} {p : Prop} [Decidable p] {a : Option α} {x : α}
    (hnp : ¬ p) (ha : a = some x) : (if p then none else a) = some x := by
  rw [ite_eq_right hnp]; exact ha

private theorem some_triple_inj {a1 a2 b1 b2 : Nat} {c1 c2 : List Rat}
    (h : some (a1, b1, c1) = some (a2, b2, c2)) : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem nat_lt12_cases : ∀ {tg : Nat}, tg < 12 →
    tg = 0 ∨ tg = 1 ∨ tg = 2 ∨ tg = 3 ∨ tg = 4 ∨ tg = 5 ∨ tg = 6 ∨ tg = 7 ∨
      tg = 8 ∨ tg = 9 ∨ tg = 10 ∨ tg = 11
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | 9, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl)))))))))
  | 10, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl rfl))))))))))
  | 11, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr rfl))))))))))
  | _ + 12, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 12 _))

private theorem stepRpnRat_ge12 {rem s : Nat} {stk : List Rat}
    (hge : 12 ≤ (s &&& mask64) &&& 255) : stepRpnRat rem s stk = none := by
  unfold stepRpnRat
  by_cases hrem : rem < 1
  · rw [ite_eq_left hrem]
  · rw [ite_eq_right hrem]; dsimp only
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge
    rw [hk]; rfl

private theorem stepRpnRat_eq_bin {rem s k : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = k)
    (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    stepRpnRat rem s stk = match stk with
      | b :: a :: rest =>
        some (rem - 1, s >>> 64, (if k = 0 then a + b else if k = 1 then a - b else a * b) :: rest)
      | _ => none := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]
  rcases hk with rfl | rfl | rfl <;> rfl

private theorem stepRpnRat_eq_3 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 3) :
    stepRpnRat rem s stk = match stk with
      | b :: a :: rest => if b == 0 then none else some (rem - 1, s >>> 64, (a / b) :: rest)
      | _ => none := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_eq_4 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 4) :
    stepRpnRat rem s stk = match stk with
      | a :: rest => if a == 0 then none else some (rem - 1, s >>> 64, a⁻¹ :: rest)
      | _ => none := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_eq_5 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 5) :
    stepRpnRat rem s stk = match stk with
      | a :: rest => some (rem - 1, s >>> 64, (-a) :: rest)
      | _ => none := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_eq_6 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 6) :
    stepRpnRat rem s stk =
      if rem - 1 < 1 then none else
      match stk with
      | a :: rest => some (rem - 1 - 1, (s >>> 64) >>> 64, (a ^ ((s >>> 64) &&& mask64)) :: rest)
      | _ => none := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_eq_7 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 7) :
    stepRpnRat rem s stk =
      if rem - 1 < 1 then none else
      match stk with
      | a :: rest =>
        if (BitVec.ofNat 64 ((s >>> 64) &&& mask64)).toInt < 0 && a == 0 then none
        else some (rem - 1 - 1, (s >>> 64) >>> 64,
          (a ^ (BitVec.ofNat 64 ((s >>> 64) &&& mask64)).toInt) :: rest)
      | _ => none := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_eq_8 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 8) :
    stepRpnRat rem s stk =
      some (rem - 1, s >>> 64, (((s &&& mask64) >>> 8 : Nat) : Rat) :: stk) := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_eq_9 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 9) :
    let w := s &&& mask64; let nl := (w >>> 8) &&& 65535
    stepRpnRat rem s stk = if (w >>> 24) ≠ 0 then none else if rem - 1 < nl then none
      else some (rem - 1 - nl, (s >>> 64) >>> (64 * nl),
        (((s >>> 64) % 2 ^ (64 * nl) : Nat) : Rat) :: stk) := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_eq_10 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 10) :
    let w := s &&& mask64
    let z : Int :=
      if ((w >>> 8) &&& 1) == 1 then -((w >>> 9 : Nat) : Int) else ((w >>> 9 : Nat) : Int)
    stepRpnRat rem s stk = some (rem - 1, s >>> 64, (z : Rat) :: stk) := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_eq_11 {rem s : Nat} {stk : List Rat}
    (hrem : ¬ rem < 1) (htg : (s &&& mask64) &&& 255 = 11) :
    let w := s &&& mask64; let s1 := s >>> 64
    let nl := (w >>> 16) &&& 65535; let dl := (w >>> 32) &&& 65535
    stepRpnRat rem s stk =
      if (w >>> 48) ≠ 0 then none else if dl == 0 || rem - 1 < nl + dl then none
      else if ((s1 >>> (64 * nl)) % 2 ^ (64 * dl)) == 0 then none
      else
        let z : Int := if ((w >>> 8) &&& 1) == 1
          then -((s1 % 2 ^ (64 * nl) : Nat) : Int) else ((s1 % 2 ^ (64 * nl) : Nat) : Int)
        some (rem - 1 - (nl + dl), (s1 >>> (64 * nl)) >>> (64 * dl),
          ((z : Rat) / (((s1 >>> (64 * nl)) % 2 ^ (64 * dl) : Nat) : Rat)) :: stk) := by
  unfold stepRpnRat; rw [ite_eq_right hrem]; dsimp only; rw [htg]; rfl

private theorem stepRpnRat_bridge {α : Type} [Field α] [IsCharP α 0]
    {rem s rem' s' : Nat} {rstk rstk' : List Rat}
    (hstep : stepRpnRat rem s rstk = some (rem', s', rstk'))
    (k : Nat → List α → α) :
    stepRpnContK s (rstk.map ofRat) k = k s' (rstk'.map ofRat) := by
  have hrem : ¬ rem < 1 := fun h => by
    unfold stepRpnRat at hstep; rw [ite_eq_left h] at hstep; cases hstep
  by_cases hlt : (s &&& mask64) &&& 255 < 12
  · have htagDef : Nat.land (Nat.land s mask64) 255 = (s &&& mask64) &&& 255 := rfl
    rcases nat_lt12_cases hlt with
      htg | htg | htg | htg | htg | htg | htg | htg | htg | htg | htg | htg
    · rw [stepRpnRat_eq_bin hrem htg (Or.inl rfl)] at hstep
      rcases rstk with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · cases hstep
      · cases hstep
      · obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
        unfold stepRpnContK; dsimp only; rw [htagDef, htg]
        change k (s >>> 64) ((ofRat a + ofRat b) :: rest.map ofRat) = _
        rw [← ofRat_add]; rfl
    · rw [stepRpnRat_eq_bin hrem htg (Or.inr (Or.inl rfl))] at hstep
      rcases rstk with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · cases hstep
      · cases hstep
      · obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
        unfold stepRpnContK; dsimp only; rw [htagDef, htg]
        change k (s >>> 64) ((ofRat a - ofRat b) :: rest.map ofRat) = _
        rw [← ofRat_sub]; rfl
    · rw [stepRpnRat_eq_bin hrem htg (Or.inr (Or.inr rfl))] at hstep
      rcases rstk with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · cases hstep
      · cases hstep
      · obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
        unfold stepRpnContK; dsimp only; rw [htagDef, htg]
        change k (s >>> 64) ((ofRat a * ofRat b) :: rest.map ofRat) = _
        rw [← ofRat_mul]; rfl
    · rw [stepRpnRat_eq_3 hrem htg] at hstep
      rcases rstk with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · cases hstep
      · cases hstep
      · obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
        obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
        unfold stepRpnContK; dsimp only; rw [htagDef, htg]
        change k (s >>> 64) ((ofRat a / ofRat b) :: rest.map ofRat) = _
        rw [← ofRat_div]; rfl
    · rw [stepRpnRat_eq_4 hrem htg] at hstep
      rcases rstk with _ | ⟨a, rest⟩
      · cases hstep
      · obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
        obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
        unfold stepRpnContK; dsimp only; rw [htagDef, htg]
        change k (s >>> 64) ((ofRat a)⁻¹ :: rest.map ofRat) = _
        rw [← ofRat_inv]; rfl
    · rw [stepRpnRat_eq_5 hrem htg] at hstep
      rcases rstk with _ | ⟨a, rest⟩
      · cases hstep
      · obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
        unfold stepRpnContK; dsimp only; rw [htagDef, htg]
        change k (s >>> 64) ((-ofRat a) :: rest.map ofRat) = _
        rw [← ofRat_neg]; rfl
    · rw [stepRpnRat_eq_6 hrem htg] at hstep
      obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
      rcases rstk with _ | ⟨a, rest⟩
      · cases hstep
      · obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
        unfold stepRpnContK; dsimp only; rw [htagDef, htg]
        change k ((s >>> 64) >>> 64) (((ofRat a) ^ ((s >>> 64) &&& mask64)) :: rest.map ofRat) = _
        rw [← ofRat_npow]; rfl
    · rw [stepRpnRat_eq_7 hrem htg] at hstep
      obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
      rcases rstk with _ | ⟨a, rest⟩
      · cases hstep
      · obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
        obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
        unfold stepRpnContK; dsimp only; rw [htagDef, htg]
        change k ((s >>> 64) >>> 64)
          (((ofRat a) ^ i64WordK ((s >>> 64) &&& mask64)) :: rest.map ofRat) = _
        rw [i64WordK_eq _ (land_mask64_lt _), ← ofRat_zpow]; rfl
    · rw [stepRpnRat_eq_8 hrem htg] at hstep
      obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
      unfold stepRpnContK; dsimp only; rw [htagDef, htg]
      change k (s >>> 64) ((OfNat.ofNat ((s &&& mask64) >>> 8) : α) :: rstk.map ofRat) = _
      rw [ofNat_eq]; rfl
    · rw [stepRpnRat_eq_9 hrem htg] at hstep
      obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
      unfold stepRpnContK; dsimp only; rw [htagDef, htg]
      change k ((s >>> 64) >>> (64 * (((s &&& mask64) >>> 8) &&& 65535)))
        ((OfNat.ofNat (lowWordsK (s >>> 64) (((s &&& mask64) >>> 8) &&& 65535)) : α) ::
          rstk.map ofRat) = _
      rw [lowWordsK_eq_mod, ofNat_eq]; rfl
    · rw [stepRpnRat_eq_10 hrem htg] at hstep
      obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
      unfold stepRpnContK; dsimp only; rw [htagDef, htg]
      change k (s >>> 64) ((IntCast.intCast (signedMagK
        (Nat.beq (((s &&& mask64) >>> 8) &&& 1) 1) ((s &&& mask64) >>> 9)) : α) ::
        rstk.map ofRat) = _
      have hb_eq : (Nat.beq (((s &&& mask64) >>> 8) &&& 1) 1) =
          ((((s &&& mask64) >>> 8) &&& 1) == 1) := rfl
      rw [hb_eq, signedMagK_eq, intCast_eq]; rfl
    · rw [stepRpnRat_eq_11 hrem htg] at hstep
      obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨_, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨_, rfl, rfl⟩ := some_triple_inj hstep
      unfold stepRpnContK; dsimp only; rw [htagDef, htg]
      let w := s &&& mask64; let s1 := s >>> 64
      let nl := (w >>> 16) &&& 65535; let dl := (w >>> 32) &&& 65535
      change k ((s1 >>> (64 * nl)) >>> (64 * dl))
        (((IntCast.intCast (signedMagK (Nat.beq ((w >>> 8) &&& 1) 1)
          (lowWordsK s1 nl)) : α) /
          (NatCast.natCast (lowWordsK (s1 >>> (64 * nl)) dl) : α)) :: rstk.map ofRat) = _
      have hb_eq : (Nat.beq ((w >>> 8) &&& 1) 1) = (((w >>> 8) &&& 1) == 1) := rfl
      rw [lowWordsK_eq_mod, lowWordsK_eq_mod, hb_eq, signedMagK_eq, intCast_eq, natCast_eq,
        ← ofRat_div]; rfl
  · rw [stepRpnRat_ge12 (Nat.le_of_not_lt hlt)] at hstep; cases hstep

private theorem runRpnRat_bridge {α : Type} [Field α] [IsCharP α 0] :
    ∀ ops rem s rstk q,
      runRpnRat ops rem s rstk = some q →
      Nat.rec (motive := fun _ => Nat → List α → α)
        (fun _ st => head0K st) (fun _ ih s' st => stepRpnContK s' st ih)
        ops s (rstk.map ofRat) = (ofRat q : α)
  | 0, rem, s, rstk, q, hrun => by
    dsimp only [runRpnRat] at hrun
    by_cases hrem : (rem == 0) = true
    · rw [ite_eq_left hrem] at hrun
      rcases rstk with _ | ⟨x, _ | _⟩
      · cases hrun
      · cases hrun; rfl
      · cases hrun
    · rw [ite_eq_right hrem] at hrun; cases hrun
  | ops + 1, rem, s, rstk, q, hrun => by
    dsimp only [runRpnRat] at hrun
    cases hst : stepRpnRat rem s rstk with
    | none => rw [hst] at hrun; cases hrun
    | some p =>
      rcases p with ⟨rem', s', rstk'⟩
      rw [hst] at hrun
      change stepRpnContK s (rstk.map ofRat) (fun s'' st =>
        Nat.rec (motive := fun _ => Nat → List α → α)
          (fun _ st0 => head0K st0) (fun _ ih s''' st1 => stepRpnContK s''' st1 ih)
          ops s'' st) = (ofRat q : α)
      rw [stepRpnRat_bridge hst]
      exact runRpnRat_bridge ops rem' s' rstk' q hrun

private theorem mod_pow2_eq_of_le {B k a b : Nat} (h : a % 2 ^ B = b % 2 ^ B) (hk : k ≤ B) :
    a % 2 ^ k = b % 2 ^ k := by
  have hdvd : 2 ^ k ∣ 2 ^ B := Nat.pow_dvd_pow 2 hk
  calc
    a % 2 ^ k = (a % 2 ^ B) % 2 ^ k := (Nat.mod_mod_of_dvd a hdvd).symm
    _ = (b % 2 ^ B) % 2 ^ k := by rw [h]
    _ = b % 2 ^ k := Nat.mod_mod_of_dvd b hdvd

private theorem div_mod_pow2_eq (a p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    (a / p) % q = (a % (p * q)) / p := by
  have hlt : a % (p * q) < p * q := Nat.mod_lt a (Nat.mul_pos hp hq)
  have hdiv_lt : (a % (p * q)) / p < q := Nat.div_lt_of_lt_mul hlt
  have hdecomp : a = p * (q * (a / (p * q))) + a % (p * q) := by
    have h := (Nat.div_add_mod a (p * q)).symm
    rwa [Nat.mul_assoc] at h
  conv =>
    lhs
    rw [hdecomp, Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.add_comm, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hdiv_lt

private theorem mod_pow2_shiftRight {B sh a b : Nat} (h : a % 2 ^ B = b % 2 ^ B) (hsh : sh ≤ B) :
    (a >>> sh) % 2 ^ (B - sh) = (b >>> sh) % 2 ^ (B - sh) := by
  simp only [Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ sh := Nat.two_pow_pos sh
  have hq : 0 < 2 ^ (B - sh) := Nat.two_pow_pos (B - sh)
  rw [div_mod_pow2_eq a _ _ hp hq, div_mod_pow2_eq b _ _ hp hq]
  have hprod : 2 ^ sh * 2 ^ (B - sh) = 2 ^ B := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hsh]
  rw [hprod, h]

private theorem mod_pow2_and_mask64 {B a b : Nat} (h : a % 2 ^ B = b % 2 ^ B) (h64 : 64 ≤ B) :
    a &&& mask64 = b &&& mask64 := by
  have h1 := mod_pow2_eq_of_le h h64
  rwa [← land_mask64_eq_mod a, ← land_mask64_eq_mod b] at h1

private theorem budget_sub1 {rem B : Nat} (hB : 64 * rem ≤ B) (h1 : 1 ≤ rem) :
    64 * (rem - 1) ≤ B - 64 ∧ 64 ≤ B ∧ B - 64 * (rem - (rem - 1)) = B - 64 := by
  omega

private theorem budget_sub1k {rem B k : Nat} (hB : 64 * rem ≤ B) (h1 : 1 ≤ rem)
    (hk : k ≤ rem - 1) :
    64 * (rem - 1 - k) ≤ B - 64 - 64 * k ∧
    64 * k ≤ B - 64 ∧
    B - 64 * (rem - (rem - 1 - k)) = B - 64 - 64 * k := by
  omega

private theorem stepRpnRat_congr {rem s1 s2 B rstk rem' s1' rstk'}
    (hB : 64 * rem ≤ B)
    (hm : s1 % 2 ^ B = s2 % 2 ^ B)
    (hstep : stepRpnRat rem s1 rstk = some (rem', s1', rstk')) :
    ∃ s2', stepRpnRat rem s2 rstk = some (rem', s2', rstk') ∧
      64 * rem' ≤ B - 64 * (rem - rem') ∧
      s1' % 2 ^ (B - 64 * (rem - rem')) = s2' % 2 ^ (B - 64 * (rem - rem')) := by
  have hrem : ¬ rem < 1 := fun h => by
    unfold stepRpnRat at hstep; rw [ite_eq_left h] at hstep; cases hstep
  have h1 : 1 ≤ rem := Nat.le_of_not_lt hrem
  obtain ⟨hB1, h64, hsub1⟩ := budget_sub1 hB h1
  have hw : s1 &&& mask64 = s2 &&& mask64 := mod_pow2_and_mask64 hm h64
  have hm1 : (s1 >>> 64) % 2 ^ (B - 64) = (s2 >>> 64) % 2 ^ (B - 64) :=
    mod_pow2_shiftRight hm h64
  have finish1 {out : List Rat} (he : some (rem - 1, s1 >>> 64, out) = some (rem', s1', rstk')) :
      ∃ s2', some (rem - 1, s2 >>> 64, out) = some (rem', s2', rstk') ∧
        64 * rem' ≤ B - 64 * (rem - rem') ∧
        s1' % 2 ^ (B - 64 * (rem - rem')) = s2' % 2 ^ (B - 64 * (rem - rem')) := by
    obtain ⟨rfl, rfl, rfl⟩ := some_triple_inj he
    exact ⟨s2 >>> 64, rfl, by rwa [hsub1], by rwa [hsub1]⟩
  have finish1_ite {p : Prop} [Decidable p] {out : List Rat}
      (he : (if p then none else some (rem - 1, s1 >>> 64, out)) = some (rem', s1', rstk')) :
      ∃ s2', (if p then none else some (rem - 1, s2 >>> 64, out)) = some (rem', s2', rstk') ∧
        64 * rem' ≤ B - 64 * (rem - rem') ∧
        s1' % 2 ^ (B - 64 * (rem - rem')) = s2' % 2 ^ (B - 64 * (rem - rem')) := by
    obtain ⟨hnp, he⟩ := opt_ite_none_ne he
    obtain ⟨rfl, rfl, rfl⟩ := some_triple_inj he
    exact ⟨s2 >>> 64, opt_ite_none_eq hnp rfl, by rwa [hsub1], by rwa [hsub1]⟩
  by_cases hlt : (s1 &&& mask64) &&& 255 < 12
  · rcases nat_lt12_cases hlt with
      htg | htg | htg | htg | htg | htg | htg | htg | htg | htg | htg | htg
    · rw [stepRpnRat_eq_bin hrem htg (Or.inl rfl)] at hstep
      rw [stepRpnRat_eq_bin hrem (hw ▸ htg) (Or.inl rfl)]
      rcases rstk with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · cases hstep
      · cases hstep
      · exact finish1 hstep
    · rw [stepRpnRat_eq_bin hrem htg (Or.inr (Or.inl rfl))] at hstep
      rw [stepRpnRat_eq_bin hrem (hw ▸ htg) (Or.inr (Or.inl rfl))]
      rcases rstk with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · cases hstep
      · cases hstep
      · exact finish1 hstep
    · rw [stepRpnRat_eq_bin hrem htg (Or.inr (Or.inr rfl))] at hstep
      rw [stepRpnRat_eq_bin hrem (hw ▸ htg) (Or.inr (Or.inr rfl))]
      rcases rstk with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · cases hstep
      · cases hstep
      · exact finish1 hstep
    · rw [stepRpnRat_eq_3 hrem htg] at hstep; rw [stepRpnRat_eq_3 hrem (hw ▸ htg)]
      rcases rstk with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · cases hstep
      · cases hstep
      · exact finish1_ite hstep
    · rw [stepRpnRat_eq_4 hrem htg] at hstep; rw [stepRpnRat_eq_4 hrem (hw ▸ htg)]
      rcases rstk with _ | ⟨a, rest⟩
      · cases hstep
      · exact finish1_ite hstep
    · rw [stepRpnRat_eq_5 hrem htg] at hstep; rw [stepRpnRat_eq_5 hrem (hw ▸ htg)]
      rcases rstk with _ | ⟨a, rest⟩
      · cases hstep
      · exact finish1 hstep
    · rw [stepRpnRat_eq_6 hrem htg] at hstep; rw [stepRpnRat_eq_6 hrem (hw ▸ htg)]
      obtain ⟨hrem1, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨hB2, h64', hsub2⟩ := budget_sub1k hB h1 (Nat.le_of_not_lt hrem1)
      have hm2 := mod_pow2_shiftRight hm1 h64'
      have hew := mod_pow2_and_mask64 hm1 h64'
      rcases rstk with _ | ⟨a, rest⟩
      · cases hstep
      · obtain ⟨rfl, rfl, rfl⟩ := some_triple_inj hstep
        refine ⟨(s2 >>> 64) >>> 64, opt_ite_none_eq hrem1 (by rw [hew]), ?_, ?_⟩
        · rwa [hsub2]
        · rwa [hsub2]
    · rw [stepRpnRat_eq_7 hrem htg] at hstep; rw [stepRpnRat_eq_7 hrem (hw ▸ htg)]
      obtain ⟨hrem1, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨hB2, h64', hsub2⟩ := budget_sub1k hB h1 (Nat.le_of_not_lt hrem1)
      have hm2 := mod_pow2_shiftRight hm1 h64'
      have hew := mod_pow2_and_mask64 hm1 h64'
      rcases rstk with _ | ⟨a, rest⟩
      · cases hstep
      · obtain ⟨hneg, hstep⟩ := opt_ite_none_ne hstep
        obtain ⟨rfl, rfl, rfl⟩ := some_triple_inj hstep
        refine ⟨(s2 >>> 64) >>> 64, opt_ite_none_eq hrem1 ?_, ?_, ?_⟩
        · rw [← hew]; exact opt_ite_none_eq hneg rfl
        · rwa [hsub2]
        · rwa [hsub2]
    · rw [stepRpnRat_eq_8 hrem htg] at hstep; rw [stepRpnRat_eq_8 hrem (hw ▸ htg), ← hw]
      exact finish1 hstep
    · rw [stepRpnRat_eq_9 hrem htg] at hstep; rw [stepRpnRat_eq_9 hrem (hw ▸ htg), ← hw]
      obtain ⟨hw0, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨hnl, hstep⟩ := opt_ite_none_ne hstep
      let nl := ((s1 &&& mask64) >>> 8) &&& 65535
      obtain ⟨hB2, hnl_le, hsub2⟩ := budget_sub1k hB h1 (Nat.le_of_not_lt hnl)
      have hval := mod_pow2_eq_of_le hm1 hnl_le
      obtain ⟨rfl, rfl, rfl⟩ := some_triple_inj hstep
      refine ⟨(s2 >>> 64) >>> (64 * nl),
        opt_ite_none_eq hw0 (opt_ite_none_eq hnl (by rw [hval])), ?_, ?_⟩
      · rwa [hsub2]
      · rw [hsub2]; exact mod_pow2_shiftRight hm1 hnl_le
    · rw [stepRpnRat_eq_10 hrem htg] at hstep; rw [stepRpnRat_eq_10 hrem (hw ▸ htg), ← hw]
      exact finish1 hstep
    · rw [stepRpnRat_eq_11 hrem htg] at hstep; rw [stepRpnRat_eq_11 hrem (hw ▸ htg), ← hw]
      obtain ⟨hw0, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨hbad, hstep⟩ := opt_ite_none_ne hstep
      let nl := ((s1 &&& mask64) >>> 16) &&& 65535
      let dl := ((s1 &&& mask64) >>> 32) &&& 65535
      have hlen_le : nl + dl ≤ rem - 1 := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
        exact Nat.le_of_not_lt (fun hc => hbad (Or.inr hc))
      obtain ⟨hB2, hnd_le, hsub2⟩ := budget_sub1k hB h1 hlen_le
      have hnl_le : 64 * nl ≤ B - 64 :=
        Nat.le_trans (Nat.mul_le_mul_left 64 (Nat.le_add_right nl dl)) hnd_le
      have hm2 := mod_pow2_shiftRight hm1 hnl_le
      have hdl_le' : 64 * dl ≤ B - 64 - 64 * nl := by
        rw [Nat.le_sub_iff_add_le hnl_le, ← Nat.mul_add, Nat.add_comm]; exact hnd_le
      have hnval := mod_pow2_eq_of_le hm1 hnl_le
      have hdval := mod_pow2_eq_of_le hm2 hdl_le'
      obtain ⟨hd0, hstep⟩ := opt_ite_none_ne hstep
      obtain ⟨rfl, rfl, rfl⟩ := some_triple_inj hstep
      refine ⟨((s2 >>> 64) >>> (64 * nl)) >>> (64 * dl),
        opt_ite_none_eq hw0 (opt_ite_none_eq hbad ?_), ?_, ?_⟩
      · rw [← hnval, ← hdval]; exact opt_ite_none_eq hd0 rfl
      · rwa [hsub2]
      · rw [hsub2, Nat.mul_add, ← Nat.sub_sub]; exact mod_pow2_shiftRight hm2 hdl_le'
  · rw [stepRpnRat_ge12 (Nat.le_of_not_lt hlt)] at hstep; cases hstep

private theorem runRpnRat_congr :
    ∀ ops rem s1 s2 B rstk q,
      64 * rem ≤ B →
      s1 % 2 ^ B = s2 % 2 ^ B →
      runRpnRat ops rem s1 rstk = some q →
      runRpnRat ops rem s2 rstk = some q
  | 0, rem, s1, s2, B, rstk, q, _, _, hrun => hrun
  | ops + 1, rem, s1, s2, B, rstk, q, hB, hm, hrun => by
    dsimp only [runRpnRat] at hrun ⊢
    cases hst : stepRpnRat rem s1 rstk with
    | none => rw [hst] at hrun; cases hrun
    | some p =>
      rcases p with ⟨rem', s1', rstk'⟩
      rw [hst] at hrun
      obtain ⟨s2', hst2, hB', hm'⟩ := stepRpnRat_congr hB hm hst
      rw [hst2]
      exact runRpnRat_congr ops rem' s1' s2' (B - 64 * (rem - rem')) rstk' q hB' hm' hrun

private theorem prob_hdr_mod_eq (prob : SizedBytes) (h32 : 32 ≤ prob.len) :
    littleEndian prob.toList % 2 ^ (8 * prob.len) = prob.n % 2 ^ (8 * prob.len) ∧
    (littleEndian prob.toList >>> 64) &&& mask64 = (prob.n >>> 64) &&& mask64 ∧
    (littleEndian prob.toList >>> 128) &&& mask64 = (prob.n >>> 128) &&& mask64 ∧
    (littleEndian prob.toList >>> 192) &&& mask64 = (prob.n >>> 192) &&& mask64 := by
  have hle : littleEndian prob.toList = prob.n % 2 ^ (8 * prob.len) := by
    rw [SizedBytes.littleEndian_toList]; rfl
  have hmod : littleEndian prob.toList % 2 ^ (8 * prob.len) = prob.n % 2 ^ (8 * prob.len) := by
    rw [hle, Nat.mod_mod]
  exact ⟨hmod,
    mod_pow2_and_mask64 (mod_pow2_shiftRight hmod (by omega)) (by omega),
    mod_pow2_and_mask64 (mod_pow2_shiftRight hmod (by omega)) (by omega),
    mod_pow2_and_mask64 (mod_pow2_shiftRight hmod (by omega)) (by omega)⟩

/-- Top-level kernel soundness for Mode 0 `FRAT1`: if `prob : SizedBytes` encodes a valid equal
pair (`validFratRpnEq prob.toList`), then `denoteRpnLhsK prob.n = denoteRpnRhsK prob.n`. -/
public theorem denoteRpn_eq_of_valid {α : Type} [Field α] [IsCharP α 0]
    (prob : SizedBytes) (_hval : prob.Valid) (hEq : validFratRpnEq prob.toList) :
    denoteRpnLhsK (α := α) prob.n = denoteRpnRhsK (α := α) prob.n := by
  rcases hEq with ⟨hdiv, h32, hrest⟩
  dsimp only at hrest
  rcases hrest with ⟨_, hlOpsPos, hrOpsPos, hlWPos, hltW, qL, qR, hrunL, hrunR, hqEq⟩
  have hlen : prob.toList.length = prob.len := SizedBytes.toList_length prob
  rw [hlen] at hdiv h32
  obtain ⟨hmodRoot, hlOps_eq, hlW_eq, hrOps_eq⟩ := prob_hdr_mod_eq prob h32
  let lw := (littleEndian prob.toList >>> 128) &&& mask64
  have hL : runRpnRat (rpnLhsOpsK prob.n) (rpnLhsWordsK prob.n) (prob.n >>> 256) [] = some qL := by
    change runRpnRat ((prob.n >>> 64) &&& mask64) ((prob.n >>> 128) &&& mask64) _ _ = _
    rw [← hlOps_eq, ← hlW_eq]
    exact runRpnRat_congr _ _ _ _ (8 * prob.len - 256) [] qL (by omega)
      (mod_pow2_shiftRight hmodRoot (by omega)) hrunL
  have hrunR' : runRpnRat ((littleEndian prob.toList >>> 192) &&& mask64)
      (prob.len / 8 - 4 - lw) (littleEndian prob.toList >>> (256 + 64 * lw)) [] = some qR := by
    simpa only [hlen, lw] using hrunR
  have hR : runRpnRat (rpnRhsOpsK prob.n) (prob.len / 8 - 4 - rpnLhsWordsK prob.n)
      (prob.n >>> (256 + 64 * rpnLhsWordsK prob.n)) [] = some qR := by
    change runRpnRat ((prob.n >>> 192) &&& mask64)
      (prob.len / 8 - 4 - ((prob.n >>> 128) &&& mask64))
      (prob.n >>> (256 + 64 * ((prob.n >>> 128) &&& mask64))) [] = some qR
    rw [← hrOps_eq, ← hlW_eq]
    exact runRpnRat_congr _ _ _ _ (8 * prob.len - (256 + 64 * lw)) [] qR (by omega)
      (mod_pow2_shiftRight hmodRoot (by change 256 + 64 * lw ≤ 8 * prob.len; omega)) hrunR'
  have dL : denoteRpnLhsK (α := α) prob.n = ofRat qL := runRpnRat_bridge _ _ _ [] qL hL
  have dR : denoteRpnRhsK (α := α) prob.n = ofRat qR := runRpnRat_bridge _ _ _ [] qR hR
  rw [dL, dR, hqEq]

/-! ## 4. Mode 1: `PolyQ` Common-Denominator Kernel Denotation & Cancellation -/

section PolyQDenote

variable {α : Type} [Field α]

/-- One W16 monomial factor `ctx.get v ^ p` (`p = 1` simplified). -/
@[expose] public noncomputable def pqPowK (ctx : Context α) (v p : Nat) : α :=
  Bool.rec (ctx.get v ^ p) (ctx.get v) (Nat.beq p 1)

/-- Monomial product up to first slot with `pow = 0`. -/
@[expose] public noncomputable def pqMonK (ctx : Context α) (fuel : Nat) : Nat → α :=
  Nat.rec (fun _ => 1)
    (fun _ ih w =>
      let v := Nat.land w 255
      let p := Nat.land (Nat.shiftRight w 8) 255
      Bool.rec (pqPowK ctx v p * ih (Nat.shiftRight w 16)) 1 (Nat.beq p 0))
    fuel

/-- Polynomial sum of `count` W16 `(mon : u64, coef : i64)` records via `Nat.rec`. -/
@[expose] public noncomputable def pqSumK (ctx : Context α) (count stream : Nat) : α :=
  Nat.rec (fun _ => IntCast.intCast (0 : Int))
    (fun _ ih s =>
      let mon := Nat.land s mask64
      let coefW := Nat.land (Nat.shiftRight s 64) mask64
      i64WordK coefW • pqMonK ctx 4 mon + ih (Nat.shiftRight s 128))
    count stream

/-- Decode `PolyQ` header: `n_lhs`, `den_lhs`, `den_rhs`. -/
public abbrev pqLhsCountK (n : Nat) : Nat := Nat.land (Nat.shiftRight n 64) mask64
public abbrev pqLhsDenK (n : Nat) : Nat := Nat.land (Nat.shiftRight n 128) mask64
public abbrev pqRhsDenK (n : Nat) : Nat := Nat.land (Nat.shiftRight n 192) mask64

/-- `RHS` record count inferred from total byte length and `n_lhs`. -/
public abbrev pqRhsCountK (lenBytes n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.sub (Nat.div lenBytes 8) 4) (Nat.mul 2 (pqLhsCountK n))) 2

/-- Kernel-fast `PolyQ` LHS denotation (`P_L * (den_L : α)⁻¹`). -/
@[expose] public noncomputable def denotePolyQLhsK (ctx : Context α) (n : Nat) : α :=
  pqSumK ctx (pqLhsCountK n) (Nat.shiftRight n 256) * (NatCast.natCast (pqLhsDenK n) : α)⁻¹

/-- Kernel-fast `PolyQ` RHS denotation (`P_R * (den_R : α)⁻¹`). -/
@[expose] public noncomputable def denotePolyQRhsK (ctx : Context α) (lenBytes n : Nat) : α :=
  pqSumK ctx (pqRhsCountK lenBytes n)
    (Nat.shiftRight n (Nat.add 256 (Nat.mul 128 (pqLhsCountK n)))) *
    (NatCast.natCast (pqRhsDenK n) : α)⁻¹

end PolyQDenote

/-- Extract `k` W16 `(mon : u64, coef : i64)` pairs from stream `s`. -/
@[expose] public def parseW16Pairs : Nat → Nat → List (Nat × Int)
  | 0, _ => []
  | k + 1, s =>
    let mon := s &&& mask64
    let cw := (s >>> 64) &&& mask64
    (mon, (BitVec.ofNat 64 cw).toInt) :: parseW16Pairs k (s >>> 128)

/-- Direct evaluation of `(mon, coef)` list in `[CommRing α]` using `pqMonK`. -/
@[expose] public noncomputable def evalTerms {α : Type} [Field α] (ctx : Context α) :
    List (Nat × Int) → α
  | [] => 0
  | (m, c) :: rest => c • pqMonK ctx 4 m + evalTerms ctx rest

private theorem pqSumK_eq_evalTerms {α : Type} [Field α] (ctx : Context α) :
    ∀ k s, pqSumK ctx k s = evalTerms ctx (parseW16Pairs k s)
  | 0, _ => by
    change (IntCast.intCast (0 : Int) : α) = 0
    exact Ring.intCast_zero
  | k + 1, s => by
    change i64WordK ((s >>> 64) &&& mask64) • pqMonK ctx 4 (s &&& mask64) +
        pqSumK ctx k (s >>> 128) = _
    dsimp only [parseW16Pairs, evalTerms]
    rw [pqSumK_eq_evalTerms ctx k (s >>> 128), i64WordK_eq _ (land_mask64_lt _)]

/-- Permuting term list preserves `evalTerms`. -/
public theorem evalTerms_perm {α : Type} [Field α] (ctx : Context α)
    {xs ys : List (Nat × Int)} (hp : xs.Perm ys) :
    evalTerms ctx xs = evalTerms ctx ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨m, c⟩
    dsimp only [evalTerms]; rw [ih]
  | swap x y l =>
    rcases x with ⟨m1, c1⟩; rcases y with ⟨m2, c2⟩
    dsimp only [evalTerms]
    rw [← Semiring.add_assoc, Semiring.add_comm (c2 • _), Semiring.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Merging equal-monomial terms preserves `evalTerms`. -/
public theorem evalTerms_merge_cons {α : Type} [Field α] (ctx : Context α)
    (m : Nat) (c1 c2 : Int) (rest : List (Nat × Int)) :
    evalTerms ctx ((m, c1) :: (m, c2) :: rest) = evalTerms ctx ((m, c1 + c2) :: rest) := by
  dsimp only [evalTerms]
  rw [← Semiring.add_assoc, Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul,
    Ring.zsmul_eq_intCast_mul, Ring.intCast_add, Semiring.right_distrib]

/-- If every coefficient in `ts` is zero, `evalTerms ctx ts = 0`. -/
public theorem evalTerms_all_zero {α : Type} [Field α] (ctx : Context α)
    {ts : List (Nat × Int)} (hz : ∀ p ∈ ts, p.2 = 0) :
    evalTerms ctx ts = 0 := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    have hc : c = 0 := hz (m, c) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2 = 0 := fun q hq => hz q (List.mem_cons_of_mem _ hq)
    dsimp only [evalTerms]
    rw [hc, Ring.zsmul_eq_intCast_mul, Ring.intCast_zero, Semiring.zero_mul,
      ih hrest, Semiring.add_zero]

/-- Scaling all coefficients by integer `k` scales `evalTerms` by `(k : α)`. -/
public theorem evalTerms_scale {α : Type} [Field α] (ctx : Context α) (k : Int)
    (ts : List (Nat × Int)) :
    evalTerms ctx (ts.map fun (m, c) => (m, k * c)) = (k : α) * evalTerms ctx ts := by
  induction ts with
  | nil => dsimp only [List.map, evalTerms]; rw [Semiring.mul_zero]
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    dsimp only [List.map, evalTerms]
    rw [ih, Ring.zsmul_eq_intCast_mul, Ring.zsmul_eq_intCast_mul, Ring.intCast_mul,
      Semiring.mul_assoc, Semiring.left_distrib]

/-- Appending term lists adds their `evalTerms`. -/
public theorem evalTerms_append {α : Type} [Field α] (ctx : Context α)
    (xs ys : List (Nat × Int)) :
    evalTerms ctx (xs ++ ys) = evalTerms ctx xs + evalTerms ctx ys := by
  induction xs with
  | nil =>
    dsimp only [List.nil_append, evalTerms]
    rw [Semiring.add_comm 0, Semiring.add_zero]
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    dsimp only [List.cons_append, evalTerms]
    rw [ih, Semiring.add_assoc]

/-- Exact `PolyQ` soundness predicate over little-endian bytes: positive denominators `dL, dR`
and cross-multiplied difference list `(dR * cL) ++ (-dL * cR)` sums to zero. -/
@[expose] public def validFratPolyQEq (bs : List UInt8) : Prop :=
  bs.length % 8 = 0 ∧ 32 ≤ bs.length ∧
  let n := littleEndian bs
  let totalWords := bs.length / 8
  let magic := n &&& mask64
  let nL := (n >>> 64) &&& mask64
  let dL := (n >>> 128) &&& mask64
  let dR := (n >>> 192) &&& mask64
  magic = fratMagicPolyQ ∧
  0 < dL ∧ 0 < dR ∧
  2 * nL ≤ totalWords - 4 ∧ (totalWords - 4) % 2 = 0 ∧
  let nR := (totalWords - 4 - 2 * nL) / 2
  let lhsTerms := parseW16Pairs nL (n >>> 256)
  let rhsTerms := parseW16Pairs nR (n >>> (256 + 128 * nL))
  ∀ {α : Type} [Field α] (ctx : Context α),
    evalTerms ctx (lhsTerms.map fun (m, c) => (m, (dR : Int) * c)) +
      evalTerms ctx (rhsTerms.map fun (m, c) => (m, -(dL : Int) * c)) = 0

private theorem parseW16Pairs_congr :
    ∀ k s1 s2 B,
      128 * k ≤ B →
      s1 % 2 ^ B = s2 % 2 ^ B →
      parseW16Pairs k s1 = parseW16Pairs k s2
  | 0, _, _, _, _, _ => rfl
  | k + 1, s1, s2, B, hB, hm => by
    dsimp only [parseW16Pairs]
    have h64 : 64 ≤ B := by omega
    have h128 : 128 ≤ B := by omega
    have hm1 := mod_pow2_shiftRight hm h64
    have hm2 := mod_pow2_shiftRight hm h128
    have hmon := mod_pow2_and_mask64 hm h64
    have hcoef := mod_pow2_and_mask64 hm1 (by omega)
    rw [hmon, hcoef, parseW16Pairs_congr k (s1 >>> 128) (s2 >>> 128) (B - 128) (by omega) hm2]

/-- Top-level kernel soundness for Mode 1 `PolyQ`: if `prob : SizedBytes` satisfies
`validFratPolyQEq prob.toList`, then `denotePolyQLhsK ctx prob.n` equals
`denotePolyQRhsK ctx prob.len prob.n` in every `[Field α] [IsCharP α 0]`. -/
public theorem denotePolyQ_eq_of_valid {α : Type} [Field α] [IsCharP α 0]
    (ctx : Context α) (prob : SizedBytes) (_hval : prob.Valid)
    (hEq : validFratPolyQEq prob.toList) :
    denotePolyQLhsK ctx prob.n = denotePolyQRhsK ctx prob.len prob.n := by
  rcases hEq with ⟨hdiv, h32, hrest⟩
  dsimp only at hrest
  rcases hrest with ⟨_, hdL, hdR, h2nL, hev, hsum0⟩
  have hlen : prob.toList.length = prob.len := SizedBytes.toList_length prob
  rw [hlen] at hdiv h32
  obtain ⟨hmodRoot, hnL_eq, hdL_eq, hdR_eq⟩ := prob_hdr_mod_eq prob h32
  let nL := pqLhsCountK prob.n
  let dL := pqLhsDenK prob.n
  let dR := pqRhsDenK prob.n
  let nR := pqRhsCountK prob.len prob.n
  have hnL_bound : 2 * nL ≤ prob.len / 8 - 4 := by
    change 2 * ((prob.n >>> 64) &&& mask64) ≤ prob.len / 8 - 4
    rw [← hnL_eq, ← hlen]; exact h2nL
  have hnR_le : 2 * nR ≤ prob.len / 8 - 4 - 2 * nL := by
    change 2 * ((prob.len / 8 - 4 - 2 * nL) / 2) ≤ prob.len / 8 - 4 - 2 * nL
    exact Nat.mul_div_le _ 2
  have hB : 256 + 128 * nL + 128 * nR ≤ 8 * prob.len := by omega
  have hLterms : parseW16Pairs nL (littleEndian prob.toList >>> 256) =
      parseW16Pairs nL (prob.n >>> 256) :=
    parseW16Pairs_congr nL _ _ (8 * prob.len - 256) (by omega)
      (mod_pow2_shiftRight hmodRoot (by omega))
  have hRterms : parseW16Pairs nR (littleEndian prob.toList >>> (256 + 128 * nL)) =
      parseW16Pairs nR (prob.n >>> (256 + 128 * nL)) :=
    parseW16Pairs_congr nR _ _ (8 * prob.len - (256 + 128 * nL)) (by omega)
      (mod_pow2_shiftRight hmodRoot (by omega))
  have hzero := hsum0 ctx
  rw [hlen] at hzero
  rw [hnL_eq, hdL_eq, hdR_eq] at hzero
  change evalTerms ctx ((parseW16Pairs nL (littleEndian prob.toList >>> 256)).map
        fun (m, c) => (m, (dR : Int) * c)) +
      evalTerms ctx ((parseW16Pairs nR (littleEndian prob.toList >>> (256 + 128 * nL))).map
        fun (m, c) => (m, -(dL : Int) * c)) = 0 at hzero
  rw [hLterms, hRterms, evalTerms_scale, evalTerms_scale, Ring.intCast_neg,
    Ring.intCast_natCast, Ring.intCast_natCast] at hzero
  rw [← pqSumK_eq_evalTerms, ← pqSumK_eq_evalTerms] at hzero
  have hdL_nz : (dL : α) ≠ 0 := Lean.Grind.Field.natCast_ne_zero
    (by change (prob.n >>> 128) &&& mask64 ≠ 0; rw [← hdL_eq]; omega)
  have hdR_nz : (dR : α) ≠ 0 := Lean.Grind.Field.natCast_ne_zero
    (by change (prob.n >>> 192) &&& mask64 ≠ 0; rw [← hdR_eq]; omega)
  have hsub : (dR : α) * pqSumK ctx nL (prob.n >>> 256) =
      (dL : α) * pqSumK ctx nR (prob.n >>> (256 + 128 * nL)) := by
    rw [Ring.neg_mul] at hzero
    exact AddCommGroup.sub_eq_zero_iff.mp (by rw [Ring.sub_eq_add_neg]; exact hzero)
  unfold denotePolyQLhsK denotePolyQRhsK
  calc
    pqSumK ctx nL (prob.n >>> 256) * (dL : α)⁻¹
      = (dR : α) * pqSumK ctx nL (prob.n >>> 256) * (dR : α)⁻¹ * (dL : α)⁻¹ := by
        rw [CommSemiring.mul_comm (dR : α), Semiring.mul_assoc _ (dR : α),
          Field.mul_inv_cancel hdR_nz, Semiring.mul_one]
    _ = (dL : α) * pqSumK ctx nR (prob.n >>> (256 + 128 * nL)) * (dR : α)⁻¹ * (dL : α)⁻¹ := by
        rw [hsub]
    _ = pqSumK ctx nR (prob.n >>> (256 + 128 * nL)) * (dR : α)⁻¹ := by
        rw [CommSemiring.mul_comm (dL : α),
          Semiring.mul_assoc (pqSumK ctx nR _) (dL : α) (dR : α)⁻¹,
          CommSemiring.mul_comm (dL : α) (dR : α)⁻¹,
          Semiring.mul_assoc (pqSumK ctx nR _) ((dR : α)⁻¹ * (dL : α)) (dL : α)⁻¹,
          Semiring.mul_assoc (dR : α)⁻¹ (dL : α) (dL : α)⁻¹,
          Field.mul_inv_cancel hdL_nz, Semiring.mul_one]

end LeanQbe.T.Examples.GrindCheckers.Field.Wire
