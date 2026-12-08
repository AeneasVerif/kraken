module

/-!
# Dettman Zero-Carry-Propagation Multiplication (`DettmanMultiplication.v` Port)

Pure `Nat`/`Int` port of `Crypto.Arithmetic.DettmanMultiplication`
(`DettmanMultiplication.v:13-553`) without Mathlib, `QArith`, or duplication of `PR-FC-1`'s
`Core/Expr` or `LowerK`:

1. **Ceiling-power-of-two weights in `Nat`:** `weightNat num den i = 2 ^ ⌈(num · i) / den⌉`,
   replacing `DettmanMultiplication.v:387-553` (`QArith`) with pure `Nat` proofs of `WeightProps`,
   `weightNat_s_small`, `weightNat_s_big`, and `weightNat_lt_width`.
2. **General Dettman schedule (`DettmanParams`):** `carryFromPosition`, `carryReduce`,
   `carryReduceRw` (splitting wide accumulators at `2^register_width` before reduction),
   `moveToWeightS`, `carryReduceS`, `reduceCarryBorrow`, `mulmod`, and `squaremod`, together with
   `Dettman.eval_mulmod` and `Dettman.eval_squaremod` (`DettmanMultiplication.v:371-383`).
3. **`secp256k1` `5×52` instantiation (`secp256k1Params`):** `s = 2^256`,
   `c = 2^32 + 977 = 0x1000003d1`, `p = 2^256 - 2^32 - 977`, `rw = 64`, `n = 5`,
   `lastLimbWidth = 48`, `lastReduction = 2`, proving `weight i = 2^(52 * i)`.
4. **Fable §2.3 LowerK Slot Audit (`d × k` and `shr → d`):** `carryReduceRw` splits positions
   `n + i` (`2^416` and `2^364`) at `2^64` via `low 64 : d → w` and `shr 64 : d → w` *before*
   multiplying by the folded constants `0x1000003d10 < 2^64` and `0x1000003d10000 < 2^64`
   (`w × k → d`), and every `shr 52` acts on a `< 2^116` accumulator (`shr 52 : d → w`). Thus
   **neither `d × k` nor `shr` with a `d` result is needed in `PR-FC-1`'s `LowerK`**, provided
   constant scaling `c' * (fw / s)` is constant-folded into `E.const (c' * (fw / s))`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FiatCrypto.Dettman

/-! ## 1. Definitions: Ceiling Weights, Weighted Terms, and Dettman Schedule -/

@[expose] public section

/-- Ceiling integer division `⌈a / b⌉` in `Nat` (for `b > 0`). -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Fiat-Crypto unsaturated limb weight `2 ^ ⌈(num * i) / den⌉` in pure `Nat`. -/
def weightNat (num den i : Nat) : Nat :=
  2 ^ ceilDiv (num * i) den

/-- Weight-system invariants mirroring `Core.v` `Weight.weight_properties`. -/
structure WeightProps (weight : Nat → Nat) : Prop where
  weight_0 : weight 0 = 1
  weight_pos : ∀ i, 0 < weight i
  weight_multiples : ∀ i, weight (i + 1) % weight i = 0

/-- Weighted term list `[(w_k, v_k), ...]` representing `∑ w_k * v_k` in `Nat`. -/
abbrev WPoly := List (Nat × Nat)

/-- Evaluate a weighted term list `∑ t.1 * t.2`. -/
def assocEval : WPoly → Nat
  | [] => 0
  | (w, v) :: rest => w * v + assocEval rest

/-- Schoolbook product of two weighted term lists (`Core.v` `Associational.mul`). -/
def assocMul (p q : WPoly) : WPoly :=
  p.flatMap fun (w1, v1) => q.map fun (w2, v2) => (w1 * w2, v1 * v2)

/-- Symmetric square of a weighted term list (`Core.v` `Associational.square`). -/
def assocSquare : WPoly → WPoly
  | [] => []
  | (w, v) :: ts =>
    let twoV := 2 * v
    ((w * w, v * v) :: ts.map (fun (w', v') => (w * w', twoV * v'))) ++ assocSquare ts

/-- Boolean `Nat` equality (`==` triggers `Nat.reduceBeq` on GMP literals). -/
def natEq (a b : Nat) : Bool :=
  a == b

/-- Accumulate `(w, v)` into the first matching weight bucket (`Core.v` `dedup_weights`). -/
def addAtWeight (w v : Nat) : WPoly → WPoly
  | [] => [(w, v)]
  | (w', v') :: rest =>
    if natEq w w' then (w', v' + v) :: rest
    else (w', v') :: addAtWeight w v rest

/-- Deduplicate weights by summing values at identical weights in first-seen order. -/
def dedupWeights (p : WPoly) : WPoly :=
  p.foldl (fun acc (w, v) => addAtWeight w v acc) []

/-- Carry single term at weight `w` by factor `fw` (`Core.v` `Associational.carryterm`). -/
def assocCarryTerm (w fw : Nat) : Nat × Nat → WPoly
  | (wt, vt) => if natEq wt w then [(w * fw, vt / fw), (w, vt % fw)] else [(wt, vt)]

/-- Carry all terms at weight `w` by factor `fw` (`Core.v` `Associational.carry`). -/
def assocCarry (w fw : Nat) (p : WPoly) : WPoly :=
  p.flatMap (assocCarryTerm w fw)

/-- Borrow single term at weight `w` downward by factor `fw`
    (`Core.v` `Associational.borrowterm`). -/
def assocBorrowTerm (w fw : Nat) : Nat × Nat → WPoly
  | (wt, vt) => if natEq wt w then [(w / fw, vt * fw)] else [(wt, vt)]

/-- Borrow all terms at weight `w` downward by factor `fw` (`Core.v` `Associational.borrow`). -/
def assocBorrow (w fw : Nat) (p : WPoly) : WPoly :=
  p.flatMap (assocBorrowTerm w fw)

/-- Split terms matching exact weight `w`, dividing their weight by `fw` (`Core.v` `split_one`). -/
def splitOne (w fw : Nat) : WPoly → WPoly × WPoly
  | [] => ([], [])
  | (wt, vt) :: rest =>
    let (lo, hi) := splitOne w fw rest
    if natEq wt w then (lo, (wt / fw, vt) :: hi) else ((wt, vt) :: lo, hi)

/-- Reduce terms at exact weight `w` by factor `fw` modulo `s - assocEval c`
    (`Core.v` `Associational.reduce_one`). -/
def reduceOne (s w fw : Nat) (c : WPoly) (p : WPoly) : WPoly :=
  let (lo, hi) := splitOne w fw p
  lo ++ assocMul hi (c.map (fun (wc, vc) => (wc, vc * (fw / s))))

/-- Convert positional `n`-limb list to `WPoly` (`Core.v` `Positional.to_associational`). -/
def toAssoc (weight : Nat → Nat) (n : Nat) (xs : List Nat) : WPoly :=
  ((List.range n).map weight).zip xs

/-- Evaluate `n`-limb positional list under `weight` (`Core.v` `Positional.eval`). -/
def posEval (weight : Nat → Nat) (n : Nat) (xs : List Nat) : Nat :=
  assocEval (toAssoc weight n xs)

/-- Add `x` to index `i` of a limb list (`Core.v` `Positional.add_to_nth`). -/
def addToNth : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, x, y :: ys => (x + y) :: ys
  | i + 1, x, y :: ys => y :: addToNth i x ys

/-- Place weighted term `t` into highest dividing limb `≤ i` (`Core.v` `Positional.place`). -/
def place (weight : Nat → Nat) : Nat × Nat → Nat → Nat × Nat
  | (wt, vt), 0 => (0, wt * vt)
  | (wt, vt), i + 1 =>
    if natEq (wt % weight (i + 1)) 0 then
      (i + 1, (wt / weight (i + 1)) * vt)
    else
      place weight (wt, vt) i

/-- Convert `WPoly` into an `n`-limb positional list (`Core.v` `Positional.from_associational`). -/
def fromAssoc (weight : Nat → Nat) (n : Nat) (p : WPoly) : List Nat :=
  p.foldr (fun t ls =>
    let pl := place weight t (n - 1)
    addToNth pl.1 pl.2 ls) (List.replicate n 0)

/-- Positional carry at `index` (`Core.v` `Positional.carry`). -/
def posCarry (weight : Nat → Nat) (n m index : Nat) (xs : List Nat) : List Nat :=
  fromAssoc weight m
    (assocCarry (weight index) (weight (index + 1) / weight index) (toAssoc weight n xs))

/-- Encode a single `Nat` into `n` limbs by carrying from limb `0` (`Core.v` `simple_encode`). -/
def simpleEncode (weight : Nat → Nat) (n x : Nat) : List Nat :=
  (List.range (n - 1)).reverse.foldr
    (fun i acc => posCarry weight n n i acc)
    (fromAssoc weight n [(1, x)])

/-- Parameters and hypotheses of `DettmanMultiplication.v` (`Section DettmanMultiplication`). -/
structure DettmanParams where
  s : Nat
  c : Nat
  rw : Nat
  n : Nat
  lastReduction : Nat
  weight : Nat → Nat
  hc_lt_s : c < s
  hn_ge_4 : 4 ≤ n
  s_small : ∀ i, (weight (i + n) / weight i) % s = 0
  s_big : weight (n - 1) ≤ s
  weight_lt_width : ∀ i, (weight i * 2 ^ rw) % weight (i + 1) = 0
  wprops : WeightProps weight

/-- Encoded reduction polynomial `c` (`DettmanMultiplication.v:38-45`): single limb `[(1, c)]`
    whenever `c < weight 1`, and `toAssoc weight n (simpleEncode weight n c)` in general. -/
def DettmanParams.cPoly (p : DettmanParams) : WPoly :=
  if p.c < p.weight 1 then [(1, p.c)]
  else toAssoc p.weight p.n (simpleEncode p.weight p.n p.c)

/-- `DettmanMultiplication.v:125`: `reduce' from to x`. -/
def reduce' (p : DettmanParams) (frm to : Nat) (x : WPoly) : WPoly :=
  dedupWeights (reduceOne p.s frm (frm / to) p.cPoly x)

/-- `DettmanMultiplication.v:126`: `carry' from to x`. -/
def carry' (frm to : Nat) (x : WPoly) : WPoly :=
  dedupWeights (assocCarry frm (to / frm) x)

/-- `DettmanMultiplication.v:127`: `borrow' from to x`. -/
def borrow' (frm to : Nat) (x : WPoly) : WPoly :=
  dedupWeights (assocBorrow frm (frm / to) x)

/-- `DettmanMultiplication.v:131`: `carry_from_position i x`. -/
def carryFromPosition (p : DettmanParams) (i : Nat) (x : WPoly) : WPoly :=
  carry' (p.weight i) (p.weight (i + 1)) x

/-- `DettmanMultiplication.v:140`: `carry_reduce i x`. -/
def carryReduce (p : DettmanParams) (i : Nat) (x : WPoly) : WPoly :=
  let x := carryFromPosition p (i + p.n) x
  let x := reduce' p (p.weight (i + p.n)) (p.weight i) x
  carryFromPosition p i x

/-- `DettmanMultiplication.v:159`: `carry_reduce_rw i x` (splits at `2^rw` before reducing). -/
def carryReduceRw (p : DettmanParams) (i : Nat) (x : WPoly) : WPoly :=
  let wiN := p.weight (i + p.n)
  let x := carry' wiN (wiN * 2 ^ p.rw) x
  let x := reduce' p wiN (p.weight i) x
  let x := carryFromPosition p i x
  let x := reduce' p (wiN * 2 ^ p.rw) (p.weight (i + 1)) x
  carryFromPosition p (i + 1) x

/-- Inclusive index range `[a, a+1, ..., b]` (`[]` when `b < a`, `DettmanMultiplication.v:293`). -/
def seqFromTo (a b : Nat) : List Nat :=
  if b < a then [] else (List.range (b - a + 1)).map (fun k => a + k)

/-- `DettmanMultiplication.v:222`: `carry_chain idxs x`. -/
def carryChain (p : DettmanParams) (idxs : List Nat) (x : WPoly) : WPoly :=
  idxs.foldl (fun acc i => carryFromPosition p i acc) x

/-- `DettmanMultiplication.v:234`: `carry_reduce_chain idxs x`. -/
def carryReduceChain (p : DettmanParams) (idxs : List Nat) (x : WPoly) : WPoly :=
  idxs.foldl (fun acc i => carryReduce p i acc) x

/-- `DettmanMultiplication.v:252`: `move_to_weight_s x`. -/
def moveToWeightS (p : DettmanParams) (x : WPoly) : WPoly :=
  let x := carry' (p.weight (p.n - 1)) p.s x
  borrow' (p.weight p.n) p.s x

/-- `DettmanMultiplication.v:274`: `carry_reduce_s x`. -/
def carryReduceS (p : DettmanParams) (x : WPoly) : WPoly :=
  let x := carryFromPosition p p.n x
  let x := moveToWeightS p x
  let x := reduce' p p.s (p.weight 0) x
  carryFromPosition p 0 x

/-- `DettmanMultiplication.v:300`: `reduce_carry_borrow x`. -/
def reduceCarryBorrow (p : DettmanParams) (x : WPoly) : List Nat :=
  let x := dedupWeights x
  let x := carryReduceChain p (seqFromTo (p.lastReduction + 1) (p.n - 3)) x
  let x := carryReduceRw p (p.n - 2) x
  let x := carryReduceS p x
  let x := carryReduceChain p (seqFromTo 1 (p.lastReduction - 1)) x
  let x := carryReduceRw p p.lastReduction x
  let x := carryChain p (seqFromTo (p.lastReduction + 2) (p.n - 2)) x
  fromAssoc p.weight p.n x

/-- `DettmanMultiplication.v:347`: Dettman modular multiplication `mulmod`. -/
def mulmod (p : DettmanParams) (a b : List Nat) : List Nat :=
  let aAssoc := toAssoc p.weight p.n a
  let bAssoc := toAssoc p.weight p.n b
  reduceCarryBorrow p (assocMul aAssoc bAssoc)

/-- `DettmanMultiplication.v:353`: Dettman modular squaring `squaremod`. -/
def squaremod (p : DettmanParams) (a : List Nat) : List Nat :=
  let aAssoc := toAssoc p.weight p.n a
  reduceCarryBorrow p (assocSquare aAssoc)

/-- `secp256k1` reduction constant `c' = 2^32 + 977 = 0x1000003d1`. -/
def c_secp256k1 : Nat := 0x1000003d1

/-- `secp256k1` field prime `p = 2^256 - 2^32 - 977`. -/
def p_secp256k1 : Nat := 2 ^ 256 - c_secp256k1

/-- `5×52` magnitude-`m` limb bound (`bitcoin-core/secp256k1/src/field_5x52_impl.h:35-44`
    and `PushButtonSynthesis/DettmanMultiplication.v:71-101`). -/
def DettmanMag52 (m : Nat) : List Nat → Prop
  | [a0, a1, a2, a3, a4] =>
    a0 ≤ 2 * m * 0xfffffffffffff ∧
    a1 ≤ 2 * m * 0xfffffffffffff ∧
    a2 ≤ 2 * m * 0xfffffffffffff ∧
    a3 ≤ 2 * m * 0xfffffffffffff ∧
    a4 ≤ 2 * m * 0xffffffffffff
  | _ => False

/-- Tight `5×52` limb bound (`magnitude = 1`, `secp256k1_dettman_64.c:39-40`:
    `[0x1ffffffffffffe^4, 0x1fffffffffffe]`). -/
abbrev DettmanTight52 (xs : List Nat) : Prop :=
  DettmanMag52 1 xs

/-- Exact `fiat-c` output bound of `fiat_secp256k1_dettman_mul`/`_square`
    (`secp256k1_dettman_64.c:42,127`: `[0x1ffffffffffffe^4, 0x17fffffffffff]`). -/
def DettmanFiatOut52 : List Nat → Prop
  | [a0, a1, a2, a3, a4] =>
    a0 ≤ 0x1ffffffffffffe ∧
    a1 ≤ 0x1ffffffffffffe ∧
    a2 ≤ 0x1ffffffffffffe ∧
    a3 ≤ 0x1ffffffffffffe ∧
    a4 ≤ 0x17fffffffffff
  | _ => False

/-- Loose `5×52` limb bound (`magnitude = 8`, `field_5x52_impl.h:445,462`:
    `[0xfffffffffffff0^4, 0xffffffffffff0]`). -/
abbrev DettmanLoose52 (xs : List Nat) : Prop :=
  DettmanMag52 8 xs

/-- Exact unrolled 33-variable Dettman carry-reduce schedule for `secp256k1` `5×52`
    (`fiat-c/src/secp256k1_dettman_64.c:78-115` & `fiat_secp256k1_dettman_mul.asm`). -/
def dettmanSecp256k1Mul (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) : List Nat :=
  let x1 := a4 * b4
  let x2 := x1 / 2 ^ 64
  let x3 := x1 % 2 ^ 64
  let x4 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + x3 * 0x1000003d10
  let x5 := x4 / 2 ^ 52
  let x6 := x4 % 2 ^ 52
  let x7 := x5 + (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) + x2 * 0x1000003d10000
  let x8 := x7 / 2 ^ 52
  let x9 := x7 % 2 ^ 52
  let x10 := x8 + (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1)
  let x11 := x10 / 2 ^ 52
  let x12 := x10 % 2 ^ 52
  let x13 := x9 / 2 ^ 48
  let x14 := x9 % 2 ^ 48
  let x15 := a0 * b0 + (x13 + x12 * 16) * 0x1000003d1
  let x16 := x15 / 2 ^ 52
  let x17 := x15 % 2 ^ 52
  let x18 := x11 + (a2 * b4 + a3 * b3 + a4 * b2)
  let x19 := x18 / 2 ^ 52
  let x20 := x18 % 2 ^ 52
  let x21 := x16 + (a0 * b1 + a1 * b0) + x20 * 0x1000003d10
  let x22 := x21 / 2 ^ 52
  let x23 := x21 % 2 ^ 52
  let x24 := x19 + (a3 * b4 + a4 * b3)
  let x25 := x24 / 2 ^ 64
  let x26 := x24 % 2 ^ 64
  let x27 := x22 + (a0 * b2 + a1 * b1 + a2 * b0) + x26 * 0x1000003d10
  let x28 := x27 / 2 ^ 52
  let x29 := x27 % 2 ^ 52
  let x30 := (x28 + x6) + x25 * 0x1000003d10000
  let x31 := x30 / 2 ^ 52
  let x32 := x30 % 2 ^ 52
  let x33 := x31 + x14
  [x17, x23, x29, x32, x33]

/--LowerK slot class from Fable §2.3 (`k` immediate, `w` `< 2^64`, `d` `< 2^128`). -/
inductive LowerKSlotClass where
  | k
  | w
  | d
  deriving DecidableEq, Repr

/-- Supported lowering rule witness matching Fable §2.3 lines 355–369 (`13` rules,
    explicitly excluding `d × k` and `shr` with a `d` result). -/
inductive FableLowerKOp where
  | varW
  | constK
  | addWW
  | addDD
  | addDW
  | subWW
  | mulWW_to_W
  | mulWW_to_D
  | shrW_to_W (k : Nat)
  | shrD_to_W (k : Nat)
  | shrD64_to_W
  | low_to_W (k : Nat)
  | lowD64_to_W
  deriving DecidableEq, Repr

/-- Exact `33`-step `LowerK` rule schedule of `fiat_secp256k1_dettman_mul`
    (`secp256k1_dettman_64.c:78-115`), witnessing that every node lands in Fable §2.3's
    13-row table without `d × k` or `shr → d`. -/
def secp256k1DettmanMulLowerKOps : List FableLowerKOp :=
  [ .mulWW_to_D, .shrD64_to_W, .lowD64_to_W,                         -- x1, x2, x3
    .mulWW_to_D, .addDD, .shrD_to_W 52, .low_to_W 52,                -- x4 (4 prod + x3*16c), x5, x6
    .mulWW_to_D, .addDW, .addDD, .shrD_to_W 52, .low_to_W 52,        -- x7, x8, x9
    .addDW, .addDD, .shrD_to_W 52, .low_to_W 52,                     -- x10, x11, x12
    .shrW_to_W 48, .low_to_W 48,                                     -- x13, x14
    .mulWW_to_W, .addWW, .mulWW_to_D, .addDD, .shrD_to_W 52, .low_to_W 52, -- x15, x16, x17
    .addDW, .addDD, .shrD_to_W 52, .low_to_W 52,                     -- x18, x19, x20
    .mulWW_to_D, .addDW, .addDD, .shrD_to_W 52, .low_to_W 52,        -- x21, x22, x23
    .addDW, .addDD, .shrD64_to_W, .lowD64_to_W,                      -- x24, x25, x26
    .mulWW_to_D, .addDW, .addDD, .shrD_to_W 52, .low_to_W 52,        -- x27, x28, x29
    .addWW, .mulWW_to_D, .addDW, .shrD_to_W 52, .low_to_W 52,        -- x30, x31, x32
    .addWW ]                                                         -- x33

end

/-! ## 2. Pure `Nat` Ceiling-Power-of-Two Weight Proofs (Replacing `QArith`) -/

public section

theorem ceilDiv_zero (b : Nat) (hb : 0 < b) : ceilDiv 0 b = 0 := by
  unfold ceilDiv
  rw [Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

theorem ceilDiv_lower (a b : Nat) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
  rw [Nat.mul_comm]
  omega

theorem ceilDiv_upper (a b : Nat) : ceilDiv a b * b ≤ a + b - 1 := by
  unfold ceilDiv
  rw [Nat.mul_comm]
  exact Nat.mul_div_le (a + b - 1) b

theorem ceilDiv_mono {a1 a2 b : Nat} (h : a1 ≤ a2) : ceilDiv a1 b ≤ ceilDiv a2 b := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

theorem ceilDiv_mul_self (k b : Nat) (hb : 0 < b) : ceilDiv (k * b) b = k := by
  unfold ceilDiv
  have heq : k * b + b - 1 = (b - 1) + k * b := by omega
  rw [heq, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by omega : b - 1 < b), Nat.zero_add]

theorem pow2_mod_pow2_of_le {a b : Nat} (h : a ≤ b) : (2 ^ b) % (2 ^ a) = 0 := by
  have heq : b = a + (b - a) := by omega
  rw [heq, Nat.pow_add]
  exact Nat.mul_mod_right (2 ^ a) (2 ^ (b - a))

theorem pow2_div_pow2_of_le {a b : Nat} (h : a ≤ b) : 2 ^ b / 2 ^ a = 2 ^ (b - a) := by
  have heq : b = (b - a) + a := by omega
  conv => lhs; rw [heq, Nat.pow_add]
  exact Nat.mul_div_left (2 ^ (b - a)) (Nat.two_pow_pos a)

theorem weightNat_zero (num den : Nat) (hden : 0 < den) : weightNat num den 0 = 1 := by
  simp [weightNat, ceilDiv_zero den hden]

theorem weightNat_pos (num den i : Nat) : 0 < weightNat num den i :=
  Nat.two_pow_pos _

theorem weightNat_props (num den : Nat) (hden : 0 < den) :
    WeightProps (weightNat num den) where
  weight_0 := weightNat_zero num den hden
  weight_pos := weightNat_pos num den
  weight_multiples i := by
    apply pow2_mod_pow2_of_le
    apply ceilDiv_mono
    exact Nat.mul_le_mul_left num (Nat.le_succ i)

/-- Pure `Nat` replacement for `DettmanMultiplication.v:453-489` (`s_small`). -/
theorem weightNat_s_small (log2s num den n i : Nat)
    (hden : 0 < den) (hbig : log2s ≤ (n * num) / den) :
    (weightNat num den (i + n) / weightNat num den i) % (2 ^ log2s) = 0 := by
  have hle1 : ceilDiv (num * i) den ≤ ceilDiv (num * (i + n)) den :=
    ceilDiv_mono (Nat.mul_le_mul_left num (Nat.le_add_right i n))
  unfold weightNat
  rw [pow2_div_pow2_of_le hle1]
  apply pow2_mod_pow2_of_le
  have hmul : log2s * den ≤ n * num := by
    have h1 : log2s * den ≤ ((n * num) / den) * den := Nat.mul_le_mul_right den hbig
    have h2 : ((n * num) / den) * den ≤ n * num := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (n * num) den
    omega
  have hqi_up := ceilDiv_upper (num * i) den
  have hqin_lo := ceilDiv_lower (num * (i + n)) den hden
  have hdist : num * (i + n) = num * i + n * num := by
    rw [Nat.mul_add, Nat.mul_comm num n]
  by_cases hle : ceilDiv (num * i) den + log2s ≤ ceilDiv (num * (i + n)) den
  · omega
  · have hlt : ceilDiv (num * (i + n)) den + 1 ≤ ceilDiv (num * i) den + log2s := by omega
    have hmul2 : (ceilDiv (num * (i + n)) den + 1) * den ≤
        (ceilDiv (num * i) den + log2s) * den := Nat.mul_le_mul_right den hlt
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hmul2
    omega

/-- Pure `Nat` replacement for `DettmanMultiplication.v:497-511` (`s_big`). -/
theorem weightNat_s_big (log2s lastLimbWidth n : Nat) (hn : 1 < n) :
    weightNat (log2s - lastLimbWidth) (n - 1) (n - 1) ≤ 2 ^ log2s := by
  unfold weightNat
  rw [ceilDiv_mul_self (log2s - lastLimbWidth) (n - 1) (by omega)]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le log2s lastLimbWidth)

/-- Pure `Nat` replacement for `DettmanMultiplication.v:513-548` (`weight_lt_width`). -/
theorem weightNat_lt_width (num den rw i : Nat)
    (hden : 0 < den) (hreg : num ≤ rw * den) :
    (weightNat num den i * 2 ^ rw) % weightNat num den (i + 1) = 0 := by
  unfold weightNat
  rw [← Nat.pow_add]
  apply pow2_mod_pow2_of_le
  have hqi_lo := ceilDiv_lower (num * i) den hden
  have hqi1_up := ceilDiv_upper (num * (i + 1)) den
  have hdist : num * (i + 1) = num * i + num := by rw [Nat.mul_add, Nat.mul_one]
  by_cases hle : ceilDiv (num * (i + 1)) den ≤ ceilDiv (num * i) den + rw
  · exact hle
  · have hlt : ceilDiv (num * i) den + rw + 1 ≤ ceilDiv (num * (i + 1)) den := by omega
    have hmul : (ceilDiv (num * i) den + rw + 1) * den ≤
        ceilDiv (num * (i + 1)) den * den := Nat.mul_le_mul_right den hlt
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hmul
    omega

/-! ## 3. Weighted-Term & Positional Algebra Lemmas -/

theorem assocEval_nil : assocEval [] = 0 := rfl

theorem assocEval_cons (w v : Nat) (p : WPoly) :
    assocEval ((w, v) :: p) = w * v + assocEval p := rfl

theorem assocEval_append (p q : WPoly) :
    assocEval (p ++ q) = assocEval p + assocEval q := by
  induction p with
  | nil => simp [assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨w, v⟩
    simp only [List.cons_append, assocEval, ih, Nat.add_assoc]

theorem assocEval_map_mul (a x : Nat) (p : WPoly) :
    assocEval (p.map fun (w, v) => (a * w, x * v)) = a * x * assocEval p := by
  induction p with
  | nil => simp [assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨w, v⟩
    simp only [List.map_cons, assocEval, ih, Nat.mul_add]
    have hmul : a * w * (x * v) = a * x * (w * v) := by ac_rfl
    rw [hmul]

theorem assocEval_map_mul_snd (x : Nat) (p : WPoly) :
    assocEval (p.map fun (w, v) => (w, v * x)) = x * assocEval p := by
  induction p with
  | nil => simp [assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨w, v⟩
    simp only [List.map_cons, assocEval, ih, Nat.mul_add]
    have hmul : w * (v * x) = x * (w * v) := by ac_rfl
    rw [hmul]

theorem assocEval_mul (p q : WPoly) :
    assocEval (assocMul p q) = assocEval p * assocEval q := by
  induction p with
  | nil => simp [assocMul, assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨w, v⟩
    simp only [assocMul, List.flatMap_cons, assocEval_append]
    change assocEval (q.map fun (w2, v2) => (w * w2, v * v2)) + assocEval (assocMul tl q) =
      (w * v + assocEval tl) * assocEval q
    rw [assocEval_map_mul, ih, Nat.add_mul]

theorem assocEval_square (p : WPoly) :
    assocEval (assocSquare p) = assocEval p * assocEval p := by
  induction p with
  | nil => simp [assocSquare, assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨w, v⟩
    simp only [assocSquare, assocEval_append, assocEval, ih]
    have hmap : assocEval (tl.map fun (w', v') => (w * w', 2 * v * v')) =
        w * (2 * v) * assocEval tl := assocEval_map_mul w (2 * v) tl
    rw [hmap]
    have h1 : (w * v + assocEval tl) * (w * v + assocEval tl) =
        (w * v) * (w * v) + 2 * ((w * v) * assocEval tl) + assocEval tl * assocEval tl := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.two_mul]
      ac_rfl
    have h2 : w * w * (v * v) = (w * v) * (w * v) := by ac_rfl
    have h3 : w * (2 * v) * assocEval tl = 2 * ((w * v) * assocEval tl) := by ac_rfl
    omega

theorem natEq_iff (a b : Nat) : natEq a b = true ↔ a = b := by
  unfold natEq
  exact beq_iff_eq

theorem natEq_self (a : Nat) : natEq a a = true :=
  (natEq_iff a a).mpr rfl

theorem assocEval_addAtWeight (w v : Nat) (acc : WPoly) :
    assocEval (addAtWeight w v acc) = assocEval acc + w * v := by
  induction acc with
  | nil => simp [addAtWeight, assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨w', v'⟩
    simp only [addAtWeight]
    by_cases h : natEq w w' = true
    · have heq : w = w' := (natEq_iff w w').mp h
      subst heq
      simp [natEq_self, assocEval, Nat.mul_add]
      omega
    · simp [h, assocEval, ih]
      omega

theorem assocEval_dedupWeights (p : WPoly) :
    assocEval (dedupWeights p) = assocEval p := by
  unfold dedupWeights
  suffices ∀ acc, assocEval (p.foldl (fun a (w, v) => addAtWeight w v a) acc) =
      assocEval acc + assocEval p by
    simpa [assocEval] using this []
  induction p with
  | nil => intro acc; simp [assocEval]
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨w, v⟩
    simp only [List.foldl_cons, ih, assocEval_addAtWeight, assocEval]
    omega

theorem assocEval_carry (w fw : Nat) (p : WPoly) :
    assocEval (assocCarry w fw p) = assocEval p := by
  induction p with
  | nil => simp [assocCarry, assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨wt, vt⟩
    simp only [assocCarry, List.flatMap_cons, assocEval_append]
    change assocEval (assocCarryTerm w fw (wt, vt)) + assocEval (assocCarry w fw tl) =
      wt * vt + assocEval tl
    rw [ih]
    unfold assocCarryTerm
    by_cases h : natEq wt w = true
    · have heq : wt = w := (natEq_iff wt w).mp h
      subst heq
      simp only [natEq_self, ↓reduceIte, assocEval, Nat.add_zero]
      have hdm := Nat.div_add_mod vt fw
      have hlin : wt * fw * (vt / fw) + wt * (vt % fw) =
          wt * (fw * (vt / fw) + vt % fw) := by
        rw [Nat.mul_add, Nat.mul_assoc]
      rw [hlin, hdm]
    · simp [h, assocEval]

theorem assocEval_borrow (w fw : Nat) (p : WPoly) (hdiv : w % fw = 0) :
    assocEval (assocBorrow w fw p) = assocEval p := by
  have hdvd : fw ∣ w := Nat.dvd_of_mod_eq_zero hdiv
  have hmul : (w / fw) * fw = w := Nat.div_mul_cancel hdvd
  induction p with
  | nil => simp [assocBorrow, assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨wt, vt⟩
    simp only [assocBorrow, List.flatMap_cons, assocEval_append]
    change assocEval (assocBorrowTerm w fw (wt, vt)) + assocEval (assocBorrow w fw tl) =
      wt * vt + assocEval tl
    rw [ih]
    unfold assocBorrowTerm
    by_cases h : natEq wt w = true
    · have heq : wt = w := (natEq_iff wt w).mp h
      subst heq
      simp only [natEq_self, ↓reduceIte, assocEval, Nat.add_zero]
      have h1 : (wt / fw) * (vt * fw) = ((wt / fw) * fw) * vt := by ac_rfl
      rw [h1, hmul]
    · simp [h, assocEval]

theorem assocEval_splitOne (w fw : Nat) (p : WPoly) (hdiv : w % fw = 0) :
    assocEval (splitOne w fw p).1 + fw * assocEval (splitOne w fw p).2 = assocEval p := by
  have hmul : fw * (w / fw) = w := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
  induction p with
  | nil => simp [splitOne, assocEval]
  | cons hd tl ih =>
    rcases hd with ⟨wt, vt⟩
    unfold splitOne
    by_cases h : natEq wt w = true
    · have heq : wt = w := (natEq_iff wt w).mp h
      subst heq
      simp only [natEq_self, ↓reduceIte, assocEval, Nat.mul_add]
      have hterm : fw * (wt / fw * vt) = wt * vt := by
        rw [← Nat.mul_assoc, hmul]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, assocEval]
      omega

/-- Fundamental Solinas modular reduction rule in pure `Nat` (`c ≤ s`). -/
theorem reduction_rule_nat (a b s c : Nat) (hcs : c ≤ s) :
    (a + s * b) % (s - c) = (a + c * b) % (s - c) := by
  have hs : s = c + (s - c) := by omega
  have hlin : a + s * b = (a + c * b) + (s - c) * b := by
    conv => lhs; rw [hs]
    rw [Nat.add_mul, ← Nat.add_assoc]
  rw [hlin, Nat.add_mul_mod_self_left]

theorem assocEval_reduceOne (s w fw : Nat) (c p : WPoly)
    (hcs : assocEval c ≤ s) (h_w_fw : w % fw = 0) (h_fw_s : fw % s = 0) :
    assocEval (reduceOne s w fw c p) % (s - assocEval c) =
      assocEval p % (s - assocEval c) := by
  unfold reduceOne
  simp only [assocEval_append, assocEval_mul, assocEval_map_mul_snd]
  have hsp := assocEval_splitOne w fw p h_w_fw
  have hfw : s * (fw / s) = fw := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h_fw_s)
  rw [← hsp]
  have hrhs : assocEval (splitOne w fw p).1 + fw * assocEval (splitOne w fw p).2 =
      assocEval (splitOne w fw p).1 + s * ((fw / s) * assocEval (splitOne w fw p).2) := by
    rw [← Nat.mul_assoc, hfw]
  rw [hrhs, reduction_rule_nat _ _ s (assocEval c) hcs]
  have hcomm : assocEval (splitOne w fw p).2 * (fw / s * assocEval c) =
      assocEval c * (fw / s * assocEval (splitOne w fw p).2) := by ac_rfl
  rw [hcomm]

/-! ### Positional Evaluation & `fromAssoc` / `simpleEncode` -/

theorem length_addToNth (i x : Nat) (ls : List Nat) :
    (addToNth i x ls).length = ls.length := by
  induction i generalizing ls with
  | zero => cases ls <;> simp [addToNth]
  | succ i ih => cases ls <;> simp [addToNth, ih]

theorem posEval_replicate_zero (weight : Nat → Nat) (n : Nat) :
    posEval weight n (List.replicate n 0) = 0 := by
  unfold posEval toAssoc
  suffices ∀ (ws : List Nat) (k : Nat), assocEval (ws.zip (List.replicate k 0)) = 0 from
    this _ _
  intro ws
  induction ws with
  | nil => intro k; simp [assocEval]
  | cons w tl ih =>
    intro k
    cases k with
    | zero => simp [assocEval]
    | succ k => simp [List.replicate_succ, assocEval, ih]

private theorem assocEval_zip_addToNth (ws : List Nat) (i x : Nat) (ls : List Nat)
    (hlen : ws.length = ls.length) (hi : i < ls.length) :
    assocEval (ws.zip (addToNth i x ls)) = ws[i]'(by omega) * x + assocEval (ws.zip ls) := by
  induction i generalizing ws ls with
  | zero =>
    cases ws with
    | nil => simp at hlen; omega
    | cons w wtl =>
      cases ls with
      | nil => simp at hi
      | cons y ltl =>
        simp [addToNth, assocEval, Nat.mul_add]
        omega
  | succ i ih =>
    cases ws with
    | nil => simp at hlen; omega
    | cons w wtl =>
      cases ls with
      | nil => simp at hi
      | cons y ltl =>
        simp only [List.length_cons] at hlen hi
        simp only [addToNth, List.zip_cons_cons, assocEval, List.getElem_cons_succ]
        rw [ih wtl ltl (by omega) (by omega)]
        omega

theorem posEval_addToNth (weight : Nat → Nat) (n i x : Nat) (ls : List Nat)
    (hlen : ls.length = n) (hi : i < n) :
    posEval weight n (addToNth i x ls) = weight i * x + posEval weight n ls := by
  unfold posEval toAssoc
  have hwlen : ((List.range n).map weight).length = ls.length := by simp [hlen]
  rw [assocEval_zip_addToNth _ i x ls hwlen (by omega)]
  simp

theorem place_fst_lt (weight : Nat → Nat) (t : Nat × Nat) (k : Nat) :
    (place weight t k).1 < k + 1 := by
  rcases t with ⟨wt, vt⟩
  induction k with
  | zero => simp [place]
  | succ k ih =>
    unfold place
    by_cases h : natEq (wt % weight (k + 1)) 0 = true
    · simp [h]
    · simp [h]; omega

theorem weight_place (weight : Nat → Nat) (hw0 : weight 0 = 1) (t : Nat × Nat) (k : Nat) :
    weight (place weight t k).1 * (place weight t k).2 = t.1 * t.2 := by
  rcases t with ⟨wt, vt⟩
  induction k with
  | zero => simp [place, hw0]
  | succ k ih =>
    unfold place
    by_cases h : natEq (wt % weight (k + 1)) 0 = true
    · have hmod : wt % weight (k + 1) = 0 := (natEq_iff _ 0).mp h
      simp only [h, ↓reduceIte]
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
    · simp [h, ih]

theorem length_fromAssoc (weight : Nat → Nat) (n : Nat) (p : WPoly) :
    (fromAssoc weight n p).length = n := by
  unfold fromAssoc
  induction p with
  | nil => simp
  | cons hd tl ih => simp [length_addToNth, ih]

theorem posEval_fromAssoc (weight : Nat → Nat) (hw0 : weight 0 = 1)
    (n : Nat) (hn : 0 < n) (p : WPoly) :
    posEval weight n (fromAssoc weight n p) = assocEval p := by
  unfold fromAssoc
  induction p with
  | nil =>
    simpa [assocEval] using posEval_replicate_zero weight n
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    have hlen : (List.foldr (fun t ls => addToNth (place weight t (n - 1)).1
        (place weight t (n - 1)).2 ls) (List.replicate n 0) tl).length = n :=
      length_fromAssoc weight n tl
    have hlt : (place weight hd (n - 1)).1 < n := by
      have h1 := place_fst_lt weight hd (n - 1)
      omega
    rw [posEval_addToNth weight n _ _ _ hlen hlt, weight_place weight hw0, ih]
    rcases hd with ⟨w, v⟩
    rfl

theorem posEval_posCarry (weight : Nat → Nat) (hw0 : weight 0 = 1)
    (n m index : Nat) (hm : 0 < m) (xs : List Nat) :
    posEval weight m (posCarry weight n m index xs) = posEval weight n xs := by
  unfold posCarry
  rw [posEval_fromAssoc weight hw0 m hm, assocEval_carry]
  rfl

theorem posEval_simpleEncode (weight : Nat → Nat) (hw0 : weight 0 = 1)
    (n x : Nat) (hn : 0 < n) :
    posEval weight n (simpleEncode weight n x) = x := by
  unfold simpleEncode
  have hinit : posEval weight n (fromAssoc weight n [(1, x)]) = x := by
    rw [posEval_fromAssoc weight hw0 n hn]
    simp [assocEval]
  generalize (List.range (n - 1)).reverse = idxs
  induction idxs with
  | nil => exact hinit
  | cons idx tl ih =>
    simp only [List.foldr_cons, posEval_posCarry weight hw0 n n idx hn, ih]

/-! ## 4. General `DettmanMultiplication.v` Theorems -/

theorem weight_multiples_full {weight : Nat → Nat} (wp : WeightProps weight)
    {i j : Nat} (hij : i ≤ j) :
    weight j % weight i = 0 := by
  suffices ∀ d, weight (i + d) % weight i = 0 by
    have heq : j = i + (j - i) := by omega
    rw [heq]; exact this (j - i)
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : weight i ∣ weight (i + d) := Nat.dvd_of_mod_eq_zero ih
    have h2 : weight (i + d) ∣ weight (i + d + 1) :=
      Nat.dvd_of_mod_eq_zero (wp.weight_multiples (i + d))
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h1 h2)

theorem mod_quotient_zero {x y : Nat} (hy : 0 < y) (hmod : x % y = 0) :
    x % (x / y) = 0 := by
  have hdvd : y ∣ x := Nat.dvd_of_mod_eq_zero hmod
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.mul_div_right k hy]
  exact Nat.mul_mod_left y k

theorem DettmanParams.c_correct (p : DettmanParams) :
    assocEval p.cPoly = p.c := by
  unfold DettmanParams.cPoly
  by_cases h : p.c < p.weight 1
  · simp [h, assocEval]
  · simp only [h, ↓reduceIte]
    change posEval p.weight p.n (simpleEncode p.weight p.n p.c) = p.c
    exact posEval_simpleEncode p.weight p.wprops.weight_0 p.n p.c (by have := p.hn_ge_4; omega)

theorem eval_carry_from_position (p : DettmanParams) (i : Nat) (x : WPoly) :
    assocEval (carryFromPosition p i x) = assocEval x := by
  unfold carryFromPosition carry'
  rw [assocEval_dedupWeights, assocEval_carry]

theorem eval_carry_reduce (p : DettmanParams) (i : Nat) (x : WPoly) :
    assocEval (carryReduce p i x) % (p.s - p.c) = assocEval x % (p.s - p.c) := by
  unfold carryReduce reduce'
  rw [eval_carry_from_position, assocEval_dedupWeights]
  have hc_le : assocEval p.cPoly ≤ p.s := by rw [p.c_correct]; exact Nat.le_of_lt p.hc_lt_s
  have h_w_fw : p.weight (i + p.n) % (p.weight (i + p.n) / p.weight i) = 0 :=
    mod_quotient_zero (p.wprops.weight_pos i)
      (weight_multiples_full p.wprops (Nat.le_add_right i p.n))
  have h_fw_s : (p.weight (i + p.n) / p.weight i) % p.s = 0 := p.s_small i
  have hred := assocEval_reduceOne p.s (p.weight (i + p.n))
    (p.weight (i + p.n) / p.weight i) p.cPoly (carryFromPosition p (i + p.n) x)
    hc_le h_w_fw h_fw_s
  rw [p.c_correct] at hred
  rw [hred, eval_carry_from_position]

/-- `DettmanMultiplication.v:168`: divisibility of the shifted high reduction factor by `s`. -/
theorem reduction_divides (p : DettmanParams) (i : Nat) :
    ((p.weight (i + p.n) * 2 ^ p.rw) / p.weight (i + 1)) % p.s = 0 := by
  have hltw : p.weight (i + p.n + 1) ∣ p.weight (i + p.n) * 2 ^ p.rw :=
    Nat.dvd_of_mod_eq_zero (p.weight_lt_width (i + p.n))
  rcases hltw with ⟨k, hk⟩
  have hmul : p.weight (i + 1) ∣ p.weight (i + 1 + p.n) :=
    Nat.dvd_of_mod_eq_zero (weight_multiples_full p.wprops (Nat.le_add_right (i + 1) p.n))
  have hidx : i + p.n + 1 = i + 1 + p.n := by omega
  rw [hidx] at hk
  have hq : p.weight (i + 1 + p.n) =
      p.weight (i + 1) * (p.weight (i + 1 + p.n) / p.weight (i + 1)) :=
    (Nat.mul_div_cancel' hmul).symm
  rw [hq, Nat.mul_assoc] at hk
  rw [hk, Nat.mul_div_right _ (p.wprops.weight_pos (i + 1))]
  have hs : p.s ∣ p.weight (i + 1 + p.n) / p.weight (i + 1) :=
    Nat.dvd_of_mod_eq_zero (p.s_small (i + 1))
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hs k)

theorem eval_carry_reduce_rw (p : DettmanParams) (i : Nat) (x : WPoly) :
    assocEval (carryReduceRw p i x) % (p.s - p.c) = assocEval x % (p.s - p.c) := by
  unfold carryReduceRw reduce' carry'
  rw [eval_carry_from_position, assocEval_dedupWeights]
  have hc_le : assocEval p.cPoly ≤ p.s := by rw [p.c_correct]; exact Nat.le_of_lt p.hc_lt_s
  have hdiv2 : p.weight (i + 1) ∣ p.weight (i + p.n) * 2 ^ p.rw := by
    have h1 : p.weight (i + 1) ∣ p.weight (i + p.n) :=
      Nat.dvd_of_mod_eq_zero (weight_multiples_full p.wprops (by have := p.hn_ge_4; omega))
    exact Nat.dvd_mul_right_of_dvd h1 (2 ^ p.rw)
  have hw_fw2 : (p.weight (i + p.n) * 2 ^ p.rw) %
      ((p.weight (i + p.n) * 2 ^ p.rw) / p.weight (i + 1)) = 0 :=
    mod_quotient_zero (p.wprops.weight_pos (i + 1)) (Nat.mod_eq_zero_of_dvd hdiv2)
  rw [← p.c_correct]
  rw [assocEval_reduceOne p.s (p.weight (i + p.n) * 2 ^ p.rw)
    ((p.weight (i + p.n) * 2 ^ p.rw) / p.weight (i + 1)) p.cPoly _
    hc_le hw_fw2 (reduction_divides p i)]
  rw [eval_carry_from_position, assocEval_dedupWeights]
  have hw_fw1 : p.weight (i + p.n) % (p.weight (i + p.n) / p.weight i) = 0 :=
    mod_quotient_zero (p.wprops.weight_pos i)
      (weight_multiples_full p.wprops (Nat.le_add_right i p.n))
  rw [assocEval_reduceOne p.s (p.weight (i + p.n))
    (p.weight (i + p.n) / p.weight i) p.cPoly _ hc_le hw_fw1 (p.s_small i)]
  rw [assocEval_dedupWeights, assocEval_carry]

theorem eval_carry_chain (p : DettmanParams) (idxs : List Nat) (x : WPoly) :
    assocEval (carryChain p idxs x) = assocEval x := by
  unfold carryChain
  induction idxs generalizing x with
  | nil => rfl
  | cons i tl ih => simp [List.foldl_cons, ih, eval_carry_from_position]

theorem eval_carry_reduce_chain (p : DettmanParams) (idxs : List Nat) (x : WPoly) :
    assocEval (carryReduceChain p idxs x) % (p.s - p.c) = assocEval x % (p.s - p.c) := by
  unfold carryReduceChain
  induction idxs generalizing x with
  | nil => rfl
  | cons i tl ih => simp only [List.foldl_cons, ih, eval_carry_reduce]

theorem eval_move_to_weight_s (p : DettmanParams) (x : WPoly) :
    assocEval (moveToWeightS p x) = assocEval x := by
  unfold moveToWeightS borrow' carry'
  rw [assocEval_dedupWeights]
  have hwn_mod_s : p.weight p.n % p.s = 0 := by
    have h0 := p.s_small 0
    simp only [Nat.zero_add, p.wprops.weight_0, Nat.div_one] at h0
    exact h0
  have hs_pos : 0 < p.s :=
    Nat.lt_of_lt_of_le (p.wprops.weight_pos (p.n - 1)) p.s_big
  have hw_fw : p.weight p.n % (p.weight p.n / p.s) = 0 :=
    mod_quotient_zero hs_pos hwn_mod_s
  rw [assocEval_borrow _ _ _ hw_fw, assocEval_dedupWeights, assocEval_carry]

theorem eval_carry_reduce_s (p : DettmanParams) (x : WPoly) :
    assocEval (carryReduceS p x) % (p.s - p.c) = assocEval x % (p.s - p.c) := by
  unfold carryReduceS reduce'
  rw [eval_carry_from_position, assocEval_dedupWeights]
  have hc_le : assocEval p.cPoly ≤ p.s := by rw [p.c_correct]; exact Nat.le_of_lt p.hc_lt_s
  have hw0 : p.weight 0 = 1 := p.wprops.weight_0
  have h_w_fw : p.s % (p.s / p.weight 0) = 0 := by rw [hw0, Nat.div_one]; exact Nat.mod_self p.s
  have h_fw_s : (p.s / p.weight 0) % p.s = 0 := by rw [hw0, Nat.div_one]; exact Nat.mod_self p.s
  rw [← p.c_correct]
  rw [assocEval_reduceOne p.s p.s (p.s / p.weight 0) p.cPoly _ hc_le h_w_fw h_fw_s]
  rw [eval_move_to_weight_s, eval_carry_from_position]

theorem eval_reduce_carry_borrow (p : DettmanParams) (x : WPoly) :
    posEval p.weight p.n (reduceCarryBorrow p x) % (p.s - p.c) =
      assocEval x % (p.s - p.c) := by
  unfold reduceCarryBorrow
  rw [posEval_fromAssoc p.weight p.wprops.weight_0 p.n (by have := p.hn_ge_4; omega),
    eval_carry_chain, eval_carry_reduce_rw, eval_carry_reduce_chain,
    eval_carry_reduce_s, eval_carry_reduce_rw, eval_carry_reduce_chain,
    assocEval_dedupWeights]

theorem length_mulmod (p : DettmanParams) (a b : List Nat) :
    (mulmod p a b).length = p.n :=
  length_fromAssoc p.weight p.n _

theorem length_squaremod (p : DettmanParams) (a : List Nat) :
    (squaremod p a).length = p.n :=
  length_fromAssoc p.weight p.n _

/-- **`Dettman.eval_mulmod`** (`DettmanMultiplication.v:371-376`):
    Dettman zero-carry-propagation multiplication preserves evaluation modulo `s - c`. -/
theorem eval_mulmod (p : DettmanParams) (a b : List Nat) :
    posEval p.weight p.n (mulmod p a b) % (p.s - p.c) =
      (posEval p.weight p.n a * posEval p.weight p.n b) % (p.s - p.c) := by
  unfold mulmod
  rw [eval_reduce_carry_borrow, assocEval_mul]
  rfl

/-- **`Dettman.eval_squaremod`** (`DettmanMultiplication.v:378-383`):
    Dettman zero-carry-propagation squaring preserves evaluation modulo `s - c`. -/
theorem eval_squaremod (p : DettmanParams) (a : List Nat) :
    posEval p.weight p.n (squaremod p a) % (p.s - p.c) =
      (posEval p.weight p.n a * posEval p.weight p.n a) % (p.s - p.c) := by
  unfold squaremod
  rw [eval_reduce_carry_borrow, assocEval_square]
  rfl

/-- `Int`-cast corollary of `Dettman.eval_mulmod` for `Core/Expr` (`E.eval : E → Int`) bridges. -/
theorem eval_mulmod_int (p : DettmanParams) (a b : List Nat) :
    ((posEval p.weight p.n (mulmod p a b) : Nat) : Int) % ((p.s - p.c : Nat) : Int) =
      (((posEval p.weight p.n a : Nat) : Int) * ((posEval p.weight p.n b : Nat) : Int)) %
        ((p.s - p.c : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]
  exact congrArg Int.ofNat (eval_mulmod p a b)

/-- `Int`-cast corollary of `Dettman.eval_squaremod` for `Core/Expr` (`E.eval : E → Int`). -/
theorem eval_squaremod_int (p : DettmanParams) (a : List Nat) :
    ((posEval p.weight p.n (squaremod p a) : Nat) : Int) % ((p.s - p.c : Nat) : Int) =
      (((posEval p.weight p.n a : Nat) : Int) * ((posEval p.weight p.n a : Nat) : Int)) %
        ((p.s - p.c : Nat) : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod]
  exact congrArg Int.ofNat (eval_squaremod p a)

/-- Construct `DettmanParams` from `(log2s, c, rw, n, lastLimbWidth, lastReduction)` with
    ceiling-power-of-two weights `2 ^ ⌈((log2s - lastLimbWidth) · i) / (n - 1)⌉`
    (`DettmanMultiplication.v:387-553`, pure `Nat` without `QArith`). -/
@[expose] def modOpsParams (log2s c rw n lastLimbWidth lastReduction : Nat)
    (hc_lt_s : c < 2 ^ log2s)
    (hn_ge_4 : 4 ≤ n)
    (hreg_big : log2s - lastLimbWidth ≤ rw * (n - 1))
    (hwt_big : log2s ≤ (n * (log2s - lastLimbWidth)) / (n - 1)) : DettmanParams where
  s := 2 ^ log2s
  c := c
  rw := rw
  n := n
  lastReduction := lastReduction
  weight := weightNat (log2s - lastLimbWidth) (n - 1)
  hc_lt_s := hc_lt_s
  hn_ge_4 := hn_ge_4
  s_small i := weightNat_s_small log2s (log2s - lastLimbWidth) (n - 1) n i (by omega) hwt_big
  s_big := weightNat_s_big log2s lastLimbWidth n (by omega)
  weight_lt_width i :=
    weightNat_lt_width (log2s - lastLimbWidth) (n - 1) rw i (by omega) hreg_big
  wprops := weightNat_props (log2s - lastLimbWidth) (n - 1) (by omega)

/-! ## 5. Concrete `secp256k1` (`5×52`, `last_limb_width = 48`, `last_reduction = 2`) Instance -/

/-- `secp256k1` Dettman parameters (`n = 5`, `rw = 64`, `lastLimbWidth = 48`,
    `lastReduction = 2`, `s = 2^256`, `c' = 0x1000003d1`, `p = 2^256 - 2^32 - 977`). -/
@[expose] def secp256k1Params : DettmanParams :=
  modOpsParams 256 c_secp256k1 64 5 48 2
    (by decide) (by decide) (by decide) (by decide)

theorem secp256k1_modulus_eq : secp256k1Params.s - secp256k1Params.c = p_secp256k1 := rfl

theorem secp256k1_weight_eq (i : Nat) : secp256k1Params.weight i = 2 ^ (52 * i) := by
  change weightNat 208 4 i = 2 ^ (52 * i)
  unfold weightNat
  have hmul : 208 * i = (52 * i) * 4 := by omega
  rw [hmul, ceilDiv_mul_self (52 * i) 4 (by decide)]

theorem secp256k1_eval_mulmod (a b : List Nat) :
    posEval secp256k1Params.weight 5 (mulmod secp256k1Params a b) % p_secp256k1 =
      (posEval secp256k1Params.weight 5 a * posEval secp256k1Params.weight 5 b) % p_secp256k1 :=
  eval_mulmod secp256k1Params a b

theorem secp256k1_eval_squaremod (a : List Nat) :
    posEval secp256k1Params.weight 5 (squaremod secp256k1Params a) % p_secp256k1 =
      (posEval secp256k1Params.weight 5 a * posEval secp256k1Params.weight 5 a) % p_secp256k1 :=
  eval_squaremod secp256k1Params a

/-! ### Exact Verification of the `secp256k1` Dettman Carry Schedule & `5×52` Limb Bounds -/

section SecpSchedule

private theorem secp_s : secp256k1Params.s = 2 ^ 256 := rfl
private theorem secp_c : secp256k1Params.c = c_secp256k1 := rfl
private theorem secp_rw : secp256k1Params.rw = 64 := rfl
private theorem secp_n : secp256k1Params.n = 5 := rfl
private theorem secp_lr : secp256k1Params.lastReduction = 2 := rfl

private theorem pow2_inj {a b : Nat} : (2 : Nat) ^ a = 2 ^ b ↔ a = b := by
  constructor
  · intro h
    by_cases hab : a = b
    · exact hab
    · by_cases hlt : a < b
      · have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
      · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : b < a); omega
  · intro h; subst h; rfl

private theorem natEq_pow2 (a b : Nat) : natEq (2 ^ a) (2 ^ b) = (a == b) := by
  by_cases h : a = b
  · subst h; simp [natEq]
  · have hne : (2 : Nat) ^ a ≠ 2 ^ b := fun heq => h (pow2_inj.mp heq)
    unfold natEq
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem natEq_one_pow2 (b : Nat) : natEq 1 (2 ^ b) = (0 == b) :=
  natEq_pow2 0 b

private theorem natEq_pow2_one (a : Nat) : natEq (2 ^ a) 1 = (a == 0) :=
  natEq_pow2 a 0

private theorem natEq_pow2_zero (a : Nat) : natEq (2 ^ a) 0 = false := by
  have hpos : 0 < (2 : Nat) ^ a := Nat.two_pow_pos a
  cases h : natEq (2 ^ a) 0 with
  | false => rfl
  | true => have := (natEq_iff _ _).mp h; omega

private theorem pow2_mul_pow2 (a b : Nat) : (2 : Nat) ^ a * 2 ^ b = 2 ^ (a + b) :=
  (Nat.pow_add 2 a b).symm

private theorem pow2_div_pow2 (a b : Nat) :
    (2 : Nat) ^ b / 2 ^ a = if a ≤ b then 2 ^ (b - a) else 0 := by
  by_cases h : a ≤ b
  · simp [h, pow2_div_pow2_of_le h]
  · have hlt : (2 : Nat) ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) (by omega)
    simp [h, Nat.div_eq_of_lt hlt]

private theorem natEq_pow2_mod_zero (a b : Nat) :
    natEq ((2 : Nat) ^ b % 2 ^ a) 0 = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, pow2_mod_pow2_of_le h, natEq_self]
  · have hlt : (2 : Nat) ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt hlt, natEq_pow2_zero]
    simp [h]

private theorem natEq_one_mod_pow2_zero (a : Nat) :
    natEq (1 % (2 : Nat) ^ a) 0 = decide (a ≤ 0) :=
  natEq_pow2_mod_zero a 0

private theorem pow2_0 : (2 : Nat) ^ 0 = 1 := rfl

private theorem secp256k1_fromAssoc5 (z4 z3 z2 z1 z0 : Nat) :
    fromAssoc secp256k1Params.weight 5
      [ (2 ^ 208, z4), (2 ^ 156, z3), (2 ^ 104, z2), (2 ^ 52, z1), (1, z0) ] =
    [z0, z1, z2, z3, z4] := by
  simp only [fromAssoc, place, addToNth, secp256k1_weight_eq,
    List.replicate_succ, List.replicate_zero, List.foldr_cons, List.foldr_nil,
    pow2_div_pow2, natEq_pow2_mod_zero, natEq_one_mod_pow2_zero, pow2_0,
    Nat.one_mul, Nat.add_zero,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    decide_true, decide_false, Bool.false_eq_true, eq_self, ↓reduceIte]

private theorem secp256k1_cPoly : secp256k1Params.cPoly = [(1, c_secp256k1)] := by
  unfold DettmanParams.cPoly
  rw [secp_c, secp256k1_weight_eq 1]
  have hlt : c_secp256k1 < 2 ^ (52 * 1) := by decide
  simp only [hlt, ↓reduceIte]

private theorem secp256k1_stage0 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    dedupWeights (assocMul
      (toAssoc secp256k1Params.weight 5 [a0, a1, a2, a3, a4])
      (toAssoc secp256k1Params.weight 5 [b0, b1, b2, b3, b4])) =
    [ (1, a0 * b0),
      (2 ^ 52, a0 * b1 + a1 * b0),
      (2 ^ 104, a0 * b2 + a1 * b1 + a2 * b0),
      (2 ^ 156, a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0),
      (2 ^ 208, a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0),
      (2 ^ 260, a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1),
      (2 ^ 312, a2 * b4 + a3 * b3 + a4 * b2),
      (2 ^ 364, a3 * b4 + a4 * b3),
      (2 ^ 416, a4 * b4) ] := by
  have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  simp only [toAssoc, assocMul, dedupWeights, addAtWeight, secp256k1_weight_eq, hr5,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil,
    pow2_mul_pow2, pow2_0, Nat.one_mul, Nat.mul_one,
    natEq_pow2, natEq_pow2_one, natEq_self,
    Nat.reduceMul, Nat.reduceAdd, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte]

private theorem secp256k1_stage1 (d0 d1 d2 d3 d4 d5 d6 d7 d8 : Nat) :
    carryReduceRw secp256k1Params 3
      [ (1, d0), (2 ^ 52, d1), (2 ^ 104, d2), (2 ^ 156, d3), (2 ^ 208, d4),
        (2 ^ 260, d5), (2 ^ 312, d6), (2 ^ 364, d7), (2 ^ 416, d8) ] =
    let x4 := d3 + (d8 % 2 ^ 64) * (c_secp256k1 * 2 ^ 4)
    let x7 := (x4 / 2 ^ 52 + d4) + (d8 / 2 ^ 64) * (c_secp256k1 * 2 ^ 16)
    [ (1, d0), (2 ^ 52, d1), (2 ^ 104, d2),
      (2 ^ 260, x7 / 2 ^ 52 + d5),
      (2 ^ 208, x7 % 2 ^ 52),
      (2 ^ 156, x4 % 2 ^ 52),
      (2 ^ 312, d6), (2 ^ 364, d7) ] := by
  simp only [carryReduceRw, carryFromPosition, carry', reduce', secp256k1_cPoly,
    secp_s, secp_rw, secp_n, secp256k1_weight_eq,
    reduceOne, splitOne, assocCarry, assocCarryTerm, assocMul, dedupWeights, addAtWeight,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    pow2_mul_pow2, pow2_div_pow2, Nat.mul_one,
    natEq_pow2, natEq_one_pow2, natEq_pow2_one, natEq_self,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff,
    beq_iff_eq, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem s2_a (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) :
    carryFromPosition secp256k1Params 5
      [ (1, s0), (2 ^ 52, s1), (2 ^ 104, s2), (2 ^ 260, s3),
        (2 ^ 208, s4), (2 ^ 156, s5), (2 ^ 312, s6), (2 ^ 364, s7) ] =
    [ (1, s0), (2 ^ 52, s1), (2 ^ 104, s2),
      (2 ^ 312, s3 / 2 ^ 52 + s6), (2 ^ 260, s3 % 2 ^ 52),
      (2 ^ 208, s4), (2 ^ 156, s5), (2 ^ 364, s7) ] := by
  simp only [carryFromPosition, carry', secp256k1_weight_eq,
    assocCarry, assocCarryTerm, dedupWeights, addAtWeight,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil,
    pow2_mul_pow2, pow2_div_pow2,
    natEq_pow2, natEq_one_pow2, natEq_pow2_one, natEq_self,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff,
    beq_iff_eq, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem s2_b (s0 s1 s2 q3 r3 s4 s5 s7 : Nat) :
    moveToWeightS secp256k1Params
      [ (1, s0), (2 ^ 52, s1), (2 ^ 104, s2),
        (2 ^ 312, q3), (2 ^ 260, r3),
        (2 ^ 208, s4), (2 ^ 156, s5), (2 ^ 364, s7) ] =
    [ (1, s0), (2 ^ 52, s1), (2 ^ 104, s2),
      (2 ^ 312, q3), (2 ^ 256, r3 * 2 ^ 4 + s4 / 2 ^ 48),
      (2 ^ 208, s4 % 2 ^ 48), (2 ^ 156, s5), (2 ^ 364, s7) ] := by
  simp only [moveToWeightS, carry', borrow', secp_s, secp_n, secp256k1_weight_eq,
    assocCarry, assocCarryTerm, assocBorrow, assocBorrowTerm, dedupWeights, addAtWeight,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil,
    pow2_mul_pow2, pow2_div_pow2,
    natEq_pow2, natEq_one_pow2, natEq_pow2_one, natEq_self,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff,
    beq_iff_eq, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem s2_c (s0 s1 s2 q3 ws r4 s5 s7 : Nat) :
    reduce' secp256k1Params (2 ^ 256) 1
      [ (1, s0), (2 ^ 52, s1), (2 ^ 104, s2),
        (2 ^ 312, q3), (2 ^ 256, ws),
        (2 ^ 208, r4), (2 ^ 156, s5), (2 ^ 364, s7) ] =
    [ (1, s0 + ws * c_secp256k1), (2 ^ 52, s1), (2 ^ 104, s2),
      (2 ^ 312, q3), (2 ^ 208, r4), (2 ^ 156, s5), (2 ^ 364, s7) ] := by
  simp only [reduce', secp256k1_cPoly, secp_s,
    reduceOne, splitOne, assocMul, dedupWeights, addAtWeight,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    pow2_div_pow2, pow2_0, Nat.mul_one, Nat.div_one,
    natEq_pow2, natEq_one_pow2, natEq_pow2_one, natEq_self,
    Nat.reduceSub, Nat.reduceLeDiff,
    beq_iff_eq, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem s2_d (x15 s1 s2 q3 r4 s5 s7 : Nat) :
    carryFromPosition secp256k1Params 0
      [ (1, x15), (2 ^ 52, s1), (2 ^ 104, s2),
        (2 ^ 312, q3), (2 ^ 208, r4), (2 ^ 156, s5), (2 ^ 364, s7) ] =
    [ (2 ^ 52, x15 / 2 ^ 52 + s1), (1, x15 % 2 ^ 52), (2 ^ 104, s2),
      (2 ^ 312, q3), (2 ^ 208, r4), (2 ^ 156, s5), (2 ^ 364, s7) ] := by
  simp only [carryFromPosition, carry', secp256k1_weight_eq,
    assocCarry, assocCarryTerm, dedupWeights, addAtWeight,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.foldl_cons, List.foldl_nil,
    pow2_0, Nat.one_mul, Nat.div_one,
    natEq_pow2, natEq_one_pow2, natEq_pow2_one, natEq_self,
    Nat.reduceMul, Nat.reduceAdd,
    beq_iff_eq, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem secp256k1_stage2 (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) :
    carryReduceS secp256k1Params
      [ (1, s0), (2 ^ 52, s1), (2 ^ 104, s2), (2 ^ 260, s3),
        (2 ^ 208, s4), (2 ^ 156, s5), (2 ^ 312, s6), (2 ^ 364, s7) ] =
    let x15 := s0 + ((s3 % 2 ^ 52) * 2 ^ 4 + s4 / 2 ^ 48) * c_secp256k1
    [ (2 ^ 52, x15 / 2 ^ 52 + s1),
      (1, x15 % 2 ^ 52),
      (2 ^ 104, s2),
      (2 ^ 312, s3 / 2 ^ 52 + s6),
      (2 ^ 208, s4 % 2 ^ 48),
      (2 ^ 156, s5),
      (2 ^ 364, s7) ] := by
  unfold carryReduceS
  dsimp only []
  have hw0 : secp256k1Params.weight 0 = 1 := rfl
  rw [secp_n, secp_s, hw0, s2_a, s2_b, s2_c, s2_d]

private theorem secp256k1_stage3 (t0 t1 t2 t3 t4 t5 t6 : Nat) :
    carryReduce secp256k1Params 1
      [ (2 ^ 52, t0), (1, t1), (2 ^ 104, t2), (2 ^ 312, t3),
        (2 ^ 208, t4), (2 ^ 156, t5), (2 ^ 364, t6) ] =
    let x21 := t0 + (t3 % 2 ^ 52) * (c_secp256k1 * 2 ^ 4)
    [ (2 ^ 104, x21 / 2 ^ 52 + t2),
      (2 ^ 52, x21 % 2 ^ 52),
      (1, t1),
      (2 ^ 364, t3 / 2 ^ 52 + t6),
      (2 ^ 208, t4),
      (2 ^ 156, t5) ] := by
  simp only [carryReduce, carryFromPosition, carry', reduce', secp256k1_cPoly,
    secp_s, secp_n, secp256k1_weight_eq,
    reduceOne, splitOne, assocCarry, assocCarryTerm, assocMul, dedupWeights, addAtWeight,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    pow2_mul_pow2, pow2_div_pow2, Nat.mul_one,
    natEq_pow2, natEq_one_pow2, natEq_pow2_one, natEq_self,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff,
    beq_iff_eq, Nat.reduceEqDiff, eq_self, ↓reduceIte]

private theorem secp256k1_stage4 (u0 u1 u2 u3 u4 u5 : Nat) :
    carryReduceRw secp256k1Params 2
      [ (2 ^ 104, u0), (2 ^ 52, u1), (1, u2), (2 ^ 364, u3),
        (2 ^ 208, u4), (2 ^ 156, u5) ] =
    let x27 := u0 + (u3 % 2 ^ 64) * (c_secp256k1 * 2 ^ 4)
    let x30 := (x27 / 2 ^ 52 + u5) + (u3 / 2 ^ 64) * (c_secp256k1 * 2 ^ 16)
    [ (2 ^ 208, x30 / 2 ^ 52 + u4),
      (2 ^ 156, x30 % 2 ^ 52),
      (2 ^ 104, x27 % 2 ^ 52),
      (2 ^ 52, u1),
      (1, u2) ] := by
  simp only [carryReduceRw, carryFromPosition, carry', reduce', secp256k1_cPoly,
    secp_s, secp_rw, secp_n, secp256k1_weight_eq,
    reduceOne, splitOne, assocCarry, assocCarryTerm, assocMul, dedupWeights, addAtWeight,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    pow2_mul_pow2, pow2_div_pow2, Nat.mul_one,
    natEq_pow2, natEq_one_pow2, natEq_pow2_one, natEq_self,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff,
    beq_iff_eq, Nat.reduceEqDiff, eq_self, ↓reduceIte]

/-- **Exact carry-schedule theorem for `secp256k1`:** the general `Dettman.mulmod` algorithm
    on `secp256k1Params` evaluates limb-for-limb to the unrolled 33-variable straight-line
    schedule `dettmanSecp256k1Mul` (`fiat_secp256k1_dettman_mul`). -/
theorem mulmod_secp256k1_eq_schedule (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    mulmod secp256k1Params [a0, a1, a2, a3, a4] [b0, b1, b2, b3, b4] =
      dettmanSecp256k1Mul a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 := by
  unfold mulmod reduceCarryBorrow
  simp only [secp_n, secp_lr]
  have hch1 : seqFromTo (2 + 1) (5 - 3) = [] := rfl
  have hch2 : seqFromTo 1 (2 - 1) = [1] := rfl
  have hch3 : seqFromTo (2 + 2) (5 - 2) = [] := rfl
  rw [hch1, hch2, hch3]
  simp only [carryReduceChain, carryChain, List.foldl_nil, List.foldl_cons,
    Nat.reduceSub]
  rw [secp256k1_stage0, secp256k1_stage1, secp256k1_stage2,
      secp256k1_stage3, secp256k1_stage4, secp256k1_fromAssoc5]
  unfold dettmanSecp256k1Mul c_secp256k1
  dsimp only []
  have hm16 : 0x1000003d1 * 2 ^ 4 = 0x1000003d10 := rfl
  have hm64k : 0x1000003d1 * 2 ^ 16 = 0x1000003d10000 := rfl
  have hcomm (p q : Nat) : p * 2 ^ 4 + q = q + p * 16 := Nat.add_comm _ _
  simp only [hm16, hm64k, hcomm]

end SecpSchedule

theorem DettmanMag52.mono {m1 m2 : Nat} {xs : List Nat}
    (h : DettmanMag52 m1 xs) (hle : m1 ≤ m2) : DettmanMag52 m2 xs := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
    try exact False.elim h
  dsimp only [DettmanMag52] at h ⊢
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  have hm52 : 2 * m1 * 0xfffffffffffff ≤ 2 * m2 * 0xfffffffffffff :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle)
  have hm48 : 2 * m1 * 0xffffffffffff ≤ 2 * m2 * 0xffffffffffff :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle)
  exact ⟨Nat.le_trans h0 hm52, Nat.le_trans h1 hm52, Nat.le_trans h2 hm52,
    Nat.le_trans h3 hm52, Nat.le_trans h4 hm48⟩

theorem DettmanFiatOut52.toTight {xs : List Nat} (h : DettmanFiatOut52 xs) :
    DettmanTight52 xs := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
    try exact False.elim h
  dsimp only [DettmanFiatOut52, DettmanTight52, DettmanMag52] at h ⊢
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Exact `5×52` loose-to-tight limb bound preservation for `Dettman.mulmod`:**
    multiplying any two magnitude-8 (`DettmanLoose52`) elements produces an output inside
    `DettmanFiatOut52` (and hence `DettmanTight52`). -/
theorem dettman_secp256k1_mulmod_bounds {a b : List Nat}
    (ha : DettmanLoose52 a) (hb : DettmanLoose52 b) :
    DettmanFiatOut52 (mulmod secp256k1Params a b) ∧
      DettmanTight52 (mulmod secp256k1Params a b) := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;>
    try exact False.elim ha
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | _⟩⟩⟩⟩⟩ <;>
    try exact False.elim hb
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  rw [mulmod_secp256k1_eq_schedule]
  have hp44 := Nat.mul_le_mul ha4 hb4
  have hp03 := Nat.mul_le_mul ha0 hb3
  have hp12 := Nat.mul_le_mul ha1 hb2
  have hp21 := Nat.mul_le_mul ha2 hb1
  have hp30 := Nat.mul_le_mul ha3 hb0
  have hp04 := Nat.mul_le_mul ha0 hb4
  have hp13 := Nat.mul_le_mul ha1 hb3
  have hp22 := Nat.mul_le_mul ha2 hb2
  have hp31 := Nat.mul_le_mul ha3 hb1
  have hp40 := Nat.mul_le_mul ha4 hb0
  have hp14 := Nat.mul_le_mul ha1 hb4
  have hp23 := Nat.mul_le_mul ha2 hb3
  have hp32 := Nat.mul_le_mul ha3 hb2
  have hp41 := Nat.mul_le_mul ha4 hb1
  have hp00 := Nat.mul_le_mul ha0 hb0
  have hp24 := Nat.mul_le_mul ha2 hb4
  have hp33 := Nat.mul_le_mul ha3 hb3
  have hp42 := Nat.mul_le_mul ha4 hb2
  have hp01 := Nat.mul_le_mul ha0 hb1
  have hp10 := Nat.mul_le_mul ha1 hb0
  have hp34 := Nat.mul_le_mul ha3 hb4
  have hp43 := Nat.mul_le_mul ha4 hb3
  have hp02 := Nat.mul_le_mul ha0 hb2
  have hp11 := Nat.mul_le_mul ha1 hb1
  have hp20 := Nat.mul_le_mul ha2 hb0
  have hfout : DettmanFiatOut52 (dettmanSecp256k1Mul a0 a1 a2 a3 a4 b0 b1 b2 b3 b4) := by
    unfold dettmanSecp256k1Mul
    dsimp only []
    generalize a4 * b4 = x1 at hp44 ⊢
    have hx2 : x1 / 2 ^ 64 ≤ 2 ^ 40 := by omega
    have hx3 : x1 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    generalize x1 / 2 ^ 64 = x2 at hx2 ⊢
    generalize x1 % 2 ^ 64 = x3 at hx3 ⊢
    have hx4 : a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + x3 * 0x1000003d10 < 2 ^ 115 := by omega
    generalize a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + x3 * 0x1000003d10 = x4 at hx4 ⊢
    have hx5 : x4 / 2 ^ 52 < 2 ^ 63 := by omega
    have hx6 : x4 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    generalize x4 / 2 ^ 52 = x5 at hx5 ⊢
    generalize x4 % 2 ^ 52 = x6 at hx6 ⊢
    have hx7 : x5 + (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) + x2 * 0x1000003d10000 <
        2 ^ 115 := by omega
    generalize x5 + (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) + x2 * 0x1000003d10000 =
      x7 at hx7 ⊢
    have hx8 : x7 / 2 ^ 52 < 2 ^ 63 := by omega
    have hx9 : x7 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    generalize x7 / 2 ^ 52 = x8 at hx8 ⊢
    generalize x7 % 2 ^ 52 = x9 at hx9 ⊢
    have hx10 : x8 + (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) < 2 ^ 115 := by omega
    generalize x8 + (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) = x10 at hx10 ⊢
    have hx11 : x10 / 2 ^ 52 < 2 ^ 63 := by omega
    have hx12 : x10 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    generalize x10 / 2 ^ 52 = x11 at hx11 ⊢
    generalize x10 % 2 ^ 52 = x12 at hx12 ⊢
    have hx13 : x9 / 2 ^ 48 < 16 := by omega
    have hx14 : x9 % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
    generalize x9 / 2 ^ 48 = x13 at hx13 ⊢
    generalize x9 % 2 ^ 48 = x14 at hx14 ⊢
    have hx15 : a0 * b0 + (x13 + x12 * 16) * 0x1000003d1 < 2 ^ 114 := by omega
    generalize a0 * b0 + (x13 + x12 * 16) * 0x1000003d1 = x15 at hx15 ⊢
    have hx16 : x15 / 2 ^ 52 < 2 ^ 62 := by omega
    have hx17 : x15 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    generalize x15 / 2 ^ 52 = x16 at hx16 ⊢
    generalize x15 % 2 ^ 52 = x17 at hx17 ⊢
    have hx18 : x11 + (a2 * b4 + a3 * b3 + a4 * b2) < 2 ^ 114 := by omega
    generalize x11 + (a2 * b4 + a3 * b3 + a4 * b2) = x18 at hx18 ⊢
    have hx19 : x18 / 2 ^ 52 < 2 ^ 62 := by omega
    have hx20 : x18 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    generalize x18 / 2 ^ 52 = x19 at hx19 ⊢
    generalize x18 % 2 ^ 52 = x20 at hx20 ⊢
    have hx21 : x16 + (a0 * b1 + a1 * b0) + x20 * 0x1000003d10 < 2 ^ 114 := by omega
    generalize x16 + (a0 * b1 + a1 * b0) + x20 * 0x1000003d10 = x21 at hx21 ⊢
    have hx22 : x21 / 2 ^ 52 < 2 ^ 62 := by omega
    have hx23 : x21 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    generalize x21 / 2 ^ 52 = x22 at hx22 ⊢
    generalize x21 % 2 ^ 52 = x23 at hx23 ⊢
    have hx24 : x19 + (a3 * b4 + a4 * b3) < 2 ^ 110 := by omega
    generalize x19 + (a3 * b4 + a4 * b3) = x24 at hx24 ⊢
    have hx25 : x24 / 2 ^ 64 < 2 ^ 46 := by omega
    have hx26 : x24 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    generalize x24 / 2 ^ 64 = x25 at hx25 ⊢
    generalize x24 % 2 ^ 64 = x26 at hx26 ⊢
    have hx27 : x22 + (a0 * b2 + a1 * b1 + a2 * b0) + x26 * 0x1000003d10 < 2 ^ 115 := by omega
    generalize x22 + (a0 * b2 + a1 * b1 + a2 * b0) + x26 * 0x1000003d10 = x27 at hx27 ⊢
    have hx28 : x27 / 2 ^ 52 < 2 ^ 63 := by omega
    have hx29 : x27 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    generalize x27 / 2 ^ 52 = x28 at hx28 ⊢
    generalize x27 % 2 ^ 52 = x29 at hx29 ⊢
    have hx30 : (x28 + x6) + x25 * 0x1000003d10000 < 2 ^ 96 := by omega
    generalize (x28 + x6) + x25 * 0x1000003d10000 = x30 at hx30 ⊢
    have hx31 : x30 / 2 ^ 52 < 2 ^ 44 := by omega
    have hx32 : x30 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    dsimp only [DettmanFiatOut52]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨hfout, hfout.toTight⟩

/-- Explicit verification of Fable §2.3 line 370: every operation in
    `secp256k1DettmanMulLowerKOps` belongs to Fable §2.3's existing 13-row `LowerK` table
    (zero `d × k` and zero `shr` with a `d` result; all shifts on `d` have `0 < k < 64` or
    `k = 64` with `w` result). -/
theorem secp256k1_lowerK_no_d_mul_k_or_shr_d :
    secp256k1DettmanMulLowerKOps.all (fun
      | .shrD_to_W k => decide (0 < k ∧ k < 64)
      | .low_to_W k => decide (k < 64)
      | .shrW_to_W k => decide (k < 64)
      | _ => true) = true := by
  decide

end

end LeanQbe.T.Examples.FiatCrypto.Dettman
