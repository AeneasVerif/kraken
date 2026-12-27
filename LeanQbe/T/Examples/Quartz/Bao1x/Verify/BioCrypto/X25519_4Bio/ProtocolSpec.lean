/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.FieldMath2
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdBounds
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SafeGcdSubs
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract

/-!
# 4-Core X25519 (`x25519_4bio`): Pure Protocol Specification & RFC 7748 Equivalence

Defines the exact 32-bit word-level 4-core X25519 protocol (clamping, 255-round Montgomery ladder
with 3-way split multiplication, 20-round / 590-step progressive-shrinking SafeGCD, conditional
negation, final multiply & freeze) and proves **unconditionally** (using
`SafeGcdConvergence.safeGcd590Assumptions_proved`) that it produces exact RFC 7748 output
`bytesToWords32 (X25519.x25519Spec kBytes uBytes)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio (limbs32Val_lt_pow)

@[expose] public section

/-! ## 1. Constants, Clamping, Conditional Swap & Conditional Negate -/

/-- Core 2's `.Lc2_e0` constant: `2^(-590) mod (2^255 - 19)` in 8 little-endian 32-bit words. -/
def e0Words : List (BitVec 32) :=
  [0x75022099#32, 0xa0f99e23#32, 0x1d132595#32, 0xa8c68f3f#32,
   0x05ac5242#32, 0x6c6c8938#32, 0x41770615#32, 0x276508b2#32]

/-- Core 0 RFC 7748 scalar clamping on an 8-word little-endian scalar. -/
def clampK4 : List (BitVec 32) → List (BitVec 32)
  | [k0, k1, k2, k3, k4, k5, k6, k7] =>
    [k0 &&& 0xfffffff8#32, k1, k2, k3, k4, k5, k6,
     ((k7 <<< 1).ushiftRight 1) ||| (1#32 <<< 30)]
  | ks => ks

/-- Core 0 RFC 7748 `u`-coordinate MSB clearing on an 8-word little-endian input. -/
def clearU4 : List (BitVec 32) → List (BitVec 32)
  | [u0, u1, u2, u3, u4, u5, u6, u7] =>
    [u0, u1, u2, u3, u4, u5, u6, (u7 <<< 1).ushiftRight 1]
  | us => us

/-- Constant-time word-wise conditional select (`mask ∈ {0, 0xffffffff}`). -/
def cswapWords (a b : List (BitVec 32)) (mask : BitVec 32) : List (BitVec 32) :=
  List.zipWith (fun ai bi => ai ^^^ ((bi ^^^ ai) &&& mask)) a b

/-- Scalar bit mask at bit index `t ∈ 0..254` of clamped 8-word scalar `k'`. -/
def scalarBitMask (k' : List (BitVec 32)) (t : Nat) : BitVec 32 :=
  if (k'.getD (t / 32) 0#32).getLsbD (t % 32) then 0xffffffff#32 else 0#32

/-- Core 0's conditional negation loop (`0x0eac..0x0ed2`): computes `p - d` with borrow and
    selects via `negMask ∈ {0, 0xffffffff}`. -/
def condNegLoop (negMask : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → BitVec 32 → List (BitVec 32)
  | [], _, _ => []
  | _, [], _ => []
  | pi :: ps, di :: ds, bor =>
    let b1 : BitVec 32 := if pi.ult di then 1#32 else 0#32
    let d1 := pi - di
    let b2 : BitVec 32 := if d1.ult bor then 1#32 else 0#32
    let d2 := d1 - bor
    let out := di ^^^ ((d2 ^^^ di) &&& negMask)
    out :: condNegLoop negMask ps ds (b1 + b2)

/-- Conditional negation mod `p25519`: if `negMask = 0xffffffff` then `p25519 - d` else `d`. -/
def condNeg8 (d : List (BitVec 32)) (negMask : BitVec 32) : List (BitVec 32) :=
  condNegLoop negMask p25519Limbs d 0#32

/-! ## 2. 4-Core Montgomery Ladder State & Per-Round Messages -/

/-- State held across all 4 cores at the start/end of a Montgomery ladder round. -/
structure Ladder4State where
  x2 : List (BitVec 32)
  z2 : List (BitVec 32)
  x3 : List (BitVec 32)
  z3 : List (BitVec 32)
  swap : BitVec 32

/-- All intermediate 8-word (and 11-word) FIFO messages exchanged in one ladder round. -/
structure Ladder4Round where
  kt : BitVec 32
  mask : BitVec 32
  x2s : List (BitVec 32)
  z2s : List (BitVec 32)
  x3s : List (BitVec 32)
  z3s : List (BitVec 32)
  A : List (BitVec 32)
  B : List (BitVec 32)
  C : List (BitVec 32)
  D : List (BitVec 32)
  AA : List (BitVec 32)
  BB : List (BitVec 32)
  DA : List (BitVec 32)
  CB : List (BitVec 32)
  E : List (BitVec 32)
  a24E : List (BitVec 32)
  x3Sum : List (BitVec 32)
  z3Diff : List (BitVec 32)
  tSq : List (BitVec 32)
  rMid : List (BitVec 32)
  rHi : List (BitVec 32)
  next : Ladder4State

/-- Initial 4-core ladder state `(x2=1, z2=0, x3=u', z3=1, swap=0)`. -/
def ladder4Init (u' : List (BitVec 32)) : Ladder4State :=
  { x2 := [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]
    z2 := [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]
    x3 := u'
    z3 := [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32]
    swap := 0#32 }

/-- One 4-core Montgomery ladder round for scalar bit mask `kt ∈ {0, 0xffffffff}`. -/
def ladder4Round (u' : List (BitVec 32)) (kt : BitVec 32) (st : Ladder4State) : Ladder4Round :=
  let mask := st.swap ^^^ kt
  let x2s := cswapWords st.x2 st.x3 mask
  let x3s := cswapWords st.x3 st.x2 mask
  let z2s := cswapWords st.z2 st.z3 mask
  let z3s := cswapWords st.z3 st.z2 mask
  let A := pfAdd8 x2s z2s
  let B := pfSub8 x2s z2s
  let C := pfAdd8 x3s z3s
  let D := pfSub8 x3s z3s
  let AA := reduce512_8 (combaSqr16 A)
  let BB := reduce512_8 (combaSqr16 B)
  let DA := reduce512_8 (win4Mul16 D A)
  let CB := reduce512_8 (win4Mul16 C B)
  let E := pfSub8 AA BB
  let a24E := maddA24_8 E AA
  let x2' := reduce512_8 (win4Mul16 AA BB)
  let z2' := reduce512_8 (win4Mul16 E a24E)
  let x3Sum := pfAdd8 DA CB
  let x3' := reduce512_8 (combaSqr16 x3Sum)
  let z3Diff := pfSub8 DA CB
  let tSq := reduce512_8 (combaSqr16 z3Diff)
  let rMid := mul3Rows11 u' (tSq.getD 2 0#32) (tSq.getD 3 0#32) (tSq.getD 4 0#32)
  let rHi := mul3Rows11 u' (tSq.getD 5 0#32) (tSq.getD 6 0#32) (tSq.getD 7 0#32)
  let z3' := reduce512_8 (mulLo2Merge16 u' (tSq.getD 0 0#32) (tSq.getD 1 0#32) rMid rHi)
  { kt, mask, x2s, z2s, x3s, z3s, A, B, C, D, AA, BB, DA, CB, E, a24E,
    x3Sum, z3Diff, tSq, rMid, rHi, next := ⟨x2', z2', x3', z3', kt⟩ }

/-- Run `n` ladder rounds for bits `n - 1` down to `0` of clamped scalar `k'`. -/
def ladder4Loop (k' u' : List (BitVec 32)) : Nat → Ladder4State → Ladder4State
  | 0, st => st
  | n + 1, st => ladder4Loop k' u' n (ladder4Round u' (scalarBitMask k' n) st).next

/-- Final ladder state after 255 rounds, plus final cswap and freeze of `z2`. -/
def ladder4After255 (k' u' : List (BitVec 32)) : Ladder4State :=
  ladder4Loop k' u' 255 (ladder4Init u')

def ladder4FinalX2 (k' u' : List (BitVec 32)) : List (BitVec 32) :=
  let st := ladder4After255 k' u'
  cswapWords st.x2 st.x3 st.swap

def ladder4FinalZ2 (k' u' : List (BitVec 32)) : List (BitVec 32) :=
  let st := ladder4After255 k' u'
  cswapWords st.z2 st.z3 st.swap

/-! ## 3. 20-Round / 590-Step 4-Core SafeGCD Protocol -/

/-- State across Cores 0, 1, 2 at the start of SafeGCD round `r ∈ 0..19`. -/
structure Sg4State where
  m : BitVec 32
  f : List (BitVec 32)
  g : List (BitVec 32)
  d : List (BitVec 32)
  e : List (BitVec 32)

/-- Intermediate messages of one SafeGCD round `r < 19` (30 steps). -/
structure Sg4Round where
  m' : BitVec 32
  u : BitVec 32
  v : BitVec 32
  q : BitVec 32
  rr : BitVec 32
  fNew0 : BitVec 32
  gNew0 : BitVec 32
  next : Sg4State

/-- Initial SafeGCD state from frozen `z2fr` (`f = p25519`, `g = z2fr`, `d = 0`, `e = e0`). -/
def sg4Init (z2fr : List (BitVec 32)) : Sg4State :=
  { m := 0xffffffff#32
    f := p25519Limbs ++ [0#32]
    g := z2fr ++ [0#32]
    d := List.replicate 8 0#32
    e := e0Words }

/-- One 30-step SafeGCD round `r < 19` with progressive limb count `sgNu r`. -/
def sg4Step (r : Nat) (st : Sg4State) : Sg4Round :=
  let (m', u, v, q, rr) := divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
  let fNew0 := sgLimb0 u v (st.f.getD 0 0#32) (st.f.getD 1 0#32)
    (st.g.getD 0 0#32) (st.g.getD 1 0#32)
  let gNew0 := sgLimb0 q rr (st.f.getD 0 0#32) (st.f.getD 1 0#32)
    (st.g.getD 0 0#32) (st.g.getD 1 0#32)
  let nU := sgNu r
  let f' := sgUpdateFg u v (st.f.take (nU + 1)) (st.g.take (nU + 1))
  let g' := sgUpdateFg q rr (st.f.take (nU + 1)) (st.g.take (nU + 1))
  let d' := sgUpdateDeBv u v st.d st.e
  let e' := sgUpdateDeBv q rr st.d st.e
  { m', u, v, q, rr, fNew0, gNew0, next := ⟨m', f', g', d', e'⟩ }

/-- Run `k` SafeGCD rounds starting from round `0`. -/
def sg4Run (z2fr : List (BitVec 32)) : Nat → Sg4State
  | 0 => sg4Init z2fr
  | r + 1 => (sg4Step r (sg4Run z2fr r)).next

/-- Final 20-step SafeGCD round (`r = 19`): returns `(fTopSignWord, dFinal)`. -/
def sg4Final (z2fr : List (BitVec 32)) : BitVec 32 × List (BitVec 32) :=
  let st := sg4Run z2fr 19
  let (_, u, v, _, _) := divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32)
  let fFinal := sgUpdateFg u v (st.f.take 3) (st.g.take 3)
  let dFinal := sgUpdateDeBv u v st.d st.e
  (fFinal.getD 2 0#32, dFinal)

/-- Full 4-core X25519 word-level protocol output (8 little-endian 32-bit words). -/
def protocol4Out (k u : List (BitVec 32)) : List (BitVec 32) :=
  let k' := clampK4 k
  let u' := clearU4 u
  let x2f := ladder4FinalX2 k' u'
  let z2fr := feFreeze8 (ladder4FinalZ2 k' u')
  let (fSign, dFinal) := sg4Final z2fr
  let dFrz := feFreeze8 dFinal
  let dInv := condNeg8 dFrz (fSign.sshiftRight 31)
  feFreeze8 (reduce512_8 (win4Mul16 x2f dInv))

end

/-! ## 4. Bitwise & Algebraic Helper Lemmas -/

private theorem p25519Limbs_val : limbs32Val p25519Limbs = p25519 := by
  decide

private theorem e0Words_len : e0Words.length = 8 := rfl

private theorem e0Words_lt_p : limbs32Val e0Words < p25519 := by decide

private theorem p25519_eq_ed : p25519 = Ed25519.p25519 := by
  unfold p25519 Ed25519.p25519; rfl

private theorem p25519_gt1 : 1 < p25519 := by
  have h1 : 2 ^ 255 = 2 * 2 ^ 254 := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 100 < 2 ^ 254 := by
    calc 100 < 2 ^ 7 := by decide
      _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by decide)
  change 1 < 2 ^ 255 - 19; omega

private theorem p25519_odd : (p25519 : Int) % 2 = 1 := by
  have h1 : 2 ^ 255 = 2 * 2 ^ 254 := by rw [Nat.pow_succ, Nat.mul_comm]
  have h2 : 100 < 2 ^ 254 := by
    calc 100 < 2 ^ 7 := by decide
      _ ≤ 2 ^ 254 := Nat.pow_le_pow_right (by decide) (by decide)
  change ((2 ^ 255 - 19 : Nat) : Int) % 2 = 1; omega

private theorem p25519_lt_256 : p25519 < 2 ^ (8 * 32) := by
  have h1 : 2 ^ 255 < 2 ^ (8 * 32) := Nat.pow_lt_pow_right (by decide) (by decide)
  change 2 ^ 255 - 19 < 2 ^ (8 * 32); omega

private theorem pow_split_add (b x y z : Nat) : b ^ (x + y + z) = b ^ x * b ^ y * b ^ z := by
  rw [Nat.pow_add, Nat.pow_add]

set_option exponentiation.threshold 600 in
private theorem e0Words_inv_590 :
    (limbs32Val e0Words * 2 ^ 590) % p25519 = 1 := by
  have h590 : 2 ^ 590 = 2 ^ 200 * 2 ^ 200 * 2 ^ 190 :=
    (congrArg (2 ^ ·) (rfl : 590 = 200 + 200 + 190)).trans (pow_split_add 2 200 200 190)
  have hA : (limbs32Val e0Words * 2 ^ 200) % p25519 =
      55009261230470159321724166008282482539711367588325076226268278562781612226003 := by decide
  have hB : (55009261230470159321724166008282482539711367588325076226268278562781612226003 *
      2 ^ 200) % p25519 =
      30471602430872683006202890791759975750860522280431727378806569133037529858038 := by decide
  have hC : (30471602430872683006202890791759975750860522280431727378806569133037529858038 *
      2 ^ 190) % p25519 = 1 := by decide
  have hmod : ∀ a b m : Nat, (a * b) % m = ((a % m) * b) % m := fun a b m => by
    rw [Nat.mul_mod (a % m), Nat.mod_mod, ← Nat.mul_mod]
  calc (limbs32Val e0Words * 2 ^ 590) % p25519
      = (((limbs32Val e0Words * 2 ^ 200) * 2 ^ 200) * 2 ^ 190) % p25519 := by
          rw [h590, ← Nat.mul_assoc, ← Nat.mul_assoc]
    _ = ((((limbs32Val e0Words * 2 ^ 200) * 2 ^ 200) % p25519) * 2 ^ 190) % p25519 := hmod _ _ _
    _ = (((((limbs32Val e0Words * 2 ^ 200) % p25519) * 2 ^ 200) % p25519) * 2 ^ 190) % p25519 := by
          rw [hmod (limbs32Val e0Words * 2 ^ 200) (2 ^ 200) p25519]
    _ = 1 := by rw [hA, hB, hC]

private theorem e0Words_sgDeBound : sgDeBound (limbs32Val e0Words) := by
  have h := e0Words_lt_p
  have hp : p25519 < 7 * 2 ^ 253 := by decide
  unfold sgDeBound; omega

private theorem zero8_val : limbs32Val (List.replicate 8 0#32) = 0 := by decide

private theorem zero8_sgDeBound : sgDeBound (limbs32Val (List.replicate 8 0#32)) := by
  rw [zero8_val]; unfold sgDeBound; omega

private theorem limbs32Val_one8 :
    limbs32Val [1#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] = 1 := by decide

private theorem limbs32Val_zero8 :
    limbs32Val [0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32] = 0 := by decide

private theorem bv32_mask_zero (x y : BitVec 32) : x ^^^ ((y ^^^ x) &&& 0#32) = x := by
  simp

private theorem bv32_mask_ones (x y : BitVec 32) : x ^^^ ((y ^^^ x) &&& 0xffffffff#32) = y := by
  have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := rfl
  rw [hall, BitVec.and_allOnes]
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

public section

theorem cswapWords_length (a b : List (BitVec 32)) (m : BitVec 32) (h : a.length = b.length) :
    (cswapWords a b m).length = a.length := by
  simp [cswapWords, h]

theorem cswapWords_zero {a b : List (BitVec 32)} (h : a.length = b.length) :
    cswapWords a b 0#32 = a := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      unfold cswapWords
      rw [List.zipWith_cons_cons, bv32_mask_zero]
      exact congrArg (x :: ·) (ih (by simpa using h))

theorem cswapWords_ones {a b : List (BitVec 32)} (h : a.length = b.length) :
    cswapWords a b 0xffffffff#32 = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      unfold cswapWords
      rw [List.zipWith_cons_cons, bv32_mask_ones]
      exact congrArg (y :: ·) (ih (by simpa using h))

/-- Core 1/2's fast low-limb formula `sgLimb0` equals the head word of `sgUpdateFg` identically
    for ALL inputs (no bounds or non-zero hypotheses needed). -/
theorem sgLimb0_eq_sgUpdateFg_head (u v f0 f1 g0 g1 : BitVec 32)
    (fs gs : List (BitVec 32)) (hlen : fs.length = gs.length) :
    sgLimb0 u v f0 f1 g0 g1 =
      (sgUpdateFg u v (f0 :: f1 :: fs) (g0 :: g1 :: gs)).getD 0 0#32 := by
  unfold sgLimb0 sgUpdateFg
  dsimp only
  cases fs with
  | nil =>
    cases gs with
    | nil =>
      simp only [sgFgLoop, sgMacS, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [BitVec.or_comm, BitVec.add_assoc]
    | cons _ _ => simp at hlen
  | cons _ _ =>
    cases gs with
    | nil => simp at hlen
    | cons _ _ =>
      simp only [sgFgLoop, sgMacU, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [BitVec.or_comm, BitVec.add_assoc]

end

/-! ## 5. Clamping, `u`-Decode & Scalar Bit Lemmas -/

private theorem clampK4_length {k : List (BitVec 32)} (hk : k.length = 8) :
    (clampK4 k).length = 8 := by
  rcases k with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hk; done)
  rfl

private theorem clearU4_length {u : List (BitVec 32)} (hu : u.length = 8) :
    (clearU4 u).length = 8 := by
  rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hu; done)
  rfl

private theorem bv32_and_not7_toNat (x : BitVec 32) :
    (x &&& 0xfffffff8#32).toNat = (x.toNat / 8) * 8 := by
  have heq : x &&& 0xfffffff8#32 = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hm : (0xfffffff8#32 : BitVec 32).getLsbD i = decide (3 ≤ i) := by
      have : i < 32 := hi
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => decide
      | n + 32 => omega
    rw [hm]
    by_cases h3 : i < 3
    · have : ¬(3 ≤ i) := by omega
      simp [h3, this]
    · have h3' : 3 ≤ i := by omega
      simp only [h3', h3, decide_true, Bool.and_true, decide_false, Bool.not_false, Bool.true_and,
        hi, show 3 + (i - 3) = i by omega]
  rw [heq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hx := x.isLt; omega

private theorem bv32_clear_msb_toNat (x : BitVec 32) :
    ((x <<< 1).ushiftRight 1).toNat = x.toNat % 2 ^ 31 := by
  have hlt := x.isLt
  change ((x <<< 1) >>> 1).toNat = x.toNat % 2 ^ 31
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem bv32_clamp_hi_toNat (x : BitVec 32) :
    (((x <<< 1).ushiftRight 1) ||| (1#32 <<< 30)).toNat = x.toNat % 2 ^ 30 + 2 ^ 30 := by
  change (((x <<< 1) >>> 1) ||| (1#32 <<< 30)).toNat = x.toNat % 2 ^ 30 + 2 ^ 30
  have hor : ((x <<< 1) >>> 1) ||| (1#32 <<< 30) = ((x <<< 2) >>> 2) ||| (1#32 <<< 30) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h30 : i = 30
    · subst h30; simp
    · by_cases h31 : i = 31
      · subst h31; simp
      · have hlt30 : i < 30 := by omega
        simp [hlt30, show 1 + i < 32 by omega, show 2 + i < 32 by omega]
  have hlo : ((x <<< 2) >>> 2).toNat = x.toNat % 2 ^ 30 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have hx := x.isLt; omega
  have h130 : ((1#32 : BitVec 32) <<< 30).toNat = 2 ^ 30 := by decide
  rw [hor, BitVec.toNat_or, hlo, h130]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  have hlt : x.toNat % 2 ^ 30 < 2 ^ 30 := Nat.mod_lt _ (by decide)
  by_cases hi : i < 30
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 30 = 2 ^ (30 - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
    have heven : 2 ^ (30 - i) % 2 = 0 := by
      have : 30 - i = (29 - i) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
    simp only [Nat.one_and_eq_mod_two, heven, bne_self_eq_false, Bool.or_false]
    rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
  · by_cases h30 : i = 30
    · subst h30
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt,
        Nat.add_div_right _ (by decide : 0 < 2 ^ 30)]
      decide
    · have hgt : 30 < i := by omega
      have h2i : 2 ^ 30 + 2 ^ 30 ≤ 2 ^ i := by
        have h31 : 31 ≤ i := by omega
        calc 2 ^ 30 + 2 ^ 30 = 2 ^ 31 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h31
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (by omega : x.toNat % 2 ^ 30 < 2 ^ i),
        Nat.div_eq_of_lt (by omega : 2 ^ 30 < 2 ^ i),
        Nat.div_eq_of_lt (by omega : x.toNat % 2 ^ 30 + 2 ^ 30 < 2 ^ i)]
      rfl

private theorem limbs32Val_clampK4 {k : List (BitVec 32)} (hk : k.length = 8) :
    limbs32Val (clampK4 k) = X25519.clampScalarNat (limbs32Val k) := by
  rcases k with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hk; done)
  simp only [clampK4, limbs32Val, X25519.clampScalarNat, bv32_and_not7_toNat, bv32_clamp_hi_toNat]
  have h0 := k0.isLt; have h1 := k1.isLt; have h2 := k2.isLt; have h3 := k3.isLt
  have h4 := k4.isLt; have h5 := k5.isLt; have h6 := k6.isLt; have h7 := k7.isLt
  omega

private theorem limbs32Val_clearU4 {u : List (BitVec 32)} (hu : u.length = 8) :
    limbs32Val (clearU4 u) = limbs32Val u % 2 ^ 255 := by
  rcases u with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hu; done)
  simp only [clearU4, limbs32Val, bv32_clear_msb_toNat]
  have h0 := u0.isLt; have h1 := u1.isLt; have h2 := u2.isLt; have h3 := u3.isLt
  have h4 := u4.isLt; have h5 := u5.isLt; have h6 := u6.isLt; have h7 := u7.isLt
  omega

private theorem limbs32Val_testBit (ws : List (BitVec 32)) (t : Nat) (ht : t < 32 * ws.length) :
    (limbs32Val ws).testBit t = (ws.getD (t / 32) 0#32).getLsbD (t % 32) := by
  induction ws generalizing t with
  | nil => simp at ht
  | cons w rest ih =>
    simp only [limbs32Val, List.length_cons] at ht ⊢
    by_cases h32 : t < 32
    · have hd : t / 32 = 0 := Nat.div_eq_of_lt h32
      have hm : t % 32 = t := Nat.mod_eq_of_lt h32
      rw [hd, hm]
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, BitVec.getLsbD]
      have hpow : 2 ^ 32 = 2 ^ (32 - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
      have heven : 2 ^ (32 - t) % 2 = 0 := by
        have : 32 - t = (31 - t) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rw [Nat.mul_comm (2 ^ 32), hpow, ← Nat.mul_assoc,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos t), Nat.add_mod, Nat.mul_mod, heven,
        Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    · have hge : 32 ≤ t := by omega
      have hd : t / 32 = (t - 32) / 32 + 1 := by omega
      have hm : t % 32 = (t - 32) % 32 := by omega
      rw [hd, hm]
      simp only [List.getD, List.getElem?_cons_succ]
      change (w.toNat + 2 ^ 32 * limbs32Val rest).testBit t =
        (rest.getD ((t - 32) / 32) 0#32).getLsbD ((t - 32) % 32)
      rw [← ih (t - 32) (by omega)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ t = 2 ^ 32 * 2 ^ (t - 32) := by rw [← Nat.pow_add]; congr 1; omega
      have hw : w.toNat < 2 ^ 32 := w.isLt
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32),
        Nat.div_eq_of_lt hw, Nat.zero_add]

private theorem scalarBitMask_eq_bit {k' : List (BitVec 32)} (hk : k'.length = 8)
    {t : Nat} (ht : t < 255) :
    scalarBitMask k' t =
      if (limbs32Val k' / 2 ^ t) % 2 = 1 then 0xffffffff#32 else 0#32 := by
  unfold scalarBitMask
  rw [← limbs32Val_testBit k' t (by omega)]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_iff_ne, ne_eq]
  rcases Nat.mod_two_eq_zero_or_one (limbs32Val k' / 2 ^ t) with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ## 6. Ladder Mathematical Equivalence to `X25519.ladderLoop` -/

private theorem ladder4Round_lengths {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} {st : Ladder4State}
    (hx2 : st.x2.length = 8) (hz2 : st.z2.length = 8)
    (hx3 : st.x3.length = 8) (hz3 : st.z3.length = 8) :
    let rd := ladder4Round u' kt st
    rd.next.x2.length = 8 ∧ rd.next.z2.length = 8 ∧
    rd.next.x3.length = 8 ∧ rd.next.z3.length = 8 := by
  have hx2sL : (cswapWords st.x2 st.x3 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hx2.trans hx3.symm), hx2]
  have hz2sL : (cswapWords st.z2 st.z3 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hz2.trans hz3.symm), hz2]
  have hx3sL : (cswapWords st.x3 st.x2 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hx3.trans hx2.symm), hx3]
  have hz3sL : (cswapWords st.z3 st.z2 (st.swap ^^^ kt)).length = 8 := by
    rw [cswapWords_length _ _ _ (hz3.trans hz2.symm), hz3]
  have hAL := (pfAdd8_mod hx2sL hz2sL).1
  have hBL := (pfSub8_mod hx2sL hz2sL).1
  have hCL := (pfAdd8_mod hx3sL hz3sL).1
  have hDL := (pfSub8_mod hx3sL hz3sL).1
  have hAAL := (feSqr8_mod hAL).1
  have hBBL := (feSqr8_mod hBL).1
  have hDAL := (feMul8_mod hDL hAL).1
  have hCBL := (feMul8_mod hCL hBL).1
  have hEL := (pfSub8_mod hAAL hBBL).1
  have ha24EL := (maddA24_8_mod hEL hAAL).1
  have hx3SumL := (pfAdd8_mod hDAL hCBL).1
  have hz3DiffL := (pfSub8_mod hDAL hCBL).1
  have htSqL := (feSqr8_mod hz3DiffL).1
  refine ⟨(feMul8_mod hAAL hBBL).1, (feMul8_mod hEL ha24EL).1, (feSqr8_mod hx3SumL).1, ?_⟩
  dsimp only [ladder4Round]
  generalize reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16
      (pfSub8 (cswapWords st.x3 st.x2 (st.swap ^^^ kt)) (cswapWords st.z3 st.z2 (st.swap ^^^ kt)))
      (pfAdd8 (cswapWords st.x2 st.x3 (st.swap ^^^ kt)) (cswapWords st.z2 st.z3 (st.swap ^^^ kt)))))
      (reduce512_8 (win4Mul16
      (pfAdd8 (cswapWords st.x3 st.x2 (st.swap ^^^ kt)) (cswapWords st.z3 st.z2 (st.swap ^^^ kt)))
      (pfSub8 (cswapWords st.x2 st.x3 (st.swap ^^^ kt))
        (cswapWords st.z2 st.z3 (st.swap ^^^ kt))))))) = tSq at htSqL ⊢
  rcases tSq with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at htSqL; done)
  have hml := mulLo2Merge16_exact hu (show [t0, t1, t2, t3, t4, t5, t6, t7].length = 8 from rfl)
  exact (reduce512_8_mod hml.1).1

private def maskToBit (m : BitVec 32) : Nat := if m = 0xffffffff#32 then 1 else 0

private def isBoolMask (m : BitVec 32) : Prop := m = 0#32 ∨ m = 0xffffffff#32

private theorem pfSub8_eq_feSub {a b : List (BitVec 32)} (ha : a.length = 8) (hb : b.length = 8)
    {sa sb : Nat} (hsaLt : sa < p25519) (hsbLt : sb < p25519)
    (hsa : limbs32Val a % p25519 = sa % p25519) (hsb : limbs32Val b % p25519 = sb % p25519) :
    limbs32Val (pfSub8 a b) % p25519 = X25519.feSub sa sb := by
  have hm := (pfSub8_mod ha hb).2
  have hp : 0 < p25519 := by decide
  have h1 : ((limbs32Val (pfSub8 a b) % p25519 : Nat) : Int) =
      ((limbs32Val a : Int) - (limbs32Val b : Int)) % (p25519 : Int) := by
    rw [Int.natCast_emod]; exact hm
  have hfe : (X25519.feSub sa sb : Int) = ((sa : Int) - (sb : Int)) % (p25519 : Int) := by
    unfold X25519.feSub
    split
    · have : ((sa - sb : Nat) : Int) = (sa : Int) - (sb : Int) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    · have : ((sa + p25519 - sb : Nat) : Int) = ((sa : Int) - (sb : Int)) + (p25519 : Int) := by
        omega
      rw [← Int.add_emod_right ((sa : Int) - (sb : Int)) (p25519 : Int), ← this,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have heq : ((limbs32Val (pfSub8 a b) % p25519 : Nat) : Int) = (X25519.feSub sa sb : Int) := by
    rw [h1, hfe, Int.sub_emod, Int.sub_emod (sa : Int)]
    have haI : (limbs32Val a : Int) % (p25519 : Int) = (sa : Int) % (p25519 : Int) := by
      rw [← Int.natCast_emod, ← Int.natCast_emod, hsa]
    have hbI : (limbs32Val b : Int) % (p25519 : Int) = (sb : Int) % (p25519 : Int) := by
      rw [← Int.natCast_emod, ← Int.natCast_emod, hsb]
    rw [haI, hbI]
  exact_mod_cast heq

private theorem ladder4Round_refines {u' : List (BitVec 32)} (hu : u'.length = 8)
    {kt : BitVec 32} (hkt : isBoolMask kt)
    {st : Ladder4State} {spec : X25519.LadderState}
    (hx2Len : st.x2.length = 8) (hz2Len : st.z2.length = 8)
    (hx3Len : st.x3.length = 8) (hz3Len : st.z3.length = 8)
    (hsw : isBoolMask st.swap)
    (hsx2Lt : spec.x2 < p25519) (hsz2Lt : spec.z2 < p25519)
    (hsx3Lt : spec.x3 < p25519) (hsz3Lt : spec.z3 < p25519)
    (hx2 : limbs32Val st.x2 % p25519 = spec.x2 % p25519)
    (hz2 : limbs32Val st.z2 % p25519 = spec.z2 % p25519)
    (hx3 : limbs32Val st.x3 % p25519 = spec.x3 % p25519)
    (hz3 : limbs32Val st.z3 % p25519 = spec.z3 % p25519)
    (hswEq : maskToBit st.swap = spec.swap) :
    let rd := ladder4Round u' kt st
    let sp' := X25519.ladderBitStep (limbs32Val u' % p25519) (maskToBit kt) spec
    sp'.x2 < p25519 ∧ sp'.z2 < p25519 ∧ sp'.x3 < p25519 ∧ sp'.z3 < p25519 ∧
    limbs32Val rd.next.x2 % p25519 = sp'.x2 % p25519 ∧
    limbs32Val rd.next.z2 % p25519 = sp'.z2 % p25519 ∧
    limbs32Val rd.next.x3 % p25519 = sp'.x3 % p25519 ∧
    limbs32Val rd.next.z3 % p25519 = sp'.z3 % p25519 ∧
    maskToBit rd.next.swap = sp'.swap := by
  dsimp only [ladder4Round, X25519.ladderBitStep]
  have hpPos : 0 < p25519 := by decide
  have hswap :
      limbs32Val (cswapWords st.x2 st.x3 (st.swap ^^^ kt)) % p25519 =
        (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.x2 spec.x3).1 % p25519 ∧
      limbs32Val (cswapWords st.x3 st.x2 (st.swap ^^^ kt)) % p25519 =
        (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.x2 spec.x3).2 % p25519 ∧
      limbs32Val (cswapWords st.z2 st.z3 (st.swap ^^^ kt)) % p25519 =
        (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.z2 spec.z3).1 % p25519 ∧
      limbs32Val (cswapWords st.z3 st.z2 (st.swap ^^^ kt)) % p25519 =
        (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.z2 spec.z3).2 % p25519 ∧
      (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.x2 spec.x3).1 < p25519 ∧
      (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.x2 spec.x3).2 < p25519 ∧
      (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.z2 spec.z3).1 < p25519 ∧
      (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.z2 spec.z3).2 < p25519 := by
    rcases hsw with hs0 | hs1 <;> rcases hkt with hk0 | hk1 <;>
      (try rw [hs0] at hswEq ⊢) <;> (try rw [hs1] at hswEq ⊢) <;>
      (try rw [hk0]) <;> (try rw [hk1]) <;>
      simp only [maskToBit, ↓reduceIte, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero,
        show (0#32 : BitVec 32) ≠ 0xffffffff#32 by decide,
        cswapWords_zero (hx2Len.trans hx3Len.symm), cswapWords_zero (hx3Len.trans hx2Len.symm),
        cswapWords_zero (hz2Len.trans hz3Len.symm), cswapWords_zero (hz3Len.trans hz2Len.symm),
        cswapWords_ones (hx2Len.trans hx3Len.symm), cswapWords_ones (hx3Len.trans hx2Len.symm),
        cswapWords_ones (hz2Len.trans hz3Len.symm), cswapWords_ones (hz3Len.trans hz2Len.symm),
        X25519.cswapNat, ← hswEq] <;>
      simp [hx2, hz2, hx3, hz3, hsx2Lt, hsz2Lt, hsx3Lt, hsz3Lt]
  let x2s := cswapWords st.x2 st.x3 (st.swap ^^^ kt)
  let x3s := cswapWords st.x3 st.x2 (st.swap ^^^ kt)
  let z2s := cswapWords st.z2 st.z3 (st.swap ^^^ kt)
  let z3s := cswapWords st.z3 st.z2 (st.swap ^^^ kt)
  have hx2sL : x2s.length = 8 := by simp [x2s, cswapWords_length, hx2Len, hx3Len]
  have hx3sL : x3s.length = 8 := by simp [x3s, cswapWords_length, hx2Len, hx3Len]
  have hz2sL : z2s.length = 8 := by simp [z2s, cswapWords_length, hz2Len, hz3Len]
  have hz3sL : z3s.length = 8 := by simp [z3s, cswapWords_length, hz2Len, hz3Len]
  rcases hswap with ⟨hx2s, hx3s, hz2s, hz3s, hsx2sLt, hsx3sLt, hsz2sLt, hsz3sLt⟩
  let sx2 := (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.x2 spec.x3).1
  let sx3 := (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.x2 spec.x3).2
  let sz2 := (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.z2 spec.z3).1
  let sz3 := (X25519.cswapNat (if spec.swap = maskToBit kt then 0 else 1) spec.z2 spec.z3).2
  have hAL := (pfAdd8_mod hx2sL hz2sL).1
  have hBL := (pfSub8_mod hx2sL hz2sL).1
  have hCL := (pfAdd8_mod hx3sL hz3sL).1
  have hDL := (pfSub8_mod hx3sL hz3sL).1
  have hAAL := (feSqr8_mod hAL).1
  have hBBL := (feSqr8_mod hBL).1
  have hDAL := (feMul8_mod hDL hAL).1
  have hCBL := (feMul8_mod hCL hBL).1
  have hEL := (pfSub8_mod hAAL hBBL).1
  have ha24EL := (maddA24_8_mod hEL hAAL).1
  have hx3SumL := (pfAdd8_mod hDAL hCBL).1
  have hz3DiffL := (pfSub8_mod hDAL hCBL).1
  have htSqL := (feSqr8_mod hz3DiffL).1
  have hA : limbs32Val (pfAdd8 x2s z2s) % p25519 = X25519.feAdd sx2 sz2 := by
    rw [(pfAdd8_mod hx2sL hz2sL).2, Nat.add_mod, hx2s, hz2s, ← Nat.add_mod]; rfl
  have hB : limbs32Val (pfSub8 x2s z2s) % p25519 = X25519.feSub sx2 sz2 :=
    pfSub8_eq_feSub hx2sL hz2sL hsx2sLt hsz2sLt hx2s hz2s
  have hC : limbs32Val (pfAdd8 x3s z3s) % p25519 = X25519.feAdd sx3 sz3 := by
    rw [(pfAdd8_mod hx3sL hz3sL).2, Nat.add_mod, hx3s, hz3s, ← Nat.add_mod]; rfl
  have hD : limbs32Val (pfSub8 x3s z3s) % p25519 = X25519.feSub sx3 sz3 :=
    pfSub8_eq_feSub hx3sL hz3sL hsx3sLt hsz3sLt hx3s hz3s
  have hAA : limbs32Val (reduce512_8 (combaSqr16 (pfAdd8 x2s z2s))) % p25519 =
      X25519.feSqr (X25519.feAdd sx2 sz2) := by
    rw [(feSqr8_mod hAL).2, Nat.mul_mod, hA]; rfl
  have hBB : limbs32Val (reduce512_8 (combaSqr16 (pfSub8 x2s z2s))) % p25519 =
      X25519.feSqr (X25519.feSub sx2 sz2) := by
    rw [(feSqr8_mod hBL).2, Nat.mul_mod, hB]; rfl
  have hDA : limbs32Val (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s z2s))) % p25519 =
      X25519.feMul (X25519.feSub sx3 sz3) (X25519.feAdd sx2 sz2) := by
    rw [(feMul8_mod hDL hAL).2, Nat.mul_mod, hD, hA]; rfl
  have hCB : limbs32Val (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s))) % p25519 =
      X25519.feMul (X25519.feAdd sx3 sz3) (X25519.feSub sx2 sz2) := by
    rw [(feMul8_mod hCL hBL).2, Nat.mul_mod, hC, hB]; rfl
  have hAALt : X25519.feSqr (X25519.feAdd sx2 sz2) < p25519 := Nat.mod_lt _ hpPos
  have hBBLt : X25519.feSqr (X25519.feSub sx2 sz2) < p25519 := Nat.mod_lt _ hpPos
  have hDALt : X25519.feMul (X25519.feSub sx3 sz3) (X25519.feAdd sx2 sz2) < p25519 :=
    Nat.mod_lt _ hpPos
  have hCBLt : X25519.feMul (X25519.feAdd sx3 sz3) (X25519.feSub sx2 sz2) < p25519 :=
    Nat.mod_lt _ hpPos
  have hE : limbs32Val (pfSub8 (reduce512_8 (combaSqr16 (pfAdd8 x2s z2s)))
      (reduce512_8 (combaSqr16 (pfSub8 x2s z2s)))) % p25519 =
      X25519.feSub (X25519.feSqr (X25519.feAdd sx2 sz2)) (X25519.feSqr (X25519.feSub sx2 sz2)) :=
    pfSub8_eq_feSub hAAL hBBL hAALt hBBLt
      (hAA.trans (Nat.mod_eq_of_lt hAALt).symm) (hBB.trans (Nat.mod_eq_of_lt hBBLt).symm)
  have ha24E : limbs32Val (maddA24_8
      (pfSub8 (reduce512_8 (combaSqr16 (pfAdd8 x2s z2s))) (reduce512_8 (combaSqr16 (pfSub8 x2s
        z2s))))
      (reduce512_8 (combaSqr16 (pfAdd8 x2s z2s)))) % p25519 =
      X25519.feAdd (X25519.feSqr (X25519.feAdd sx2 sz2))
        (X25519.feMulA24 (X25519.feSub (X25519.feSqr (X25519.feAdd sx2 sz2))
          (X25519.feSqr (X25519.feSub sx2 sz2)))) := by
    have ha24m : 121665 % p25519 = 121665 := Nat.mod_eq_of_lt (by unfold p25519; omega)
    rw [(maddA24_8_mod hEL hAAL).2, Nat.add_mod, Nat.mul_mod 121665, ha24m, hE, hAA]
    simp only [X25519.feAdd, X25519.feMulA24, X25519.a24]
    rw [Nat.mul_comm 121665]
  have hx2' : limbs32Val (reduce512_8 (win4Mul16 (reduce512_8 (combaSqr16 (pfAdd8 x2s z2s)))
      (reduce512_8 (combaSqr16 (pfSub8 x2s z2s))))) % p25519 =
      X25519.feMul (X25519.feSqr (X25519.feAdd sx2 sz2)) (X25519.feSqr (X25519.feSub sx2 sz2)) := by
    rw [(feMul8_mod hAAL hBBL).2, Nat.mul_mod, hAA, hBB]; rfl
  have hz2' : limbs32Val (reduce512_8 (win4Mul16
      (pfSub8 (reduce512_8 (combaSqr16 (pfAdd8 x2s z2s))) (reduce512_8 (combaSqr16 (pfSub8 x2s
        z2s))))
      (maddA24_8
        (pfSub8 (reduce512_8 (combaSqr16 (pfAdd8 x2s z2s))) (reduce512_8 (combaSqr16 (pfSub8 x2s
          z2s))))
        (reduce512_8 (combaSqr16 (pfAdd8 x2s z2s)))))) % p25519 =
      X25519.feMul
        (X25519.feSub (X25519.feSqr (X25519.feAdd sx2 sz2)) (X25519.feSqr (X25519.feSub sx2 sz2)))
        (X25519.feAdd (X25519.feSqr (X25519.feAdd sx2 sz2))
          (X25519.feMulA24 (X25519.feSub (X25519.feSqr (X25519.feAdd sx2 sz2))
            (X25519.feSqr (X25519.feSub sx2 sz2))))) := by
    rw [(feMul8_mod hEL ha24EL).2, Nat.mul_mod, hE, ha24E]; rfl
  have hx3' : limbs32Val (reduce512_8 (combaSqr16 (pfAdd8
      (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s z2s)))
      (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))) % p25519 =
      X25519.feSqr (X25519.feAdd
        (X25519.feMul (X25519.feSub sx3 sz3) (X25519.feAdd sx2 sz2))
        (X25519.feMul (X25519.feAdd sx3 sz3) (X25519.feSub sx2 sz2))) := by
    rw [(feSqr8_mod hx3SumL).2, Nat.mul_mod, (pfAdd8_mod hDAL hCBL).2, Nat.add_mod, hDA, hCB]
    rfl
  have htSq : limbs32Val (reduce512_8 (combaSqr16 (pfSub8
      (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s z2s)))
      (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))) % p25519 =
      X25519.feSqr (X25519.feSub
        (X25519.feMul (X25519.feSub sx3 sz3) (X25519.feAdd sx2 sz2))
        (X25519.feMul (X25519.feAdd sx3 sz3) (X25519.feSub sx2 sz2))) := by
    have hdiff := pfSub8_eq_feSub hDAL hCBL hDALt hCBLt
      (hDA.trans (Nat.mod_eq_of_lt hDALt).symm) (hCB.trans (Nat.mod_eq_of_lt hCBLt).symm)
    rw [(feSqr8_mod hz3DiffL).2, Nat.mul_mod, hdiff]; rfl
  have hz3' : limbs32Val (reduce512_8 (mulLo2Merge16 u'
      ((reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s z2s)))
        (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))).getD 0 0#32)
      ((reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s z2s)))
        (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))).getD 1 0#32)
      (mul3Rows11 u'
        ((reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s
          z2s)))
          (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))).getD 2 0#32)
        ((reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s
          z2s)))
          (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))).getD 3 0#32)
        ((reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s
          z2s)))
          (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))).getD 4 0#32))
      (mul3Rows11 u'
        ((reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s
          z2s)))
          (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))).getD 5 0#32)
        ((reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s
          z2s)))
          (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))).getD 6 0#32)
        ((reduce512_8 (combaSqr16 (pfSub8 (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s
          z2s)))
          (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s)))))).getD 7 0#32)))) % p25519 =
      X25519.feMul (limbs32Val u' % p25519) (X25519.feSqr (X25519.feSub
        (X25519.feMul (X25519.feSub sx3 sz3) (X25519.feAdd sx2 sz2))
        (X25519.feMul (X25519.feAdd sx3 sz3) (X25519.feSub sx2 sz2)))) := by
    generalize reduce512_8 (combaSqr16 (pfSub8
      (reduce512_8 (win4Mul16 (pfSub8 x3s z3s) (pfAdd8 x2s z2s)))
      (reduce512_8 (win4Mul16 (pfAdd8 x3s z3s) (pfSub8 x2s z2s))))) = tSq at htSqL htSq ⊢
    rcases tSq with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7,
      _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      (try simp at htSqL; done)
    have hml := mulLo2Merge16_exact hu (show [t0, t1, t2, t3, t4, t5, t6, t7].length = 8 from rfl)
    have hred := reduce512_8_mod hml.1
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [hred.2, hml.2, Nat.mul_mod, htSq]; rfl
  simp only [X25519.ladderArith]
  refine ⟨Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos, Nat.mod_lt _ hpPos,
    ?_, ?_, ?_, ?_, trivial⟩
  · rw [hx2']; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hpPos)).symm
  · rw [hz2']; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hpPos)).symm
  · rw [hx3']; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hpPos)).symm
  · rw [hz3']; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hpPos)).symm

private theorem ladder4Loop_refines {k' u' : List (BitVec 32)}
    (hk : k'.length = 8) (hu : u'.length = 8) :
    ∀ (n : Nat), n ≤ 255 →
    ∀ (st : Ladder4State) (spec : X25519.LadderState),
      st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 → st.z3.length = 8 →
      isBoolMask st.swap →
      spec.x2 < p25519 → spec.z2 < p25519 → spec.x3 < p25519 → spec.z3 < p25519 →
      limbs32Val st.x2 % p25519 = spec.x2 % p25519 →
      limbs32Val st.z2 % p25519 = spec.z2 % p25519 →
      limbs32Val st.x3 % p25519 = spec.x3 % p25519 →
      limbs32Val st.z3 % p25519 = spec.z3 % p25519 →
      maskToBit st.swap = spec.swap →
      let st' := ladder4Loop k' u' n st
      let sp' := X25519.ladderLoop (limbs32Val k') (limbs32Val u' % p25519) n spec
      st'.x2.length = 8 ∧ st'.z2.length = 8 ∧ st'.x3.length = 8 ∧ st'.z3.length = 8 ∧
      isBoolMask st'.swap ∧
      limbs32Val st'.x2 % p25519 = sp'.x2 % p25519 ∧
      limbs32Val st'.z2 % p25519 = sp'.z2 % p25519 ∧
      limbs32Val st'.x3 % p25519 = sp'.x3 % p25519 ∧
      limbs32Val st'.z3 % p25519 = sp'.z3 % p25519 ∧
      maskToBit st'.swap = sp'.swap := by
  intro n
  induction n with
  | zero =>
    intro _ st spec hx2L hz2L hx3L hz3L hsw _ _ _ _ hx2 hz2 hx3 hz3 hswEq
    exact ⟨hx2L, hz2L, hx3L, hz3L, hsw, hx2, hz2, hx3, hz3, hswEq⟩
  | succ m ih =>
    intro hm st spec hx2L hz2L hx3L hz3L hsw hsx2 hsz2 hsx3 hsz3 hx2 hz2 hx3 hz3 hswEq
    have hktEq := scalarBitMask_eq_bit hk (by omega : m < 255)
    have hktBool : isBoolMask (scalarBitMask k' m) := by
      rw [hktEq]; split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hktBit : maskToBit (scalarBitMask k' m) = (limbs32Val k' / 2 ^ m) % 2 := by
      rw [hktEq]
      rcases Nat.mod_two_eq_zero_or_one (limbs32Val k' / 2 ^ m) with h0 | h1
      · simp [h0, maskToBit]
      · simp [h1, maskToBit]
    have hstep := ladder4Round_refines hu hktBool hx2L hz2L hx3L hz3L hsw hsx2 hsz2 hsx3 hsz3
      hx2 hz2 hx3 hz3 hswEq
    have hlen := ladder4Round_lengths hu (kt := scalarBitMask k' m) hx2L hz2L hx3L hz3L
    dsimp only [ladder4Loop, X25519.ladderLoop]
    rw [← hktBit]
    exact ih (by omega) _ _ hlen.1 hlen.2.1 hlen.2.2.1 hlen.2.2.2 hktBool
      hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
      hstep.2.2.2.2.1 hstep.2.2.2.2.2.1 hstep.2.2.2.2.2.2.1 hstep.2.2.2.2.2.2.2.1
      hstep.2.2.2.2.2.2.2.2

/-! ## 7. 20-Round / 590-Step SafeGCD Correctness (Both `z % p ≠ 0` and `z % p = 0`) -/

private theorem condNegLoop_zero {ps ds : List (BitVec 32)} (h : ps.length = ds.length)
    (bor : BitVec 32) : condNegLoop 0#32 ps ds bor = ds := by
  induction ps generalizing ds bor with
  | nil => cases ds with | nil => rfl | cons _ _ => simp at h
  | cons p ps ih =>
    cases ds with
    | nil => simp at h
    | cons d ds =>
      simp only [condNegLoop, bv32_mask_zero, List.cons.injEq, true_and]
      exact ih (by simpa using h) _

private theorem condNegLoop_ones_val :
    ∀ (ps ds : List (BitVec 32)) (bor : BitVec 32),
      ps.length = ds.length → bor.toNat ≤ 1 →
      limbs32Val ds + bor.toNat ≤ limbs32Val ps →
      (condNegLoop 0xffffffff#32 ps ds bor).length = ps.length ∧
      limbs32Val (condNegLoop 0xffffffff#32 ps ds bor) =
        limbs32Val ps - limbs32Val ds - bor.toNat := by
  intro ps
  induction ps with
  | nil =>
    intro ds bor hlen hbor hle
    cases ds with
    | nil => simp [condNegLoop, limbs32Val] at hle ⊢
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro ds bor hlen hbor hle
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      simp only [condNegLoop, bv32_mask_ones, List.length_cons, limbs32Val] at hlen hle ⊢
      have hp := p.isLt; have hd := d.isLt
      have hsub1 : (p - d).toNat = (p.toNat + 2 ^ 32 - d.toNat) % 2 ^ 32 := by
        rw [BitVec.toNat_sub]; omega
      have hsub2 : (p - d - bor).toNat = ((p - d).toNat + 2 ^ 32 - bor.toNat) % 2 ^ 32 := by
        rw [BitVec.toNat_sub]; omega
      have hb1 : (if p.ult d then (1#32 : BitVec 32) else 0#32).toNat =
          if p.toNat < d.toNat then 1 else 0 := bv32_ult_toNat p d
      have hb2 : (if (p - d).ult bor then (1#32 : BitVec 32) else 0#32).toNat =
          if (p - d).toNat < bor.toNat then 1 else 0 := bv32_ult_toNat (p - d) bor
      have hb12 : ((if p.ult d then (1#32 : BitVec 32) else 0#32) +
          if (p - d).ult bor then 1#32 else 0#32).toNat =
          (if p.toNat < d.toNat then 1 else 0) + (if (p - d).toNat < bor.toNat then 1 else 0) := by
        rw [BitVec.toNat_add, hb1, hb2]; split <;> split <;> omega
      have hbLe1 : ((if p.ult d then (1#32 : BitVec 32) else 0#32) +
          if (p - d).ult bor then 1#32 else 0#32).toNat ≤ 1 := by
        rw [hb12]
        by_cases h1 : p.toNat < d.toNat
        · have hge : 1 ≤ (p - d).toNat := by rw [hsub1]; omega
          simp only [h1, ↓reduceIte, show ¬((p - d).toNat < bor.toNat) by omega]
          omega
        · simp only [h1, ↓reduceIte]; split <;> omega
      have hstep : (p - d - bor).toNat + d.toNat + bor.toNat =
          p.toNat + ((if p.ult d then (1#32 : BitVec 32) else 0#32) +
            if (p - d).ult bor then 1#32 else 0#32).toNat * 2 ^ 32 := by
        rw [hb12, hsub2]
        by_cases h1 : p.toNat < d.toNat
        · have hpd : (p - d).toNat = p.toNat + 2 ^ 32 - d.toNat := by rw [hsub1]; omega
          rw [hpd]
          simp only [h1, ↓reduceIte, show ¬(p.toNat + 2 ^ 32 - d.toNat < bor.toNat) by omega]
          omega
        · have hpd : (p - d).toNat = p.toNat - d.toNat := by rw [hsub1]; omega
          rw [hpd]
          by_cases h2 : p.toNat - d.toNat < bor.toNat
          · simp only [h1, h2, ↓reduceIte]; omega
          · simp only [h1, h2, ↓reduceIte]; omega
      have hle' : limbs32Val ds + ((if p.ult d then (1#32 : BitVec 32) else 0#32) +
          if (p - d).ult bor then 1#32 else 0#32).toNat ≤ limbs32Val ps := by
        have hlt := (p - d - bor).isLt
        omega
      have hrec := ih ds _ (by omega) hbLe1 hle'
      refine ⟨by omega, ?_⟩
      rw [hrec.2]
      have hlt := (p - d - bor).isLt
      omega

private theorem condNeg8_mod {d : List (BitVec 32)} (hdLen : d.length = 8)
    (hdLt : limbs32Val d < p25519) (sWord : BitVec 32) :
    (condNeg8 d (sWord.sshiftRight 31)).length = 8 ∧
    ((limbs32Val (condNeg8 d (sWord.sshiftRight 31)) : Int) % (p25519 : Int) =
      if sWord.toInt < 0 then (-(limbs32Val d : Int)) % (p25519 : Int)
      else (limbs32Val d : Int) % (p25519 : Int)) := by
  have hmask : sWord.sshiftRight 31 = if sWord.toInt < 0 then 0xffffffff#32 else 0#32 := by
    have h1 := sWord.le_toInt; have h2 := sWord.toInt_lt
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    split
    · have : (0xffffffff#32 : BitVec 32).toInt = -1 := by decide
      rw [this]; omega
    · have : (0#32 : BitVec 32).toInt = 0 := rfl
      rw [this]; omega
  rw [hmask]
  split
  · have h := condNegLoop_ones_val p25519Limbs d 0#32 (by simp [p25519Limbs, hdLen]) (by decide)
      (by rw [p25519Limbs_val]; simp; omega)
    refine ⟨h.1, ?_⟩
    unfold condNeg8
    rw [h.2, p25519Limbs_val, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero]
    have : ((p25519 - limbs32Val d : Nat) : Int) = (p25519 : Int) + (-(limbs32Val d : Int)) := by
      omega
    rw [this, Int.add_emod_left]
  · refine ⟨by unfold condNeg8; rw [condNegLoop_zero (by simp [p25519Limbs, hdLen])]; exact hdLen,
      ?_⟩
    unfold condNeg8; rw [condNegLoop_zero (by simp [p25519Limbs, hdLen])]

/-- Helper: `divstep2Iter` step decomposition (`k + n`). -/
private theorem divstep2Iter_add (k n : Nat) (d f g : Int) :
    let (dk, fk, gk, mk) := divstep2Iter k d f g
    let (dn, fn, gn, mn) := divstep2Iter n dk fk gk
    divstep2Iter (k + n) d f g = (dn, fn, gn, mn.mul mk) := by
  induction n with
  | zero =>
    rcases h : divstep2Iter k d f g with ⟨dk, fk, gk, mk⟩
    simp [divstep2Iter, DivstepMat.mul, DivstepMat.id]
  | succ m ih =>
    rcases h : divstep2Iter k d f g with ⟨dk, fk, gk, mk⟩
    rw [h] at ih
    dsimp only at ih ⊢
    rcases hm : divstep2Iter m dk fk gk with ⟨dm, fm, gm, mm⟩
    rw [hm] at ih
    dsimp only at ih ⊢
    rw [show k + (m + 1) = (k + m) + 1 by omega]
    simp only [divstep2Iter, ih, hm]
    rcases hs : divstep2Spec dm fm gm with ⟨d1, f1, g1⟩
    simp only [Prod.mk.injEq, true_and]
    cases mm; cases mk; cases divstep2MatStep dm fm gm
    simp only [DivstepMat.mul, DivstepMat.mk.injEq]
    grind

/-- Helper: `divstep2Iter` step preserves `|d| ≤ |d0| + 2 * k`. -/
private theorem divstep2Iter_d_bound (k : Nat) (d f g : Int) :
    let (dk, _, _, _) := divstep2Iter k d f g;
    -((Int.natAbs d : Int) + 2 * (k : Int)) - 2 ≤ dk ∧
      dk ≤ ((Int.natAbs d : Int) + 2 * (k : Int)) + 2 := by
  induction k with
  | zero => simp only [divstep2Iter]; omega
  | succ m ih =>
    rcases hm : divstep2Iter m d f g with ⟨dm, fm, gm, mm⟩
    rw [hm] at ih
    simp only [divstep2Iter, hm, divstep2Spec]
    split <;> omega

/-- Helper: `mDivstep2N` with `g = 0` keeps `g = 0`, `v = 0`, `q = 0`, and decrements `m` by `k`. -/
private theorem mDivstep2N_zero_g (k : Nat) (m f : Int) :
    let s := mDivstep2N k ⟨m, f, 0, SwarMat.id⟩
    s.m = m - (k : Int) ∧ s.f = f ∧ s.g = 0 ∧ s.mat.v = 0 ∧ s.mat.q = 0 := by
  have hgen : ∀ (n : Nat) (m0 f0 : Int) (M : SwarMat), M.v = 0 → M.q = 0 →
      let s := mDivstep2N n ⟨m0, f0, 0, M⟩
      s.m = m0 - (n : Int) ∧ s.f = f0 ∧ s.g = 0 ∧ s.mat.v = 0 ∧ s.mat.q = 0 := by
    intro n; induction n with
    | zero => intro m0 f0 M hv hq; exact ⟨by simp [mDivstep2N], rfl, rfl, hv, hq⟩
    | succ j ih =>
      intro m0 f0 M hv hq
      have hrec := ih (m0 - 1) f0 ⟨2 * M.u, 2 * M.v, M.q, M.r⟩ (by dsimp; omega) hq
      simp only [mDivstep2N, mDivstep2Step,
        show ((0 : Int) % 2 ≠ 0) = False by decide, and_false, ↓reduceIte, Int.zero_ediv]
      exact ⟨by rw [hrec.1]; omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
  exact hgen k m f SwarMat.id rfl rfl

private theorem limbsSigned_replicate_zero (n : Nat) :
    limbsSigned (List.replicate n 0#32) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [limbsSigned]
    | succ k' =>
      change limbsSigned (0#32 :: 0#32 :: List.replicate k' 0#32) = 0
      simp only [limbsSigned, show (0#32 : BitVec 32).toNat = 0 from rfl, Int.natCast_zero,
        Int.zero_add]
      change 2 ^ 32 * limbsSigned (List.replicate (k' + 1) 0#32) = 0
      rw [ih]; simp

private theorem limbsSigned_eq_zero_imp_replicate :
    ∀ (xs : List (BitVec 32)), limbsSigned xs = 0 → xs = List.replicate xs.length 0#32
  | [], _ => rfl
  | [x], h => by
    simp only [limbsSigned, List.length_singleton, List.replicate] at h ⊢
    exact congrArg (· :: []) (BitVec.eq_of_toInt_eq h)
  | x :: y :: rest, h => by
    simp only [limbsSigned] at h
    have hx := x.isLt
    have hx0 : x = 0#32 := BitVec.eq_of_toNat_eq (by
      have h0 : (0#32 : BitVec 32).toNat = 0 := rfl; rw [h0]; omega)
    have hrest0 : limbsSigned (y :: rest) = 0 := by
      have hx0' : x.toNat = 0 := by rw [hx0]; rfl
      omega
    have hrec := limbsSigned_eq_zero_imp_replicate (y :: rest) hrest0
    rw [hx0]; exact congrArg (0#32 :: ·) hrec

private theorem sgNu_mono_le (k : Nat) (hk : k < 19) :
    sgNu k + 1 ≤ (if k = 0 then 9 else sgNu (k - 1) + 1) := by
  have : ∀ j : Nat, j < 19 → sgNu j + 1 ≤ (if j = 0 then 9 else sgNu (j - 1) + 1) := by
    intro j hj
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => decide
    | n + 19 => omega
  exact this k hk

private theorem sgNu_ge1 (k : Nat) : 1 ≤ sgNu k := by
  unfold sgNu; split <;> omega

private theorem bv32_zero_of_limbs32Val_zero {xs : List (BitVec 32)}
    (hlen : xs.length = 8) (hz : limbs32Val xs = 0) : xs = List.replicate 8 0#32 := by
  rcases xs with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | ⟨z3, _ | ⟨z4, _ | ⟨z5, _ | ⟨z6, _ | ⟨z7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hlen; done)
  simp only [limbs32Val] at hz
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  have hz0 : z0 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  have hz1 : z1 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  have hz2 : z2 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  have hz3 : z3 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  have hz4 : z4 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  have hz5 : z5 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  have hz6 : z6 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  have hz7 : z7 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  subst hz0; subst hz1; subst hz2; subst hz3; subst hz4; subst hz5; subst hz6; subst hz7; rfl

/-- When `z2fr = [0..0]`, every SafeGCD round keeps `d ≡ 0 (mod p25519)` and `g = [0..0]`. -/
private theorem sg4Run_zero_case {z2fr : List (BitVec 32)} (hzLen : z2fr.length = 8)
    (hz0 : limbs32Val z2fr = 0) :
    ∀ r ≤ 19,
      let st := sg4Run z2fr r
      st.m = BitVec.ofInt 32 (-(1 + 30 * (r : Int))) ∧
      st.f.length = (if r = 0 then 9 else sgNu (r - 1) + 1) ∧
      st.g = List.replicate (if r = 0 then 9 else sgNu (r - 1) + 1) 0#32 ∧
      st.d.length = 8 ∧ sgDeBound (limbs32Val st.d) ∧ limbs32Val st.d % p25519 = 0 ∧
      st.e.length = 8 ∧ sgDeBound (limbs32Val st.e) := by
  have hzEq : z2fr = List.replicate 8 0#32 := bv32_zero_of_limbs32Val_zero hzLen hz0
  intro r
  induction r with
  | zero =>
    intro _
    simp only [sg4Run, sg4Init, hzEq, List.replicate, ↓reduceIte]
    exact ⟨by decide, by decide, rfl, rfl, zero8_sgDeBound,
      by rw [limbs32Val_zero8]; exact Nat.zero_mod _, rfl, e0Words_sgDeBound⟩
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hm, hfL, hgEq, hdL, hdB, hdMod, heL, heB⟩
    let st := sg4Run z2fr k
    have hnuLe : sgNu k + 1 ≤ (if k = 0 then 9 else sgNu (k - 1) + 1) := sgNu_mono_le k (by omega)
    have hnuGe : 2 ≤ sgNu k + 1 := by have := sgNu_ge1 k; omega
    have hg0 : st.g.getD 0 0#32 = 0#32 := by
      rw [hgEq]
      cases hn : (if k = 0 then 9 else sgNu (k - 1) + 1) with
      | zero => omega
      | succ _ => rfl
    have hdiv := divstepsN_bv32_sound 3 (by decide) (by decide)
      (-(1 + 30 * (k : Int))) ((st.f.getD 0 0#32).toNat : Int) 0
      (by omega) (by omega) (st.f.getD 0 0#32) 0#32 rfl (by simp)
    have hzg := mDivstep2N_zero_g 30 (-(1 + 30 * (k : Int))) ((st.f.getD 0 0#32).toNat : Int)
    rcases hdn : divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) with
      ⟨m', u, v, q, rr⟩
    rw [hm, hg0] at hdn
    rw [hdn] at hdiv
    dsimp only at hdiv hzg
    rcases hdiv with ⟨hm', hu', hv', hq', hr', huI, hvI, hqI, hrI, huvB, hqrB⟩
    unfold SwarMat.l1Row1 at huvB
    unfold SwarMat.l1Row2 at hqrB
    rw [← huI, ← hvI] at huvB
    rw [← hqI, ← hrI] at hqrB
    have hv0 : v = 0#32 := by rw [hv', hzg.2.2.2.1]; rfl
    have hq0 : q = 0#32 := by rw [hq', hzg.2.2.2.2]; rfl
    have hde_d := sgUpdateDeBv_exact u v st.d st.e hdL heL hdB heB (by omega)
    have hde_e := sgUpdateDeBv_exact q rr st.d st.e hdL heL hdB heB (by omega)
    have hdMod' : limbs32Val (sgUpdateDeBv u v st.d st.e) % p25519 = 0 := by
      have hv0I : v.toInt = 0 := by rw [hv0]; rfl
      have hdm : ((limbs32Val (sgUpdateDeBv u v st.d st.e) : Int) % (p25519 : Int)) = 0 := by
        have h1 : ((limbs32Val (sgUpdateDeBv u v st.d st.e) : Int) % (p25519 : Int)) =
            (u.toInt * (limbs32Val st.d : Int) + v.toInt *
              (limbs32Val st.e : Int)) % (p25519 : Int) :=
          hde_d.2.2.2
        have hdm0 : (limbs32Val st.d : Int) % (p25519 : Int) = 0 := by
          rw [← Int.natCast_emod, hdMod]; rfl
        rw [h1, hv0I, Int.zero_mul, Int.add_zero, Int.mul_emod, hdm0, Int.mul_zero, Int.zero_emod]
      exact_mod_cast hdm
    have hgtake : st.g.take (sgNu k + 1) = List.replicate (sgNu k + 1) 0#32 := by
      rw [hgEq, List.take_replicate, Nat.min_eq_left hnuLe]
    have hftakeLen : (st.f.take (sgNu k + 1)).length = sgNu k + 1 := by
      rw [List.length_take, hfL, Nat.min_eq_left hnuLe]
    have hgtakeLen : (st.g.take (sgNu k + 1)).length = sgNu k + 1 := by
      rw [hgtake, List.length_replicate]
    have hpowPos : (0 : Int) < 2 ^ (32 * (min (sgNu k + 1) st.f.length - 1) + 31) :=
      Int.pow_pos (by decide)
    have hq0I : q.toInt = 0 := by rw [hq0]; rfl
    have hfg_g := sgUpdateFg_exact q rr (st.f.take (sgNu k + 1)) (st.g.take (sgNu k + 1))
      (hftakeLen.trans hgtakeLen.symm) (by omega) (by omega)
      (by rw [hq0I, hgtake, limbsSigned_replicate_zero]; simp)
      (by rw [hq0I, hgtake, limbsSigned_replicate_zero]; simp; omega)
      (by rw [hq0I, hgtake, limbsSigned_replicate_zero]; simp; omega)
    have hgNext : sgUpdateFg q rr (st.f.take (sgNu k + 1)) (st.g.take (sgNu k + 1)) =
        List.replicate (sgNu k + 1) 0#32 := by
      have h0 : limbsSigned (sgUpdateFg q rr (st.f.take (sgNu k + 1)) (st.g.take (sgNu k + 1))) =
        0 := by
        rw [hfg_g.2, hq0I, hgtake, limbsSigned_replicate_zero]; simp
      have hrep := limbsSigned_eq_zero_imp_replicate _ h0
      rwa [hfg_g.1, hftakeLen] at hrep
    have hfNextLen : (sgUpdateFg u v (st.f.take (sgNu k + 1)) (st.g.take (sgNu k + 1))).length =
        sgNu k + 1 := by
      have hlen_fn : ∀ (u' v' : BitVec 32) (f' g' : List (BitVec 32)),
          f'.length = g'.length → 2 ≤ f'.length → (sgUpdateFg u' v' f' g').length = f'.length := by
        intro u' v' f' g' hl h2
        rcases f' with _ | ⟨f0', fs'⟩; · simp at h2
        rcases g' with _ | ⟨g0', gs'⟩; · simp at hl
        have hfl : ∀ (a b : List (BitVec 32)) (p c : BitVec 32),
            a.length = b.length → 1 ≤ a.length → (sgFgLoop u' v' a b p c).length = a.length +
              1 := by
          intro a; induction a with
          | nil => intro _ _ _ _ h1; simp at h1
          | cons ah at' iha =>
            intro b p c hab _
            cases b with
            | nil => simp at hab
            | cons bh bt' =>
              cases at' with
              | nil => cases bt' with | nil => rfl | cons _ _ => simp at hab
              | cons ah2 at2 =>
                cases bt' with
                | nil => simp at hab
                | cons bh2 bt2 =>
                  simp only [sgFgLoop, List.length_cons]
                  rw [iha (bh2 :: bt2) _ _ (by simpa using hab) (by simp)]
                  simp only [List.length_cons]
        unfold sgUpdateFg; dsimp only
        rw [hfl fs' gs' _ _ (by simpa using hl) (by simp at h2; omega)]
        simp
      rw [hlen_fn u v _ _ (hftakeLen.trans hgtakeLen.symm) (by omega), hftakeLen]
    simp only [sg4Run, sg4Step, st, hm, hg0, hdn, Nat.add_sub_cancel,
      show ¬(k + 1 = 0) by omega, ↓reduceIte]
    refine ⟨?_, hfNextLen, hgNext, hde_d.1, hde_d.2.2.1, hdMod', hde_e.1, hde_e.2.2.1⟩
    rw [hm', hzg.1]; congr 1; omega

private theorem sg4Final_zero_case {z2fr : List (BitVec 32)} (hzLen : z2fr.length = 8)
    (hz0 : limbs32Val z2fr = 0) :
    (sg4Final z2fr).2.length = 8 ∧ limbs32Val (sg4Final z2fr).2 % p25519 = 0 := by
  have h19 := sg4Run_zero_case hzLen hz0 19 (Nat.le_refl 19)
  rcases h19 with ⟨hm, hfL, hgEq, hdL, hdB, hdMod, heL, heB⟩
  let st := sg4Run z2fr 19
  have hg0 : st.g.getD 0 0#32 = 0#32 := by rw [hgEq]; rfl
  have hdiv := divstepsN_bv32_sound 2 (by decide) (by decide)
    (-(1 + 30 * ((19 : Nat) : Int))) ((st.f.getD 0 0#32).toNat : Int) 0
    (by omega) (by omega) (st.f.getD 0 0#32) 0#32 rfl (by simp)
  have hzg := mDivstep2N_zero_g 20 (-(1 + 30 * ((19 : Nat) : Int))) ((st.f.getD 0 0#32).toNat : Int)
  rcases hdn : divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) with
    ⟨m', u, v, q, rr⟩
  rw [hm, hg0] at hdn
  rw [hdn] at hdiv
  dsimp only at hdiv hzg
  rcases hdiv with ⟨_, _, hv', _, _, huI, hvI, _, _, huvB, _⟩
  unfold SwarMat.l1Row1 at huvB
  rw [← huI, ← hvI] at huvB
  have hv0 : v = 0#32 := by rw [hv', hzg.2.2.2.1]; rfl
  have hde_d := sgUpdateDeBv_exact u v st.d st.e hdL heL hdB heB (by omega)
  simp only [sg4Final, st, hm, hg0, hdn]
  refine ⟨hde_d.1, ?_⟩
  have hv0I : v.toInt = 0 := by rw [hv0]; rfl
  have hdm : ((limbs32Val (sgUpdateDeBv u v st.d st.e) : Int) % (p25519 : Int)) = 0 := by
    have h1 : ((limbs32Val (sgUpdateDeBv u v st.d st.e) : Int) % (p25519 : Int)) =
        (u.toInt * (limbs32Val st.d : Int) + v.toInt * (limbs32Val st.e : Int)) % (p25519 : Int) :=
      hde_d.2.2.2
    have hdm0 : (limbs32Val st.d : Int) % (p25519 : Int) = 0 := by
      rw [← Int.natCast_emod, hdMod]; rfl
    rw [h1, hv0I, Int.zero_mul, Int.add_zero, Int.mul_emod, hdm0, Int.mul_zero, Int.zero_emod]
  exact_mod_cast hdm

/-! ## 8. Main Non-Zero SafeGCD Proof & Unconditional RFC 7748 Equivalence -/

private theorem limbsSigned_head_mod (xs : List (BitVec 32)) (h2 : 2 ≤ xs.length) (n : Nat)
    (hn : n ≤ 32) :
    ((xs.getD 0 0#32).toNat : Int) % (2 ^ n : Int) = limbsSigned xs % (2 ^ n : Int) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩ <;> (try simp at h2; done)
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, limbsSigned]
  have hdvd : (2 ^ n : Int) ∣ (2 ^ 32 : Int) := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hn)
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Int.mul_assoc, Int.add_mul_emod_self_left]

/-- Exact invariant of `sg4Run z2fr r` for `0 < limbs32Val z2fr < p25519` across rounds `r = 0..19`.
    -/
private theorem sg4Run_nonzero {z2fr : List (BitVec 32)} (hzLen : z2fr.length = 8)
    (hzLt : limbs32Val z2fr < p25519) (hzNe : limbs32Val z2fr ≠ 0) :
    ∀ r ≤ 19, ∀ dk fk gk mk,
      divstep2Iter (30 * r) 1 (p25519 : Int) (limbs32Val z2fr : Int) = (dk, fk, gk, mk) →
      let st := sg4Run z2fr r
      (∃ m_r : Int, -(2 * m_r + 1) = dk ∧ st.m = BitVec.ofInt 32 m_r) ∧
      st.f.length = (if r = 0 then 9 else sgNu (r - 1) + 1) ∧
      st.g.length = (if r = 0 then 9 else sgNu (r - 1) + 1) ∧
      limbsSigned st.f = fk ∧ limbsSigned st.g = gk ∧
      st.d.length = 8 ∧ st.e.length = 8 ∧
      sgDeBound (limbs32Val st.d) ∧ sgDeBound (limbs32Val st.e) ∧
      ((limbs32Val st.d : Int) * (2 ^ 590 : Int)) % (p25519 : Int) = mk.v % (p25519 : Int) ∧
      ((limbs32Val st.e : Int) * (2 ^ 590 : Int)) % (p25519 : Int) = mk.r % (p25519 : Int) := by
  have hzMod : limbs32Val z2fr % p25519 = limbs32Val z2fr := Nat.mod_eq_of_lt hzLt
  have hzModNe : limbs32Val z2fr % p25519 ≠ 0 := by rw [hzMod]; exact hzNe
  have hpowCast : ∀ n : Nat, ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := fun n => by
    rw [Int.natCast_pow]; rfl
  intro r
  induction r with
  | zero =>
    intro _ dk fk gk mk hit0
    simp only [divstep2Iter, Prod.mk.injEq] at hit0
    rcases hit0 with ⟨rfl, rfl, rfl, rfl⟩
    simp only [sg4Run, sg4Init, DivstepMat.id, ↓reduceIte,
      List.length_append, List.length_singleton, hzLen, zero8_val, Int.natCast_zero, Int.zero_mul,
      Int.zero_emod]
    have hfl : p25519Limbs.length = 8 := rfl
    have hfs : limbsSigned (p25519Limbs ++ [0#32]) = (p25519 : Int) := by
      rw [limbsSigned_append_zero, p25519Limbs_val]
    have hgs : limbsSigned (z2fr ++ [0#32]) = (limbs32Val z2fr : Int) :=
      limbsSigned_append_zero z2fr
    have he590 : ((limbs32Val e0Words : Int) * (2 ^ 590 : Int)) % (p25519 : Int) =
        (1 : Int) % (p25519 : Int) := by
      have hp1 : 1 < p25519 := p25519_gt1
      have h1m : (1 : Int) % (p25519 : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      have h1 : (((limbs32Val e0Words * 2 ^ 590) % p25519 : Nat) : Int) = (1 : Int) :=
        congrArg Int.ofNat e0Words_inv_590
      rw [Int.natCast_emod, Int.natCast_mul, hpowCast 590] at h1
      rw [h1m]; exact h1
    exact ⟨⟨-1, by omega, by decide⟩, by simp [hfl], trivial, hfs, hgs, rfl, e0Words_len,
      zero8_sgDeBound, e0Words_sgDeBound, trivial, he590⟩
  | succ k ih =>
    intro hk dNext fNext gNext mNext hitNext
    let st := sg4Run z2fr k
    rcases hitk : divstep2Iter (30 * k) 1 (p25519 : Int) (limbs32Val z2fr : Int) with
      ⟨dk, fk, gk, mk⟩
    rcases ih (by omega) dk fk gk mk hitk with
      ⟨⟨m_k, hmkD, hm⟩, hfL, hgL, hfs, hgs, hdL, heL, hdB, heB, hdMod, heMod⟩
    change st.f.length = _ at hfL
    change st.g.length = _ at hgL
    have hnuLe : sgNu k + 1 ≤ (if k = 0 then 9 else sgNu (k - 1) + 1) := sgNu_mono_le k (by omega)
    have hnuGe : 2 ≤ sgNu k + 1 := by have := sgNu_ge1 k; omega
    have hdkB := divstep2Iter_d_bound (30 * k) 1 (p25519 : Int) (limbs32Val z2fr : Int)
    rw [hitk] at hdkB
    have hinvk :=
      divstep2_iter_invariant (30 * k) 1 (p25519 : Int) (limbs32Val z2fr : Int) p25519_odd
    rw [hitk] at hinvk
    have hfgB0 := divstep2Iter_sgNu_bound k (by omega) (limbs32Val z2fr) hzModNe (30 * k)
      (by simp [sgRoundSteps, show k ≤ 19 by omega])
    rw [hzMod, hitk] at hfgB0
    have hstep30 : ∀ n30 : Nat, n30 = 30 →
        let st' := sg4Run z2fr (k + 1)
        (∃ m_r : Int, -(2 * m_r + 1) = dNext ∧ st'.m = BitVec.ofInt 32 m_r) ∧
        st'.f.length = (if k + 1 = 0 then 9 else sgNu (k + 1 - 1) + 1) ∧
        st'.g.length = (if k + 1 = 0 then 9 else sgNu (k + 1 - 1) + 1) ∧
        limbsSigned st'.f = fNext ∧ limbsSigned st'.g = gNext ∧
        st'.d.length = 8 ∧ st'.e.length = 8 ∧
        sgDeBound (limbs32Val st'.d) ∧ sgDeBound (limbs32Val st'.e) ∧
        ((limbs32Val st'.d : Int) * (2 ^ 590 : Int)) % (p25519 : Int) = mNext.v % (p25519 : Int) ∧
        ((limbs32Val st'.e : Int) * (2 ^ 590 : Int)) % (p25519 : Int) =
          mNext.r % (p25519 : Int) := by
      intro n30 hn30
      have hadd := divstep2Iter_add (30 * k) n30 1 (p25519 : Int) (limbs32Val z2fr : Int)
      rw [hitk] at hadd; dsimp only at hadd
      rcases hit30 : divstep2Iter n30 dk fk gk with ⟨d1, f1, g1, m30⟩
      rw [hit30] at hadd; dsimp only at hadd
      have hfgB1 :
          (-(2 : Int) ^ (32 * sgNu k + 31) < f1 ∧ f1 < (2 : Int) ^ (32 * sgNu k + 31)) ∧
          (-(2 : Int) ^ (32 * sgNu k + 31) < g1 ∧ g1 < (2 : Int) ^ (32 * sgNu k + 31)) := by
        have hb := divstep2Iter_sgNu_bound k (by omega) (limbs32Val z2fr) hzModNe (30 * k + n30)
          (by simp only [sgRoundSteps, show k ≤ 19 by omega, ↓reduceIte]; omega)
        rw [hzMod, hadd] at hb
        exact hb
      rw [show 30 * (k + 1) = 30 * k + n30 by omega, hadd] at hitNext
      simp only [Prod.mk.injEq] at hitNext
      rcases hitNext with ⟨hdEq, hfEq, hgEq, hmEq⟩
      rw [← hdEq, ← hfEq, ← hgEq, ← hmEq]
      have hinv30 := divstep2_iter_invariant n30 dk fk gk hinvk.1
      rw [hit30] at hinv30; dsimp only at hinv30
      dsimp only at hdkB hfgB0
      have h1a : (Int.natAbs 1 : Int) = 1 := rfl
      have hdiv := divstepsN_bv32_sound 3 (by decide) (by decide) m_k fk gk
        (by omega) (by omega) (st.f.getD 0 0#32) (st.g.getD 0 0#32)
        (by rw [← hfs]; exact limbsSigned_head_mod st.f (by omega) 30 (by decide))
        (by rw [← hgs]; exact limbsSigned_head_mod st.g (by omega) 30 (by decide))
      have hequiv := mDivstep2N_equiv_byDivstep2N n30 ⟨m_k, fk, gk, SwarMat.id⟩
      simp only [DivstepState.toBY, hmkD] at hequiv
      have hby := byDivstep2N_eq_divstep2Iter n30 dk fk gk
      rw [hit30] at hby; dsimp only at hby
      rcases hdn : divstepsN_bv32 3 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) with
        ⟨m', u, v, q, rr⟩
      rw [hm] at hdn
      rw [hdn] at hdiv
      dsimp only at hdiv
      rcases hdiv with ⟨hm', hu', hv', hq', hr', huI, hvI, hqI, hrI, huvB, hqrB⟩
      unfold SwarMat.l1Row1 at huvB
      unfold SwarMat.l1Row2 at hqrB
      rw [← huI, ← hvI] at huvB
      rw [← hqI, ← hrI] at hqrB
      have h103 : 10 * 3 = n30 := by omega
      rw [h103] at hm' huI hvI hqI hrI
      have hm1D : -(2 * (mDivstep2N n30 ⟨m_k, fk, gk, SwarMat.id⟩).m + 1) = d1 := by
        have := congrArg DivstepState.m hequiv; exact this.symm.trans hby.1
      have hmatEq : (mDivstep2N n30 ⟨m_k, fk, gk, SwarMat.id⟩).mat =
          (byDivstep2N n30 ⟨dk, fk, gk, SwarMat.id⟩).mat := (congrArg DivstepState.mat hequiv).symm
      have huE : u.toInt = m30.u := huI.trans (by rw [hmatEq]; exact hby.2.2.2.1)
      have hvE : v.toInt = m30.v := hvI.trans (by rw [hmatEq]; exact hby.2.2.2.2.1)
      have hqE : q.toInt = m30.q := hqI.trans (by rw [hmatEq]; exact hby.2.2.2.2.2.1)
      have hrE : rr.toInt = m30.r := hrI.trans (by rw [hmatEq]; exact hby.2.2.2.2.2.2)
      have hftakeLen : (st.f.take (sgNu k + 1)).length = sgNu k + 1 := by
        rw [List.length_take, hfL, Nat.min_eq_left hnuLe]
      have hgtakeLen : (st.g.take (sgNu k + 1)).length = sgNu k + 1 := by
        rw [List.length_take, hgL, Nat.min_eq_left hnuLe]
      have hftakeS : limbsSigned (st.f.take (sgNu k + 1)) = fk := by
        rw [← hfs]
        exact limbsSigned_take_of_bounds (by omega) (by omega)
          (by rw [hfs, Nat.add_sub_cancel]; exact Int.le_of_lt hfgB0.1.1)
          (by rw [hfs, Nat.add_sub_cancel]; exact hfgB0.1.2)
      have hgtakeS : limbsSigned (st.g.take (sgNu k + 1)) = gk := by
        rw [← hgs]
        exact limbsSigned_take_of_bounds (by omega) (by omega)
          (by rw [hgs, Nat.add_sub_cancel]; exact Int.le_of_lt hfgB0.2.1)
          (by rw [hgs, Nat.add_sub_cancel]; exact hfgB0.2.2)
      have happ := hinv30.2.2
      simp only [DivstepMat.apply, Prod.mk.injEq] at happ
      have hf1_eq : u.toInt * limbsSigned (st.f.take (sgNu k + 1)) +
          v.toInt * limbsSigned (st.g.take (sgNu k + 1)) = 2 ^ 30 * f1 := by
        rw [huE, hvE, hftakeS, hgtakeS, ← hn30]; exact happ.1
      have hg1_eq : q.toInt * limbsSigned (st.f.take (sgNu k + 1)) +
          rr.toInt * limbsSigned (st.g.take (sgNu k + 1)) = 2 ^ 30 * g1 := by
        rw [hqE, hrE, hftakeS, hgtakeS, ← hn30]; exact happ.2
      have hdiv_f : (u.toInt * limbsSigned (st.f.take (sgNu k + 1)) +
          v.toInt * limbsSigned (st.g.take (sgNu k + 1))) / (2 ^ 30 : Int) = f1 := by
        rw [hf1_eq]; exact Int.mul_ediv_cancel_left f1 (by decide)
      have hdiv_g : (q.toInt * limbsSigned (st.f.take (sgNu k + 1)) +
          rr.toInt * limbsSigned (st.g.take (sgNu k + 1))) / (2 ^ 30 : Int) = g1 := by
        rw [hg1_eq]; exact Int.mul_ediv_cancel_left g1 (by decide)
      have hfg_f := sgUpdateFg_exact u v (st.f.take (sgNu k + 1)) (st.g.take (sgNu k + 1))
        (hftakeLen.trans hgtakeLen.symm) (by omega) (by omega)
        ⟨f1, hf1_eq⟩ (by rw [hdiv_f, hftakeLen, Nat.add_sub_cancel]; omega)
        (by rw [hdiv_f, hftakeLen, Nat.add_sub_cancel]; omega)
      have hfg_g := sgUpdateFg_exact q rr (st.f.take (sgNu k + 1)) (st.g.take (sgNu k + 1))
        (hftakeLen.trans hgtakeLen.symm) (by omega) (by omega)
        ⟨g1, hg1_eq⟩ (by rw [hdiv_g, hftakeLen, Nat.add_sub_cancel]; omega)
        (by rw [hdiv_g, hftakeLen, Nat.add_sub_cancel]; omega)
      have hde_d := sgUpdateDeBv_exact u v st.d st.e hdL heL hdB heB (by omega)
      have hde_e := sgUpdateDeBv_exact q rr st.d st.e hdL heL hdB heB (by omega)
      have hde_dM := hde_d.2.2.2; rw [← p25519_eq_ed] at hde_dM
      have hde_eM := hde_e.2.2.2; rw [← p25519_eq_ed] at hde_eM
      have hdMod' : ((limbs32Val (sgUpdateDeBv u v st.d st.e) : Int) *
        (2 ^ 590 : Int)) % (p25519 : Int) =
          (m30.mul mk).v % (p25519 : Int) := by
        rw [Int.mul_emod, hde_dM, ← Int.mul_emod, Int.add_mul, Int.mul_assoc, Int.mul_assoc,
          Int.add_emod, Int.mul_emod u.toInt, hdMod, ← Int.mul_emod u.toInt,
          Int.mul_emod v.toInt, heMod, ← Int.mul_emod v.toInt, ← Int.add_emod, huE, hvE]
        rfl
      have heMod' : ((limbs32Val (sgUpdateDeBv q rr st.d st.e) : Int) *
        (2 ^ 590 : Int)) % (p25519 : Int) =
          (m30.mul mk).r % (p25519 : Int) := by
        rw [Int.mul_emod, hde_eM, ← Int.mul_emod, Int.add_mul, Int.mul_assoc, Int.mul_assoc,
          Int.add_emod, Int.mul_emod q.toInt, hdMod, ← Int.mul_emod q.toInt,
          Int.mul_emod rr.toInt, heMod, ← Int.mul_emod rr.toInt, ← Int.add_emod, hqE, hrE]
        rfl
      dsimp only [sg4Run, sg4Step]
      rw [hm, hdn]
      dsimp only
      simp only [Nat.add_sub_cancel, show ¬(k + 1 = 0) by omega, ↓reduceIte]
      exact ⟨⟨(mDivstep2N n30 ⟨m_k, fk, gk, SwarMat.id⟩).m, hm1D, hm'⟩,
        by rw [hfg_f.1, hftakeLen], by rw [hfg_g.1, hftakeLen],
        by rw [hfg_f.2, hdiv_f], by rw [hfg_g.2, hdiv_g],
        hde_d.1, hde_e.1, hde_d.2.2.1, hde_e.2.2.1, hdMod', heMod'⟩
    exact hstep30 30 rfl

set_option exponentiation.threshold 600 in
/-- Unconditional SafeGCD inversion theorem (covers BOTH `z % p ≠ 0` and `z % p = 0`):
    `(condNeg8 (feFreeze8 dFinal) (fSign.sshiftRight 31))` has value congruent to
    `X25519.feInvChain (limbs32Val z2fr)` modulo `p25519`. -/
private theorem sg4Final_mod_feInvChain {z2fr : List (BitVec 32)}
    (hzLen : z2fr.length = 8) (hzLt : limbs32Val z2fr < p25519) :
    let (fSign, dFinal) := sg4Final z2fr
    let dInv := condNeg8 (feFreeze8 dFinal) (fSign.sshiftRight 31)
    dInv.length = 8 ∧
    limbs32Val dInv % p25519 = X25519.feInvChain (limbs32Val z2fr) % p25519 := by
  by_cases hz0 : limbs32Val z2fr = 0
  · have hd0 := sg4Final_zero_case hzLen hz0
    rcases hfin : sg4Final z2fr with ⟨fSign, dFinal⟩
    rw [hfin] at hd0; dsimp only at hd0
    have hfrz := feFreeze8_exact hd0.1
    have hfrzVal : limbs32Val (feFreeze8 dFinal) = 0 := by
      rw [hfrz.2, hd0.2]
    have hpPos : 0 < p25519 := X25519.p25519_pos
    have hneg := condNeg8_mod hfrz.1 (by rw [hfrzVal]; exact hpPos) fSign
    have hinv0 : X25519.feInvChain 0 = 0 := by
      have hsqrN : ∀ n, X25519.feSqrN 0 n = 0 := by
        intro n; induction n with
        | zero => exact Nat.zero_mod _
        | succ k ih => simp [X25519.feSqrN, X25519.feSqr, ih]
      simp [X25519.feInvChain, X25519.feSqr, X25519.feMul, hsqrN]
    dsimp only
    rw [hz0, hinv0]
    refine ⟨hneg.1, ?_⟩
    have hmod0 : ((limbs32Val (condNeg8 (feFreeze8 dFinal)
        (fSign.sshiftRight 31)) : Int) % (p25519 : Int)) = 0 := by
      rw [hneg.2, hfrzVal]; split <;> simp
    exact_mod_cast hmod0
  · have hstep19 : ∀ (r19 n20 : Nat), r19 = 19 → n20 = 20 →
        let (fSign, dFinal) := sg4Final z2fr
        let dInv := condNeg8 (feFreeze8 dFinal) (fSign.sshiftRight 31)
        dInv.length = 8 ∧
        limbs32Val dInv % p25519 = X25519.feInvChain (limbs32Val z2fr) % p25519 := by
      intro r19 n20 hr19 hn20
      let st := sg4Run z2fr r19
      rcases hit19 : divstep2Iter (30 * r19) 1 (p25519 : Int) (limbs32Val z2fr : Int) with
        ⟨d19, f19, g19, m19⟩
      rcases sg4Run_nonzero hzLen hzLt hz0 r19 (by omega) d19 f19 g19 m19 hit19 with
        ⟨⟨m_19, hm19D, hm⟩, hfL, hgL, hfs, hgs, hdL, heL, hdB, heB, hdMod, heMod⟩
      have hlen19 : (if r19 = 0 then 9 else sgNu (r19 - 1) + 1) = 3 := by subst hr19; decide
      rw [hlen19] at hfL hgL
      have hd19B := divstep2Iter_d_bound (30 * r19) 1 (p25519 : Int) (limbs32Val z2fr : Int)
      rw [hit19] at hd19B; dsimp only at hd19B
      have hinv19 :=
        divstep2_iter_invariant (30 * r19) 1 (p25519 : Int) (limbs32Val z2fr : Int) p25519_odd
      rw [hit19] at hinv19; dsimp only at hinv19
      have hadd := divstep2Iter_add (30 * r19) n20 1 (p25519 : Int) (limbs32Val z2fr : Int)
      rw [hit19] at hadd; dsimp only at hadd
      rcases hit20 : divstep2Iter n20 d19 f19 g19 with ⟨d590, f590, g590, m20⟩
      rw [hit20] at hadd; dsimp only at hadd
      have hinv20 := divstep2_iter_invariant n20 d19 f19 g19 hinv19.1
      rw [hit20] at hinv20; dsimp only at hinv20
      have hinv590 :=
        divstep2_iter_invariant (30 * r19 + n20) 1 (p25519 : Int) (limbs32Val z2fr : Int) p25519_odd
      rw [hadd] at hinv590; dsimp only at hinv590
      have hzMod : limbs32Val z2fr % p25519 = limbs32Val z2fr := Nat.mod_eq_of_lt hzLt
      have hzModNe : limbs32Val z2fr % p25519 ≠ 0 := by rw [hzMod]; exact hz0
      have hconv := safeGcd590Assumptions_proved.converges (limbs32Val z2fr) hzModNe
        d590 f590 g590 (m20.mul m19)
        (by dsimp only [safeGcdSteps590]; rw [hzMod, show (590 : Nat) = 30 * r19 +
          n20 by omega]; exact hadd)
      have h1a : (Int.natAbs 1 : Int) = 1 := rfl
      rw [h1a] at hd19B
      have hdiv := divstepsN_bv32_sound 2 (by decide) (by decide) m_19 f19 g19
        (by omega) (by omega) (st.f.getD 0 0#32) (st.g.getD 0 0#32)
        (by
          rw [← hfs]
          exact limbsSigned_head_mod st.f
            (by change (sg4Run z2fr r19).f.length ≥ 2; omega) 20 (by decide))
        (by
          rw [← hgs]
          exact limbsSigned_head_mod st.g
            (by change (sg4Run z2fr r19).g.length ≥ 2; omega) 20 (by decide))
      have hequiv := mDivstep2N_equiv_byDivstep2N n20 ⟨m_19, f19, g19, SwarMat.id⟩
      simp only [DivstepState.toBY, hm19D] at hequiv
      have hby := byDivstep2N_eq_divstep2Iter n20 d19 f19 g19
      rw [hit20] at hby
      rcases hdn : divstepsN_bv32 2 st.m (st.f.getD 0 0#32) (st.g.getD 0 0#32) with
        ⟨m', u, v, q, rr⟩
      rw [hm] at hdn
      rw [hdn] at hdiv
      dsimp only at hdiv hby
      rcases hdiv with ⟨_, hu', hv', _, _, huI, hvI, _, _, huvB, _⟩
      unfold SwarMat.l1Row1 at huvB
      rw [← huI, ← hvI] at huvB
      have hmatEq : (mDivstep2N n20 ⟨m_19, f19, g19, SwarMat.id⟩).mat =
          (byDivstep2N n20 ⟨d19, f19, g19, SwarMat.id⟩).mat :=
            (congrArg DivstepState.mat hequiv).symm
      have h102 : 10 * 2 = n20 := by omega
      rw [h102] at huI hvI
      have huE : u.toInt = m20.u := huI.trans (by rw [hmatEq]; exact hby.2.2.2.1)
      have hvE : v.toInt = m20.v := hvI.trans (by rw [hmatEq]; exact hby.2.2.2.2.1)
      have happ20 := hinv20.2.2
      simp only [DivstepMat.apply, Prod.mk.injEq] at happ20
      have hfS : u.toInt * limbsSigned st.f + v.toInt * limbsSigned st.g = 2 ^ 20 * f590 := by
        rw [huE, hvE, hfs, hgs, ← hn20]; exact happ20.1
      have hstTake : st.f.take 3 = st.f ∧ st.g.take 3 = st.g :=
        ⟨List.take_of_length_le (by rw [hfL]; exact Nat.le_refl 3),
         List.take_of_length_le (by rw [hgL]; exact Nat.le_refl 3)⟩
      have hdivF : (u.toInt * limbsSigned st.f + v.toInt * limbsSigned st.g) / (2 ^ 30 : Int) =
          if f590 = 1 then 0 else -1 := by
        rw [hfS]
        rcases hconv.1 with hf1 | hfm1
        · rw [hf1]; decide
        · rw [hfm1]; decide
      have huv30 : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30 := by
        have h2030 : 2 ^ (10 * 2) ≤ 2 ^ 30 := by decide
        omega
      have hfg := sgUpdateFg_ediv u v st.f st.g (hfL.trans hgL.symm) (by rw [hfL]; decide) huv30
        (by rw [hdivF, hfL]; split <;> decide) (by rw [hdivF, hfL]; split <;> decide)
      have hfSign : ((sgUpdateFg u v st.f st.g).getD 2 0#32).toInt < 0 ↔ f590 = -1 := by
        have hlen3 : (sgUpdateFg u v st.f st.g).length = 3 := by rw [hfg.1, hfL]
        have hsVal : limbsSigned (sgUpdateFg u v st.f st.g) = if f590 = 1 then 0 else -1 := by
          rw [hfg.2, hdivF]
        rcases hL : sgUpdateFg u v st.f st.g with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;>
          (try rw [hL] at hlen3; simp at hlen3; done)
        rw [hL] at hsVal
        simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          limbsSigned] at hsVal ⊢
        have h0 := w0.isLt; have h1 := w1.isLt
        rcases hconv.1 with hf1 | hfm1
        · rw [hf1] at hsVal ⊢
          simp only [↓reduceIte] at hsVal
          have hw2 : w2.toInt = 0 := by omega
          omega
        · rw [hfm1] at hsVal ⊢
          simp only [show ¬((-1 : Int) = 1) by decide, ↓reduceIte] at hsVal
          have hw2 : w2.toInt = -1 := by omega
          omega
      have hde_d := sgUpdateDeBv_exact u v st.d st.e hdL heL hdB heB huv30
      have hde_dM := hde_d.2.2.2; rw [← p25519_eq_ed] at hde_dM
      have hd590Mod : ((limbs32Val (sgUpdateDeBv u v st.d st.e) : Int) * (2 ^ 590 : Int)) %
          (p25519 : Int) = (m20.mul m19).v % (p25519 : Int) := by
        rw [Int.mul_emod, hde_dM, ← Int.mul_emod, Int.add_mul, Int.mul_assoc, Int.mul_assoc,
          Int.add_emod, Int.mul_emod u.toInt, hdMod, ← Int.mul_emod u.toInt,
          Int.mul_emod v.toInt, heMod, ← Int.mul_emod v.toInt, ← Int.add_emod, huE, hvE]
        rfl
      have hfrz := feFreeze8_exact hde_d.1
      have hneg := condNeg8_mod hfrz.1 (by rw [hfrz.2]; exact Nat.mod_lt _ X25519.p25519_pos)
        ((sgUpdateFg u v st.f st.g).getD 2 0#32)
      have happ590 := hinv590.2.2
      simp only [DivstepMat.apply, Prod.mk.injEq] at happ590
      have hmvz : ((m20.mul m19).v * (limbs32Val z2fr : Int)) % (p25519 : Int) =
          ((2 ^ 590 : Int) * f590) % (p25519 : Int) := by
        have h1 := congrArg (· % (p25519 : Int)) happ590.1
        rw [Int.add_comm, Int.mul_comm (m20.mul m19).u (p25519 : Int),
          Int.add_mul_emod_self_left, show 30 * r19 + n20 = 590 by omega] at h1
        exact h1
      have hdInvZ : ((limbs32Val (condNeg8 (feFreeze8 (sgUpdateDeBv u v st.d st.e))
          (((sgUpdateFg u v st.f st.g).getD 2 0#32).sshiftRight 31)) : Int) *
          (limbs32Val z2fr : Int) * (2 ^ 590 : Int)) % (p25519 : Int) =
          (2 ^ 590 : Int) % (p25519 : Int) := by
        have hfrzI : (limbs32Val (feFreeze8 (sgUpdateDeBv u v st.d st.e)) : Int) % (p25519 : Int) =
            (limbs32Val (sgUpdateDeBv u v st.d st.e) : Int) % (p25519 : Int) := by
          rw [← Int.natCast_emod, hfrz.2, Nat.mod_mod, Int.natCast_emod]
        have himodL : ∀ a b m : Int, (a * b) % m = ((a % m) * b) % m := fun a b m => by
          rw [Int.mul_emod (a % m), Int.emod_emod, ← Int.mul_emod]
        have himodL3 : ∀ a b c m : Int, (a * b * c) % m = ((a % m) * b * c) % m := fun a b c m => by
          rw [himodL (a * b) c m, himodL a b m, ← himodL ((a % m) * b) c m]
        have hpos : ((limbs32Val (feFreeze8 (sgUpdateDeBv u v st.d st.e)) : Int) *
            (limbs32Val z2fr : Int) * (2 ^ 590 : Int)) % (p25519 : Int) =
            ((2 ^ 590 : Int) * f590) % (p25519 : Int) := by
          calc ((limbs32Val (feFreeze8 (sgUpdateDeBv u v st.d st.e)) : Int) *
                (limbs32Val z2fr : Int) * (2 ^ 590 : Int)) % (p25519 : Int)
              = (((limbs32Val (feFreeze8 (sgUpdateDeBv u v st.d st.e)) : Int) * (2 ^ 590 : Int)) *
                  (limbs32Val z2fr : Int)) % (p25519 : Int) := by
                  rw [Int.mul_right_comm]
            _ = (((limbs32Val (feFreeze8 (sgUpdateDeBv u v st.d st.e)) : Int) * (2 ^ 590 : Int)) %
                  (p25519 : Int) * (limbs32Val z2fr : Int)) % (p25519 : Int) := himodL _ _ _
            _ = (((limbs32Val (feFreeze8 (sgUpdateDeBv u v st.d st.e)) : Int) % (p25519 : Int) *
                  (2 ^ 590 : Int)) % (p25519 : Int) *
                    (limbs32Val z2fr : Int)) % (p25519 : Int) := by
                  rw [himodL (limbs32Val (feFreeze8 _) : Int)]
            _ = (((limbs32Val (sgUpdateDeBv u v st.d st.e) : Int) *
              (2 ^ 590 : Int)) % (p25519 : Int) *
                  (limbs32Val z2fr : Int)) % (p25519 : Int) := by
                  rw [hfrzI, ← himodL (limbs32Val (sgUpdateDeBv u v st.d st.e) : Int)]
            _ = (((m20.mul m19).v % (p25519 : Int)) *
              (limbs32Val z2fr : Int)) % (p25519 : Int) := by
                  rw [hd590Mod]
            _ = ((m20.mul m19).v * (limbs32Val z2fr : Int)) % (p25519 : Int) := (himodL _ _ _).symm
            _ = ((2 ^ 590 : Int) * f590) % (p25519 : Int) := hmvz
        rw [himodL3, hneg.2]
        by_cases hlt : ((sgUpdateFg u v st.f st.g).getD 2 0#32).toInt < 0
        · have hfm1 : f590 = -1 := hfSign.mp hlt
          simp only [hlt, ↓reduceIte]
          rw [← himodL3]
          have hsub : (p25519 : Int) ∣
              ((limbs32Val (feFreeze8 (sgUpdateDeBv u v st.d st.e)) : Int) *
                (limbs32Val z2fr : Int) * (2 ^ 590 : Int)) - ((2 ^ 590 : Int) * f590) :=
            Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hpos, Int.sub_self, Int.zero_emod])
          rcases hsub with ⟨k, hk⟩
          have hk2 : (-(limbs32Val (feFreeze8 (sgUpdateDeBv u v st.d st.e)) : Int)) *
              (limbs32Val z2fr : Int) * (2 ^ 590 : Int) =
              (2 ^ 590 : Int) + (p25519 : Int) * (-k) := by rw [hfm1] at hk; grind
          rw [hk2, Int.add_mul_emod_self_left]
        · have hf1 : f590 = 1 := by
            rcases hconv.1 with h1 | hm1
            · exact h1
            · exact absurd (hfSign.mpr hm1) hlt
          simp only [hlt, ↓reduceIte]
          rw [← himodL3, hpos, hf1, Int.mul_one]
      have hferm := safeGcd590Assumptions_proved.fermat (limbs32Val z2fr) hzModNe
      have hdInvMod : limbs32Val (condNeg8 (feFreeze8 (sgUpdateDeBv u v st.d st.e))
          (((sgUpdateFg u v st.f st.g).getD 2 0#32).sshiftRight 31)) % p25519 =
          X25519.feInvChain (limbs32Val z2fr) % p25519 := by
        let x := limbs32Val (condNeg8 (feFreeze8 (sgUpdateDeBv u v st.d st.e))
          (((sgUpdateFg u v st.f st.g).getD 2 0#32).sshiftRight 31))
        let y := X25519.feInvChain (limbs32Val z2fr)
        have hmodL : ∀ a b m : Nat, (a * b) % m = ((a % m) * b) % m := fun a b m => by
          rw [Nat.mul_mod (a % m), Nat.mod_mod, ← Nat.mul_mod]
        have hmodR : ∀ a b m : Nat, (a * b) % m = (a * (b % m)) % m := fun a b m => by
          rw [Nat.mul_comm, hmodL, Nat.mul_comm]
        have hxz : (x * limbs32Val z2fr * 2 ^ 590) % p25519 = 2 ^ 590 % p25519 := by
          have hpowC : ∀ m : Nat, ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := fun m => by
            rw [Int.natCast_pow]; rfl
          have hI : (((x * limbs32Val z2fr * 2 ^ 590) % p25519 : Nat) : Int) =
              (((2 ^ 590 % p25519 : Nat) : Int)) := by
            rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, Int.natCast_mul, hpowC 590]
            exact hdInvZ
          exact Int.ofNat.inj hI
        have h1 : (x * limbs32Val z2fr) % p25519 = 1 := by
          calc (x * limbs32Val z2fr) % p25519
              = ((x * limbs32Val z2fr) * 1) % p25519 := by rw [Nat.mul_one]
            _ = ((x * limbs32Val z2fr) * ((limbs32Val e0Words * 2 ^ 590) % p25519)) % p25519 := by
                rw [e0Words_inv_590]
            _ = ((x * limbs32Val z2fr) * (limbs32Val e0Words * 2 ^ 590)) % p25519 :=
                (hmodR _ _ _).symm
            _ = ((x * limbs32Val z2fr * 2 ^ 590) * limbs32Val e0Words) % p25519 := by
                rw [Nat.mul_comm (limbs32Val e0Words) (2 ^ 590), ← Nat.mul_assoc]
            _ = (((x * limbs32Val z2fr * 2 ^ 590) % p25519) * limbs32Val e0Words) % p25519 :=
                hmodL _ _ _
            _ = ((2 ^ 590 % p25519) * limbs32Val e0Words) % p25519 := by rw [hxz]
            _ = (2 ^ 590 * limbs32Val e0Words) % p25519 := (hmodL _ _ _).symm
            _ = (limbs32Val e0Words * 2 ^ 590) % p25519 := by rw [Nat.mul_comm]
            _ = 1 := e0Words_inv_590
        calc x % p25519
            = (x * 1) % p25519 := by rw [Nat.mul_one]
          _ = (x * ((limbs32Val z2fr * y) % p25519)) % p25519 := by rw [hferm]
          _ = (x * (limbs32Val z2fr * y)) % p25519 := (hmodR _ _ _).symm
          _ = ((x * limbs32Val z2fr) * y) % p25519 := by rw [Nat.mul_assoc]
          _ = (((x * limbs32Val z2fr) % p25519) * y) % p25519 := hmodL _ _ _
          _ = y % p25519 := by rw [h1, Nat.one_mul]
      have hstEq : sg4Run z2fr 19 = st := by rw [← hr19]
      unfold sg4Final
      rw [hstEq]
      dsimp only
      rw [hm, hdn]
      dsimp only
      rw [hstTake.1, hstTake.2]
      exact ⟨hneg.1, hdInvMod⟩
    exact hstep19 19 20 rfl rfl

/-! ## 9. Byte/Word Bridge & Top-Level Unconditional Protocol Equivalence -/

private theorem bytesToWords32_length_aux (n : Nat) :
    ∀ bs : List UInt8, bs.length = 4 * n → (bytesToWords32 bs).length = n := by
  induction n with
  | zero => intro bs h; cases bs with | nil => rfl | cons _ _ => simp at h
  | succ k ih =>
    intro bs h
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩
    · simp at h
    · simp at h; omega
    · simp at h; omega
    · simp at h; omega
    · exact congrArg Nat.succ (ih rest (by simp at h; omega))

private theorem bv_append_toNat_eq_add {n m : Nat} (a : BitVec n) (b : BitVec m) :
    (a ++ b).toNat = a.toNat * 2 ^ m + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  have hb : b.toNat < 2 ^ m := b.isLt
  by_cases hi : i < m
  · have hpow : 2 ^ m = 2 ^ (m - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
    have heven : 2 ^ (m - i) % 2 = 0 := by
      have : m - i = (m - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos i),
      Nat.add_comm (a.toNat * _ * _), Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod, bne_self_eq_false, Bool.false_or,
      Nat.add_mod, Nat.mul_mod, heven, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  · have hge : m ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← Nat.pow_add]; congr 1; omega
    have hlt : b.toNat < 2 ^ i := by
      calc b.toNat < 2 ^ m := hb
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two,
      Nat.div_eq_of_lt hlt, Nat.zero_mod, bne_self_eq_false, Bool.or_false]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.two_pow_pos m),
      Nat.add_comm (a.toNat * 2 ^ m), Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem limbs32Val_bytesToWords32_aux (n : Nat) :
    ∀ bs : List UInt8, bs.length = 4 * n →
      limbs32Val (bytesToWords32 bs) = littleEndian bs := by
  induction n with
  | zero => intro bs h; cases bs with | nil => rfl | cons _ _ => simp at h
  | succ k ih =>
    intro bs h
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp at h
    · simp at h; omega
    · simp at h; omega
    · simp at h; omega
    · simp only [bytesToWords32, limbs32Val, littleEndian, leBytesToU32,
        bv_append_toNat_eq_add, UInt8.toNat_toBitVec]
      rw [ih rest (by simp at h; omega)]
      have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
      omega

private theorem decodeBytesAux_length4 (x n : Nat) : (decodeBytesAux x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [decodeBytesAux, ih]

private theorem littleEndian_decodeBytesAux4 (n x : Nat) (hx : x < 2 ^ (8 * n)) :
    littleEndian (decodeBytesAux x n) = x := by
  induction n generalizing x with
  | zero => simp [decodeBytesAux, littleEndian]; omega
  | succ k ih =>
    simp only [decodeBytesAux, littleEndian]
    have hlt : x / 256 < 2 ^ (8 * k) := by
      have : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
        rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
      omega
    rw [ih (x / 256) hlt]
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]; omega
    omega

private theorem limbs32Val_inj4 : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → limbs32Val xs = limbs32Val ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [limbs32Val] at heq
    have hx := x.isLt; have hy := y.isLt
    have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
    have htl : limbs32Val xs = limbs32Val ys := by omega
    rw [hxy, limbs32Val_inj4 (Nat.succ.inj hlen) htl]

public section

/-- **Unconditional 4-Core X25519 Word-Level Mathematical Equivalence:**
    For arbitrary 32-byte inputs `kBytes, uBytes`, the pure 4-core X25519 word protocol
    (`protocol4Out`) computes exact RFC 7748 output `bytesToWords32 (X25519.x25519Spec kBytes
    uBytes)`
    with **ZERO** unproved assumptions. -/
theorem protocol4Out_eq_x25519Spec (kBytes uBytes : List UInt8)
    (hk : kBytes.length = 32) (hu : uBytes.length = 32) :
    protocol4Out (bytesToWords32 kBytes) (bytesToWords32 uBytes) =
      bytesToWords32 (X25519.x25519Spec kBytes uBytes) := by
  have hkLen : (bytesToWords32 kBytes).length = 8 := bytesToWords32_length_aux 8 kBytes hk
  have huLen : (bytesToWords32 uBytes).length = 8 := bytesToWords32_length_aux 8 uBytes hu
  have hkVal : limbs32Val (bytesToWords32 kBytes) = littleEndian kBytes :=
    limbs32Val_bytesToWords32_aux 8 kBytes hk
  have huVal : limbs32Val (bytesToWords32 uBytes) = littleEndian uBytes :=
    limbs32Val_bytesToWords32_aux 8 uBytes hu
  let k' := clampK4 (bytesToWords32 kBytes)
  let u' := clearU4 (bytesToWords32 uBytes)
  have hk'Len : k'.length = 8 := clampK4_length hkLen
  have hu'Len : u'.length = 8 := clearU4_length huLen
  have hk'Val : limbs32Val k' = X25519.clampScalarNat (littleEndian kBytes) := by
    rw [← hkVal]; exact limbs32Val_clampK4 hkLen
  have hu'Val : limbs32Val u' % p25519 = X25519.decodeUNat (littleEndian uBytes) := by
    rw [← huVal, limbs32Val_clearU4 huLen]; rfl
  have hpPos : 0 < p25519 := X25519.p25519_pos
  have h1lt : 1 < p25519 := p25519_gt1
  have hlad := ladder4Loop_refines hk'Len hu'Len 255 (Nat.le_refl 255) (ladder4Init u')
    ⟨1, 0, limbs32Val u' % p25519, 1, 0⟩ rfl rfl hu'Len rfl (Or.inl rfl)
    h1lt hpPos (Nat.mod_lt _ hpPos) h1lt
    (by dsimp only [ladder4Init]; rw [limbs32Val_one8])
    (by dsimp only [ladder4Init]; rw [limbs32Val_zero8])
    (by dsimp only [ladder4Init]; exact (Nat.mod_mod _ _).symm)
    (by dsimp only [ladder4Init]; rw [limbs32Val_one8])
    (by dsimp only [ladder4Init]; decide)
  rcases hlad with ⟨hx2L, hz2L, hx3L, hz3L, hsw, hx2M, hz2M, hx3M, hz3M, hswEq⟩
  let st := ladder4After255 k' u'
  let sp := X25519.ladderLoop (limbs32Val k') (limbs32Val u' % p25519) 255
    ⟨1, 0, limbs32Val u' % p25519, 1, 0⟩
  have hfinSwap :
      (ladder4FinalX2 k' u').length = 8 ∧ (ladder4FinalZ2 k' u').length = 8 ∧
      limbs32Val (ladder4FinalX2 k' u') % p25519 =
        (X25519.cswapNat sp.swap sp.x2 sp.x3).1 % p25519 ∧
      limbs32Val (ladder4FinalZ2 k' u') % p25519 =
        (X25519.cswapNat sp.swap sp.z2 sp.z3).1 % p25519 := by
    unfold ladder4FinalX2 ladder4FinalZ2 ladder4After255
    rcases hsw with hs0 | hs1
    · dsimp only
      rw [hs0, cswapWords_zero (hx2L.trans hx3L.symm), cswapWords_zero (hz2L.trans hz3L.symm)]
      have hsp0 : sp.swap = 0 := by rw [← hswEq, hs0]; rfl
      rw [hsp0]
      simp only [X25519.cswapNat, show (0 : Nat) % 2 ≠ 1 by decide, ↓reduceIte]
      exact ⟨hx2L, hz2L, hx2M, hz2M⟩
    · dsimp only
      rw [hs1, cswapWords_ones (hx2L.trans hx3L.symm), cswapWords_ones (hz2L.trans hz3L.symm)]
      have hsp1 : sp.swap = 1 := by rw [← hswEq, hs1]; rfl
      rw [hsp1]
      simp only [X25519.cswapNat, show (1 : Nat) % 2 = 1 by decide, ↓reduceIte]
      exact ⟨hx3L, hz3L, hx3M, hz3M⟩
  have hzFrz := feFreeze8_exact hfinSwap.2.1
  have hsg := sg4Final_mod_feInvChain hzFrz.1 (by rw [hzFrz.2]; exact Nat.mod_lt _ hpPos)
  rcases hsf : sg4Final (feFreeze8 (ladder4FinalZ2 k' u')) with ⟨fSign, dFinal⟩
  rw [hsf] at hsg
  dsimp only at hsg
  let dInv := condNeg8 (feFreeze8 dFinal) (fSign.sshiftRight 31)
  have hmul := feMul8_mod hfinSwap.1 hsg.1
  have houtFrz := feFreeze8_exact hmul.1
  have hfeInv_mod : ∀ a b : Nat, a % p25519 = b % p25519 →
      X25519.feInvChain a % p25519 = X25519.feInvChain b % p25519 := by
    intro a b hab
    rw [X25519.feInvChain_eq_feInv, X25519.feInvChain_eq_feInv]
    unfold X25519.feInv
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hpPos), Nat.mod_eq_of_lt (Nat.mod_lt _ hpPos)]
    have hpow : ∀ n : Nat, (a ^ n) % p25519 = (b ^ n) % p25519 := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, hab, ← Nat.mul_mod]
    exact hpow _
  have houtVal : limbs32Val (protocol4Out (bytesToWords32 kBytes) (bytesToWords32 uBytes)) =
      X25519.x25519Nat (littleEndian kBytes) (littleEndian uBytes) := by
    unfold protocol4Out
    dsimp only [k', u']
    rw [hsf]
    dsimp only
    rw [houtFrz.2, hmul.2, Nat.mul_mod, hfinSwap.2.2.1, hsg.2]
    have hzEq : limbs32Val (feFreeze8 (ladder4FinalZ2 k' u')) % p25519 =
        (X25519.cswapNat sp.swap sp.z2 sp.z3).1 % p25519 := by
      rw [hzFrz.2, Nat.mod_mod, hfinSwap.2.2.2]
    rw [hfeInv_mod _ _ hzEq, ← Nat.mul_mod]
    unfold X25519.x25519Nat X25519.x25519Finish X25519.feMul
    rw [← hk'Val, ← hu'Val]
  have houtLen : (protocol4Out (bytesToWords32 kBytes) (bytesToWords32 uBytes)).length = 8 := by
    unfold protocol4Out; dsimp only [k', u']; rw [hsf]; exact houtFrz.1
  have hspecEq : X25519.x25519Spec kBytes uBytes =
      X25519.encodeUCoordinate (X25519.x25519Nat (littleEndian kBytes)
        (littleEndian uBytes)) := rfl
  have hxLt : X25519.x25519Nat (littleEndian kBytes) (littleEndian uBytes) < p25519 :=
    Nat.mod_lt _ hpPos
  have hxLt256 : X25519.x25519Nat (littleEndian kBytes) (littleEndian uBytes) <
      2 ^ (8 * 32) := Nat.lt_trans hxLt p25519_lt_256
  rw [hspecEq]
  have heLen : (X25519.encodeUCoordinate (X25519.x25519Nat (littleEndian kBytes)
      (littleEndian uBytes))).length = 32 := decodeBytesAux_length4 _ 32
  apply limbs32Val_inj4 (houtLen.trans (bytesToWords32_length_aux 8 _ heLen).symm)
  rw [houtVal, limbs32Val_bytesToWords32_aux 8 _ heLen, X25519.encodeUCoordinate,
    Nat.mod_eq_of_lt hxLt, littleEndian_decodeBytesAux4 32 _ hxLt256]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

