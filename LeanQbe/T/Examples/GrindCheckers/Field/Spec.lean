/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Field.Wire
public import LeanQbe.T.Examples.GrindCheckers.Field.Program
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp_fixed
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.NatBytes

/-!
# `GrindCheckers.Field.Spec`: FrameCalc Specifications for `fieldModule`

Clean, arch-neutral WP specifications (`<= std3`, zero proof-tactic public imports) for all
`18` local C0 functions in `fieldModule` + linked `fieldEnv` combining the `9` pure-limb
`Runtime.Spec.BigNum` contracts with the local field checker specs.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.GrindCheckers.Field.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Examples.GrindCheckers.Field.Wire

/-! ## 1. Workspace Constants & Pure Rational / PolyQ Predicates -/

def bnCap : Nat := 48
def bnMaxStk : Nat := 64
def bnSlotWords : Nat := 99
def bnScrStride : Nat := 100
def bnTotalWords : Nat := 7335
def fieldWorkLen : Nat := 65536

/-- Signed rational constructed from negative flag `isNeg`, numerator `n`, and denominator `d`. -/
@[expose] def ratOfSigned (isNeg : Bool) (n d : Nat) : Rat :=
  if d = 0 then 0 else ((if isNeg then -(n : Int) else (n : Int)) : Rat) / (d : Rat)

/-- Canonical `u64` stack slot `(sign, num, den)` invariant representing `q : Rat`. -/
@[expose] def I64SlotInv (s n d : BitVec 64) (q : Rat) : Prop :=
  d ≠ 0#64 ∧ (s = 0#64 ∨ (s = 1#64 ∧ n ≠ 0#64)) ∧
  q = ratOfSigned (s == 1#64) n.toNat d.toNat

/-- Valid `I64` stack array predicate: `slots.length ≥ 3 * sp` and the first `sp` slots
encode `rstk` (reversed so stack top `rstk[0]` sits at slot `sp - 1`). -/
@[expose] def I64StackInv (xs : List (BitVec 64)) (sp : Nat) (rstk : List Rat) : Prop :=
  3 * sp ≤ xs.length ∧ rstk.length = sp ∧
  ∀ i : Nat, (hi : i < sp) →
    I64SlotInv xs[3 * i]! xs[3 * i + 1]! xs[3 * i + 2]! rstk[sp - 1 - i]!

/-- Canonical `99`-word BigNum slot invariant representing `q : Rat`. -/
@[expose] def BnSlotInv (xs : List (BitVec 64)) (q : Rat) : Prop :=
  xs.length = 99 ∧ xs[1]!.toNat ≤ 48 ∧ 1 ≤ xs[2]!.toNat ∧ xs[2]!.toNat ≤ 48 ∧
  let nVal := limbsVal (xs.extract 3 (3 + xs[1]!.toNat))
  let dVal := limbsVal (xs.extract 51 (51 + xs[2]!.toNat))
  limbLenNat nVal = xs[1]!.toNat ∧ limbLenNat dVal = xs[2]!.toNat ∧
  (xs[0]! = 0#64 ∨ (xs[0]! = 1#64 ∧ 0 < nVal)) ∧ 0 < dVal ∧
  q = ratOfSigned (xs[0]! == 1#64) nVal dVal

/-- Valid `64`-slot BigNum stack array (`6336` `u64` words) encoding `rstk`. -/
@[expose] def BnStackInv (xs : List (BitVec 64)) (sp : Nat) (rstk : List Rat) : Prop :=
  xs.length = 6336 ∧ sp ≤ 64 ∧ rstk.length = sp ∧
  ∀ i : Nat, i < sp →
    BnSlotInv (xs.extract (99 * i) (99 * i + 99)) rstk[sp - 1 - i]!

/-- Separated `9`-buffer scratch memory (`9 × 100` `u64` words starting at `scrBase`). -/
@[expose] def bnScrMem (scrBase : BitVec 64)
    (p1 p2 t1 t2 ga gb q r g : List (BitVec 64)) : Mem 64 → Prop :=
  array64 scrBase p1 ⋆
  array64 (scrBase + 800#64) p2 ⋆
  array64 (scrBase + 1600#64) t1 ⋆
  array64 (scrBase + 2400#64) t2 ⋆
  array64 (scrBase + 3200#64) ga ⋆
  array64 (scrBase + 4000#64) gb ⋆
  array64 (scrBase + 4800#64) q ⋆
  array64 (scrBase + 5600#64) r ⋆
  array64 (scrBase + 6400#64) g

/-- Length invariant for `bnScrMem`: all 9 scratch arrays have length `100`. -/
@[expose] def BnScrWf (p1 p2 t1 t2 ga gb q r g : List (BitVec 64)) : Prop :=
  p1.length = 100 ∧ p2.length = 100 ∧ t1.length = 100 ∧ t2.length = 100 ∧
  ga.length = 100 ∧ gb.length = 100 ∧ q.length = 100 ∧ r.length = 100 ∧ g.length = 100

/-- Existential unshaped scratch predicate covering `[scrBase .. scrBase + 7200)`. -/
@[expose] def bnScrAny (scrBase : BitVec 64) (m : Mem 64) : Prop :=
  ∃ p1 p2 t1 t2 ga gb q r g, BnScrWf p1 p2 t1 t2 ga gb q r g ∧
    bnScrMem scrBase p1 p2 t1 t2 ga gb q r g m

/-- Signed 128-bit integer value decoded from `(s, lo, hi)`. -/
@[expose] def signed128Val (s lo hi : BitVec 64) : Int :=
  if lo = 0#64 && hi = 0#64 then 0
  else
    let mag : Nat := lo.toNat + 2 ^ 64 * hi.toNat
    if s = 0#64 then (mag : Int) else -(mag : Int)

/-- Decode `N` raw 4-word `(mon, s, lo, hi)` slots from `xs`. -/
@[expose] def pqRawSlots : Nat → List (BitVec 64) →
    List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
  | 0, _ => []
  | n + 1, m :: s :: lo :: hi :: rest => (m, s, lo, hi) :: pqRawSlots n rest
  | _ + 1, _ => []

/-- Decode `N` 4-word `(mon, s, lo, hi)` slots from `xs` into `List (Nat × Int)`. -/
@[expose] def pqTermsOfWords : Nat → List (BitVec 64) → List (Nat × Int)
  | 0, _ => []
  | n + 1, m :: s :: lo :: hi :: rest => (m.toNat, signed128Val s lo hi) :: pqTermsOfWords n rest
  | _ + 1, _ => []

/-- Combined validity predicate returned by `field_rat_eq_bytes`. -/
@[expose] def validFratEq (bs : List UInt8) : Prop :=
  validFratRpnEq bs ∨ validFratPolyQEq bs

/-- Extract Mode-0 magic word from `SizedBytes`. -/
abbrev fratMagicWord (n : Nat) : Nat := Nat.land n mask64

theorem validFratEq_rpn {prob : SizedBytes} (h : validFratEq prob.toList)
    (hm : fratMagicWord prob.n = fratMagicRpn) : validFratRpnEq prob.toList := by
  rcases h with hr | hp
  · exact hr
  · exfalso
    rcases hp with ⟨_, h32, hrest⟩
    dsimp only at hrest
    have hle : littleEndian prob.toList = prob.n % 2 ^ (8 * prob.len) := by
      rw [SizedBytes.littleEndian_toList]; rfl
    have hlen : prob.toList.length = prob.len := SizedBytes.toList_length prob
    have h64 : 64 ≤ 8 * prob.len := by omega
    have h1 : (littleEndian prob.toList) &&& mask64 = prob.n &&& mask64 := by
      rw [show mask64 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.and_two_pow_sub_one_eq_mod, hle]
      exact Nat.mod_mod_of_dvd prob.n (Nat.pow_dvd_pow 2 h64)
    have hm1 : (littleEndian prob.toList) &&& mask64 = fratMagicPolyQ := hrest.1
    rw [h1] at hm1
    change fratMagicWord prob.n = fratMagicPolyQ at hm1
    rw [hm] at hm1
    have hne : fratMagicRpn ≠ fratMagicPolyQ := by decide
    exact hne hm1

theorem validFratEq_polyq {prob : SizedBytes} (h : validFratEq prob.toList)
    (hm : fratMagicWord prob.n = fratMagicPolyQ) : validFratPolyQEq prob.toList := by
  rcases h with hr | hp
  · exfalso
    rcases hr with ⟨_, h32, hrest⟩
    dsimp only at hrest
    have hle : littleEndian prob.toList = prob.n % 2 ^ (8 * prob.len) := by
      rw [SizedBytes.littleEndian_toList]; rfl
    have hlen : prob.toList.length = prob.len := SizedBytes.toList_length prob
    have h64 : 64 ≤ 8 * prob.len := by omega
    have h1 : (littleEndian prob.toList) &&& mask64 = prob.n &&& mask64 := by
      rw [show mask64 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.and_two_pow_sub_one_eq_mod, hle]
      exact Nat.mod_mod_of_dvd prob.n (Nat.pow_dvd_pow 2 h64)
    have hm1 : (littleEndian prob.toList) &&& mask64 = fratMagicRpn := hrest.1
    rw [h1] at hm1
    change fratMagicWord prob.n = fratMagicRpn at hm1
    rw [hm] at hm1
    have hne : fratMagicPolyQ ≠ fratMagicRpn := by decide
    exact hne hm1
  · exact hp

/-! ## 2. Per-Function C0 WP Specifications -/

@[expose] def fratU64GcdSpec : Spec [i64, i64] [i64] := fun (a, b, ()) m Q _ =>
  Q (BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat), ()) m

@[expose] def fratI64AddSpec : Spec [i64, i64] [i64] := fun (stkPtr, sp, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (rstk : List Rat) (b a : Rat) (rest : List Rat) (R : Mem 64 → Prop),
    2 ≤ sp.toNat ∧ rstk = b :: a :: rest ∧ I64StackInv xs sp.toNat rstk ∧
    (array64 stkPtr xs ⋆ R) m ∧
    ∀ rc xs' m',
      xs'.length = xs.length →
      (rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) ((a + b) :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratI64MulSpec : Spec [i64, i64] [i64] := fun (stkPtr, sp, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (rstk : List Rat) (b a : Rat) (rest : List Rat) (R : Mem 64 → Prop),
    2 ≤ sp.toNat ∧ rstk = b :: a :: rest ∧ I64StackInv xs sp.toNat rstk ∧
    (array64 stkPtr xs ⋆ R) m ∧
    ∀ rc xs' m',
      xs'.length = xs.length →
      (rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → I64StackInv xs' (sp.toNat - 1) ((a * b) :: rest)) →
      (array64 stkPtr xs' ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratI64PowSpec : Spec [i64, i64] [i64] := fun (slotPtr, exp, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (a : Rat) (R : Mem 64 → Prop),
    3 ≤ xs.length ∧ I64SlotInv xs[0]! xs[1]! xs[2]! a ∧
    (array64 slotPtr xs ⋆ R) m ∧
    ∀ rc xs' m',
      xs'.length = xs.length →
      (rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → I64SlotInv xs'[0]! xs'[1]! xs'[2]! (a ^ exp.toNat)) →
      (array64 slotPtr xs' ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratI64EvalExprSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (wordsPtr, nWords, nOps, stkPtr, maxStk, ()) m Q _ =>
  ∃ (wXs stkXs : List (BitVec 64)) (R : Mem 64 → Prop),
    nWords.toNat = wXs.length ∧ 3 * maxStk.toNat ≤ stkXs.length ∧
    8 * wXs.length ≤ 2 ^ 64 ∧
    (array64 wordsPtr wXs ⋆ array64 stkPtr stkXs ⋆ R) m ∧
    ∀ rc stkXs' m',
      stkXs'.length = stkXs.length →
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → ∃ q : Rat,
        runRpnRat nOps.toNat nWords.toNat (limbsVal wXs) [] = some q ∧
        1 ≤ stkXs'.length / 3 ∧ I64SlotInv stkXs'[0]! stkXs'[1]! stkXs'[2]! q) →
      (array64 wordsPtr wXs ⋆ array64 stkPtr stkXs' ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratEvalI64Spec : Spec [i64, i64, i64, i64] [i64] :=
    fun (probPtr, totalWords, workPtr, workWords, ()) m Q _ =>
  ∃ (probBs : List UInt8) (wXs : List (BitVec 64)) (R : Mem 64 → Prop),
    probBs.length % 8 = 0 ∧ 32 ≤ probBs.length ∧ probBs.length < 2 ^ 64 ∧
    totalWords.toNat = probBs.length / 8 ∧ workWords.toNat ≤ wXs.length ∧
    ((littleEndian probBs) &&& mask64) = fratMagicRpn ∧
    ((littleEndian probBs >>> 64) &&& mask64) ≠ 0 ∧
    ((littleEndian probBs >>> 192) &&& mask64) ≠ 0 ∧
    0 < ((littleEndian probBs >>> 128) &&& mask64) ∧
    4 + ((littleEndian probBs >>> 128) &&& mask64) < totalWords.toNat ∧
    (bytes probPtr probBs ⋆ array64 workPtr wXs ⋆ R) m ∧
    ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc = 1#64 → validFratRpnEq probBs) →
      (bytes probPtr probBs ⋆ array64 workPtr wXs' ⋆ R) m' →
      Q (rc, ()) m'

/-- Separated `5`-buffer GCD scratch memory (`ga, gb, q, r, g` at `scrBase + 3200 .. + 6400`). -/
@[expose] def bnGcdScrMem (scrBase : BitVec 64)
    (ga gb q r g : List (BitVec 64)) : Mem 64 → Prop :=
  array64 (scrBase + 3200#64) ga ⋆
  array64 (scrBase + 4000#64) gb ⋆
  array64 (scrBase + 4800#64) q ⋆
  array64 (scrBase + 5600#64) r ⋆
  array64 (scrBase + 6400#64) g

@[expose] def fratBnGcdSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, b, nb, scrBase, ()) m Q _ =>
  ∃ (aXs bXs ga gb q r g : List (BitVec 64)) (R : Mem 64 → Prop),
    na.toNat ≤ aXs.length ∧ nb.toNat ≤ bXs.length ∧
    na.toNat ≤ 100 ∧ nb.toNat ≤ 100 ∧
    ga.length = 100 ∧ gb.length = 100 ∧ q.length = 100 ∧ r.length = 100 ∧ g.length = 100 ∧
    (array64 a aXs ⋆ array64 b bXs ⋆ bnGcdScrMem scrBase ga gb q r g ⋆ R) m ∧
    let aVal := limbsVal (aXs.take na.toNat)
    let bVal := limbsVal (bXs.take nb.toNat)
    let gVal := Nat.gcd aVal bVal
    let gl := limbLenNat gVal
    ∀ ga' gb' q' r' g' m',
      ga'.length = 100 ∧ gb'.length = 100 ∧ q'.length = 100 ∧
      r'.length = 100 ∧ g'.length = 100 →
      gl ≤ 100 →
      limbsVal (g'.take gl) = gVal →
      (array64 a aXs ⋆ array64 b bXs ⋆ bnGcdScrMem scrBase ga' gb' q' r' g' ⋆ R) m' →
      Q (BitVec.ofNat 64 gl, ()) m'

@[expose] def fratBnReduceAndStoreSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (rs, ln, ld, dstSlot, workPtr, ()) m Q _ =>
  ∃ (lhsSave p1 p2 t1 t2 ga gb q r g dstXs : List (BitVec 64)) (R : Mem 64 → Prop),
    (rs = 0#64 ∨ rs = 1#64) ∧ ln.toNat ≤ 100 ∧ ld.toNat ≤ 100 ∧
    dstXs.length = 99 ∧ lhsSave.length = 99 ∧ BnScrWf p1 p2 t1 t2 ga gb q r g ∧
    (array64 workPtr lhsSave ⋆ bnScrMem (workPtr + 792#64) p1 p2 t1 t2 ga gb q r g ⋆
      array64 dstSlot dstXs ⋆ R) m ∧
    let nVal := limbsVal (t2.take ln.toNat)
    let dVal := limbsVal (t1.take ld.toNat)
    ∀ rc dstXs' m',
      dstXs'.length = 99 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → 0 < dVal ∧ BnSlotInv dstXs' (ratOfSigned (rs == 1#64) nVal dVal)) →
      (array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
        array64 dstSlot dstXs' ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratBnAddSpec : Spec [i64, i64, i64] [i64] := fun (stkPtr, sp, workPtr, ()) m Q _ =>
  ∃ (stkXs lhsSave : List (BitVec 64)) (rstk : List Rat) (b a : Rat) (rest : List Rat)
    (R : Mem 64 → Prop),
    2 ≤ sp.toNat ∧ rstk = b :: a :: rest ∧ BnStackInv stkXs sp.toNat rstk ∧
    lhsSave.length = 99 ∧
    (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m ∧
    ∀ rc stkXs' m',
      stkXs'.length = 6336 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → BnStackInv stkXs' (sp.toNat - 1) ((a + b) :: rest)) →
      (array64 stkPtr stkXs' ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratBnMulSpec : Spec [i64, i64, i64] [i64] := fun (stkPtr, sp, workPtr, ()) m Q _ =>
  ∃ (stkXs lhsSave : List (BitVec 64)) (rstk : List Rat) (b a : Rat) (rest : List Rat)
    (R : Mem 64 → Prop),
    2 ≤ sp.toNat ∧ rstk = b :: a :: rest ∧ BnStackInv stkXs sp.toNat rstk ∧
    lhsSave.length = 99 ∧
    (array64 stkPtr stkXs ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m ∧
    ∀ rc stkXs' m',
      stkXs'.length = 6336 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → BnStackInv stkXs' (sp.toNat - 1) ((a * b) :: rest)) →
      (array64 stkPtr stkXs' ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratBnPowSpec : Spec [i64, i64, i64] [i64] := fun (slotPtr, exp, workPtr, ()) m Q _ =>
  ∃ (slotXs lhsSave : List (BitVec 64)) (a : Rat) (R : Mem 64 → Prop),
    BnSlotInv slotXs a ∧ lhsSave.length = 99 ∧
    (array64 slotPtr slotXs ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m ∧
    ∀ rc slotXs' m',
      slotXs'.length = 99 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → BnSlotInv slotXs' (a ^ exp.toNat)) →
      (array64 slotPtr slotXs' ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratBnSwapNumDenSpec : Spec [i64, i64] [] := fun (slotPtr, tmpPtr, ()) m Q _ =>
  ∃ (slotXs tmpXs : List (BitVec 64)) (a : Rat) (R : Mem 64 → Prop),
    a ≠ 0 ∧ BnSlotInv slotXs a ∧ tmpXs.length = 100 ∧
    (array64 slotPtr slotXs ⋆ array64 tmpPtr tmpXs ⋆ R) m ∧
    ∀ slotXs' tmpXs' m',
      tmpXs'.length = 100 → BnSlotInv slotXs' a⁻¹ →
      (array64 slotPtr slotXs' ⋆ array64 tmpPtr tmpXs' ⋆ R) m' →
      Q () m'

@[expose] def fratBnEvalExprSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (wordsPtr, nWords, nOps, stkPtr, workPtr, ()) m Q _ =>
  ∃ (wXs lhsSave stkXs : List (BitVec 64)) (R : Mem 64 → Prop),
    nWords.toNat = wXs.length ∧ 8 * wXs.length ≤ 2 ^ 64 ∧
    lhsSave.length = 99 ∧ stkXs.length = 6336 ∧
    (array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
      array64 stkPtr stkXs ⋆ R) m ∧
    ∀ rc stkXs' m',
      stkXs'.length = 6336 →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∃ q : Rat,
        runRpnRat nOps.toNat nWords.toNat (limbsVal wXs) [] = some q ∧
        BnSlotInv (stkXs'.extract 0 99) q) →
      (array64 wordsPtr wXs ⋆ array64 workPtr lhsSave ⋆ bnScrAny (workPtr + 792#64) ⋆
        array64 stkPtr stkXs' ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratEvalBnSpec : Spec [i64, i64, i64, i64] [i64] :=
    fun (probPtr, totalWords, workPtr, workWords, ()) m Q _ =>
  ∃ (probBs : List UInt8) (wXs : List (BitVec 64)) (R : Mem 64 → Prop),
    probBs.length % 8 = 0 ∧ 32 ≤ probBs.length ∧ probBs.length < 2 ^ 64 ∧
    totalWords.toNat = probBs.length / 8 ∧ workWords.toNat ≤ wXs.length ∧
    ((littleEndian probBs) &&& mask64) = fratMagicRpn ∧
    ((littleEndian probBs >>> 64) &&& mask64) ≠ 0 ∧
    ((littleEndian probBs >>> 192) &&& mask64) ≠ 0 ∧
    0 < ((littleEndian probBs >>> 128) &&& mask64) ∧
    4 + ((littleEndian probBs >>> 128) &&& mask64) < totalWords.toNat ∧
    (bytes probPtr probBs ⋆ array64 workPtr wXs ⋆ R) m ∧
    ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → validFratRpnEq probBs) →
      (bytes probPtr probBs ⋆ array64 workPtr wXs' ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratPqSwap4Spec : Spec [i64, i64, i64] [] := fun (basePtr, i, j, ()) m Q _ =>
  ∃ (xs : List (BitVec 64)) (N : Nat) (R : Mem 64 → Prop),
    4 * N ≤ xs.length ∧ i.toNat < N ∧ j.toNat < N ∧
    (array64 basePtr xs ⋆ R) m ∧
    ∀ xs' m',
      xs'.length = xs.length →
      (pqRawSlots N xs').Perm (pqRawSlots N xs) →
      (array64 basePtr xs' ⋆ R) m' →
      Q () m'

@[expose] def fratPqAddSlotSpec : Spec [i64, i64] [i64] := fun (accPtr, termPtr, ()) m Q _ =>
  ∃ (accXs termXs : List (BitVec 64)) (R : Mem 64 → Prop),
    4 ≤ accXs.length ∧ 4 ≤ termXs.length ∧
    (accXs[1]! = 0#64 ∨ accXs[1]! = 1#64) ∧
    (termXs[1]! = 0#64 ∨ termXs[1]! = 1#64) ∧
    (array64 accPtr accXs ⋆ array64 termPtr termXs ⋆ R) m ∧
    ∀ rc accXs' m',
      accXs'.length = accXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 →
        accXs'[0]! = accXs[0]! ∧
        (accXs'[1]! = 0#64 ∨ accXs'[1]! = 1#64) ∧
        signed128Val accXs'[1]! accXs'[2]! accXs'[3]! =
          signed128Val accXs[1]! accXs[2]! accXs[3]! +
          signed128Val termXs[1]! termXs[2]! termXs[3]!) →
      (array64 accPtr accXs' ⋆ array64 termPtr termXs ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fratPolyQCheckSpec : Spec [i64, i64, i64, i64] [i64] :=
    fun (probPtr, totalWords, workPtr, workWords, ()) m Q _ =>
  ∃ (probBs : List UInt8) (wXs : List (BitVec 64)) (R : Mem 64 → Prop),
    probBs.length % 8 = 0 ∧ 32 ≤ probBs.length ∧ probBs.length < 2 ^ 64 ∧
    totalWords.toNat = probBs.length / 8 ∧ workWords.toNat ≤ wXs.length ∧
    ((littleEndian probBs) &&& mask64) = fratMagicPolyQ ∧
    (bytes probPtr probBs ⋆ array64 workPtr wXs ⋆ R) m ∧
    ∀ rc wXs' m',
      wXs'.length = wXs.length →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → validFratPolyQEq probBs) →
      (bytes probPtr probBs ⋆ array64 workPtr wXs' ⋆ R) m' →
      Q (rc, ()) m'

@[expose] def fieldRatEqBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
    fun (probPtr, probLen, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
  ∃ (probBs certBs : List UInt8) (R : Mem 64 → Prop),
    probLen.toNat = probBs.length ∧ certLen.toNat = certBs.length ∧
    probBs.length < 2 ^ 64 ∧ certBs.length < 2 ^ 64 ∧ workLen.toNat < 2 ^ 64 ∧
    (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ region workPtr workLen.toNat ⋆ R) m ∧
    ∀ rc m',
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → validFratEq probBs) →
      (bytes probPtr probBs ⋆ bytes certPtr certBs ⋆ region workPtr workLen.toNat ⋆ R) m' →
      Q (rc, ()) m'

/-! ## 3. Canonical Environment `fieldEnv` & `XFree` Witnesses -/

/-- Canonical `27`-row specification table matching `fieldFns` in exact order. -/
@[expose] def fieldSpecEntries : List SpecEntry :=
  [ ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩
  , ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩
  , ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩
  , ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bnCmpFixedSpec, false⟩
  , ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bnCmpSpec, false⟩
  , ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bnAddSpec, false⟩
  , ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩
  , ⟨"bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulSpec, false⟩
  , ⟨"bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩
  , ⟨"frat_u64_gcd", [i64, i64], [i64], fratU64GcdSpec, false⟩
  , ⟨"frat_i64_add", [i64, i64], [i64], fratI64AddSpec, false⟩
  , ⟨"frat_i64_mul", [i64, i64], [i64], fratI64MulSpec, false⟩
  , ⟨"frat_i64_pow", [i64, i64], [i64], fratI64PowSpec, false⟩
  , ⟨"frat_i64_eval_expr", [i64, i64, i64, i64, i64], [i64], fratI64EvalExprSpec, false⟩
  , ⟨"frat_eval_i64", [i64, i64, i64, i64], [i64], fratEvalI64Spec, false⟩
  , ⟨"frat_bn_gcd", [i64, i64, i64, i64, i64], [i64], fratBnGcdSpec, false⟩
  , ⟨"frat_bn_reduce_and_store", [i64, i64, i64, i64, i64], [i64],
      fratBnReduceAndStoreSpec, false⟩
  , ⟨"frat_bn_add", [i64, i64, i64], [i64], fratBnAddSpec, false⟩
  , ⟨"frat_bn_mul", [i64, i64, i64], [i64], fratBnMulSpec, false⟩
  , ⟨"frat_bn_pow", [i64, i64, i64], [i64], fratBnPowSpec, false⟩
  , ⟨"frat_bn_swap_num_den", [i64, i64], [], fratBnSwapNumDenSpec, false⟩
  , ⟨"frat_bn_eval_expr", [i64, i64, i64, i64, i64], [i64], fratBnEvalExprSpec, false⟩
  , ⟨"frat_eval_bn", [i64, i64, i64, i64], [i64], fratEvalBnSpec, false⟩
  , ⟨"frat_pq_swap4", [i64, i64, i64], [], fratPqSwap4Spec, false⟩
  , ⟨"frat_pq_add_slot", [i64, i64], [i64], fratPqAddSlotSpec, false⟩
  , ⟨"frat_polyq_check", [i64, i64, i64, i64], [i64], fratPolyQCheckSpec, false⟩
  , ⟨"field_rat_eq_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      fieldRatEqBytesSpec, false⟩ ]

theorem fieldSpecEntries_nodup : (fieldSpecEntries.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

theorem fieldSpecEntries_sigs : fieldSpecEntries.map SpecEntry.sig = fieldFns.map Fn.sig := by
  decide

/-- Canonical specification environment for `fieldModule`. -/
@[expose] def fieldEnv : Env := Env.ofTable fieldSpecEntries

theorem fieldEnv_sat : fieldEnv.Sat fieldSpecEntries :=
  Env.Sat.ofTable_self fieldSpecEntries_nodup

theorem fratU64GcdSpec_xfree : Spec.XFree fratU64GcdSpec := by xfree
theorem fratI64AddSpec_xfree : Spec.XFree fratI64AddSpec := by xfree
theorem fratI64MulSpec_xfree : Spec.XFree fratI64MulSpec := by xfree
theorem fratI64PowSpec_xfree : Spec.XFree fratI64PowSpec := by xfree
theorem fratI64EvalExprSpec_xfree : Spec.XFree fratI64EvalExprSpec := by xfree
theorem fratEvalI64Spec_xfree : Spec.XFree fratEvalI64Spec := by xfree
theorem fratBnGcdSpec_xfree : Spec.XFree fratBnGcdSpec := by xfree
theorem fratBnReduceAndStoreSpec_xfree : Spec.XFree fratBnReduceAndStoreSpec := by xfree
theorem fratBnAddSpec_xfree : Spec.XFree fratBnAddSpec := by xfree
theorem fratBnMulSpec_xfree : Spec.XFree fratBnMulSpec := by xfree
theorem fratBnPowSpec_xfree : Spec.XFree fratBnPowSpec := by xfree
theorem fratBnSwapNumDenSpec_xfree : Spec.XFree fratBnSwapNumDenSpec := by xfree
theorem fratBnEvalExprSpec_xfree : Spec.XFree fratBnEvalExprSpec := by xfree
theorem fratEvalBnSpec_xfree : Spec.XFree fratEvalBnSpec := by xfree
theorem fratPqSwap4Spec_xfree : Spec.XFree fratPqSwap4Spec := by xfree
theorem fratPqAddSlotSpec_xfree : Spec.XFree fratPqAddSlotSpec := by xfree
theorem fratPolyQCheckSpec_xfree : Spec.XFree fratPolyQCheckSpec := by xfree
theorem fieldRatEqBytesSpec_xfree : Spec.XFree fieldRatEqBytesSpec := by xfree

end LeanQbe.T.Examples.GrindCheckers.Field.Spec
