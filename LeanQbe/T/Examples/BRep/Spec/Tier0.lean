/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
public import LeanQbe.T.Examples.BRep.Ref.Tier0

/-!
# Arch-Free `Spec.XFree` Separation-Logic Contracts for Tier -1 / Tier 0 (`BRep/Spec/Tier0.lean`)

Exit-insensitive (`Spec.XFree`, `XPost := fun _ _ _ _ => False`), aliasing-safe separation-logic
contracts for all `18` pure-GPR dual-arch functions in `BRep/Src/Tier0.lean`, plus canonical
`brepTier0Specs` and `brepTier0Env`.

Every `BrepFb64` contract is universally quantified over enclosed real values (`∀ x, wa.Encloses x →
...`), making box-enclosure and point-enclosure composition completely effortless with zero
quantifier-swap friction.

Strictly `[P-Spec]`-clean (`0` proofs/theorems, `0` `Proof.*` imports,
`0` blanket `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Heap Predicates (`BrepFb64`, `BrepIvBox3`, `BrepDop14`, `BrepIvSurfProxy`) -/

/-- Writable 16-byte `BrepFb64` output slot at `p`. -/
@[expose] public def Fb64Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ (m0 : BitVec 64) (r0 e0 : BitVec 32),
    (cell64 p m0 ⋆ cell (t := i32) (p + 8#64) r0 ⋆ cell (t := i32) (p + 12#64) e0) m

/-- Concrete `BrepFb64` struct at `p` holding word `w`. -/
@[expose] public def Fb64WordAt (p : BitVec 64) (w : Fb64Word) : Mem 64 → Prop :=
  cell64 p w.mid_m ⋆ cell (t := i32) (p + 8#64) w.rad_m ⋆ cell (t := i32) (p + 12#64) w.exp

/-- Well-formed `BrepFb64` struct at `p` soundly enclosing `x : CReal`. -/
@[expose] public def Fb64At (p : BitVec 64) (x : CReal) : Mem 64 → Prop :=
  fun m => ∃ w : Fb64Word, w.Wf ∧ w.Encloses x ∧ Fb64WordAt p w m

/-- Aliasing-safe read-only view of a well-formed `BrepFb64` at `p` in `m`. -/
@[expose] public def Fb64Reads (m : Mem 64) (p : BitVec 64) (w : Fb64Word) : Prop :=
  loadVal m i64 p = some w.mid_m ∧
  loadVal m i32 (p + 8#64) = some w.rad_m ∧
  loadVal m i32 (p + 12#64) = some w.exp ∧
  w.Wf

/-- Contiguous array of `n` writable 16-byte `BrepFb64` scratch slots starting at `p`. -/
@[expose] public def Fb64ArraySlot (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => Fb64Slot p ⋆ Fb64ArraySlot (p + 16#64) n

/-- 48-byte `BrepIvBox3` at `p` holding well-formed order-key box `b`. -/
@[expose] public def IvBox3At (p : BitVec 64) (b : IvBox3Keys) : Mem 64 → Prop :=
  fun m => b.Wf ∧
    array64 p [b.xmin_k, b.xmax_k, b.ymin_k, b.ymax_k, b.zmin_k, b.zmax_k] m

/-- Writable 48-byte `BrepIvBox3` slot at `p`. -/
@[expose] public def IvBox3Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 6 ∧ array64 p ws m

/-- 112-byte `BrepDop14` at `p` holding 7 finite lower and 7 finite upper order-keys. -/
@[expose] public def Dop14At (p : BitVec 64) (lo hi : List (BitVec 64)) : Mem 64 → Prop :=
  fun m =>
    lo.length = 7 ∧ hi.length = 7 ∧
    (∀ k ∈ lo, keyIsFinite k = true) ∧
    (∀ k ∈ hi, keyIsFinite k = true) ∧
    array64 p (lo ++ hi) m

/-- Exact real surface implicit evaluation denoted by a `BrepIvSurfProxy` (`kind ∈ {0, 1, 2}`). -/
@[expose] public def SurfProxyAt (p : BitVec 64) (F : Pt3 → CReal) : Mem 64 → Prop :=
  fun m =>
    ∃ (kind flags : BitVec 64) (cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : CReal),
      (kind = 1#64 → ∀ pt, F pt = evalCenteredPlane cx cy cz c0 c1 c2 c3 pt) ∧
      (kind = 2#64 → ∀ pt, F pt = evalCenteredQuadric cx cy cz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 pt) ∧
      (cell64 p kind ⋆ cell64 (p + 8#64) flags ⋆
       Fb64At (p + 16#64) cx ⋆ Fb64At (p + 32#64) cy ⋆ Fb64At (p + 48#64) cz ⋆
       Fb64At (p + 64#64) c0 ⋆ Fb64At (p + 80#64) c1 ⋆ Fb64At (p + 96#64) c2 ⋆
       Fb64At (p + 112#64) c3 ⋆ Fb64At (p + 128#64) c4 ⋆ Fb64At (p + 144#64) c5 ⋆
       Fb64At (p + 160#64) c6 ⋆ Fb64At (p + 176#64) c7 ⋆ Fb64At (p + 192#64) c8 ⋆
       Fb64At (p + 208#64) c9) m

/-! ## 2. Order-Key & Box / 14-DOP Culling Contracts (`1`–`5`) -/

/-- `brep_f64_bits_to_key(u) -> f64BitsToKey u`. -/
@[expose] public def brepF64BitsToKeySpec : Spec [i64] [i64] :=
  fun (u, ()) m Q _ => Q (f64BitsToKey u, ()) m

/-- `brep_key_to_f64_bits(k) -> keyToF64Bits k`. -/
@[expose] public def brepKeyToF64BitsSpec : Spec [i64] [i64] :=
  fun (k, ()) m Q _ => Q (keyToF64Bits k, ()) m

/-- `brep_ivbox3_overlaps(a, b) -> {0, 1}`: returns `0` iff `a` and `b` are disjoint in `ℝ³`! -/
@[expose] public def brepIvBox3OverlapsSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (bA bB : IvBox3Keys) (R : Mem 64 → Prop),
      (IvBox3At aPtr bA ⋆ IvBox3At bPtr bB ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        rc = (if IvBox3Keys.overlaps bA bB then 1#64 else 0#64) →
        (rc = 0#64 → SetDisjoint3 (BoxSet3 bA.toBox3Rat) (BoxSet3 bB.toBox3Rat)) →
        Q (rc, ()) m

/-- `brep_ivbox3_union(dst, a, b)`: aliasing-safe sound outer union enclosing `a ∪ b`. -/
@[expose] public def brepIvBox3UnionSpec : Spec [i64, i64, i64] [] :=
  fun (dstPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (bA bB : IvBox3Keys) (R : Mem 64 → Prop),
      bA.Wf ∧ bB.Wf ∧
      loadVal m i64 aPtr = some bA.xmin_k ∧
      loadVal m i64 (aPtr + 8#64) = some bA.xmax_k ∧
      loadVal m i64 (aPtr + 16#64) = some bA.ymin_k ∧
      loadVal m i64 (aPtr + 24#64) = some bA.ymax_k ∧
      loadVal m i64 (aPtr + 32#64) = some bA.zmin_k ∧
      loadVal m i64 (aPtr + 40#64) = some bA.zmax_k ∧
      loadVal m i64 bPtr = some bB.xmin_k ∧
      loadVal m i64 (bPtr + 8#64) = some bB.xmax_k ∧
      loadVal m i64 (bPtr + 16#64) = some bB.ymin_k ∧
      loadVal m i64 (bPtr + 24#64) = some bB.ymax_k ∧
      loadVal m i64 (bPtr + 32#64) = some bB.zmin_k ∧
      loadVal m i64 (bPtr + 40#64) = some bB.zmax_k ∧
      (IvBox3Slot dstPtr ⋆ R) m ∧
      ∀ m', (IvBox3At dstPtr (IvBox3Keys.union bA bB) ⋆ R) m' → Q () m'

/-- `brep_dop14_overlaps(a, b) -> {0, 1}`: returning `0` certifies 14-DOP disjointness in `ℝ³`! -/
@[expose] public def brepDop14OverlapsSpec : Spec [i64, i64] [i64] :=
  fun (aPtr, bPtr, ()) m Q _ =>
    ∃ (loA hiA loB hiB : List (BitVec 64)) (R : Mem 64 → Prop),
      (Dop14At aPtr loA hiA ⋆ Dop14At bPtr loB hiB ⋆ R) m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 0#64 → ∀ p : Pt3, InDop14 p loA hiA → ¬ InDop14 p loB hiB) →
        Q (rc, ()) m

/-! ## 3. Pure-GPR Fixed-Width Ball Contracts (`6`–`16`, Universal Enclosure Form) -/

/-- `brep_fb64_set_indet(res)`: writes indeterminate ball (soundly encloses every `x : CReal`). -/
@[expose] public def brepFb64SetIndetSpec : Spec [i64] [] :=
  fun (resPtr, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → (∀ x : CReal, w.Encloses x) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_pack(res, neg, am, rad, exp)`: universally encloses every `x` in
`[(±am - rad) * 2^exp, (±am + rad) * 2^exp]` into well-formed `Fb64WordAt res w`. -/
@[expose] public def brepFb64PackSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (resPtr, neg, am, rad, exp, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      let signedM : Int := if neg ≠ 0#64 then -(Int.ofNat am.toNat) else Int.ofNat am.toNat
      Int.ofNat exp.toInt.natAbs ≤ 2 ^ 40 ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (∀ x : CReal,
          CReal.ofRat (dyadicVal (signedM - Int.ofNat rad.toNat) exp.toInt) ≤ x →
          x ≤ CReal.ofRat (dyadicVal (signedM + Int.ofNat rad.toNat) exp.toInt) →
          w.Encloses x) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_from_i64(res, x)`: encloses exact integer `x.toInt`. -/
@[expose] public def brepFb64FromI64Spec : Spec [i64, i64] [] :=
  fun (resPtr, x, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → w.Encloses (CReal.ofRat x.toInt) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_from_f64_bits(res, bits)`: encloses `f64BitsToRat bits` (or indet if non-finite). -/
@[expose] public def brepFb64FromF64BitsSpec : Spec [i64, i64] [] :=
  fun (resPtr, bits, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (f64BitsIsFinite bits = true → w.Encloses (CReal.ofRat (f64BitsToRat bits))) →
        (f64BitsIsFinite bits = false → ∀ x : CReal, w.Encloses x) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_neg(res, a)`: aliasing-safe universal ball negation. -/
@[expose] public def brepFb64NegSpec : Spec [i64, i64] [] :=
  fun (resPtr, aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → (∀ x : CReal, wa.Encloses x → w.Encloses (-x)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_sgn(a) -> {-1, 0, +1}`: non-zero output certifies strict sign
of EVERY enclosed `x`! -/
@[expose] public def brepFb64SgnSpec : Spec [i64] [i64] :=
  fun (aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ R m ∧
      ∀ (rc : BitVec 64),
        (rc = 0#64 ∨ rc = 1#64 ∨ rc = BitVec.ofInt 64 (-1)) →
        (rc = 1#64 → ∀ x : CReal, wa.Encloses x → (0 : CReal) < x) →
        (rc = BitVec.ofInt 64 (-1) → ∀ x : CReal, wa.Encloses x → x < (0 : CReal)) →
        Q (rc, ()) m

/-- `brep_fb64_add(res, a, b)`: aliasing-safe universal sound ball addition. -/
@[expose] public def brepFb64AddSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (wa wb : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ Fb64Reads m bPtr wb ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x + y)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_sub(res, a, b)`: aliasing-safe universal sound ball subtraction. -/
@[expose] public def brepFb64SubSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (wa wb : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ Fb64Reads m bPtr wb ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x - y)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_mul(res, a, b)`: aliasing-safe universal sound ball multiplication. -/
@[expose] public def brepFb64MulSpec : Spec [i64, i64, i64] [] :=
  fun (resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (wa wb : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧ Fb64Reads m bPtr wb ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → (∀ x y : CReal, wa.Encloses x → wb.Encloses y → w.Encloses (x * y)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_sqr(res, a)`: aliasing-safe tight non-negative universal ball squaring. -/
@[expose] public def brepFb64SqrSpec : Spec [i64, i64] [] :=
  fun (resPtr, aPtr, ()) m Q _ =>
    ∃ (wa : Fb64Word) (R : Mem 64 → Prop),
      Fb64Reads m aPtr wa ∧
      (Fb64Slot resPtr ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf → (∀ x : CReal, wa.Encloses x → w.Encloses (x * x)) →
        (Fb64WordAt resPtr w ⋆ R) m' → Q () m'

/-- `brep_fb64_from_key_interval(res, lo_k, hi_k, scr)`: encloses EVERY `x` in `[lo_k, hi_k]`! -/
@[expose] public def brepFb64FromKeyIntervalSpec : Spec [i64, i64, i64, i64] [] :=
  fun (resPtr, loK, hiK, scrPtr, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      keyIsFinite loK = true ∧ keyIsFinite hiK = true ∧ loK ≤ hiK ∧
      (Fb64Slot resPtr ⋆ Fb64ArraySlot scrPtr 4 ⋆ R) m ∧
      ∀ (w : Fb64Word) (m' : Mem 64),
        w.Wf →
        (∀ x : CReal, CReal.ofRat (keyToRat loK) ≤ x → x ≤ CReal.ofRat (keyToRat hiK) →
          w.Encloses x) →
        (Fb64WordAt resPtr w ⋆ Fb64ArraySlot scrPtr 4 ⋆ R) m' →
        Q () m'

/-! ## 4. Centered-Form Implicit Disjointness & Exact 128-Bit `orient2d` (`17`–`18`) -/

/-- `brep_fb64_implicit_disjoint(surf, box, scr) -> {0, 1}`:
returning `1` unconditionally certifies `∀ p ∈ box, F(p) ≠ 0` (zero bignums, dual-arch!). -/
@[expose] public def brepFb64ImplicitDisjointSpec : Spec [i64, i64, i64] [i64] :=
  fun (surfPtr, boxPtr, scrPtr, ()) m Q _ =>
    ∃ (F : Pt3 → CReal) (box : IvBox3Keys) (R : Mem 64 → Prop),
      (SurfProxyAt surfPtr F ⋆ IvBox3At boxPtr box ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m ∧
      ∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → ∀ p : Pt3, InBox3 p box.toBox3Rat → F p ≠ (0 : CReal)) →
        (SurfProxyAt surfPtr F ⋆ IvBox3At boxPtr box ⋆ Fb64ArraySlot scrPtr 10 ⋆ R) m' →
        Q (rc, ()) m'

/-- `brep_orient2d_i128(ax, ay, bx, by, cx, cy) -> {-1, 0, +1}`:
exact 2D orientation sign (INCLUDING exact collinear `0`!) for `|dx|, |dy| < 2^61`. -/
@[expose] public def brepOrient2dI128Spec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ax, ay, bx, by_, cx, cy, ()) m Q _ =>
    (bx.toInt - ax.toInt).natAbs < 2 ^ 61 ∧
    (by_.toInt - ay.toInt).natAbs < 2 ^ 61 ∧
    (cx.toInt - ax.toInt).natAbs < 2 ^ 61 ∧
    (cy.toInt - ay.toInt).natAbs < 2 ^ 61 ∧
    Q (BitVec.ofInt 64
         (intSign (orient2dDetInt ax.toInt ay.toInt bx.toInt by_.toInt cx.toInt cy.toInt)),
       ()) m

/-! ## 5. Canonical Spec Table & Environment (`18` Functions) -/

@[expose] public def brepTier0Specs : List SpecEntry :=
  [ { name := "brep_f64_bits_to_key", as := [i64], rs := [i64], spec := brepF64BitsToKeySpec }
  , { name := "brep_key_to_f64_bits", as := [i64], rs := [i64], spec := brepKeyToF64BitsSpec }
  , { name := "brep_ivbox3_overlaps", as := [i64, i64], rs := [i64],
      spec := brepIvBox3OverlapsSpec }
  , { name := "brep_ivbox3_union", as := [i64, i64, i64], rs := [], spec := brepIvBox3UnionSpec }
  , { name := "brep_dop14_overlaps", as := [i64, i64], rs := [i64], spec := brepDop14OverlapsSpec }
  , { name := "brep_fb64_set_indet", as := [i64], rs := [], spec := brepFb64SetIndetSpec }
  , { name := "brep_fb64_pack", as := [i64, i64, i64, i64, i64], rs := [],
      spec := brepFb64PackSpec }
  , { name := "brep_fb64_from_i64", as := [i64, i64], rs := [], spec := brepFb64FromI64Spec }
  , { name := "brep_fb64_from_f64_bits", as := [i64, i64], rs := [],
      spec := brepFb64FromF64BitsSpec }
  , { name := "brep_fb64_neg", as := [i64, i64], rs := [], spec := brepFb64NegSpec }
  , { name := "brep_fb64_sgn", as := [i64], rs := [i64], spec := brepFb64SgnSpec }
  , { name := "brep_fb64_add", as := [i64, i64, i64], rs := [], spec := brepFb64AddSpec }
  , { name := "brep_fb64_sub", as := [i64, i64, i64], rs := [], spec := brepFb64SubSpec }
  , { name := "brep_fb64_mul", as := [i64, i64, i64], rs := [], spec := brepFb64MulSpec }
  , { name := "brep_fb64_sqr", as := [i64, i64], rs := [], spec := brepFb64SqrSpec }
  , { name := "brep_fb64_from_key_interval", as := [i64, i64, i64, i64], rs := [],
      spec := brepFb64FromKeyIntervalSpec }
  , { name := "brep_fb64_implicit_disjoint", as := [i64, i64, i64], rs := [i64],
      spec := brepFb64ImplicitDisjointSpec }
  , { name := "brep_orient2d_i128", as := [i64, i64, i64, i64, i64, i64], rs := [i64],
      spec := brepOrient2dI128Spec }
  ]

@[expose] public def brepTier0Env : Env :=
  Env.ofTable brepTier0Specs

end LeanQbe.T.Examples.BRep.Spec
