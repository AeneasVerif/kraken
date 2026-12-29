module

public import Kraken.Float.Examples.Curve25519.Common

@[expose] public section

/-!
# Curve25519/FP64: Verified Line-by-Line Transcription of DJB's `fp64` Field Arithmetic

Faithful line-by-line transcription and verification of Daniel J. Bernstein's original
IEEE 754 `binary64` (53-bit significand, 12-limb radix-$2^{21.25}$) Curve25519 arithmetic
from his Fall 2006 Fields Institute course (*High-speed cryptography*, `cr.yp.to/highspeed/fall2006.html`):
- `curve25519_mul` (`fall2006/curve25519_mul.q`): 12-limb Karatsuba polynomial multiplication
  (114 `fadd` + 142 `fmul`).
- `curve25519_modp` (`fall2006/curve25519_modp.q`): 23-limb to 12-limb reduction modulo $2^{255}-19$
  using `scale = 19 * 2^(-255)` (11 `fadd` + 11 `fmul`).
- `curve25519_carry` (`fall2006/curve25519_carry.q`): interleaved reduction modulo $2^{255}-19$
  and 13-step carry propagation using `alpha_k = 3 * 2^(k+51)` (63 `fadd` + 11 `fmul`).
- `curve25519_mulcarry`: complete multiplication modulo $2^{255}-19$ (`mul` followed by `carry`).

**Soundness across all rounding modes & DAZ/FTZ:**
Verified directly on `NondetNormalFloat` (`fp64 := Float.Model.Format.binary64`), which holds
simultaneously across all 6 IEEE 754 rounding modes and all DAZ/FTZ configurations — even for
inputs that are sums/differences of two reduced Curve25519 elements (`MulInput12`), matching
every call in the Curve25519 Montgomery ladder.
-/

namespace Curve25519.FP64

open NondetFloatCore NondetNormalFloat WPTactic Curve25519

set_option backward.grind.normalizer false



/-- 12-limb radix-$2^{21.25}$ floating-point representation (`h_0, h_22, ..., h_234`). -/
structure Limbs12 where
  (l0 l22 l43 l64 l85 l107 l128 l149 l170 l192 l213 l234 : Bits fp64)

/-- 23-limb unreduced product representation (`h_0, h_22, ..., h_468`). -/
structure Limbs23 where
  (l0 l22 l43 l64 l85 l107 l128 l149 l170 l192 l213 l234 : Bits fp64)
  (l255 l277 l298 l319 l340 l362 l383 l404 l425 l447 l468 : Bits fp64)

/-- Scaled integer coefficients `(f_0 / 2^0, f_22 / 2^22, ..., f_234 / 2^234)`. -/
structure IntLimbs12 where
  (l0 l22 l43 l64 l85 l107 l128 l149 l170 l192 l213 l234 : Int)

/-- Scaled integer coefficients `(h_0 / 2^0, h_22 / 2^22, ..., h_468 / 2^468)`. -/
structure IntLimbs23 where
  (l0 l22 l43 l64 l85 l107 l128 l149 l170 l192 l213 l234 : Int)
  (l255 l277 l298 l319 l340 l362 l383 l404 l425 l447 l468 : Int)

/-- Integer value represented by 12 scaled limbs. -/
def eval12 (m : IntLimbs12) : Int :=
  m.l0 + 2^22 * m.l22 + 2^43 * m.l43 + 2^64 * m.l64 + 2^85 * m.l85 + 2^107 * m.l107 +
  2^128 * m.l128 + 2^149 * m.l149 + 2^170 * m.l170 + 2^192 * m.l192 + 2^213 * m.l213 + 2^234 * m.l234

/-- Integer value represented by 23 scaled limbs. -/
def eval23 (m : IntLimbs23) : Int :=
  m.l0 + 2^22 * m.l22 + 2^43 * m.l43 + 2^64 * m.l64 + 2^85 * m.l85 + 2^107 * m.l107 +
  2^128 * m.l128 + 2^149 * m.l149 + 2^170 * m.l170 + 2^192 * m.l192 + 2^213 * m.l213 + 2^234 * m.l234 +
  2^255 * m.l255 + 2^277 * m.l277 + 2^298 * m.l298 + 2^319 * m.l319 + 2^340 * m.l340 + 2^362 * m.l362 +
  2^383 * m.l383 + 2^404 * m.l404 + 2^425 * m.l425 + 2^447 * m.l447 + 2^468 * m.l468

/-- Exact floating-point representation predicate for 12 limbs. -/
def Rep12 (m : IntLimbs12) (x : Limbs12) : Prop :=
  Rep fp64 0 m.l0 x.l0 ∧ Rep fp64 22 m.l22 x.l22 ∧ Rep fp64 43 m.l43 x.l43 ∧
  Rep fp64 64 m.l64 x.l64 ∧ Rep fp64 85 m.l85 x.l85 ∧ Rep fp64 107 m.l107 x.l107 ∧
  Rep fp64 128 m.l128 x.l128 ∧ Rep fp64 149 m.l149 x.l149 ∧ Rep fp64 170 m.l170 x.l170 ∧
  Rep fp64 192 m.l192 x.l192 ∧ Rep fp64 213 m.l213 x.l213 ∧ Rep fp64 234 m.l234 x.l234

/-- Exact floating-point representation predicate for 23 limbs. -/
def Rep23 (m : IntLimbs23) (x : Limbs23) : Prop :=
  Rep fp64 0 m.l0 x.l0 ∧ Rep fp64 22 m.l22 x.l22 ∧ Rep fp64 43 m.l43 x.l43 ∧
  Rep fp64 64 m.l64 x.l64 ∧ Rep fp64 85 m.l85 x.l85 ∧ Rep fp64 107 m.l107 x.l107 ∧
  Rep fp64 128 m.l128 x.l128 ∧ Rep fp64 149 m.l149 x.l149 ∧ Rep fp64 170 m.l170 x.l170 ∧
  Rep fp64 192 m.l192 x.l192 ∧ Rep fp64 213 m.l213 x.l213 ∧ Rep fp64 234 m.l234 x.l234 ∧
  Rep fp64 255 m.l255 x.l255 ∧ Rep fp64 277 m.l277 x.l277 ∧ Rep fp64 298 m.l298 x.l298 ∧
  Rep fp64 319 m.l319 x.l319 ∧ Rep fp64 340 m.l340 x.l340 ∧ Rep fp64 362 m.l362 x.l362 ∧
  Rep fp64 383 m.l383 x.l383 ∧ Rep fp64 404 m.l404 x.l404 ∧ Rep fp64 425 m.l425 x.l425 ∧
  Rep fp64 447 m.l447 x.l447 ∧ Rep fp64 468 m.l468 x.l468

/-- Reduced output invariant after `curve25519_carry` under all-6-modes faithful rounding. -/
def Reduced12 (m : IntLimbs12) : Prop :=
  Bnd (2^22 - 1) m.l0 ∧ Bnd (2^21 - 1) m.l22 ∧ Bnd (2^21 - 1) m.l43 ∧
  Bnd (2^21 - 1) m.l64 ∧ Bnd (2^22 - 1) m.l85 ∧ Bnd (2^21 - 1) m.l107 ∧
  Bnd (2^21 - 1) m.l128 ∧ Bnd (2^21 - 1) m.l149 ∧ Bnd (2^22 - 1) m.l170 ∧
  Bnd (2^21 - 1) m.l192 ∧ Bnd (2^21 + 2^10) m.l213 ∧ Bnd (2^21 - 1) m.l234

/-- Input invariant for `curve25519_mul` / `curve25519_mulcarry`: up to 2× `Reduced12`
(covering both direct outputs and sums/differences `a ± b` in the Montgomery ladder!). -/
def MulInput12 (m : IntLimbs12) : Prop :=
  Bnd (2 * (2^22 - 1)) m.l0 ∧ Bnd (2 * (2^21 - 1)) m.l22 ∧ Bnd (2 * (2^21 - 1)) m.l43 ∧
  Bnd (2 * (2^21 - 1)) m.l64 ∧ Bnd (2 * (2^22 - 1)) m.l85 ∧ Bnd (2 * (2^21 - 1)) m.l107 ∧
  Bnd (2 * (2^21 - 1)) m.l128 ∧ Bnd (2 * (2^21 - 1)) m.l149 ∧ Bnd (2 * (2^22 - 1)) m.l170 ∧
  Bnd (2 * (2^21 - 1)) m.l192 ∧ Bnd (2 * (2^21 + 2^10)) m.l213 ∧ Bnd (2 * (2^21 - 1)) m.l234

/-- Schoolbook 23-limb product bounds produced by `curve25519_mul` on `MulInput12` inputs. -/
def CarryInput23 (m : IntLimbs23) : Prop :=
  Bnd (4 * 2^44) m.l0 ∧ Bnd (4 * 2^44 + 2^36) m.l22 ∧ Bnd (6 * 2^44 + 2^38) m.l43 ∧
  Bnd (8 * 2^44 + 2^38) m.l64 ∧ Bnd (14 * 2^44 + 2^38) m.l85 ∧ Bnd (10 * 2^44 + 2^38) m.l107 ∧
  Bnd (13 * 2^44 + 2^38) m.l128 ∧ Bnd (16 * 2^44 + 2^38) m.l149 ∧ Bnd (24 * 2^44 + 2^38) m.l170 ∧
  Bnd (16 * 2^44 + 2^38) m.l192 ∧ Bnd (20 * 2^44 + 2^38) m.l213 ∧ Bnd (24 * 2^44 + 2^39) m.l234 ∧
  Bnd (26 * 2^44 + 2^39) m.l255 ∧ Bnd (14 * 2^44 + 2^38) m.l277 ∧ Bnd (15 * 2^44 + 2^39) m.l298 ∧
  Bnd (16 * 2^44 + 2^39) m.l319 ∧ Bnd (16 * 2^44 + 2^39) m.l340 ∧ Bnd (8 * 2^44 + 2^38) m.l362 ∧
  Bnd (8 * 2^44 + 2^38) m.l383 ∧ Bnd (8 * 2^44 + 2^38) m.l404 ∧ Bnd (6 * 2^44 + 2^38) m.l425 ∧
  Bnd (2 * 2^44 + 2^38) m.l447 ∧ Bnd (2^44 + 2^36) m.l468


theorem reduced12_imp_mulInput12 {m : IntLimbs12} (h : Reduced12 m) : MulInput12 m := by
  grind [Reduced12, MulInput12]

/-! ## Line-by-Line Transcription of `fall2006/curve25519_mul.q` -/

set_option maxRecDepth 2048 in
def curve25519_mul (f g : Limbs12) : WP Limbs23 := fun Q =>
  let f0 := f.l0; let f22 := f.l22; let f43 := f.l43;
  let f64 := f.l64; let f85 := f.l85; let f107 := f.l107;
  let g0 := g.l0; let g22 := g.l22; let g43 := g.l43;
  let g64 := g.l64; let g85 := g.l85; let g107 := g.l107;

  mul f0 g0 fun h0 =>

  mul f0 g22 fun h22 =>
  mul f22 g0 fun f22g0 =>
  add h22 f22g0 fun h22 =>

  mul f0 g43 fun h43 =>
  mul f22 g22 fun f22g22 =>
  add h43 f22g22 fun h43 =>
  mul f43 g0 fun f43g0 =>
  add h43 f43g0 fun h43 =>

  mul f0 g64 fun h64 =>
  mul f22 g43 fun f22g43 =>
  add h64 f22g43 fun h64 =>
  mul f43 g22 fun f43g22 =>
  add h64 f43g22 fun h64 =>
  mul f64 g0 fun f64g0 =>
  add h64 f64g0 fun h64 =>

  mul f0 g85 fun h85 =>
  mul f22 g64 fun f22g64 =>
  add h85 f22g64 fun h85 =>
  mul f43 g43 fun f43g43 =>
  add h85 f43g43 fun h85 =>
  mul f64 g22 fun f64g22 =>
  add h85 f64g22 fun h85 =>
  mul f85 g0 fun f85g0 =>
  add h85 f85g0 fun h85 =>

  mul f0 g107 fun h107 =>
  mul f22 g85 fun f22g85 =>
  add h107 f22g85 fun h107 =>
  mul f43 g64 fun f43g64 =>
  add h107 f43g64 fun h107 =>
  mul f64 g43 fun f64g43 =>
  add h107 f64g43 fun h107 =>
  mul f85 g22 fun f85g22 =>
  add h107 f85g22 fun h107 =>
  mul f107 g0 fun f107g0 =>
  add h107 f107g0 fun h107 =>

  fpConst fp64 1 127 fun two127 =>
  fpConst fp64 1 (-127) fun twom127 =>

  let f128 := f.l128; let f149 := f.l149; let f170 := f.l170;
  let f192 := f.l192; let f213 := f.l213; let f234 := f.l234;

  mul twom127 f128 fun u0 =>
  mul twom127 f149 fun u22 =>
  mul twom127 f170 fun u43 =>
  mul twom127 f192 fun u64 =>
  mul twom127 f213 fun u85 =>
  mul twom127 f234 fun u107 =>

  add u0 f0 fun u0 =>
  add u22 f22 fun u22 =>
  add u43 f43 fun u43 =>
  add u64 f64 fun u64 =>
  add u85 f85 fun u85 =>
  add u107 f107 fun u107 =>

  let g128 := g.l128; let g149 := g.l149; let g170 := g.l170;
  let g192 := g.l192; let g213 := g.l213; let g234 := g.l234;

  mul twom127 g128 fun v0 =>
  mul twom127 g149 fun v22 =>
  mul twom127 g170 fun v43 =>
  mul twom127 g192 fun v64 =>
  mul twom127 g213 fun v85 =>
  mul twom127 g234 fun v107 =>

  add v0 g0 fun v0 =>
  add v22 g22 fun v22 =>
  add v43 g43 fun v43 =>
  add v64 g64 fun v64 =>
  add v85 g85 fun v85 =>
  add v107 g107 fun v107 =>

  mul u0 v0 fun w0 =>
  mul u0 v22 fun w22 =>
  mul u0 v43 fun w43 =>
  mul u0 v64 fun w64 =>
  mul u0 v85 fun w85 =>
  mul u0 v107 fun w107 =>

  mul u22 v0 fun u22v0 =>
  mul u22 v22 fun u22v22 =>
  mul u22 v43 fun u22v43 =>
  mul u22 v64 fun u22v64 =>
  mul u22 v85 fun u22v85 =>
  mul u22 v107 fun w128 =>

  add w22 u22v0 fun w22 =>
  add w43 u22v22 fun w43 =>
  add w64 u22v43 fun w64 =>
  add w85 u22v64 fun w85 =>
  add w107 u22v85 fun w107 =>

  mul u43 v0 fun u43v0 =>
  mul u43 v22 fun u43v22 =>
  mul u43 v43 fun u43v43 =>
  mul u43 v64 fun u43v64 =>
  mul u43 v85 fun u43v85 =>
  mul u43 v107 fun w149 =>

  add w43 u43v0 fun w43 =>
  add w64 u43v22 fun w64 =>
  add w85 u43v43 fun w85 =>
  add w107 u43v64 fun w107 =>
  add w128 u43v85 fun w128 =>

  mul u64 v0 fun u64v0 =>
  mul u64 v22 fun u64v22 =>
  mul u64 v43 fun u64v43 =>
  mul u64 v64 fun u64v64 =>
  mul u64 v85 fun u64v85 =>
  mul u64 v107 fun w170 =>

  add w64 u64v0 fun w64 =>
  add w85 u64v22 fun w85 =>
  add w107 u64v43 fun w107 =>
  add w128 u64v64 fun w128 =>
  add w149 u64v85 fun w149 =>

  mul u85 v0 fun u85v0 =>
  mul u85 v22 fun u85v22 =>
  mul u85 v43 fun u85v43 =>
  mul u85 v64 fun u85v64 =>
  mul u85 v85 fun u85v85 =>
  mul u85 v107 fun w192 =>

  add w85 u85v0 fun w85 =>
  add w107 u85v22 fun w107 =>
  add w128 u85v43 fun w128 =>
  add w149 u85v64 fun w149 =>
  add w170 u85v85 fun w170 =>

  mul u107 v0 fun u107v0 =>
  mul u107 v22 fun u107v22 =>
  mul u107 v43 fun u107v43 =>
  mul u107 v64 fun u107v64 =>
  mul u107 v85 fun u107v85 =>
  mul u107 v107 fun w213 =>

  add w107 u107v0 fun w107 =>
  add w128 u107v22 fun w128 =>
  add w149 u107v43 fun w149 =>
  add w170 u107v64 fun w170 =>
  add w192 u107v85 fun w192 =>

  sub w0 h0 fun h128 =>
  sub w22 h22 fun h149 =>
  sub w43 h43 fun h170 =>
  sub w64 h64 fun h192 =>
  sub w85 h85 fun h213 =>
  sub w107 h107 fun h234 =>

  mul f128 g128 fun k128 =>
  mul f128 g149 fun k149 =>
  mul f128 g170 fun k170 =>
  mul f128 g192 fun k192 =>
  mul f128 g213 fun k213 =>

  mul f149 g128 fun f149g128 =>
  add k149 f149g128 fun k149 =>
  mul f149 g149 fun f149g149 =>
  add k170 f149g149 fun k170 =>
  mul f149 g170 fun f149g170 =>
  add k192 f149g170 fun k192 =>
  mul f149 g192 fun f149g192 =>
  add k213 f149g192 fun k213 =>

  mul f170 g128 fun f170g128 =>
  add k170 f170g128 fun k170 =>
  mul f170 g149 fun f170g149 =>
  add k192 f170g149 fun k192 =>
  mul f170 g170 fun f170g170 =>
  add k213 f170g170 fun k213 =>

  mul f192 g128 fun f192g128 =>
  add k192 f192g128 fun k192 =>
  mul f192 g149 fun f192g149 =>
  add k213 f192g149 fun k213 =>

  mul f213 g128 fun f213g128 =>
  add k213 f213g128 fun k213 =>

  mul k128 twom127 fun k128 =>
  mul k149 twom127 fun k149 =>
  mul k170 twom127 fun k170 =>
  mul k192 twom127 fun k192 =>
  mul k213 twom127 fun k213 =>

  mul f22 g107 fun f22g107 =>
  sub f22g107 k128 fun k128 =>

  mul f43 g85 fun f43g85 =>
  add k128 f43g85 fun k128 =>
  mul f43 g107 fun f43g107 =>
  sub f43g107 k149 fun k149 =>

  mul f64 g64 fun f64g64 =>
  add k128 f64g64 fun k128 =>
  mul f64 g85 fun f64g85 =>
  add k149 f64g85 fun k149 =>
  mul f64 g107 fun f64g107 =>
  sub f64g107 k170 fun k170 =>

  mul f85 g43 fun f85g43 =>
  add k128 f85g43 fun k128 =>
  mul f85 g64 fun f85g64 =>
  add k149 f85g64 fun k149 =>
  mul f85 g85 fun f85g85 =>
  add k170 f85g85 fun k170 =>
  mul f85 g107 fun f85g107 =>
  sub f85g107 k192 fun k192 =>

  mul f107 g22 fun f107g22 =>
  add k128 f107g22 fun k128 =>
  mul f107 g43 fun f107g43 =>
  add k149 f107g43 fun k149 =>
  mul f107 g64 fun f107g64 =>
  add k170 f107g64 fun k170 =>
  mul f107 g85 fun f107g85 =>
  add k192 f107g85 fun k192 =>
  mul f107 g107 fun f107g107 =>
  sub f107g107 k213 fun k213 =>

  sub w128 k128 fun h255 =>
  sub w149 k149 fun h277 =>
  sub w170 k170 fun h298 =>
  sub w192 k192 fun h319 =>
  sub w213 k213 fun h340 =>

  mul h128 two127 fun h128 =>
  add h128 k128 fun h128 =>
  mul h149 two127 fun h149 =>
  add h149 k149 fun h149 =>
  mul h170 two127 fun h170 =>
  add h170 k170 fun h170 =>
  mul h192 two127 fun h192 =>
  add h192 k192 fun h192 =>
  mul h213 two127 fun h213 =>
  add h213 k213 fun h213 =>

  mul f128 g234 fun h362 =>
  mul f149 g213 fun f149g213 =>
  add h362 f149g213 fun h362 =>
  mul f170 g192 fun f170g192 =>
  add h362 f170g192 fun h362 =>
  mul f192 g170 fun f192g170 =>
  add h362 f192g170 fun h362 =>
  mul f213 g149 fun f213g149 =>
  add h362 f213g149 fun h362 =>
  mul f234 g128 fun f234g128 =>
  add h362 f234g128 fun h362 =>

  mul f149 g234 fun h383 =>
  mul f170 g213 fun f170g213 =>
  add h383 f170g213 fun h383 =>
  mul f192 g192 fun f192g192 =>
  add h383 f192g192 fun h383 =>
  mul f213 g170 fun f213g170 =>
  add h383 f213g170 fun h383 =>
  mul f234 g149 fun f234g149 =>
  add h383 f234g149 fun h383 =>

  mul f170 g234 fun h404 =>
  mul f192 g213 fun f192g213 =>
  add h404 f192g213 fun h404 =>
  mul f213 g192 fun f213g192 =>
  add h404 f213g192 fun h404 =>
  mul f234 g170 fun f234g170 =>
  add h404 f234g170 fun h404 =>

  mul f192 g234 fun h425 =>
  mul f213 g213 fun f213g213 =>
  add h425 f213g213 fun h425 =>
  mul f234 g192 fun f234g192 =>
  add h425 f234g192 fun h425 =>

  mul f213 g234 fun h447 =>
  mul f234 g213 fun f234g213 =>
  add h447 f234g213 fun h447 =>

  mul f234 g234 fun h468 =>

  mul twom127 h362 fun twom127h362 =>
  mul twom127 h383 fun twom127h383 =>
  mul twom127 h404 fun twom127h404 =>
  mul twom127 h425 fun twom127h425 =>
  mul twom127 h447 fun twom127h447 =>
  mul twom127 h468 fun twom127h468 =>

  mul h234 two127 fun h234 =>
  sub h234 twom127h362 fun h234 =>

  mul h255 two127 fun h255 =>
  sub h255 twom127h383 fun h255 =>

  mul h277 two127 fun h277 =>
  sub h277 twom127h404 fun h277 =>

  mul h298 two127 fun h298 =>
  sub h298 twom127h425 fun h298 =>

  mul h319 two127 fun h319 =>
  sub h319 twom127h447 fun h319 =>

  mul h340 two127 fun h340 =>
  sub h340 twom127h468 fun h340 =>

  Q (⟨h0, h22, h43, h64, h85, h107, h128, h149, h170, h192, h213, h234,
        h255, h277, h298, h319, h340, h362, h383, h404, h425, h447, h468⟩)

/-! ## Line-by-Line Transcription of `fall2006/curve25519_modp.q` -/

def curve25519_modp (h : Limbs23) : WP Limbs12 := fun Q =>
  let h0 := h.l0; let h22 := h.l22; let h43 := h.l43; let h64 := h.l64;
  let h85 := h.l85; let h107 := h.l107; let h128 := h.l128; let h149 := h.l149;
  let h170 := h.l170; let h192 := h.l192; let h213 := h.l213; let r234 := h.l234;
  let h255 := h.l255; let h277 := h.l277; let h298 := h.l298; let h319 := h.l319;
  let h340 := h.l340; let h362 := h.l362; let h383 := h.l383; let h468 := h.l468;
  let h404 := h.l404; let h425 := h.l425; let h447 := h.l447;

  fpConst fp64 19 (-255) fun scale =>

  mul scale h255 fun r0 =>
  mul scale h277 fun r22 =>
  mul scale h298 fun r43 =>
  mul scale h319 fun r64 =>
  mul scale h340 fun r85 =>
  mul scale h362 fun r107 =>
  mul scale h383 fun r128 =>
  mul scale h404 fun r149 =>
  mul scale h425 fun r170 =>
  mul scale h447 fun r192 =>
  mul scale h468 fun r213 =>

  add r0 h0 fun r0 =>
  add r22 h22 fun r22 =>
  add r43 h43 fun r43 =>
  add r64 h64 fun r64 =>
  add r85 h85 fun r85 =>
  add r107 h107 fun r107 =>
  add r128 h128 fun r128 =>
  add r149 h149 fun r149 =>
  add r170 h170 fun r170 =>
  add r192 h192 fun r192 =>
  add r213 h213 fun r213 =>

  Q ⟨r0, r22, r43, r64, r85, r107, r128, r149, r170, r192, r213, r234⟩

/-! ## Line-by-Line Transcription of `fall2006/curve25519_carry.q` -/

def curve25519_carry (h : Limbs23) : WP Limbs12 := fun Q =>
  let h0 := h.l0; let h22 := h.l22; let h43 := h.l43; let h64 := h.l64;
  let h85 := h.l85; let h107 := h.l107; let h128 := h.l128; let h149 := h.l149;
  let h170 := h.l170; let h192 := h.l192; let h213 := h.l213; let h234 := h.l234;
  let h255 := h.l255; let h277 := h.l277; let h298 := h.l298; let h319 := h.l319;
  let h340 := h.l340; let h362 := h.l362; let h383 := h.l383; let h468 := h.l468;
  let h404 := h.l404; let h425 := h.l425; let h447 := h.l447;

  fpConst fp64 19 (-255) fun scale =>
  fpConst fp64 3 264 fun alpha213 =>
  fpConst fp64 3 285 fun alpha234 =>
  fpConst fp64 3 306 fun alpha255 =>

  mul h447 scale fun h447 =>
  add h192 h447 fun h192 =>
  mul h468 scale fun h468 =>
  add h213 h468 fun h213 =>

  add h192 alpha213 fun closest213 =>
  sub closest213 alpha213 fun closest213 =>
  sub h192 closest213 fun h192 =>
  add h213 closest213 fun h213 =>

  add h213 alpha234 fun closest234 =>
  sub closest234 alpha234 fun closest234 =>
  sub h213 closest234 fun h213 =>
  add h234 closest234 fun h234 =>

  add h234 alpha255 fun closest255 =>
  sub closest255 alpha255 fun closest255 =>
  sub h234 closest255 fun h234 =>
  add h255 closest255 fun h255 =>

  mul h255 scale fun h255 =>
  add h0 h255 fun h0 =>
  mul h277 scale fun h277 =>
  add h22 h277 fun h22 =>
  mul h298 scale fun h298 =>
  add h43 h298 fun h43 =>
  mul h319 scale fun h319 =>
  add h64 h319 fun h64 =>
  mul h340 scale fun h340 =>
  add h85 h340 fun h85 =>
  mul h362 scale fun h362 =>
  add h107 h362 fun h107 =>
  mul h383 scale fun h383 =>
  add h128 h383 fun h128 =>
  mul h404 scale fun h404 =>
  add h149 h404 fun h149 =>
  mul h425 scale fun h425 =>
  add h170 h425 fun h170 =>

  fpConst fp64 3 73 fun alpha22 =>
  fpConst fp64 3 94 fun alpha43 =>
  fpConst fp64 3 115 fun alpha64 =>
  fpConst fp64 3 136 fun alpha85 =>
  fpConst fp64 3 158 fun alpha107 =>
  fpConst fp64 3 179 fun alpha128 =>
  fpConst fp64 3 200 fun alpha149 =>
  fpConst fp64 3 221 fun alpha170 =>
  fpConst fp64 3 243 fun alpha192 =>

  add h0 alpha22 fun closest22 =>
  sub closest22 alpha22 fun closest22 =>
  sub h0 closest22 fun h0 =>
  add h22 closest22 fun h22 =>

  add h22 alpha43 fun closest43 =>
  sub closest43 alpha43 fun closest43 =>
  sub h22 closest43 fun h22 =>
  add h43 closest43 fun h43 =>

  add h43 alpha64 fun closest64 =>
  sub closest64 alpha64 fun closest64 =>
  sub h43 closest64 fun h43 =>
  add h64 closest64 fun h64 =>

  add h64 alpha85 fun closest85 =>
  sub closest85 alpha85 fun closest85 =>
  sub h64 closest85 fun h64 =>
  add h85 closest85 fun h85 =>

  add h85 alpha107 fun closest107 =>
  sub closest107 alpha107 fun closest107 =>
  sub h85 closest107 fun h85 =>
  add h107 closest107 fun h107 =>

  add h107 alpha128 fun closest128 =>
  sub closest128 alpha128 fun closest128 =>
  sub h107 closest128 fun h107 =>
  add h128 closest128 fun h128 =>

  add h128 alpha149 fun closest149 =>
  sub closest149 alpha149 fun closest149 =>
  sub h128 closest149 fun h128 =>
  add h149 closest149 fun h149 =>

  add h149 alpha170 fun closest170 =>
  sub closest170 alpha170 fun closest170 =>
  sub h149 closest170 fun h149 =>
  add h170 closest170 fun h170 =>

  add h170 alpha192 fun closest192 =>
  sub closest192 alpha192 fun closest192 =>
  sub h170 closest192 fun h170 =>
  add h192 closest192 fun h192 =>

  add h192 alpha213 fun closest213 =>
  sub closest213 alpha213 fun closest213 =>
  sub h192 closest213 fun h192 =>
  add h213 closest213 fun h213 =>

  Q ⟨h0, h22, h43, h64, h85, h107, h128, h149, h170, h192, h213, h234⟩

/-- Complete Curve25519 `fp64` multiplication modulo $2^{255}-19$ (`curve25519_mulcarry`). -/
def curve25519_mulcarry (f g : Limbs12) : WP Limbs12 := fun Q =>
  curve25519_mul f g fun t =>
  curve25519_carry t Q

/-! ## Correctness Theorems -/

/-- Exact schoolbook 23-limb product of two 12-limb integer representations. -/
def schoolbook23 (f g : IntLimbs12) : IntLimbs23 where
  l0   := f.l0 * g.l0
  l22  := f.l0 * g.l22 + f.l22 * g.l0
  l43  := f.l0 * g.l43 + 2 * f.l22 * g.l22 + f.l43 * g.l0
  l64  := f.l0 * g.l64 + 2 * f.l22 * g.l43 + 2 * f.l43 * g.l22 + f.l64 * g.l0
  l85  := f.l0 * g.l85 + 2 * f.l22 * g.l64 + 2 * f.l43 * g.l43 + 2 * f.l64 * g.l22 + f.l85 * g.l0
  l107 := f.l0 * g.l107 + f.l22 * g.l85 + f.l43 * g.l64 + f.l64 * g.l43 + f.l85 * g.l22 + f.l107 * g.l0
  l128 := f.l0 * g.l128 + 2 * f.l22 * g.l107 + f.l43 * g.l85 + f.l64 * g.l64 + f.l85 * g.l43 + 2 * f.l107 * g.l22 + f.l128 * g.l0
  l149 := f.l0 * g.l149 + 2 * f.l22 * g.l128 + 2 * f.l43 * g.l107 + f.l64 * g.l85 + f.l85 * g.l64 + 2 * f.l107 * g.l43 + 2 * f.l128 * g.l22 + f.l149 * g.l0
  l170 := f.l0 * g.l170 + 2 * f.l22 * g.l149 + 2 * f.l43 * g.l128 + 2 * f.l64 * g.l107 + f.l85 * g.l85 + 2 * f.l107 * g.l64 + 2 * f.l128 * g.l43 + 2 * f.l149 * g.l22 + f.l170 * g.l0
  l192 := f.l0 * g.l192 + f.l22 * g.l170 + f.l43 * g.l149 + f.l64 * g.l128 + f.l85 * g.l107 + f.l107 * g.l85 + f.l128 * g.l64 + f.l149 * g.l43 + f.l170 * g.l22 + f.l192 * g.l0
  l213 := f.l0 * g.l213 + 2 * f.l22 * g.l192 + f.l43 * g.l170 + f.l64 * g.l149 + f.l85 * g.l128 + 2 * f.l107 * g.l107 + f.l128 * g.l85 + f.l149 * g.l64 + f.l170 * g.l43 + 2 * f.l192 * g.l22 + f.l213 * g.l0
  l234 := f.l0 * g.l234 + 2 * f.l22 * g.l213 + 2 * f.l43 * g.l192 + f.l64 * g.l170 + f.l85 * g.l149 + 2 * f.l107 * g.l128 + 2 * f.l128 * g.l107 + f.l149 * g.l85 + f.l170 * g.l64 + 2 * f.l192 * g.l43 + 2 * f.l213 * g.l22 + f.l234 * g.l0
  l255 := 2 * f.l22 * g.l234 + 2 * f.l43 * g.l213 + 2 * f.l64 * g.l192 + f.l85 * g.l170 + 2 * f.l107 * g.l149 + 2 * f.l128 * g.l128 + 2 * f.l149 * g.l107 + f.l170 * g.l85 + 2 * f.l192 * g.l64 + 2 * f.l213 * g.l43 + 2 * f.l234 * g.l22
  l277 := f.l43 * g.l234 + f.l64 * g.l213 + f.l85 * g.l192 + f.l107 * g.l170 + f.l128 * g.l149 + f.l149 * g.l128 + f.l170 * g.l107 + f.l192 * g.l85 + f.l213 * g.l64 + f.l234 * g.l43
  l298 := f.l64 * g.l234 + f.l85 * g.l213 + 2 * f.l107 * g.l192 + f.l128 * g.l170 + f.l149 * g.l149 + f.l170 * g.l128 + 2 * f.l192 * g.l107 + f.l213 * g.l85 + f.l234 * g.l64
  l319 := f.l85 * g.l234 + 2 * f.l107 * g.l213 + 2 * f.l128 * g.l192 + f.l149 * g.l170 + f.l170 * g.l149 + 2 * f.l192 * g.l128 + 2 * f.l213 * g.l107 + f.l234 * g.l85
  l340 := 2 * f.l107 * g.l234 + 2 * f.l128 * g.l213 + 2 * f.l149 * g.l192 + f.l170 * g.l170 + 2 * f.l192 * g.l149 + 2 * f.l213 * g.l128 + 2 * f.l234 * g.l107
  l362 := f.l128 * g.l234 + f.l149 * g.l213 + f.l170 * g.l192 + f.l192 * g.l170 + f.l213 * g.l149 + f.l234 * g.l128
  l383 := f.l149 * g.l234 + f.l170 * g.l213 + 2 * f.l192 * g.l192 + f.l213 * g.l170 + f.l234 * g.l149
  l404 := f.l170 * g.l234 + 2 * f.l192 * g.l213 + 2 * f.l213 * g.l192 + f.l234 * g.l170
  l425 := 2 * f.l192 * g.l234 + 2 * f.l213 * g.l213 + 2 * f.l234 * g.l192
  l447 := f.l213 * g.l234 + f.l234 * g.l213
  l468 := f.l234 * g.l234


theorem eval23_schoolbook (f g : IntLimbs12) :
    eval23 (schoolbook23 f g) = eval12 f * eval12 g := by
  unfold eval23 eval12 schoolbook23; grind

theorem schoolbook23_bounds {f g : IntLimbs12} (hf : MulInput12 f) (hg : MulInput12 g) :
    CarryInput23 (schoolbook23 f g) := by
  revert hf hg; simp only [MulInput12, CarryInput23, schoolbook23, and_imp]; intros
  split_and <;> solve_bnd

set_option maxRecDepth 2048 in
/-- `curve25519_mul` computes the exact 23-limb schoolbook polynomial product with zero rounding error. -/
theorem curve25519_mul_correct (f g : Limbs12) (mf mg : IntLimbs12)
    (hf : Rep12 mf f) (hg : Rep12 mg g)
    (hbf : MulInput12 mf) (hbg : MulInput12 mg)
    {Q : Limbs23 → Prop}
    (hQ : ∀ h, Rep23 (schoolbook23 mf mg) h →
      CarryInput23 (schoolbook23 mf mg) →
      eval23 (schoolbook23 mf mg) = eval12 mf * eval12 mg → Q h) :
    curve25519_mul f g Q := by
  have hProdBounds := schoolbook23_bounds hbf hbg
  cases f; cases g
  revert hf hg hbf hbg; simp only [Rep12, MulInput12, and_imp]; intros
  unfold curve25519_mul; step_fp
  apply hQ _ _ hProdBounds (eval23_schoolbook ..)
  dsimp only [Rep23, schoolbook23]
  split_and <;> (apply rep_align; with_reducible assumption; grobner)

/-- `curve25519_modp` reduces 23 limbs to 12 limbs modulo $2^{255}-19$. -/
theorem curve25519_modp_correct (h : Limbs23) (mh : IntLimbs23)
    (hh : Rep23 mh h) (hbh : CarryInput23 mh) :
    curve25519_modp h fun r =>
      ∃ mr, Rep12 mr r ∧ eval12 mr % ↑P = eval23 mh % ↑P := by
  cases h; revert hh hbh
  prove_modp curve25519_modp [Rep23, CarryInput23, Rep12, eval12, eval23]

/-- `curve25519_carry` reduces 23 limbs to 12 `Reduced12` limbs modulo $2^{255}-19$. -/
theorem curve25519_carry_correct (h : Limbs23) (mh : IntLimbs23)
    (hh : Rep23 mh h) (hbh : CarryInput23 mh)
    {Q : Limbs12 → Prop}
    (hQ : ∀ r, (∃ mr, Rep12 mr r ∧ Reduced12 mr ∧
      eval12 mr % ↑P = eval23 mh % ↑P) → Q r) :
    curve25519_carry h Q := by
  cases h; revert hh hbh
  prove_modp curve25519_carry [Rep23, CarryInput23, Rep12, Reduced12, eval12, eval23]

/-- End-to-end correctness and closed-invariant theorem for `curve25519_mulcarry`. -/
theorem curve25519_mulcarry_correct (f g : Limbs12) (mf mg : IntLimbs12)
    (hf : Rep12 mf f) (hg : Rep12 mg g)
    (hbf : MulInput12 mf) (hbg : MulInput12 mg) :
    curve25519_mulcarry f g fun r =>
      ∃ mr, Rep12 mr r ∧ Reduced12 mr ∧
        eval12 mr % ↑P = (eval12 mf * eval12 mg) % ↑P :=
  curve25519_mul_correct f g mf mg hf hg hbf hbg fun _ hProdRep hProdBnd hProdEval =>
    curve25519_carry_correct _ _ hProdRep hProdBnd fun _ hCarry => hProdEval ▸ hCarry

end Curve25519.FP64
