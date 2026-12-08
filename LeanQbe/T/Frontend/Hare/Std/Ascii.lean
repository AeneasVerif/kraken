/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Endian
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `ascii` Module & Shared Loop Kit (`Hare.Std.Ascii`)

Implements Hare's `ascii` standard library package (`valid`, `isdigit`, `isxdigit`, `isupper`,
`islower`, `isalpha`, `isalnum`, `isspace`, `isprint`, `iscntrl`, `ispunct`, `tolower`, `toupper`,
`validstr`, `strcasecmp`) in verified Hare Core PHOAS with branchless constant-time arithmetic
and zero `.rodata` lookup tables, compiled via `ClosedModule.toT_ok <= std3` with zero runtime
aborts (`A := fun _ _ => False`).

Also exports shared `loop_inv_of_measure`, `wp_cmp_and`, `wp_cmp_or`, and `errInvalid` helpers
reused across downstream `LeanQbe.T.Frontend.Hare.Std.*` packages.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

@[expose] public section

/-! ## 1. Shared Error & Combinator Helpers -/

/-- Nominal Hare error type for malformed encoded input (`!void`). -/
def errInvalid : HareTy := .alias "invalid" (.err .void)

/-! ## 2. Pure Mathematical Specification (`ascii`) -/

/-- Byte is a 7-bit ASCII value (`0 ≤ b < 128`). -/
def asciiIsValidByte (b : UInt8) : Bool := b.toNat < 128

/-- Byte is an ASCII decimal digit `'0'..'9'`. -/
def asciiIsDigitByte (b : UInt8) : Bool := 48 ≤ b.toNat && b.toNat ≤ 57

/-- Byte is an ASCII uppercase letter `'A'..'Z'`. -/
def asciiIsUpperByte (b : UInt8) : Bool := 65 ≤ b.toNat && b.toNat ≤ 90

/-- Byte is an ASCII lowercase letter `'a'..'z'`. -/
def asciiIsLowerByte (b : UInt8) : Bool := 97 ≤ b.toNat && b.toNat ≤ 122

/-- Byte is an ASCII alphabetic character (`'A'..'Z'` or `'a'..'z'`). -/
def asciiIsAlphaByte (b : UInt8) : Bool :=
  asciiIsUpperByte b || asciiIsLowerByte b

/-- Byte is an ASCII alphanumeric character. -/
def asciiIsAlnumByte (b : UInt8) : Bool :=
  asciiIsAlphaByte b || asciiIsDigitByte b

/-- Byte is an ASCII hexadecimal digit `'0'..'9'`, `'A'..'F'`, `'a'..'f'`. -/
def asciiIsXdigitByte (b : UInt8) : Bool :=
  asciiIsDigitByte b || (65 ≤ b.toNat && b.toNat ≤ 70) || (97 ≤ b.toNat && b.toNat ≤ 102)

/-- Byte is ASCII whitespace (`' '`, `'\t'`, `'\n'`, `'\v'`, `'\f'`, `'\r'`). -/
def asciiIsSpaceByte (b : UInt8) : Bool :=
  b.toNat == 32 || (9 ≤ b.toNat && b.toNat ≤ 13)

/-- Byte is a printable 7-bit ASCII character (`0x20..0x7e`). -/
def asciiIsPrintByte (b : UInt8) : Bool := 32 ≤ b.toNat && b.toNat ≤ 126

/-- Byte is an ASCII control character (`0x00..0x1f` or `0x7f`). -/
def asciiIsCntrlByte (b : UInt8) : Bool := b.toNat < 32 || b.toNat == 127

/-- Byte is printable non-space non-alphanumeric ASCII punctuation. -/
def asciiIsPunctByte (b : UInt8) : Bool :=
  asciiIsPrintByte b && b.toNat != 32 && !asciiIsAlnumByte b

/-- Convert uppercase ASCII letter to lowercase; leave all other bytes unchanged. -/
def asciiToLowerByte (b : UInt8) : UInt8 :=
  if asciiIsUpperByte b then UInt8.ofNat (b.toNat + 32) else b

/-- Convert lowercase ASCII letter to uppercase; leave all other bytes unchanged. -/
def asciiToUpperByte (b : UInt8) : UInt8 :=
  if asciiIsLowerByte b then UInt8.ofNat (b.toNat - 32) else b

/-- True iff every byte in `bs` is valid 7-bit ASCII (`< 128`). -/
def asciiValidStr (bs : List UInt8) : Bool := bs.all asciiIsValidByte

/-- Pure ASCII case-insensitive lexicographical comparison returning `-1`, `0`, or `1`. -/
def asciiStrCaseCmpAux : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs =>
      let la := (asciiToLowerByte a).toNat
      let lb := (asciiToLowerByte b).toNat
      if la < lb then -1
      else if lb < la then 1
      else asciiStrCaseCmpAux as bs

/-- `i32` result of `ascii_strcasecmp`. -/
def asciiStrCaseCmpBV (as bs : List UInt8) : BitVec 32 :=
  let r := asciiStrCaseCmpAux as bs
  if r = -1 then BitVec.ofInt 32 (-1)
  else if r = 1 then 1#32
  else 0#32

/-! ## 3. Branchless Constant-Time Hare Core `ascii` AST (`asciiMod`) -/

/-- Branchless range check `lo ≤ b ≤ hi` for unsigned `u8` via `(b - lo) ≤ (hi - lo)`. -/
def asciiInRangeExpr {V L F retTy} (lo hi : UInt8) (b : Expr V L F retTy .u8) :
    Expr V L F retTy .bool :=
  Builders.cmp .le (Builders.sub b (u8 (BitVec.ofNat 8 lo.toNat)))
    (u8 (BitVec.ofNat 8 (hi - lo).toNat))

/-- Branchless Hare Core expression for `ascii.valid`. -/
def asciiValidExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  b <ₕ u8 0x80#8

/-- Branchless Hare Core expression for `ascii.isdigit`. -/
def asciiIsDigitExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  asciiInRangeExpr 48 57 b

/-- Branchless Hare Core expression for `ascii.isupper`. -/
def asciiIsUpperExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  asciiInRangeExpr 65 90 b

/-- Branchless Hare Core expression for `ascii.islower`. -/
def asciiIsLowerExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  asciiInRangeExpr 97 122 b

/-- Branchless Hare Core expression for `ascii.isalpha` via `(b | 0x20) - 'a' ≤ 25`. -/
def asciiIsAlphaExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  asciiInRangeExpr 97 122 (Builders.bitOr b (u8 0x20#8))

/-- Branchless Hare Core expression for `ascii.isalnum`. -/
def asciiIsAlnumExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  letₕ x := b;
  Expr.or_ (asciiIsAlphaExpr (.var x)) (asciiIsDigitExpr (.var x))

/-- Branchless Hare Core expression for `ascii.isxdigit` via `(b | 0x20) - 'a' ≤ 5`. -/
def asciiIsXdigitExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  letₕ x := b;
  Expr.or_ (asciiIsDigitExpr (.var x))
    (asciiInRangeExpr 97 102 (Builders.bitOr (.var x) (u8 0x20#8)))

/-- Branchless Hare Core expression for `ascii.isspace`. -/
def asciiIsSpaceExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  letₕ x := b;
  Expr.or_ (Builders.cmp .eq (.var x) (u8 32#8)) (asciiInRangeExpr 9 13 (.var x))

/-- Branchless Hare Core expression for `ascii.isprint`. -/
def asciiIsPrintExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  asciiInRangeExpr 32 126 b

/-- Branchless Hare Core expression for `ascii.iscntrl`. -/
def asciiIsCntrlExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  letₕ x := b;
  Expr.or_ (.var x <ₕ u8 32#8) (Builders.cmp .eq (.var x) (u8 127#8))

/-- Branchless Hare Core expression for `ascii.ispunct`. -/
def asciiIsPunctExpr {V L F retTy} (b : Expr V L F retTy .u8) : Expr V L F retTy .bool :=
  letₕ x := b;
  Expr.and_ (asciiInRangeExpr 33 126 (.var x)) (.unop .boolNot (asciiIsAlnumExpr (.var x)))

/-- Branchless CT expression for `ascii.tolower` using `u16` sign-bit mask arithmetic. -/
def asciiToLowerExpr {V L F retTy} (e : Expr V L F retTy .u8) : Expr V L F retTy .u8 :=
  letₕ x := .cast (.intCast .u8 .u16) e;
  letₕ lo := Builders.sub (u16 64#16) (.var x);
  letₕ hi := Builders.sub (.var x) (u16 91#16);
  letₕ mask :=
    Builders.bitAnd (Builders.bitAnd (.var lo) (.var hi) >>ₕ u32 10#32) (u16 0x20#16);
  .cast (.intCast .u16 .u8) (Builders.bitOr (.var x) (.var mask))

/-- Branchless CT expression for `ascii.toupper` using `u16` sign-bit mask arithmetic. -/
def asciiToUpperExpr {V L F retTy} (e : Expr V L F retTy .u8) : Expr V L F retTy .u8 :=
  letₕ x := .cast (.intCast .u8 .u16) e;
  letₕ lo := Builders.sub (u16 96#16) (.var x);
  letₕ hi := Builders.sub (.var x) (u16 123#16);
  letₕ mask :=
    Builders.bitAnd (Builders.bitAnd (.var lo) (.var hi) >>ₕ u32 10#32) (u16 0x20#16);
  .cast (.intCast .u16 .u8) (Builders.bitXor (.var x) (.var mask))

/-- Hare Core loop body for `ascii_validstr`. -/
def asciiValidStrBody {V L F} (s : V (.slice .u8)) : Expr V L F .bool .bool :=
  Expr.forWhile (size 0#64)
    (fun i => .var i <ₕ .sliceLen (.var s))
    (fun cont brk i =>
      ifₕ asciiValidExpr (.sliceIndex (.var s) (.var i)) thenₕ
        .jump cont (.var i +ₕ size 1#64)
      elseₕ
        .jump brk (.const (t := .bool) false))
    (fun _ => .const (t := .bool) true)

/-- Hare Core loop body for `ascii_strcasecmp`. -/
def asciiStrCaseCmpBody {V L F} (a b : V (.slice .u8)) : Expr V L F .i32 .i32 :=
  Expr.forWhile (size 0#64)
    (fun i => Expr.and_ (.var i <ₕ .sliceLen (.var a)) (.var i <ₕ .sliceLen (.var b)))
    (fun cont brk i =>
      letₕ ra := .sliceIndex (.var a) (.var i);
      letₕ ca := asciiToLowerExpr (.var ra);
      letₕ rb := .sliceIndex (.var b) (.var i);
      letₕ cb := asciiToLowerExpr (.var rb);
      ifₕ (.var ca <ₕ .var cb) thenₕ
        .jump brk (Builders.i32 (BitVec.ofInt 32 (-1)))
      elseₕ ifₕ (.var cb <ₕ .var ca) thenₕ
        .jump brk (Builders.i32 1#32)
      elseₕ
        .jump cont (.var i +ₕ size 1#64))
    (fun i =>
      ifₕ (.var i <ₕ .sliceLen (.var a)) thenₕ Builders.i32 1#32
      elseₕ ifₕ (.var i <ₕ .sliceLen (.var b)) thenₕ Builders.i32 (BitVec.ofInt 32 (-1))
      elseₕ Builders.i32 0#32)

/-- Export signature list for `asciiMod`. -/
abbrev asciiExports : List FnSig :=
  [ ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .bool)
  , ([.u8], .u8)
  , ([.u8], .u8)
  , ([.slice .u8], .bool)
  , ([.slice .u8, .slice .u8], .i32)
  ]

/-- Verified Hare `ascii` module. -/
def asciiMod : ClosedModule asciiExports :=
  fun _ _ _ =>
    .letFn (as := [.u8]) (r := .bool) "ascii_valid"
      (fun (b, ()) => asciiValidExpr (.var b)) fun fValid =>
    .letFn (as := [.u8]) (r := .bool) "ascii_isdigit"
      (fun (b, ()) => asciiIsDigitExpr (.var b)) fun fDigit =>
    .letFn (as := [.u8]) (r := .bool) "ascii_isupper"
      (fun (b, ()) => asciiIsUpperExpr (.var b)) fun fUpper =>
    .letFn (as := [.u8]) (r := .bool) "ascii_islower"
      (fun (b, ()) => asciiIsLowerExpr (.var b)) fun fLower =>
    .letFn (as := [.u8]) (r := .bool) "ascii_isalpha"
      (fun (b, ()) => asciiIsAlphaExpr (.var b)) fun fAlpha =>
    .letFn (as := [.u8]) (r := .bool) "ascii_isalnum"
      (fun (b, ()) => asciiIsAlnumExpr (.var b)) fun fAlnum =>
    .letFn (as := [.u8]) (r := .bool) "ascii_isxdigit"
      (fun (b, ()) => asciiIsXdigitExpr (.var b)) fun fXdigit =>
    .letFn (as := [.u8]) (r := .bool) "ascii_isspace"
      (fun (b, ()) => asciiIsSpaceExpr (.var b)) fun fSpace =>
    .letFn (as := [.u8]) (r := .bool) "ascii_isprint"
      (fun (b, ()) => asciiIsPrintExpr (.var b)) fun fPrint =>
    .letFn (as := [.u8]) (r := .bool) "ascii_iscntrl"
      (fun (b, ()) => asciiIsCntrlExpr (.var b)) fun fCntrl =>
    .letFn (as := [.u8]) (r := .bool) "ascii_ispunct"
      (fun (b, ()) => asciiIsPunctExpr (.var b)) fun fPunct =>
    .letFn (as := [.u8]) (r := .u8) "ascii_tolower"
      (fun (b, ()) => asciiToLowerExpr (.var b)) fun fLowerCase =>
    .letFn (as := [.u8]) (r := .u8) "ascii_toupper"
      (fun (b, ()) => asciiToUpperExpr (.var b)) fun fUpperCase =>
    .letFn (as := [.slice .u8]) (r := .bool) "ascii_validstr"
      (fun (s, ()) => asciiValidStrBody s) fun fValidStr =>
    .letFn (as := [.slice .u8, .slice .u8]) (r := .i32) "ascii_strcasecmp"
      (fun (a, b, ()) => asciiStrCaseCmpBody a b) fun fCaseCmp =>
    .export_
      ( fValid, fDigit, fUpper, fLower, fAlpha, fAlnum, fXdigit
      , fSpace, fPrint, fCntrl, fPunct, fLowerCase, fUpperCase, fValidStr, fCaseCmp, () )

/-- Compiled QBE `LeanQbe.T.Module` for `asciiMod`. -/
def asciiTMod : LeanQbe.T.Module := asciiMod.toT

/-- Single-byte predicate specification (`A := False`). -/
def asciiBytePredSpec (p : UInt8 → Bool) : FnSpec [.u8] .bool :=
  fun (b, ()) m Q _ => Q (p (UInt8.ofBitVec b)) m

/-- Single-byte transform specification (`A := False`). -/
def asciiByteMapSpec (f : UInt8 → UInt8) : FnSpec [.u8] .u8 :=
  fun (b, ()) m Q _ => Q (f (UInt8.ofBitVec b)).toBitVec m

/-- `ascii_validstr` specification (`A := False`). -/
def asciiValidStrSpec : FnSpec [.slice .u8] .bool :=
  fun (s, ()) m Q _ =>
    ∃ bs R, (sliceBytes s bs ⋆ R) m ∧ Q (asciiValidStr bs) m

/-- `ascii_strcasecmp` specification supporting both disjoint and aliased read-only slices
(`A := False`). -/
def asciiStrCaseCmpSpec : FnSpec [.slice .u8, .slice .u8] .i32 :=
  fun (a, b, ()) m Q _ =>
    ∃ bsA bsB Ra Rb,
      (sliceBytes a bsA ⋆ Ra) m ∧ (sliceBytes b bsB ⋆ Rb) m ∧
      Q (asciiStrCaseCmpBV bsA bsB) m

/-- Tuple of exported `asciiMod` specifications. -/
abbrev asciiSpecs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) asciiExports :=
  ( asciiBytePredSpec asciiIsValidByte
  , asciiBytePredSpec asciiIsDigitByte
  , asciiBytePredSpec asciiIsUpperByte
  , asciiBytePredSpec asciiIsLowerByte
  , asciiBytePredSpec asciiIsAlphaByte
  , asciiBytePredSpec asciiIsAlnumByte
  , asciiBytePredSpec asciiIsXdigitByte
  , asciiBytePredSpec asciiIsSpaceByte
  , asciiBytePredSpec asciiIsPrintByte
  , asciiBytePredSpec asciiIsCntrlByte
  , asciiBytePredSpec asciiIsPunctByte
  , asciiByteMapSpec asciiToLowerByte
  , asciiByteMapSpec asciiToUpperByte
  , asciiValidStrSpec
  , asciiStrCaseCmpSpec
  , () )

end

/-! ## 4. Shared Measure-Based Loop Induction & Pure Algebra Theorems (`<= std3`) -/

public section

/-- `(i + 1#64).toNat = i.toNat + 1` whenever `i.toNat < bound < 2^64`. -/
theorem bv64_add_one_toNat (i : BitVec 64) {bound : Nat}
    (hlt : i.toNat < bound) (hb : bound < 2 ^ 64) :
    (i + 1#64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (i.toNat + 1 % 2 ^ 64) % 2 ^ 64 = i.toNat + 1
  exact Nat.mod_eq_of_lt (by omega)

/-- Well-founded loop invariant induction using a strictly decreasing `Nat` measure `μ`. -/
theorem loop_inv_of_measure {st : HareTy}
    (I : Val st → _root_.Mem 64 → Prop)
    (μ : Val st → _root_.Mem 64 → Nat)
    (Inv : Post st)
    (hstep : ∀ s m', I s m' →
      (∀ s' m'', I s' m'' → μ s' m'' < μ s m' → Inv s' m'') → Inv s m')
    {s0 : Val st} {m0 : _root_.Mem 64} (hi : I s0 m0) : Inv s0 m0 := by
  suffices h : ∀ k s m', μ s m' = k → I s m' → Inv s m' from h (μ s0 m0) s0 m0 rfl hi
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro s m' hk hi'
      exact hstep s m' hi' fun s' m'' hi'' hlt => ih (μ s' m'') (hk ▸ hlt) s' m'' rfl hi''

/-- Pure boolean evaluation helper for `Expr.and_`. -/
theorem wp_cmp_and {retTy : HareTy} {e1 e2 : Expr Val Label FnSpec retTy .bool}
    {b1 b2 : Bool} {Q : Post .bool} {R : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h1 : ∀ Q', Expr.Wp [] Q' R A e1 m ↔ Q' b1 m)
    (h2 : ∀ Q', Expr.Wp [] Q' R A e2 m ↔ Q' b2 m) :
    Expr.Wp [] Q R A (Expr.and_ e1 e2) m ↔ Q (b1 && b2) m := by
  unfold Expr.and_
  dsimp only [Expr.Wp]
  rw [h1]
  cases b1
  · simp [h2]
  · simp [h2]

/-- Pure boolean evaluation helper for `Expr.or_`. -/
theorem wp_cmp_or {retTy : HareTy} {e1 e2 : Expr Val Label FnSpec retTy .bool}
    {b1 b2 : Bool} {Q : Post .bool} {R : Post retTy} {A : AbortPost} {m : _root_.Mem 64}
    (h1 : ∀ Q', Expr.Wp [] Q' R A e1 m ↔ Q' b1 m)
    (h2 : ∀ Q', Expr.Wp [] Q' R A e2 m ↔ Q' b2 m) :
    Expr.Wp [] Q R A (Expr.or_ e1 e2) m ↔ Q (b1 || b2) m := by
  unfold Expr.or_
  dsimp only [Expr.Wp]
  rw [h1]
  cases b1
  · simp [h2]
  · simp [h2]

theorem asciiToLowerByte_idem (b : UInt8) :
    asciiToLowerByte (asciiToLowerByte b) = asciiToLowerByte b := by
  unfold asciiToLowerByte
  by_cases h : asciiIsUpperByte b = true
  · have hb : 65 ≤ b.toNat ∧ b.toNat ≤ 90 := by simpa [asciiIsUpperByte] using h
    have hnot : asciiIsUpperByte (UInt8.ofNat (b.toNat + 32)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hu
      have h1 : 65 ≤ (UInt8.ofNat (b.toNat + 32)).toNat ∧
          (UInt8.ofNat (b.toNat + 32)).toNat ≤ 90 := by
        simpa [asciiIsUpperByte] using hu
      rw [UInt8.toNat_ofNat'] at h1
      omega
    simp only [h, ↓reduceIte, hnot, Bool.false_eq_true]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem asciiToUpperByte_idem (b : UInt8) :
    asciiToUpperByte (asciiToUpperByte b) = asciiToUpperByte b := by
  unfold asciiToUpperByte
  by_cases h : asciiIsLowerByte b = true
  · have hb : 97 ≤ b.toNat ∧ b.toNat ≤ 122 := by simpa [asciiIsLowerByte] using h
    have hnot : asciiIsLowerByte (UInt8.ofNat (b.toNat - 32)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hl
      have h1 : 97 ≤ (UInt8.ofNat (b.toNat - 32)).toNat ∧
          (UInt8.ofNat (b.toNat - 32)).toNat ≤ 122 := by
        simpa [asciiIsLowerByte] using hl
      rw [UInt8.toNat_ofNat'] at h1
      omega
    simp only [h, ↓reduceIte, hnot, Bool.false_eq_true]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem asciiToLower_toUpper_of_lower (b : UInt8) (h : asciiIsLowerByte b = true) :
    asciiToLowerByte (asciiToUpperByte b) = b := by
  have hb : 97 ≤ b.toNat ∧ b.toNat ≤ 122 := by simpa [asciiIsLowerByte] using h
  have hsub : (b.toNat - 32) % 256 = b.toNat - 32 := Nat.mod_eq_of_lt (by omega)
  have hup : asciiIsUpperByte (UInt8.ofNat (b.toNat - 32)) = true := by
    apply Bool.eq_iff_iff.mpr
    simp only [asciiIsUpperByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.toNat_ofNat', hsub,
      iff_true]
    omega
  apply UInt8.toNat.inj
  unfold asciiToUpperByte asciiToLowerByte
  simp only [h, ↓reduceIte, hup, UInt8.toNat_ofNat']
  omega

theorem asciiToUpper_toLower_of_upper (b : UInt8) (h : asciiIsUpperByte b = true) :
    asciiToUpperByte (asciiToLowerByte b) = b := by
  have hb : 65 ≤ b.toNat ∧ b.toNat ≤ 90 := by simpa [asciiIsUpperByte] using h
  have hadd : (b.toNat + 32) % 256 = b.toNat + 32 := Nat.mod_eq_of_lt (by omega)
  have hlo : asciiIsLowerByte (UInt8.ofNat (b.toNat + 32)) = true := by
    apply Bool.eq_iff_iff.mpr
    simp only [asciiIsLowerByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.toNat_ofNat', hadd,
      iff_true]
    omega
  apply UInt8.toNat.inj
  unfold asciiToLowerByte asciiToUpperByte
  simp only [h, ↓reduceIte, hlo, UInt8.toNat_ofNat']
  omega

theorem asciiValidStr_iff (bs : List UInt8) :
    asciiValidStr bs = true ↔ ∀ b ∈ bs, b.toNat < 128 := by
  simp [asciiValidStr, asciiIsValidByte, List.all_eq_true]

theorem asciiStrCaseCmpAux_antisymm (a b : List UInt8) :
    asciiStrCaseCmpAux b a = - asciiStrCaseCmpAux a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [asciiStrCaseCmpAux]
  | cons ah at_ ih =>
      cases b with
      | nil => simp [asciiStrCaseCmpAux]
      | cons bh bt =>
          unfold asciiStrCaseCmpAux
          by_cases h1 : (asciiToLowerByte ah).toNat < (asciiToLowerByte bh).toNat
          · have h2 : ¬ (asciiToLowerByte bh).toNat < (asciiToLowerByte ah).toNat := by omega
            simp [h1, h2]
          · by_cases h2 : (asciiToLowerByte bh).toNat < (asciiToLowerByte ah).toNat
            · simp [h1, h2]
            · simp [h1, h2, ih bt]

theorem asciiStrCaseCmpAux_eq_zero_iff (a b : List UInt8) :
    asciiStrCaseCmpAux a b = 0 ↔ a.map asciiToLowerByte = b.map asciiToLowerByte := by
  induction a generalizing b with
  | nil => cases b <;> simp [asciiStrCaseCmpAux]
  | cons ah at_ ih =>
      cases b with
      | nil => simp [asciiStrCaseCmpAux]
      | cons bh bt =>
          simp only [asciiStrCaseCmpAux, List.map_cons, List.cons.injEq]
          by_cases h1 : (asciiToLowerByte ah).toNat < (asciiToLowerByte bh).toNat
          · simp only [h1, ↓reduceIte]
            constructor
            · intro h0; omega
            · intro ⟨heq, _⟩; exact absurd (congrArg UInt8.toNat heq) (by omega)
          · by_cases h2 : (asciiToLowerByte bh).toNat < (asciiToLowerByte ah).toNat
            · simp only [h1, h2, ↓reduceIte]
              constructor
              · intro h0; omega
              · intro ⟨heq, _⟩; exact absurd (congrArg UInt8.toNat heq) (by omega)
            · simp only [h1, h2, ↓reduceIte]
              have hnat : (asciiToLowerByte ah).toNat = (asciiToLowerByte bh).toNat := by omega
              have hchar : asciiToLowerByte ah = asciiToLowerByte bh := UInt8.toNat.inj hnat
              rw [ih bt]
              simp [hchar]

theorem asciiStrCaseCmpAux_self (a : List UInt8) : asciiStrCaseCmpAux a a = 0 :=
  (asciiStrCaseCmpAux_eq_zero_iff a a).mpr rfl

theorem asciiPrint_or_cntrl_iff_valid (b : UInt8) :
    (asciiIsPrintByte b || asciiIsCntrlByte b) = asciiIsValidByte b := by
  apply Bool.eq_iff_iff.mpr
  have hb := b.toNat_lt
  simp only [asciiIsPrintByte, asciiIsCntrlByte, asciiIsValidByte,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

/-! ## 5. Hare Core Bitvector Equivalence & `ClosedModule.toT_ok` Proofs (`<= std3`) -/

private theorem forall_fin256 (P : Fin 256 → Prop)
    (h : ∀ hi : Fin 16, ∀ lo : Fin 16, P ⟨hi.1 * 16 + lo.1, by omega⟩) :
    ∀ i : Fin 256, P i := by
  intro i
  have hdiv : i.1 / 16 < 16 := by omega
  have hmod : i.1 % 16 < 16 := Nat.mod_lt _ (by decide)
  have heq : (⟨i.1 / 16 * 16 + i.1 % 16, by omega⟩ : Fin 256) = i := by
    apply Fin.ext; dsimp only; omega
  rw [← heq]
  exact h ⟨i.1 / 16, hdiv⟩ ⟨i.1 % 16, hmod⟩

private theorem bv_inRange_iff (b : BitVec 8) {lo hi : UInt8} (hle : lo ≤ hi) :
    (b - BitVec.ofNat 8 lo.toNat).ule (BitVec.ofNat 8 (hi - lo).toNat) = true ↔
      lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat := by
  have hlo : lo.toNat < 256 := lo.toNat_lt
  have hhi : hi.toNat < 256 := hi.toNat_lt
  have hb : b.toNat < 256 := b.isLt
  have hleNat : lo.toNat ≤ hi.toNat := hle
  have hsub : (hi - lo).toNat = hi.toNat - lo.toNat := UInt8.toNat_sub_of_le _ _ hle
  have hhl : (hi - lo).toNat < 2 ^ 8 := (hi - lo).toNat_lt
  simp only [BitVec.ule, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhl, hsub, decide_eq_true_eq]
  by_cases h : lo.toNat ≤ b.toNat
  · have hm : (2 ^ 8 - lo.toNat + b.toNat) % 2 ^ 8 = b.toNat - lo.toNat := by omega
    rw [hm]; omega
  · have hm : (2 ^ 8 - lo.toNat + b.toNat) % 2 ^ 8 = 256 - lo.toNat + b.toNat := by omega
    rw [hm]; omega

private theorem bv_or20_inRange_iff (b : BitVec 8) {lo hi : UInt8}
    (h1 : 97 ≤ lo.toNat) (h2 : lo ≤ hi) (h3 : hi.toNat ≤ 122) :
    ((b ||| 0x20#8) - BitVec.ofNat 8 lo.toNat).ule (BitVec.ofNat 8 (hi - lo).toNat) = true ↔
      (lo.toNat - 32 ≤ b.toNat ∧ b.toNat ≤ hi.toNat - 32) ∨
        (lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat) := by
  rw [bv_inRange_iff _ h2]
  have hbit : ∀ i : Fin 256,
      let v := BitVec.ofNat 8 i.1
      ((v ||| 0x20#8).toNat ≥ 97 ∧ (v ||| 0x20#8).toNat ≤ 122 →
        (v.toNat = (v ||| 0x20#8).toNat - 32 ∨ v.toNat = (v ||| 0x20#8).toNat)) :=
    forall_fin256 _ (by decide)
  have hbit2 : ∀ i : Fin 256,
      let v := BitVec.ofNat 8 i.1
      (v.toNat ≥ 65 ∧ v.toNat ≤ 90 → (v ||| 0x20#8).toNat = v.toNat + 32) ∧
        (v.toNat ≥ 97 ∧ v.toNat ≤ 122 → (v ||| 0x20#8).toNat = v.toNat) :=
    forall_fin256 _ (by decide)
  have hbNat : BitVec.ofNat 8 b.toNat = b := by simp
  have hf1 := hbit ⟨b.toNat, b.isLt⟩
  have hf2 := hbit2 ⟨b.toNat, b.isLt⟩
  dsimp only at hf1 hf2
  rw [hbNat] at hf1 hf2
  constructor
  · intro ⟨hla, hlb⟩
    rcases hf1 ⟨by omega, by omega⟩ with heq | heq <;> omega
  · intro h
    rcases h with ⟨ha, hbz⟩ | ⟨ha, hbz⟩
    · have := hf2.1 ⟨by omega, by omega⟩; omega
    · have := hf2.2 ⟨by omega, by omega⟩; omega

private theorem asciiToLowerBV_eq (b : BitVec 8) :
    let x := b.setWidth 16
    let mask := (((64#16 - x) &&& (x - 91#16)) >>> 10) &&& 0x20#16
    (x ||| mask).setWidth 8 = (asciiToLowerByte (UInt8.ofBitVec b)).toBitVec := by
  have hcheck : ∀ i : Fin 256,
      let bv := BitVec.ofNat 8 i.1
      let x := bv.setWidth 16
      let mask := (((64#16 - x) &&& (x - 91#16)) >>> 10) &&& 0x20#16
      (x ||| mask).setWidth 8 = (asciiToLowerByte (UInt8.ofBitVec bv)).toBitVec :=
    forall_fin256 _ (by decide)
  have hb : BitVec.ofNat 8 b.toNat = b := by simp
  simpa [hb] using hcheck ⟨b.toNat, b.isLt⟩

private theorem asciiToUpperBV_eq (b : BitVec 8) :
    let x := b.setWidth 16
    let mask := (((96#16 - x) &&& (x - 123#16)) >>> 10) &&& 0x20#16
    (x ^^^ mask).setWidth 8 = (asciiToUpperByte (UInt8.ofBitVec b)).toBitVec := by
  have hcheck : ∀ i : Fin 256,
      let bv := BitVec.ofNat 8 i.1
      let x := bv.setWidth 16
      let mask := (((96#16 - x) &&& (x - 123#16)) >>> 10) &&& 0x20#16
      (x ^^^ mask).setWidth 8 = (asciiToUpperByte (UInt8.ofBitVec bv)).toBitVec :=
    forall_fin256 _ (by decide)
  have hb : BitVec.ofNat 8 b.toNat = b := by simp
  simpa [hb] using hcheck ⟨b.toNat, b.isLt⟩

private theorem asciiInRangeExpr_wp {retTy : HareTy} (lo hi : UInt8) (hle : lo ≤ hi)
    (b : BitVec 8) (m : _root_.Mem 64) (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiInRangeExpr lo hi (.var (V := Val) b)) m ↔
      Q (decide (lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat)) m := by
  unfold asciiInRangeExpr
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  have hiff : (b - BitVec.ofNat 8 lo.toNat).ule (BitVec.ofNat 8 (hi - lo).toNat) =
      decide (lo.toNat ≤ b.toNat ∧ b.toNat ≤ hi.toNat) :=
    Bool.eq_iff_iff.mpr (by simpa [decide_eq_true_eq] using bv_inRange_iff b hle)
  rw [hiff]

private theorem asciiValidExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiValidExpr (.var (V := Val) b)) m ↔
      Q (asciiIsValidByte (UInt8.ofBitVec b)) m := by
  unfold asciiValidExpr asciiIsValidByte
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  rw [BitVec.ult, BitVec.toNat_ofNat]
  rfl

private theorem asciiIsDigitExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsDigitExpr (.var (V := Val) b)) m ↔
      Q (asciiIsDigitByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsDigitExpr asciiIsDigitByte
  rw [asciiInRangeExpr_wp 48 57 (by decide)]
  simp [Bool.decide_and, UInt8.toNat_ofBitVec]

private theorem asciiIsUpperExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsUpperExpr (.var (V := Val) b)) m ↔
      Q (asciiIsUpperByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsUpperExpr asciiIsUpperByte
  rw [asciiInRangeExpr_wp 65 90 (by decide)]
  simp [Bool.decide_and, UInt8.toNat_ofBitVec]

private theorem asciiIsLowerExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsLowerExpr (.var (V := Val) b)) m ↔
      Q (asciiIsLowerByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsLowerExpr asciiIsLowerByte
  rw [asciiInRangeExpr_wp 97 122 (by decide)]
  simp [Bool.decide_and, UInt8.toNat_ofBitVec]

private theorem asciiIsAlphaExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsAlphaExpr (.var (V := Val) b)) m ↔
      Q (asciiIsAlphaByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsAlphaExpr asciiInRangeExpr asciiIsAlphaByte asciiIsUpperByte asciiIsLowerByte
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  have h := bv_or20_inRange_iff b (lo := 97) (hi := 122) (by decide) (by decide) (by decide)
  have h1 : ((b ||| 0x20#8) - BitVec.ofNat 8 97).ule (BitVec.ofNat 8 25) =
      ((65 ≤ b.toNat && b.toNat ≤ 90) || (97 ≤ b.toNat && b.toNat ≤ 122)) := by
    apply Bool.eq_iff_iff.mpr
    simpa [Bool.or_eq_true, Bool.and_eq_true] using h
  change Q (((b ||| 32#8) - BitVec.ofNat 8 97).ule (BitVec.ofNat 8 25)) m ↔ _
  rw [h1]
  simp [UInt8.toNat_ofBitVec]

private theorem asciiIsAlnumExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsAlnumExpr (.var (V := Val) b)) m ↔
      Q (asciiIsAlnumByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsAlnumExpr asciiIsAlnumByte
  dsimp only [Expr.Wp]
  rw [wp_cmp_or (b1 := asciiIsAlphaByte (UInt8.ofBitVec b))
    (b2 := asciiIsDigitByte (UInt8.ofBitVec b))
    (fun Q' => asciiIsAlphaExpr_wp b m Q' R A)
    (fun Q' => asciiIsDigitExpr_wp b m Q' R A)]

private theorem asciiIsXdigitExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsXdigitExpr (.var (V := Val) b)) m ↔
      Q (asciiIsXdigitByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsXdigitExpr asciiIsXdigitByte
  dsimp only [Expr.Wp]
  have hx := bv_or20_inRange_iff b (lo := 97) (hi := 102) (by decide) (by decide) (by decide)
  have hhex : ((b ||| 0x20#8) - BitVec.ofNat 8 97).ule (BitVec.ofNat 8 5) =
      ((65 ≤ (UInt8.ofBitVec b).toNat && (UInt8.ofBitVec b).toNat ≤ 70) ||
        (97 ≤ (UInt8.ofBitVec b).toNat && (UInt8.ofBitVec b).toNat ≤ 102)) := by
    apply Bool.eq_iff_iff.mpr
    simpa [Bool.or_eq_true, Bool.and_eq_true, UInt8.toNat_ofBitVec] using hx
  rw [Bool.or_assoc]
  refine wp_cmp_or
    (b1 := asciiIsDigitByte (UInt8.ofBitVec b))
    (b2 := ((65 ≤ (UInt8.ofBitVec b).toNat && (UInt8.ofBitVec b).toNat ≤ 70) ||
      (97 ≤ (UInt8.ofBitVec b).toNat && (UInt8.ofBitVec b).toNat ≤ 102)))
    (fun Q' => asciiIsDigitExpr_wp b m Q' R A) (fun Q' => ?_)
  unfold asciiInRangeExpr
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  change Q' (((b ||| 32#8) - BitVec.ofNat 8 97).ule (BitVec.ofNat 8 5)) m ↔ _
  rw [hhex]

private theorem asciiIsSpaceExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsSpaceExpr (.var (V := Val) b)) m ↔
      Q (asciiIsSpaceByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsSpaceExpr asciiIsSpaceByte
  dsimp only [Expr.Wp]
  have heq32 : (b == 32#8) = ((UInt8.ofBitVec b).toNat == 32) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, UInt8.toNat_ofBitVec]
    exact ⟨fun h => by subst h; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  refine wp_cmp_or (b1 := ((UInt8.ofBitVec b).toNat == 32))
    (b2 := (9 ≤ (UInt8.ofBitVec b).toNat && (UInt8.ofBitVec b).toNat ≤ 13))
    (fun Q' => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
      rw [heq32])
    (fun Q' => by
      rw [asciiInRangeExpr_wp 9 13 (by decide)]
      simp [Bool.decide_and, UInt8.toNat_ofBitVec])

private theorem asciiIsPrintExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsPrintExpr (.var (V := Val) b)) m ↔
      Q (asciiIsPrintByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsPrintExpr asciiIsPrintByte
  rw [asciiInRangeExpr_wp 32 126 (by decide)]
  simp [Bool.decide_and, UInt8.toNat_ofBitVec]

private theorem asciiIsCntrlExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsCntrlExpr (.var (V := Val) b)) m ↔
      Q (asciiIsCntrlByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsCntrlExpr asciiIsCntrlByte
  dsimp only [Expr.Wp]
  have hlt : b.ult 32#8 = decide ((UInt8.ofBitVec b).toNat < 32) := by
    rw [BitVec.ult, BitVec.toNat_ofNat]; simp [UInt8.toNat_ofBitVec]
  have heq127 : (b == 127#8) = ((UInt8.ofBitVec b).toNat == 127) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, UInt8.toNat_ofBitVec]
    exact ⟨fun h => by subst h; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  refine wp_cmp_or
    (fun Q' => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rw [hlt])
    (fun Q' => by dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]; rw [heq127])

private theorem asciiIsPunctExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .bool) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiIsPunctExpr (.var (V := Val) b)) m ↔
      Q (asciiIsPunctByte (UInt8.ofBitVec b)) m := by
  unfold asciiIsPunctExpr asciiIsPunctByte asciiIsPrintByte
  dsimp only [Expr.Wp]
  have h33 : decide (33 ≤ b.toNat ∧ b.toNat ≤ 126) =
      ((32 ≤ (UInt8.ofBitVec b).toNat && (UInt8.ofBitVec b).toNat ≤ 126) &&
        ((UInt8.ofBitVec b).toNat != 32)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, UInt8.toNat_ofBitVec]
    omega
  rw [wp_cmp_and
    (b1 := ((32 ≤ (UInt8.ofBitVec b).toNat && (UInt8.ofBitVec b).toNat ≤ 126) &&
      ((UInt8.ofBitVec b).toNat != 32)))
    (b2 := !asciiIsAlnumByte (UInt8.ofBitVec b))
    (fun Q' => by
      rw [asciiInRangeExpr_wp 33 126 (by decide), show (33 : UInt8).toNat = 33 from rfl,
        show (126 : UInt8).toNat = 126 from rfl, h33])
    (fun Q' => by
      dsimp only [Expr.Wp, UnOp.wp]
      rw [asciiIsAlnumExpr_wp]
      rfl)]

private theorem asciiToLowerExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u8) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiToLowerExpr (.var (V := Val) b)) m ↔
      Q (asciiToLowerByte (UInt8.ofBitVec b)).toBitVec m := by
  unfold asciiToLowerExpr
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsh : (10#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  have hbv :
      BitVec.setWidth IntTy.u8.width (BitVec.setWidth IntTy.u16.width b |||
        ((64#16 - BitVec.setWidth IntTy.u16.width b &&&
          BitVec.setWidth IntTy.u16.width b - 91#16) >>> (10#32).toNat &&& 32#16)) =
        (asciiToLowerByte (UInt8.ofBitVec b)).toBitVec := by
    simpa [IntTy.width] using asciiToLowerBV_eq b
  constructor
  · intro h
    have h1 := h (evalShrExact IntTy.u16 _ (10#32).toNat) (fun _ => rfl)
    unfold evalShrExact evalIntCast at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rwa [hbv] at h1
  · intro h r hr
    rw [hr hsh]
    unfold evalShrExact evalIntCast
    simp only [Bool.false_eq_true, ↓reduceIte]
    rwa [hbv]

private theorem asciiToUpperExpr_wp {retTy : HareTy} (b : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u8) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (asciiToUpperExpr (.var (V := Val) b)) m ↔
      Q (asciiToUpperByte (UInt8.ofBitVec b)).toBitVec m := by
  unfold asciiToUpperExpr
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsh : (10#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  have hbv :
      BitVec.setWidth IntTy.u8.width (BitVec.setWidth IntTy.u16.width b ^^^
        ((96#16 - BitVec.setWidth IntTy.u16.width b &&&
          BitVec.setWidth IntTy.u16.width b - 123#16) >>> (10#32).toNat &&& 32#16)) =
        (asciiToUpperByte (UInt8.ofBitVec b)).toBitVec := by
    simpa [IntTy.width] using asciiToUpperBV_eq b
  constructor
  · intro h
    have h1 := h (evalShrExact IntTy.u16 _ (10#32).toNat) (fun _ => rfl)
    unfold evalShrExact evalIntCast at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rwa [hbv] at h1
  · intro h r hr
    rw [hr hsh]
    unfold evalShrExact evalIntCast
    simp only [Bool.false_eq_true, ↓reduceIte]
    rwa [hbv]

private theorem asciiValidStrBody_wp {s : SliceVal} {m : _root_.Mem 64}
    {Q : Post .bool} {A : AbortPost} (hspec : asciiValidStrSpec (s, ()) m Q A) :
    Func.wpBody (fun (x : Tup Val [.slice .u8]) => asciiValidStrBody x.1)
      (s, PUnit.unit) m Q A := by
  obtain ⟨bs, R, hm, hpost⟩ := hspec
  have hProps := sliceBytes_props_of_sep hm
  unfold Func.wpBody asciiValidStrBody
  dsimp only [Expr.forWhile, Expr.Wp]
  intro Inv hInd
  refine loop_inv_of_measure
    (st := .size)
    (fun i m' => m' = m ∧ i.toNat ≤ bs.length ∧
      ∀ j, ∀ hj : j < bs.length, j < i.toNat → bs[j].toNat < 128)
    (fun i _ => bs.length - i.toNat)
    Inv ?_ (s0 := 0#64) (m0 := m) ⟨rfl, Nat.zero_le _, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  intro i m' ⟨hmEq, hle, hpre⟩ hRec
  subst hmEq
  apply hInd i m'
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult, unwind]
  rw [hProps.2.1]
  constructor
  · intro hltBV
    have hi : i.toNat < bs.length := by simpa using hltBV
    unfold asciiValidExpr
    dsimp only [Expr.Wp]
    simp only [show i.toNat < s.len.toNat from hProps.2.1 ▸ hi, ↓reduceIte]
    obtain ⟨p, hp, hload⟩ := loadHare_sliceBytes hi hm
    refine ⟨p, bs[i.toNat].toBitVec, hp, hload, ?_⟩
    dsimp only [BinOp.wp, HareCmp.evalBits, BitVec.ult, BitVec.toNat_ofNat]
    constructor
    · intro hval
      have hbv : bs[i.toNat].toNat < 128 := decide_eq_true_eq.mp hval
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_one_toNat i hi hProps.2.2
      refine hRec (i + 1#64) m' ⟨rfl, by omega, fun j hj hlt => ?_⟩ (by omega)
      by_cases hji : j < i.toNat
      · exact hpre j hj hji
      · have heq : j = i.toNat := by omega
        subst heq; exact hbv
    · intro hval
      have hnot : ¬ bs[i.toNat].toNat < 128 := decide_eq_false_iff_not.mp hval
      have hinv : asciiValidStr bs = false := by
        apply Bool.eq_false_iff.mpr
        intro hv
        exact hnot ((asciiValidStr_iff bs).mp hv bs[i.toNat] (List.getElem_mem hi))
      rw [hinv] at hpost
      exact hpost
  · intro hgeBV
    have hi : ¬ i.toNat < bs.length := by simpa using hgeBV
    have heqLen : i.toNat = bs.length := by omega
    have hval : asciiValidStr bs = true := by
      rw [asciiValidStr_iff]
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      exact hpre j hj (by omega)
    rw [hval] at hpost
    exact hpost

private theorem asciiStrCaseCmpBody_wp {a b : SliceVal} {m : _root_.Mem 64}
    {Q : Post .i32} {A : AbortPost} (hspec : asciiStrCaseCmpSpec (a, b, ()) m Q A) :
    Func.wpBody (fun (x : Tup Val [.slice .u8, .slice .u8]) => asciiStrCaseCmpBody x.1 x.2.1)
      (a, b, PUnit.unit) m Q A := by
  obtain ⟨bsA, bsB, Ra, Rb, hmA, hmB, hpost⟩ := hspec
  have hPA := sliceBytes_props_of_sep hmA
  have hPB := sliceBytes_props_of_sep hmB
  unfold Func.wpBody asciiStrCaseCmpBody
  dsimp only [Expr.forWhile, Expr.Wp, unwind]
  intro Inv hInd
  refine loop_inv_of_measure
    (st := .size)
    (fun i m' => m' = m ∧ i.toNat ≤ min bsA.length bsB.length ∧
      asciiStrCaseCmpAux bsA bsB = asciiStrCaseCmpAux (bsA.drop i.toNat) (bsB.drop i.toNat))
    (fun i _ => min bsA.length bsB.length - i.toNat)
    Inv ?_ (s0 := 0#64) (m0 := m) ⟨rfl, Nat.zero_le _, by simp⟩
  intro i m' ⟨hmEq, hle, hcmp⟩ hRec
  subst hmEq
  apply hInd i m'
  rw [wp_cmp_and
    (b1 := decide (i.toNat < bsA.length))
    (b2 := decide (i.toNat < bsB.length))
    (fun Q' => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]
      rw [hPA.2.1])
    (fun Q' => by
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]
      rw [hPB.2.1])]
  by_cases ha : i.toNat < bsA.length
  · by_cases hb : i.toNat < bsB.length
    · have hand : (decide (i.toNat < bsA.length) && decide (i.toNat < bsB.length)) = true := by
        simp [ha, hb]
      rw [hand]
      constructor
      · intro _
        simp only [show i.toNat < a.len.toNat from hPA.2.1 ▸ ha, ↓reduceIte]
        obtain ⟨pa, hpa, hlda⟩ := loadHare_sliceBytes ha hmA
        refine ⟨pa, bsA[i.toNat].toBitVec, hpa, hlda, ?_⟩
        rw [asciiToLowerExpr_wp]
        simp only [show i.toNat < b.len.toNat from hPB.2.1 ▸ hb, ↓reduceIte]
        obtain ⟨pb, hpb, hldb⟩ := loadHare_sliceBytes hb hmB
        refine ⟨pb, bsB[i.toNat].toBitVec, hpb, hldb, ?_⟩
        rw [asciiToLowerExpr_wp]
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult]
        have hDrop : asciiStrCaseCmpAux bsA bsB =
            asciiStrCaseCmpAux (bsA[i.toNat] :: bsA.drop (i.toNat + 1))
              (bsB[i.toNat] :: bsB.drop (i.toNat + 1)) := by
          rw [hcmp, List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
        simp only [asciiStrCaseCmpAux] at hDrop
        have hEqA : (asciiToLowerByte { toBitVec := bsA[i.toNat].toBitVec }).toBitVec.toNat =
            (asciiToLowerByte bsA[i.toNat]).toNat := rfl
        have hEqB : (asciiToLowerByte { toBitVec := bsB[i.toNat].toBitVec }).toBitVec.toNat =
            (asciiToLowerByte bsB[i.toNat]).toNat := rfl
        rw [hEqA, hEqB]
        constructor
        · intro hlt1D
          have hlt1 :
              (asciiToLowerByte bsA[i.toNat]).toNat < (asciiToLowerByte bsB[i.toNat]).toNat :=
            decide_eq_true_eq.mp hlt1D
          have hRes : asciiStrCaseCmpAux bsA bsB = -1 := by simpa [hlt1] using hDrop
          simpa [asciiStrCaseCmpBV, hRes, unwind] using hpost
        · intro hge1D
          have hlt1 :
              ¬ (asciiToLowerByte bsA[i.toNat]).toNat < (asciiToLowerByte bsB[i.toNat]).toNat :=
            decide_eq_false_iff_not.mp hge1D
          constructor
          · intro hlt2D
            have hlt2 :
                (asciiToLowerByte bsB[i.toNat]).toNat < (asciiToLowerByte bsA[i.toNat]).toNat :=
              decide_eq_true_eq.mp hlt2D
            have hRes : asciiStrCaseCmpAux bsA bsB = 1 := by simpa [hlt1, hlt2] using hDrop
            simpa [asciiStrCaseCmpBV, hRes, unwind] using hpost
          · intro hge2D
            have hlt2 : ¬ (asciiToLowerByte bsB[i.toNat]).toNat <
                (asciiToLowerByte bsA[i.toNat]).toNat :=
              decide_eq_false_iff_not.mp hge2D
            have hEqNext : asciiStrCaseCmpAux bsA bsB =
                asciiStrCaseCmpAux (bsA.drop (i.toNat + 1)) (bsB.drop (i.toNat + 1)) := by
              simpa [hlt1, hlt2] using hDrop
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_one_toNat i ha hPA.2.2
            refine hRec (i + 1#64) m' ⟨rfl, by omega, by simpa [hi1] using hEqNext⟩ (by omega)
      · intro hfalse; cases hfalse
    · have hand : (decide (i.toNat < bsA.length) && decide (i.toNat < bsB.length)) = false := by
        simp [hb]
      rw [hand]
      constructor
      · intro htrue; cases htrue
      · intro _
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult, unwind]
        rw [hPA.2.1]
        simp only [ha, decide_true]
        have hnilB : bsB.drop i.toNat = [] := List.drop_of_length_le (by omega)
        have h1 : asciiStrCaseCmpAux bsA bsB = 1 := by
          rw [hcmp, List.drop_eq_getElem_cons ha, hnilB, asciiStrCaseCmpAux]
        simpa [asciiStrCaseCmpBV, h1, unwind] using hpost
  · have hand : (decide (i.toNat < bsA.length) && decide (i.toNat < bsB.length)) = false := by
      simp [ha]
    rw [hand]
    constructor
    · intro htrue; cases htrue
    · intro _
      dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits, BitVec.ult, unwind]
      rw [hPA.2.1, hPB.2.1]
      simp only [ha, decide_false, Bool.false_eq_true]
      by_cases hb : i.toNat < bsB.length
      · simp only [hb, decide_true]
        have hnilA : bsA.drop i.toNat = [] := List.drop_of_length_le (by omega)
        have h1 : asciiStrCaseCmpAux bsA bsB = -1 := by
          rw [hcmp, hnilA, List.drop_eq_getElem_cons hb, asciiStrCaseCmpAux]
        simpa [asciiStrCaseCmpBV, h1, unwind] using hpost
      · simp only [hb, decide_false, Bool.false_eq_true]
        have hnilA : bsA.drop i.toNat = [] := List.drop_of_length_le (by omega)
        have hnilB : bsB.drop i.toNat = [] := List.drop_of_length_le (by omega)
        have h0 : asciiStrCaseCmpAux bsA bsB = 0 := by
          rw [hcmp, hnilA, hnilB, asciiStrCaseCmpAux]
        simpa [asciiStrCaseCmpBV, h0, unwind] using hpost

private theorem asciiInRangeExpr_wf {V₁ V₂ : HareTy → Type} {L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} (lo hi : UInt8)
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy .u8} {e₂ : Expr V₂ L₂ F₂ retTy .u8}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (asciiInRangeExpr lo hi e₁) (asciiInRangeExpr lo hi e₂) :=
  .binop _ (.binop _ he (.const _)) (.const _)

private theorem asciiValidExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy .u8} {e₂ : Expr V₂ L₂ F₂ retTy .u8}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (asciiValidExpr e₁) (asciiValidExpr e₂) :=
  .binop _ he (.const _)

private theorem asciiToLowerExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy .u8} {e₂ : Expr V₂ L₂ F₂ retTy .u8}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (asciiToLowerExpr e₁) (asciiToLowerExpr e₂) :=
  .let_ (.cast _ he) fun _ _ =>
  .let_ (.binop _ (.const _) (.var (.head _))) fun _ _ =>
  .let_ (.binop _ (.var (.tail _ (.head _))) (.const _)) fun _ _ =>
  .let_ (.binop _ (.binop _ (.binop _ (.var (.tail _ (.head _))) (.var (.head _))) (.const _))
      (.const _)) fun _ _ =>
  .cast _ (.binop _ (.var (.tail _ (.tail _ (.tail _ (.head _))))) (.var (.head _)))

private theorem asciiToUpperExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {retTy : HareTy} {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {e₁ : Expr V₁ L₁ F₁ retTy .u8} {e₂ : Expr V₂ L₂ F₂ retTy .u8}
    (he : Expr.Wf Gv Gl Gf e₁ e₂) :
    Expr.Wf Gv Gl Gf (asciiToUpperExpr e₁) (asciiToUpperExpr e₂) :=
  .let_ (.cast _ he) fun _ _ =>
  .let_ (.binop _ (.const _) (.var (.head _))) fun _ _ =>
  .let_ (.binop _ (.var (.tail _ (.head _))) (.const _)) fun _ _ =>
  .let_ (.binop _ (.binop _ (.binop _ (.var (.tail _ (.head _))) (.var (.head _))) (.const _))
      (.const _)) fun _ _ =>
  .cast _ (.binop _ (.var (.tail _ (.tail _ (.tail _ (.head _))))) (.var (.head _)))

private theorem asciiValidStrBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)} (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (asciiValidStrBody s₁) (asciiValidStrBody s₂) := by
  unfold asciiValidStrBody Expr.forWhile
  refine Expr.Wf.loop (.const _) fun _ _ _ _ _ _ =>
    .if_ (.binop _ (.var (.head _)) (.sliceLen (.var (.tail _ hs)))) ?_ ?_
  · refine .if_ (asciiValidExpr_wf (.sliceIndex (.var (.tail _ hs)) (.var (.head _))))
      (.jump (by simp) (.binop _ (.var (.head _)) (.const _)))
      (.jump (by simp) (.const _))
  · exact .jump (by simp) (.const _)

private theorem asciiStrCaseCmpBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ : V₁ (.slice .u8)} {a₂ : V₂ (.slice .u8)}
    {b₁ : V₁ (.slice .u8)} {b₂ : V₂ (.slice .u8)}
    (ha : ⟨.slice .u8, a₁, a₂⟩ ∈ Gv) (hb : ⟨.slice .u8, b₁, b₂⟩ ∈ Gv) :
    Expr.Wf Gv Gl Gf (asciiStrCaseCmpBody a₁ b₁) (asciiStrCaseCmpBody a₂ b₂) := by
  unfold asciiStrCaseCmpBody Expr.forWhile Expr.and_
  refine Expr.Wf.loop (.const _) fun _ _ _ _ _ _ => ?_
  refine .if_ (.if_ (.binop _ (.var (.head _)) (.sliceLen (.var (.tail _ ha))))
      (.binop _ (.var (.head _)) (.sliceLen (.var (.tail _ hb)))) (.const _)) ?_ ?_
  · refine .let_ (.sliceIndex (.var (.tail _ ha)) (.var (.head _))) fun _ _ =>
      .let_ (asciiToLowerExpr_wf (.var (.head _))) fun _ _ =>
      .let_ (.sliceIndex (.var (.tail _ (.tail _ (.tail _ hb))))
        (.var (.tail _ (.tail _ (.head _))))) fun _ _ =>
      .let_ (asciiToLowerExpr_wf (.var (.head _))) fun _ _ => ?_
    refine .if_ (.binop _ (.var (.tail _ (.tail _ (.head _)))) (.var (.head _)))
      (.jump (by simp) (.const _))
      (.if_ (.binop _ (.var (.head _)) (.var (.tail _ (.tail _ (.head _)))))
        (.jump (by simp) (.const _))
        (.jump (by simp)
          (.binop _ (.var (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (.const _))))
  · refine .jump (by simp)
      (.if_ (.binop _ (.var (.head _)) (.sliceLen (.var (.tail _ ha)))) (.const _)
        (.if_ (.binop _ (.var (.head _)) (.sliceLen (.var (.tail _ hb)))) (.const _) (.const _)))

/-- Well-formedness of `asciiMod`. -/
theorem asciiMod_wf : asciiMod.Wf := by
  intro V₁ V₂ L₁ L₂ F₁ F₂
  unfold asciiMod
  refine .letFn _ (fun _ _ => asciiValidExpr_wf (.var (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => asciiInRangeExpr_wf 48 57 (.var (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => asciiInRangeExpr_wf 65 90 (.var (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => asciiInRangeExpr_wf 97 122 (.var (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ =>
    asciiInRangeExpr_wf 97 122 (.binop _ (.var (.head _)) (.const _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => asciiInRangeExpr_wf 32 126 (.var (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => by hare_wf) fun _ _ => ?_
  refine .letFn _ (fun _ _ => asciiToLowerExpr_wf (.var (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => asciiToUpperExpr_wf (.var (.head _))) fun _ _ => ?_
  refine .letFn _ (fun _ _ => asciiValidStrBody_wf (.head _)) fun _ _ => ?_
  refine .letFn _ (fun _ _ => asciiStrCaseCmpBody_wf (.head _) (.tail _ (.head _))) fun _ _ => ?_
  refine .export_ ?_
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact .head _
    | apply List.Mem.tail)

/-- Total abort-free WP correctness of `asciiMod` (`<= std3`). -/
theorem asciiMod_wp : asciiMod.Wp asciiSpecs := by
  unfold ClosedModule.Wp asciiMod
  dsimp only [Module.Wp]
  refine ⟨asciiBytePredSpec asciiIsValidByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiValidExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsDigitByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsDigitExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsUpperByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsUpperExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsLowerByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsLowerExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsAlphaByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsAlphaExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsAlnumByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsAlnumExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsXdigitByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsXdigitExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsSpaceByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsSpaceExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsPrintByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsPrintExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsCntrlByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsCntrlExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiBytePredSpec asciiIsPunctByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiIsPunctExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiByteMapSpec asciiToLowerByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiToLowerExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiByteMapSpec asciiToUpperByte, fun ⟨b, ()⟩ m Q A h =>
      (asciiToUpperExpr_wp b m Q Q A).mpr h, ?_⟩
  refine ⟨asciiValidStrSpec, fun ⟨s, ()⟩ m Q A h => asciiValidStrBody_wp h, ?_⟩
  refine ⟨asciiStrCaseCmpSpec, fun ⟨a, b, ()⟩ m Q A h => asciiStrCaseCmpBody_wp h, ?_⟩
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact (fun _ _ _ _ h => h))

/-- End-to-end compiler correctness for `asciiMod` via `ClosedModule.toT_ok` (`<= std3`). -/
theorem asciiMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ asciiTMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        asciiSpecs asciiMod.exportSyms :=
  asciiMod.toT_ok asciiMod_wf asciiMod_wp

end

end LeanQbe.T.Frontend.Hare.Std
