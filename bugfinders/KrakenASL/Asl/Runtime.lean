module

/-!
# The ASL runtime

The values and operations that the code generated from Arm's ASL (`bugfinders/KrakenASL/Generated/`) is built
from. Hand-written and trusted (`bugfinders/KrakenASL/TRUST.md`): each operation follows the ASL reference
(herdtools7 `asllib/doc`, at the commit pinned in `translate/prepare.py`) and the reference
interpreter `aslref` at that commit (`asllib/Operations.ml`). Where the reference makes an operation
a dynamic error, the operation here is a model failure (`Outcome.fail`), so a proof cannot rely on
it.

The generated code has been type-checked by `aslref` before translation, so the operands of a
bitvector operation have equal widths. The operations are total anyway (an operand of the wrong
width is cut or zero-extended to the expected one); the `aslref` differential test checks that the
translation computes what `aslref` computes.
-/

@[expose] public section

namespace KrakenASL.Asl

/-- An ASL bitvector: its width and its value. -/
structure Bits where
  w : Nat
  v : BitVec w
  deriving DecidableEq, Repr

instance : Inhabited Bits := ⟨⟨0, 0⟩⟩

/-- An ASL array of the given element type, indexed by integers. The length is checked at each
access (`Arr.get`, `Arr.set`), from the array's declared type. -/
abbrev Arr (α : Type) := Int → α

/-- What ASL code can do besides return a value. -/
inductive Outcome (ε α : Type) where
  | ok (a : α)
  /-- An ASL exception (`throw`), not caught. -/
  | exc (e : ε)
  /-- A failure of the model: a failed `assert`, `unreachable`, a cut function, a dynamic error of
  the language, or a construct the model does not cover. -/
  | fail (msg : String)
  /-- `ARBITRARY : bits(w)`: any value. -/
  | chooseBits (w : Nat) (k : BitVec w → Outcome ε α)
  /-- `ARBITRARY : integer`: any value. -/
  | chooseInt (k : Int → Outcome ε α)

namespace Outcome

def bind {ε α β} : Outcome ε α → (α → Outcome ε β) → Outcome ε β
  | .ok a, f => f a
  | .exc e, _ => .exc e
  | .fail m, _ => .fail m
  | .chooseBits w k, f => .chooseBits w (fun x => (k x).bind f)
  | .chooseInt k, f => .chooseInt (fun x => (k x).bind f)

instance {ε} : Monad (Outcome ε) where
  pure := .ok
  bind := bind

/-- Run `x`; if it throws, run the handler on the exception. -/
def handle {ε α} : Outcome ε α → (ε → Outcome ε α) → Outcome ε α
  | .ok a, _ => .ok a
  | .exc e, h => h e
  | .fail m, _ => .fail m
  | .chooseBits w k, h => .chooseBits w (fun x => (k x).handle h)
  | .chooseInt k, h => .chooseInt (fun x => (k x).handle h)

/-- Every behaviour returns normally with a value satisfying `P` or throws an exception satisfying
`Q`, whatever values `ARBITRARY` takes; none is a model failure. -/
def All {ε α} (P : α → Prop) (Q : ε → Prop) : Outcome ε α → Prop
  | .ok a => P a
  | .exc e => Q e
  | .fail _ => False
  | .chooseBits _ k => ∀ x, (k x).All P Q
  | .chooseInt k => ∀ x, (k x).All P Q

/-- Run with `pickBits` and `pickInt` supplying the value of each `ARBITRARY`. -/
def eval {ε α} (pickBits : (w : Nat) → BitVec w) (pickInt : Int) :
    Outcome ε α → Except String (Except ε α)
  | .ok a => .ok (.ok a)
  | .exc e => .ok (.error e)
  | .fail m => .error m
  | .chooseBits w k => (k (pickBits w)).eval pickBits pickInt
  | .chooseInt k => (k pickInt).eval pickBits pickInt

end Outcome

/-- The effects of ASL code beyond the state: model failures and `ARBITRARY`. The runtime's
operations are written against this class, so that the generated code uses them in its own monad
(`Asl.M`, a state monad over `Outcome`) without lifting. -/
class MonadAsl (m : Type → Type) where
  /-- A model failure. -/
  fail {α} : String → m α
  /-- Any bitvector of width `w`. -/
  arbBitVec (w : Nat) : m (BitVec w)
  /-- Any integer. -/
  arbInteger : m Int

instance {ε} : MonadAsl (Outcome ε) :=
  ⟨.fail, fun w => .chooseBits w .ok, .chooseInt .ok⟩

instance {σ m} [Monad m] [MonadAsl m] : MonadAsl (StateT σ m) :=
  ⟨fun msg => StateT.lift (MonadAsl.fail msg), fun w => StateT.lift (MonadAsl.arbBitVec w),
    StateT.lift MonadAsl.arbInteger⟩

section
variable {m : Type → Type} [Monad m] [MonadAsl m]

/-- A model failure. -/
def fail {α} (msg : String) : m α := MonadAsl.fail msg

/-- `assert c`. -/
def assert (c : Bool) (msg : String) : m Unit := if c then pure () else fail msg

/-- `unreachable`, and the body of a cut function. -/
def unreachable {α} (msg : String := "unreachable") : m α := fail msg

/-! ## Integers -/

/-- `x DIV y`: exact division; an error unless `y > 0` and `y` divides `x`. -/
def div (x y : Int) : m Int :=
  if 0 < y ∧ x % y = 0 then pure (x.ediv y) else fail s!"{x} DIV {y}"

/-- `x DIVRM y`: division rounded towards minus infinity; an error unless `y > 0`. -/
def divrm (x y : Int) : m Int :=
  if 0 < y then pure (x.ediv y) else fail s!"{x} DIVRM {y}"

/-- `x MOD y`: the remainder of `DIVRM`; an error unless `y > 0`. -/
def mod (x y : Int) : m Int :=
  if 0 < y then pure (x.emod y) else fail s!"{x} MOD {y}"

/-- `x ^ y` on integers; an error if `y < 0`. -/
def pow (x y : Int) : m Int :=
  if 0 ≤ y then pure (x ^ y.toNat) else fail s!"{x} ^ {y}"

/-- `x << y` on integers; an error if `y < 0`. -/
def shl (x y : Int) : m Int :=
  if 0 ≤ y then pure (x * 2 ^ y.toNat) else fail s!"{x} << {y}"

/-- `x >> y` on integers (rounding towards minus infinity); an error if `y < 0`. -/
def shr (x y : Int) : m Int :=
  if 0 ≤ y then pure (x >>> y.toNat) else fail s!"{x} >> {y}"

/-- `FloorLog2(x)`, the primitive; an error unless `x > 0`. -/
def FloorLog2 (x : Int) : m Int :=
  if 0 < x then pure (Int.ofNat (Nat.log2 x.toNat)) else fail s!"FloorLog2({x})"

/-- `x[lo +: n]` on an integer: bits `lo` to `lo + n - 1` of its two's complement. -/
def Int.slice (x lo n : Int) : m Bits :=
  if 0 ≤ lo ∧ 0 ≤ n then pure ⟨n.toNat, BitVec.ofInt n.toNat (x >>> lo.toNat)⟩
  else fail s!"slice [{lo} +: {n}] of an integer"

/-- `x : integer{...}` checked against its constraints (an asserted type conversion). -/
def checkInt (x : Int) (ok : Bool) : m Int :=
  if ok then pure x else fail s!"{x} is outside its type's constraints"

/-! ## Bitvectors -/

namespace Bits

/-- A bitvector literal of width `w`. -/
def lit (w v : Nat) : Bits := ⟨w, BitVec.ofNat w v⟩

/-- `Zeros{n}` as built by the type-checker for a base value; an error if `n < 0`. -/
def zeros (n : Int) : m Bits :=
  if 0 ≤ n then pure ⟨n.toNat, 0⟩ else fail s!"bits({n})"

/-- `y` at `x`'s width. -/
def like (x y : Bits) : BitVec x.w := y.v.setWidth x.w

def and (x y : Bits) : Bits := ⟨x.w, x.v &&& x.like y⟩
def or (x y : Bits) : Bits := ⟨x.w, x.v ||| x.like y⟩
def xor (x y : Bits) : Bits := ⟨x.w, x.v ^^^ x.like y⟩
/-- `BIC`: `x AND NOT y`. -/
def bic (x y : Bits) : Bits := ⟨x.w, x.v &&& ~~~x.like y⟩
def not (x : Bits) : Bits := ⟨x.w, ~~~x.v⟩
def add (x y : Bits) : Bits := ⟨x.w, x.v + x.like y⟩
def sub (x y : Bits) : Bits := ⟨x.w, x.v - x.like y⟩
/-- `x + i` for an integer `i`: modulo `2 ^ x.w`. -/
def addInt (x : Bits) (i : Int) : Bits := ⟨x.w, BitVec.ofInt x.w (x.v.toNat + i)⟩
def subInt (x : Bits) (i : Int) : Bits := ⟨x.w, BitVec.ofInt x.w (x.v.toNat - i)⟩
/-- `x :: y`: `x` in the high bits. -/
def concat (x y : Bits) : Bits := ⟨x.w + y.w, x.v ++ y.v⟩
def eq (x y : Bits) : Bool := x.w == y.w && x.v.toNat == y.v.toNat

/-- `UInt(x)`, the primitive. -/
def UInt (x : Bits) : Int := x.v.toNat
/-- `SInt(x)`, the primitive; an error on an empty bitvector. -/
def SInt (x : Bits) : m Int :=
  if 0 < x.w then pure x.v.toInt else fail "SInt of an empty bitvector"

/-- `x[lo +: n]`; an error unless the slice lies within `x`. -/
def slice (x : Bits) (lo n : Int) : m Bits :=
  if 0 ≤ lo ∧ 0 ≤ n ∧ lo + n ≤ x.w then pure ⟨n.toNat, (x.v >>> lo.toNat).setWidth n.toNat⟩
  else fail s!"slice [{lo} +: {n}] of a {x.w}-bit value"

/-- `x[lo +: n] = y`; an error unless the slice lies within `x`. -/
def setSlice (x : Bits) (lo n : Int) (y : Bits) : m Bits :=
  if 0 ≤ lo ∧ 0 ≤ n ∧ lo + n ≤ x.w then
    let mask : BitVec x.w := (BitVec.allOnes n.toNat).setWidth x.w <<< lo.toNat
    pure ⟨x.w, (x.v &&& ~~~mask) ||| ((y.v.setWidth n.toNat).setWidth x.w <<< lo.toNat)⟩
  else fail s!"assignment to slice [{lo} +: {n}] of a {x.w}-bit value"

/-- Whether `x` matches a mask literal such as `01x` (most significant digit first; `x` matches
either bit). The mask has `x`'s width (checked by `aslref`). -/
def matchMask (x : Bits) (mask : String) : Bool :=
  let digits := mask.toList.reverse
  digits.length == x.w &&
    (digits.zipIdx.all fun (c, i) => c == 'x' || x.v.getLsbD i == (c == '1'))

/-- A write of `x` to a register declared `n` bits wide: an error unless `x` has width `n`
(which the type-checker excludes). -/
def toReg (n : Nat) (x : Bits) : m (BitVec n) :=
  if x.w = n then pure (x.v.setWidth n) else fail s!"a {x.w}-bit value written to a {n}-bit register"

/-- `x`, which is `n` bits wide, as a `BitVec n`: a register's initial value. The generated code
proves `h`, so a width mismatch fails the build instead of truncating. -/
def toBV (n : Nat) (x : Bits) (h : x.w = n) : BitVec n := h ▸ x.v

@[simp] theorem toBV_mk (n : Nat) (v : BitVec n) (h : (⟨n, v⟩ : Bits).w = n) :
    toBV n ⟨n, v⟩ h = v := rfl

end Bits

/-! ## Arrays -/

/-- `a[[i]]` for an array of length `n`; an error unless `0 ≤ i < n`. -/
def Arr.get {α} (a : Arr α) (n i : Int) : m α :=
  if 0 ≤ i ∧ i < n then pure (a i) else fail s!"index {i} of an array of length {n}"

/-- `a[[i]] = v` for an array of length `n`; an error unless `0 ≤ i < n`. -/
def Arr.set {α} (a : Arr α) (n i : Int) (v : α) : m (Arr α) :=
  if 0 ≤ i ∧ i < n then pure (fun j => if j = i then v else a j)
  else fail s!"index {i} of an array of length {n}"

/-! ## Unknown values -/

/-- `ARBITRARY : bits(n)`. -/
def arbBits (n : Int) : m Bits :=
  if 0 ≤ n then do return ⟨n.toNat, ← MonadAsl.arbBitVec n.toNat⟩ else fail s!"bits({n})"

/-- `ARBITRARY : integer`, or one satisfying `ok`: every value satisfying `ok` is a possible
outcome. A choice that does not satisfy `ok` is replaced by `dflt`, which must (it is the lower end
of the type's constraint, chosen by the generator). -/
def arbInt (ok : Int → Bool) (dflt : Int) : m Int := do
  let x ← MonadAsl.arbInteger
  return if ok x then x else dflt

/-- `ARBITRARY : boolean`. -/
def arbBool : m Bool := do return (← MonadAsl.arbBitVec 1) == 1

/-- `ARBITRARY` of an enumeration with labels `ls` (not empty). -/
def arbEnum {α} [Inhabited α] (ls : List α) : m α := do
  return ls.getD (← MonadAsl.arbInteger).toNat default

end

end KrakenASL.Asl
