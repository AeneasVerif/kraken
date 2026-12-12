/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.NvKit.WTree

/-!
# Untyped `Nat` Flat IR, 8-Way Function Table & Checkpointed Evaluator (`NvKit.UFlat`)

Arch-free (`0` ISA/Kraken.X64/Kraken.AArch64 imports, `<= std3`) untyped `Nat` IR compiled once
from typed `TFlat` and executed directly by Lean's C++ kernel with `~6–8×` lower latency and
`~4.5×` lower RAM/step than typed `TFlat`/`BitVec` reduction:
- `UWidth`, `UArg`, `UOp1`, `UOp2`, `UOp2D`, `UOp2R2`, `UOp3`, `UOp3R2`, `UFlat`: untyped scalar
  IR covering 100% of deterministic scalar QBE operations over `{bool, i8, i16, i32, i64}`.
- `UTbl`: MSB-indexed 8-way function table (`UTbl.get`, `UTbl.ofList`), with structural
  leaf-by-leaf certification (`UTblCompiles`, `UTblOkAt`, `utblCompiles_of_okAt`).
- `compileU` / `compileOp`: verified compiler from `TFlat` into `UFlat`.
- `UCallMemo` + `lookupUMemo` + `interpUMemoStep` + `Nat.rec`-based `interpUMemo`: call-boundary
  checkpointed kernel evaluator that consumes fuel only on `.call`/`.jump` and short-circuits
  memoized calls in `O(cache.length)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.NvKit

open LeanQbe.T

@[expose] public section

/-! ## 1. Scalar Widths, Arguments & Untyped Scalar Operations -/

/-- Supported scalar bitvector widths (`8`, `16`, `32`, `64`). -/
inductive UWidth where
  | w8 | w16 | w32 | w64
  deriving Repr, DecidableEq

/-- Bit count of a `UWidth`. -/
def UWidth.bits : UWidth → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64

/-- Modulus `2 ^ w.bits` as a decimal literal. -/
def UWidth.mod : UWidth → Nat
  | .w8 => M8 | .w16 => M16 | .w32 => M32 | .w64 => M64

/-- Bitmask `2 ^ w.bits - 1` as a decimal literal. -/
def UWidth.mask : UWidth → Nat
  | .w8 => 255 | .w16 => 65535 | .w32 => 4294967295 | .w64 => 18446744073709551615

/-- Sign bit `2 ^ (w.bits - 1)` as a decimal literal. -/
def UWidth.signBit : UWidth → Nat
  | .w8 => 128 | .w16 => 32768 | .w32 => 2147483648 | .w64 => 9223372036854775808

/-- Shift-count mask `w.bits - 1` (`7`/`15`/`31`/`63`). -/
def UWidth.shiftMask : UWidth → Nat
  | .w8 => 7 | .w16 => 15 | .w32 => 31 | .w64 => 63

/-- Convert a `Nat` bit width to `UWidth` via `Nat.beq` (avoids 65-branch `Nat.casesOn`). -/
def toUWidth (w : Nat) : Option UWidth :=
  match Nat.beq w 64 with
  | true => some .w64
  | false =>
    match Nat.beq w 32 with
    | true => some .w32
    | false =>
      match Nat.beq w 16 with
      | true => some .w16
      | false =>
        match Nat.beq w 8 with
        | true => some .w8
        | false => none

theorem toUWidth_bits {w : Nat} {uw : UWidth} (h : toUWidth w = some uw) : uw.bits = w := by
  dsimp only [toUWidth] at h
  cases h64 : Nat.beq w 64 <;> rw [h64] at h <;> dsimp only at h
  · cases h32 : Nat.beq w 32 <;> rw [h32] at h <;> dsimp only at h
    · cases h16 : Nat.beq w 16 <;> rw [h16] at h <;> dsimp only at h
      · cases h8 : Nat.beq w 8 <;> rw [h8] at h <;> cases h
        exact (Nat.eq_of_beq_eq_true h8).symm
      · cases h; exact (Nat.eq_of_beq_eq_true h16).symm
    · cases h; exact (Nat.eq_of_beq_eq_true h32).symm
  · cases h; exact (Nat.eq_of_beq_eq_true h64).symm

/-- Untyped operand: de Bruijn variable index or canonical `Nat` immediate. -/
inductive UArg where
  | var (idx : Nat)
  | imm (val : Nat)
  deriving Repr, DecidableEq

/-- Total 1-input, 1-output untyped scalar operations. -/
inductive UOp1 where
  | id
  | bnot
  | neg (w : UWidth)
  | not (w : UWidth)
  | trunc (w : UWidth)
  | sext (src dst : UWidth)
  | bswap (w : UWidth)
  | clz (w : UWidth)
  | ctz (w : UWidth)
  | popcnt (w : UWidth)
  deriving Repr, DecidableEq

/-- Total 2-input, 1-output untyped scalar operations. -/
inductive UOp2 where
  | fst
  | add (w : UWidth)
  | sub (w : UWidth)
  | mul (w : UWidth)
  | and
  | or
  | xor
  | shl (w : UWidth)
  | lshr (w : UWidth)
  | ashr (w : UWidth)
  | rotl (w : UWidth)
  | rotr (w : UWidth)
  | udiv0
  | sdiv0 (w : UWidth)
  | cmp (o : CmpOp) (w : UWidth)
  | bcmp (o : CmpOp)
  deriving Repr, DecidableEq

/-- Fallible (UB-checked) 2-input, 1-output scalar operations. -/
inductive UOp2D where
  | udiv
  | urem
  | sdiv (w : UWidth)
  | srem (w : UWidth)
  deriving Repr, DecidableEq

/-- Total 2-input, 2-output scalar operations. -/
inductive UOp2R2 where
  | umulw (w : UWidth)
  deriving Repr, DecidableEq

/-- Total 3-input, 1-output scalar operations. -/
inductive UOp3 where
  | select
  deriving Repr, DecidableEq

/-- Total 3-input, 2-output scalar operations. -/
inductive UOp3R2 where
  | addc (w : UWidth)
  | subb (w : UWidth)
  deriving Repr, DecidableEq

/-! ## 2. Fast Kernel-Primitive `Nat` Evaluators (Constant-LHS `Nat.add` Discipline) -/

/-- Modular subtraction `a - b` mod `w.mod` with constant `w.mod` on LHS of `Nat.add`. -/
def subW (w : UWidth) (a b : Nat) : Nat :=
  match Nat.ble b a with
  | true => Nat.sub a b
  | false => Nat.sub (Nat.add w.mod a) b

/-- Modular negation `-a` mod `w.mod`. -/
def negW (w : UWidth) (a : Nat) : Nat :=
  match Nat.beq a 0 with
  | true => 0
  | false => Nat.sub w.mod a

/-- Order-preserving unsigned key for signed two's-complement comparison (`a + 2^(w-1) mod 2^w`).
Constant `w.signBit` stays on the LHS of `Nat.add`. -/
def signedKey (w : UWidth) (a : Nat) : Nat :=
  match Nat.ble w.signBit a with
  | true => Nat.sub a w.signBit
  | false => Nat.add w.signBit a

/-- Sign extension from `src` to `dst` (`src.bits ≤ dst.bits`), constant on LHS of `Nat.add`. -/
def sextW (src dst : UWidth) (a : Nat) : Nat :=
  match Nat.ble src.signBit a with
  | true => Nat.add (Nat.sub dst.mod src.mod) a
  | false => a

/-- Arithmetic right shift of `a` by `sh = b &&& w.shiftMask` bits. -/
def ashrW (w : UWidth) (a b : Nat) : Nat :=
  let sh := Nat.land b w.shiftMask
  match Nat.ble w.signBit a with
  | true => Nat.sub w.mask (Nat.shiftRight (Nat.sub w.mask a) sh)
  | false => Nat.shiftRight a sh

/-- Rotate left of `a` by `b &&& w.shiftMask` bits at width `w`. -/
def rotlW (w : UWidth) (a b : Nat) : Nat :=
  let k := Nat.land b w.shiftMask
  match Nat.beq k 0 with
  | true => a
  | false =>
    Nat.lor (Nat.land (Nat.shiftLeft a k) w.mask) (Nat.shiftRight a (Nat.sub w.bits k))

/-- Rotate right of `a` by `b &&& w.shiftMask` bits at width `w`. -/
def rotrW (w : UWidth) (a b : Nat) : Nat :=
  let k := Nat.land b w.shiftMask
  match Nat.beq k 0 with
  | true => a
  | false =>
    Nat.lor (Nat.shiftRight a k) (Nat.land (Nat.shiftLeft a (Nat.sub w.bits k)) w.mask)

/-- Byte-swap for scalar width `w`. -/
def bswapW (w : UWidth) (a : Nat) : Nat :=
  match w with
  | .w8 => a
  | .w16 =>
    Nat.lor (Nat.shiftLeft (Nat.land a 255) 8) (Nat.shiftRight a 8)
  | .w32 =>
    let b0 := Nat.land a 255
    let b1 := Nat.land (Nat.shiftRight a 8) 255
    let b2 := Nat.land (Nat.shiftRight a 16) 255
    let b3 := Nat.shiftRight a 24
    Nat.lor (Nat.shiftLeft b0 24)
      (Nat.lor (Nat.shiftLeft b1 16) (Nat.lor (Nat.shiftLeft b2 8) b3))
  | .w64 =>
    let b0 := Nat.land a 255
    let b1 := Nat.land (Nat.shiftRight a 8) 255
    let b2 := Nat.land (Nat.shiftRight a 16) 255
    let b3 := Nat.land (Nat.shiftRight a 24) 255
    let b4 := Nat.land (Nat.shiftRight a 32) 255
    let b5 := Nat.land (Nat.shiftRight a 40) 255
    let b6 := Nat.land (Nat.shiftRight a 48) 255
    let b7 := Nat.shiftRight a 56
    Nat.lor (Nat.shiftLeft b0 56)
      (Nat.lor (Nat.shiftLeft b1 48)
        (Nat.lor (Nat.shiftLeft b2 40)
          (Nat.lor (Nat.shiftLeft b3 32)
            (Nat.lor (Nat.shiftLeft b4 24)
              (Nat.lor (Nat.shiftLeft b5 16)
                (Nat.lor (Nat.shiftLeft b6 8) b7))))))

/-- Count leading zeros in the low `n` bits of `a` (matches `BitVec.clz`). -/
def clzAux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a =>
    match Nat.beq (Nat.land (Nat.shiftRight a n) 1) 1 with
    | true => 0
    | false => Nat.add 1 (clzAux n a)

/-- Count trailing zeros in the low `n` bits of `a` (matches `a.reverse.clz`). -/
def ctzAux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a =>
    match Nat.beq (Nat.land a 1) 1 with
    | true => 0
    | false => Nat.add 1 (ctzAux n (Nat.shiftRight a 1))

/-- Population count of the low `n` bits of `a` (matches `BitVec.cpop`). -/
def popcntAux : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => Nat.add (Nat.land a 1) (popcntAux n (Nat.shiftRight a 1))

/-- Signed truncating division (`tdiv`) on canonical `Nat` representations (`b ≠ 0`). -/
def sdivW (w : UWidth) (a b : Nat) : Nat :=
  let na := Nat.ble w.signBit a
  let nb := Nat.ble w.signBit b
  let ma := match na with | true => Nat.sub w.mod a | false => a
  let mb := match nb with | true => Nat.sub w.mod b | false => b
  let q := Nat.div ma mb
  match na == nb with
  | true => Nat.land q w.mask
  | false => negW w (Nat.land q w.mask)

/-- Signed truncating remainder (`tmod`) on canonical `Nat` representations (`b ≠ 0`). -/
def sremW (w : UWidth) (a b : Nat) : Nat :=
  let na := Nat.ble w.signBit a
  let nb := Nat.ble w.signBit b
  let ma := match na with | true => Nat.sub w.mod a | false => a
  let mb := match nb with | true => Nat.sub w.mod b | false => b
  let r := Nat.mod ma mb
  match na with
  | true => negW w r
  | false => r

/-- Evaluate a `UOp1` on a canonical `Nat` argument. -/
def evalUOp1 (op : UOp1) (a : Nat) : Nat :=
  match op with
  | .id => a
  | .bnot => Nat.sub 1 a
  | .neg w => negW w a
  | .not w => Nat.sub w.mask a
  | .trunc w => Nat.land a w.mask
  | .sext src dst => sextW src dst a
  | .bswap w => bswapW w a
  | .clz w => clzAux w.bits a
  | .ctz w => ctzAux w.bits a
  | .popcnt w => popcntAux w.bits a

/-- Convert a `Bool` to `0`/`1` (`Nat`). -/
def boolToNat : Bool → Nat
  | false => 0
  | true => 1

/-- Evaluate an integer comparison `CmpOp` on canonical `Nat` operands at width `w`. -/
def evalUCmp (o : CmpOp) (w : UWidth) (a b : Nat) : Nat :=
  match o with
  | .eq => boolToNat (Nat.beq a b)
  | .ne => match Nat.beq a b with | true => 0 | false => 1
  | .ult => match Nat.ble b a with | true => 0 | false => 1
  | .ule => boolToNat (Nat.ble a b)
  | .ugt => match Nat.ble a b with | true => 0 | false => 1
  | .uge => boolToNat (Nat.ble b a)
  | .slt => match Nat.ble (signedKey w b) (signedKey w a) with | true => 0 | false => 1
  | .sle => boolToNat (Nat.ble (signedKey w a) (signedKey w b))
  | .sgt => match Nat.ble (signedKey w a) (signedKey w b) with | true => 0 | false => 1
  | .sge => boolToNat (Nat.ble (signedKey w b) (signedKey w a))

/-- Evaluate a `CmpOp` on `Bool` operands encoded as `0`/`1`. -/
def evalUBoolCmp (o : CmpOp) (a b : Nat) : Nat :=
  match o with
  | .eq => boolToNat (Nat.beq a b)
  | .ne => match Nat.beq a b with | true => 0 | false => 1
  | .ult => match Nat.beq a 0 with | true => b | false => 0
  | .ule => match Nat.beq a 0 with | true => 1 | false => b
  | .ugt => match Nat.beq b 0 with | true => a | false => 0
  | .uge => match Nat.beq b 0 with | true => 1 | false => a
  | .slt => match Nat.beq b 0 with | true => a | false => 0
  | .sle => match Nat.beq b 0 with | true => 1 | false => a
  | .sgt => match Nat.beq a 0 with | true => b | false => 0
  | .sge => match Nat.beq a 0 with | true => 1 | false => b

/-- Evaluate a total binary `UOp2` on canonical `Nat` operands. -/
def evalUOp2 (op : UOp2) (a b : Nat) : Nat :=
  match op with
  | .fst => a
  | .add w => Nat.land (Nat.add a b) w.mask
  | .sub w => subW w a b
  | .mul w => Nat.land (Nat.mul a b) w.mask
  | .and => Nat.land a b
  | .or => Nat.lor a b
  | .xor => Nat.xor a b
  | .shl w => Nat.land (Nat.shiftLeft a (Nat.land b w.shiftMask)) w.mask
  | .lshr w => Nat.shiftRight a (Nat.land b w.shiftMask)
  | .ashr w => ashrW w a b
  | .rotl w => rotlW w a b
  | .rotr w => rotrW w a b
  | .udiv0 => match Nat.beq b 0 with | true => 0 | false => Nat.div a b
  | .sdiv0 w => match Nat.beq b 0 with | true => 0 | false => sdivW w a b
  | .cmp o w => evalUCmp o w a b
  | .bcmp o => evalUBoolCmp o a b

/-- Evaluate a fallible (UB-checked) binary `UOp2D` on canonical `Nat` operands. -/
def evalUOp2D (op : UOp2D) (a b : Nat) : Option Nat :=
  match op with
  | .udiv => match Nat.beq b 0 with | true => none | false => some (Nat.div a b)
  | .urem => match Nat.beq b 0 with | true => none | false => some (Nat.mod a b)
  | .sdiv w =>
    match Nat.beq b 0 with
    | true => none
    | false =>
      match Nat.beq a w.signBit && Nat.beq b w.mask with
      | true => none
      | false => some (sdivW w a b)
  | .srem w =>
    match Nat.beq b 0 with
    | true => none
    | false =>
      match Nat.beq a w.signBit && Nat.beq b w.mask with
      | true => none
      | false => some (sremW w a b)

/-- Evaluate a 2-result binary `UOp2R2`, returning `(lo, hi)`. -/
def evalUOp2R2 (op : UOp2R2) (a b : Nat) : Nat × Nat :=
  match op with
  | .umulw w =>
    let p := Nat.mul a b
    (Nat.land p w.mask, Nat.shiftRight p w.bits)

/-- Evaluate a 3-input, 1-output `UOp3`. -/
def evalUOp3 (op : UOp3) (c a b : Nat) : Nat :=
  match op with
  | .select => match Nat.beq c 0 with | true => b | false => a

/-- Evaluate a 3-input, 2-output `UOp3R2`, returning `(r0, r1)`. -/
def evalUOp3R2 (op : UOp3R2) (a b c : Nat) : Nat × Nat :=
  match op with
  | .addc w =>
    let s := Nat.add (Nat.add a b) c
    (Nat.land s w.mask, boolToNat (Nat.ble w.mod s))
  | .subb w =>
    let bc := Nat.add b c
    let r := subW w (subW w a b) c
    let borrow := match Nat.ble bc a with | true => 0 | false => 1
    (r, borrow)

/-! ## 3. Untyped Flat IR (`UFlat`) & Verified Compiler (`compileU`) -/

/-- Untyped first-order de Bruijn IR for fast kernel evaluation. -/
inductive UFlat where
  | let1 (op : UOp1) (a : UArg) (k : UFlat)
  | let2 (op : UOp2) (a b : UArg) (k : UFlat)
  | let2D (op : UOp2D) (a b : UArg) (k : UFlat)
  | let2_2 (op : UOp2R2) (a b : UArg) (k : UFlat)
  | let3 (op : UOp3) (a b c : UArg) (k : UFlat)
  | let3_2 (op : UOp3R2) (a b c : UArg) (k : UFlat)
  | load (nb : Nat) (a : UArg) (k : UFlat)
  | store (nb : Nat) (v a : UArg) (k : UFlat)
  | call (fnId : Nat) (args : List UArg) (k : UFlat)
  | jnz (c : UArg) (t e : UFlat)
  | jump (j : Nat) (args : List UArg)
  | ret (vs : List UArg)
  | hlt
  | group (bodies : List UFlat) (k : UFlat)
  deriving Repr

/-- True iff `t` is a scalar boolean or bitvector type (`.bool` or `.bits _`). -/
def isBitOrBool : Ty → Bool
  | .bool => true
  | .bits _ => true
  | _ => false

/-- Compile a typed `Arg K t` into `UArg`, checking index scope and type agreement against `Γ`. -/
def compileUArg (Γ : List Ty) (t : Ty) : Arg K t → Option UArg
  | .var i =>
    match listGet? Γ i with
    | some t' =>
      match t'.beq t with
      | true => some (.var i)
      | false => none
    | none => none
  | .imm c =>
    match isBitOrBool t with
    | true => some (.imm (valToNat t c))
    | false => none

/-- Compile a tuple of typed `Arg K` operands into `List UArg`. -/
def compileUArgs (Γ : List Ty) : {ts : List Ty} → Tup (Arg K) ts → Option (List UArg)
  | [], () => some []
  | t :: _, (a, as) =>
    match compileUArg Γ t a with
    | some ua =>
      match compileUArgs Γ as with
      | some uas => some (ua :: uas)
      | none => none
    | none => none

/-- Compile a typed `OpCode` and operand tuple into a `UFlat → UFlat` wrapper. -/
def compileOpCode (Γ : List Ty) :
    {sig ts : List Ty} → OpCode sig ts → Tup (Arg K) sig → Option (UFlat → UFlat)
  | _, _, .copy t, (a, ()) | _, _, .declassify t, (a, ()) =>
    match isBitOrBool t, compileUArg Γ t a with
    | true, some ua => some (.let1 .id ua)
    | _, _ => none
  | _, _, .neg t, (a, ()) =>
    match t with
    | .bool => (compileUArg Γ .bool a).map (.let1 .id)
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a with
      | some uw, some ua => some (.let1 (.neg uw) ua)
      | _, _ => none
    | _ => none
  | _, _, .not t, (a, ()) =>
    match t with
    | .bool => (compileUArg Γ .bool a).map (.let1 .bnot)
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a with
      | some uw, some ua => some (.let1 (.not uw) ua)
      | _, _ => none
    | _ => none
  | _, _, .bswap t, (a, ()) =>
    match t with
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a with
      | some uw, some ua => some (.let1 (.bswap uw) ua)
      | _, _ => none
    | _ => none
  | _, _, .clz w, (a, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a with
    | some uw, some ua => some (.let1 (.clz uw) ua)
    | _, _ => none
  | _, _, .ctz w, (a, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a with
    | some uw, some ua => some (.let1 (.ctz uw) ua)
    | _, _ => none
  | _, _, .popcnt w, (a, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a with
    | some uw, some ua => some (.let1 (.popcnt uw) ua)
    | _, _ => none
  | _, _, .zext m n, (a, ()) =>
    match Nat.ble m n, compileUArg Γ (.bits m) a with
    | true, some ua => some (.let1 .id ua)
    | _, _ => none
  | _, _, .sext m n, (a, ()) =>
    match Nat.ble m n, toUWidth m, toUWidth n, compileUArg Γ (.bits m) a with
    | true, some wm, some wn, some ua =>
      if wm == wn then some (.let1 .id ua) else some (.let1 (.sext wm wn) ua)
    | _, _, _, _ => none
  | _, _, .trunc m n, (a, ()) =>
    match Nat.ble n m, toUWidth n, compileUArg Γ (.bits m) a with
    | true, some wn, some ua => some (.let1 (.trunc wn) ua)
    | _, _, _ => none
  | _, _, .ofBool n, (a, ()) =>
    match Nat.ble 1 n, compileUArg Γ .bool a with
    | true, some ua => some (.let1 .id ua)
    | _, _ => none
  | _, _, .bitcast t u _, (a, ()) =>
    match isBitOrBool t, isBitOrBool u, compileUArg Γ t a with
    | true, true, some ua => some (.let1 .id ua)
    | _, _, _ => none
  | _, _, .add t, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 .xor ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.add uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .sub t, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 .xor ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.sub uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .mul t, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 .and ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.mul uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .and t, (a, b, ()) =>
    match isBitOrBool t, compileUArg Γ t a, compileUArg Γ t b with
    | true, some ua, some ub => some (.let2 .and ua ub)
    | _, _, _ => none
  | _, _, .or t, (a, b, ()) =>
    match isBitOrBool t, compileUArg Γ t a, compileUArg Γ t b with
    | true, some ua, some ub => some (.let2 .or ua ub)
    | _, _, _ => none
  | _, _, .xor t, (a, b, ()) =>
    match isBitOrBool t, compileUArg Γ t a, compileUArg Γ t b with
    | true, some ua, some ub => some (.let2 .xor ua ub)
    | _, _, _ => none
  | _, _, .shl t, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 .fst ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.shl uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .lshr t, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 .fst ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.lshr uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .ashr t, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 .fst ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.ashr uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .rotl t, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 .fst ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.rotl uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .rotr t, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 .fst ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.rotr uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .cmp o t _ rfl, (a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some ua, some ub => some (.let2 (.bcmp o) ua ub)
      | _, _ => none
    | .bits w =>
      match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uw, some ua, some ub => some (.let2 (.cmp o uw) ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .udiv w, (a, b, ()) =>
    match compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
    | some ua, some ub => some (.let2D .udiv ua ub)
    | _, _ => none
  | _, _, .urem w, (a, b, ()) =>
    match compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
    | some ua, some ub => some (.let2D .urem ua ub)
    | _, _ => none
  | _, _, .sdiv w, (a, b, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
    | some uw, some ua, some ub => some (.let2D (.sdiv uw) ua ub)
    | _, _, _ => none
  | _, _, .srem w, (a, b, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
    | some uw, some ua, some ub => some (.let2D (.srem uw) ua ub)
    | _, _, _ => none
  | _, _, .udiv0 w, (a, b, ()) =>
    match compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
    | some ua, some ub => some (.let2 .udiv0 ua ub)
    | _, _ => none
  | _, _, .sdiv0 w, (a, b, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
    | some uw, some ua, some ub => some (.let2 (.sdiv0 uw) ua ub)
    | _, _, _ => none
  | _, _, .umulw w, (a, b, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
    | some uw, some ua, some ub => some (.let2_2 (.umulw uw) ua ub)
    | _, _, _ => none
  | _, _, .select t, (c, a, b, ()) =>
    match isBitOrBool t, compileUArg Γ .bool c, compileUArg Γ t a, compileUArg Γ t b with
    | true, some uc, some ua, some ub => some (.let3 .select uc ua ub)
    | _, _, _, _ => none
  | _, _, .blend t _ rfl, (c, a, b, ()) =>
    match t with
    | .bool =>
      match compileUArg Γ .bool c, compileUArg Γ .bool a, compileUArg Γ .bool b with
      | some uc, some ua, some ub => some (.let3 .select uc ua ub)
      | _, _, _ => none
    | .bits w =>
      match compileUArg Γ .bool c, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b with
      | some uc, some ua, some ub => some (.let3 .select uc ua ub)
      | _, _, _ => none
    | _ => none
  | _, _, .addc w, (a, b, c, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b,
        compileUArg Γ .bool c with
    | some uw, some ua, some ub, some uc => some (.let3_2 (.addc uw) ua ub uc)
    | _, _, _, _ => none
  | _, _, .subb w, (a, b, c, ()) =>
    match toUWidth w, compileUArg Γ (.bits w) a, compileUArg Γ (.bits w) b,
        compileUArg Γ .bool c with
    | some uw, some ua, some ub, some uc => some (.let3_2 (.subb uw) ua ub uc)
    | _, _, _, _ => none
  | _, _, .prefetch _, (a, ()) =>
    match compileUArg Γ i64 a with
    | some _ => some id
    | none => none
  | _, _, _, _ => none

/-- Compile a typed `Op K ts` into a `UFlat → UFlat` continuation wrapper. -/
def compileOp (Γ : List Ty) {ts : List Ty} (op : Op K ts) : Option (UFlat → UFlat) :=
  compileOpCode Γ op.code op.args

/-- Find the index of `sig` inside `sigs` (starting at `idx`). -/
def findSigIdx (target : SigEntry) : List SigEntry → Nat → Option Nat
  | [], _ => none
  | s :: ss, idx =>
    match SigEntry.beq s target with
    | true => some idx
    | false => findSigIdx target ss (idx + 1)

theorem findSigIdx_some {target : SigEntry} :
    ∀ {sigs : List SigEntry} {idx res : Nat},
      findSigIdx target sigs idx = some res →
      idx ≤ res ∧ sigs[res - idx]? = some target
  | [], _, _, h => by cases h
  | s :: ss, idx, res, h => by
    dsimp only [findSigIdx] at h
    cases hb : SigEntry.beq s target
    · rw [hb] at h; dsimp only at h
      obtain ⟨hle, hget⟩ := findSigIdx_some h
      have hpos : 0 < res - idx := by omega
      have hsub : res - idx = (res - (idx + 1)) + 1 := by omega
      refine ⟨by omega, ?_⟩
      rw [hsub]; exact hget
    · rw [hb] at h; cases h
      exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; exact congrArg some (SigEntry.beq_iff_eq.mp hb)⟩

mutual
/-- Verified compiler from typed `TFlat rs` into untyped `UFlat`. -/
def compileU (sigs : List SigEntry) (Δ : List (List Ty)) (Γ : List Ty) {rs : List Ty} :
    TFlat rs → Option UFlat
  | .let_ (ts := ts) op k =>
    match compileOp Γ op with
    | some mk =>
      match compileU sigs Δ (pushTypes ts Γ) k with
      | some uk => some (mk uk)
      | none => none
    | none => none
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ => none
  | .load t a k =>
    match scalarMemCode t, compileUArg Γ i64 a with
    | some nb, some ua =>
      match compileU sigs Δ (t :: Γ) k with
      | some uk => some (.load nb ua uk)
      | none => none
    | _, _ => none
  | .store (t := t) v a k =>
    match scalarMemCode t, compileUArg Γ t v, compileUArg Γ i64 a with
    | some nb, some uv, some ua =>
      match compileU sigs Δ Γ k with
      | some uk => some (.store nb uv ua uk)
      | none => none
    | _, _, _ => none
  | .call f (as := as) bs args k _ =>
    match findSigIdx (f, as, bs) sigs 0, compileUArgs Γ args with
    | some fnId, some uargs =>
      match compileU sigs Δ (pushTypes bs Γ) k with
      | some uk => some (.call fnId uargs uk)
      | none => none
    | _, _ => none
  | .callTable _ _ _ _ _ => none
  | .stackalloc _ _ _ _ _ => none
  | .jnz c t e =>
    match compileUArg Γ .bool c, compileU sigs Δ Γ t, compileU sigs Δ Γ e with
    | some uc, some ut, some ue => some (.jnz uc ut ue)
    | _, _, _ => none
  | .jump (ts := ts) j args =>
    match listGet? Δ j with
    | some ts' =>
      match Ty.listBeq ts' ts, compileUArgs Γ args with
      | true, some uargs => some (.jump j uargs)
      | _, _ => none
    | none => none
  | .ret vs =>
    match compileUArgs Γ vs with
    | some uvs => some (.ret uvs)
    | none => none
  | .exit _ _ => none
  | .hlt => some .hlt
  | .group (sig := sig) bodies k =>
    let Δ' := pushTypes sig Δ
    match compileUBlocks sigs Δ' Γ bodies [], compileU sigs Δ' Γ k with
    | some ubodies, some uk => some (.group ubodies uk)
    | _, _ => none

/-- Compile `TBlocks rs sig` into a `List UFlat` matching `pushTBlocks` order. -/
def compileUBlocks (sigs : List SigEntry) (Δ : List (List Ty)) (Γ : List Ty) {rs : List Ty} :
    {sig : List (List Ty)} → TBlocks rs sig → List UFlat → Option (List UFlat)
  | [], .nil, acc => some acc
  | ts :: _, .cons b bs, acc =>
    match compileU sigs Δ (pushTypes ts Γ) b with
    | some ub => compileUBlocks sigs Δ Γ bs (ub :: acc)
    | none => none
end

/-! ## 4. 8-Way Function Table (`UTbl`) & Leaf-by-Leaf Certification (`UTblOkAt`) -/

/-- MSB-indexed 8-way tree storing compiled `UFlat` function bodies by `fnId : Nat`. -/
inductive UTbl where
  | empty
  | leaf (uf : UFlat)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : UTbl)
  deriving Repr

/-- Select child `r ∈ 0..7` of a `UTbl` node via 3-level `Nat.ble`/`Nat.beq` tree. -/
def UTbl.pickChild (r : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : UTbl) : UTbl :=
  match Nat.ble r 3 with
  | true =>
    match Nat.ble r 1 with
    | true => match Nat.beq r 0 with | true => c0 | false => c1
    | false => match Nat.beq r 2 with | true => c2 | false => c3
  | false =>
    match Nat.ble r 5 with
    | true => match Nat.beq r 4 with | true => c4 | false => c5
    | false => match Nat.beq r 6 with | true => c6 | false => c7

/-- Internal MSB-first lookup (assumes `fnId < 8 ^ d`). -/
def UTbl.getAux (d : Nat) (t : UTbl) (fnId : Nat) : Option UFlat :=
  match t with
  | .empty => none
  | .leaf uf => match d with | 0 => some uf | _ + 1 => none
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    match d with
    | 0 => none
    | d' + 1 =>
      UTbl.getAux d' (UTbl.pickChild (WTree.octIdx d' fnId) c0 c1 c2 c3 c4 c5 c6 c7) fnId

/-- Sound bounds-checked 8-way function lookup (`none` whenever `fnId ≥ 8 ^ d`). -/
def UTbl.get (d : Nat) (t : UTbl) (fnId : Nat) : Option UFlat :=
  match Nat.beq (Nat.shiftRight fnId (Nat.mul 3 d)) 0 with
  | true => UTbl.getAux d t fnId
  | false => none

/-- Update child `r ∈ 0..7` in a `UTbl` node. -/
def UTbl.updNode (r : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 c' : UTbl) : UTbl :=
  match Nat.ble r 3 with
  | true =>
    match Nat.ble r 1 with
    | true =>
      match Nat.beq r 0 with
      | true => .node c' c1 c2 c3 c4 c5 c6 c7
      | false => .node c0 c' c2 c3 c4 c5 c6 c7
    | false =>
      match Nat.beq r 2 with
      | true => .node c0 c1 c' c3 c4 c5 c6 c7
      | false => .node c0 c1 c2 c' c4 c5 c6 c7
  | false =>
    match Nat.ble r 5 with
    | true =>
      match Nat.beq r 4 with
      | true => .node c0 c1 c2 c3 c' c5 c6 c7
      | false => .node c0 c1 c2 c3 c4 c' c6 c7
    | false =>
      match Nat.beq r 6 with
      | true => .node c0 c1 c2 c3 c4 c5 c' c7
      | false => .node c0 c1 c2 c3 c4 c5 c6 c'

/-- Insert `(fnId, uf)` into a depth-`d` `UTbl` (MSB-first). -/
def UTbl.set : Nat → UTbl → Nat → UFlat → UTbl
  | 0, _, _, uf => .leaf uf
  | d + 1, .empty, fnId, uf =>
    let c' := UTbl.set d .empty fnId uf
    UTbl.updNode (WTree.octIdx d fnId) .empty .empty .empty .empty .empty .empty .empty .empty c'
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, fnId, uf =>
    let r := WTree.octIdx d fnId
    let c' := UTbl.set d (UTbl.pickChild r c0 c1 c2 c3 c4 c5 c6 c7) fnId uf
    UTbl.updNode r c0 c1 c2 c3 c4 c5 c6 c7 c'
  | _, t, _, _ => t

/-- Build a depth-`d` `UTbl` from a list of `(fnId, uf)` entries. -/
def UTbl.ofList (d : Nat) (entries : List (Nat × UFlat)) : UTbl :=
  entries.foldl (fun t p => UTbl.set d t p.1 p.2) .empty

/-- Every function present in the 8-way `UTbl` compiles a well-formed `fn ∈ M.fns`. -/
def UTblCompiles (M : Module) (tblD : Nat) (sigs : List SigEntry) (utbl : UTbl) : Prop :=
  ∀ fnId uf, UTbl.get tblD utbl fnId = some uf →
    ∃ fn ∈ M.fns, sigs[fnId]? = some fn.sig ∧ fn.Wf ∧
      compileU sigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf

/-- Structural leaf-by-leaf certification judgment for a `UTbl` subtree at depth `d` covering
indices `[base, base + 8 ^ d)`. Each `.leaf uf` requires one `compileU ... = some uf` leaf. -/
inductive UTblOkAt (M : Module) (sigs : List SigEntry) : Nat → Nat → UTbl → Prop where
  | empty (d base : Nat) : UTblOkAt M sigs d base .empty
  | leaf {base : Nat} {uf : UFlat} {fn : Fn}
      (hmem : fn ∈ M.fns)
      (hsig : sigs[base]? = some fn.sig)
      (hwf : fn.Wf)
      (hcomp : compileU sigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
      UTblOkAt M sigs 0 base (.leaf uf)
  | node {d base c0 c1 c2 c3 c4 c5 c6 c7} :
      UTblOkAt M sigs d (base + 0 * 8 ^ d) c0 →
      UTblOkAt M sigs d (base + 1 * 8 ^ d) c1 →
      UTblOkAt M sigs d (base + 2 * 8 ^ d) c2 →
      UTblOkAt M sigs d (base + 3 * 8 ^ d) c3 →
      UTblOkAt M sigs d (base + 4 * 8 ^ d) c4 →
      UTblOkAt M sigs d (base + 5 * 8 ^ d) c5 →
      UTblOkAt M sigs d (base + 6 * 8 ^ d) c6 →
      UTblOkAt M sigs d (base + 7 * 8 ^ d) c7 →
      UTblOkAt M sigs (d + 1) base (.node c0 c1 c2 c3 c4 c5 c6 c7)

private theorem octIdx_of_aligned_range {d base fnId : Nat}
    (hdvd : 8 ^ (d + 1) ∣ base) (hlo : base ≤ fnId) (hhi : fnId < base + 8 ^ (d + 1)) :
    let r := WTree.octIdx d fnId
    r < 8 ∧ base + r * 8 ^ d ≤ fnId ∧ fnId < base + r * 8 ^ d + 8 ^ d := by
  rcases hdvd with ⟨q, rfl⟩
  have hpow : 8 ^ (d + 1) = 8 ^ d * 8 := Nat.pow_succ 8 d
  have hp0 : 0 < 8 ^ d := Nat.pow_pos (by decide)
  have hrem_lt : fnId - 8 ^ (d + 1) * q < 8 * 8 ^ d := by
    have : 8 ^ (d + 1) = 8 * 8 ^ d := by rw [hpow, Nat.mul_comm]
    omega
  have hfn : fnId = (fnId - 8 ^ (d + 1) * q) + 8 ^ d * (8 * q) := by
    have : 8 ^ (d + 1) * q = 8 ^ d * (8 * q) := by rw [hpow, Nat.mul_assoc]
    omega
  have hdiv : fnId / 8 ^ d = (fnId - 8 ^ (d + 1) * q) / 8 ^ d + 8 * q := by
    conv => lhs; rw [hfn]
    rw [Nat.add_mul_div_left _ _ hp0]
  have hr_lt : (fnId - 8 ^ (d + 1) * q) / 8 ^ d < 8 := by
    rw [Nat.div_lt_iff_lt_mul hp0]; exact hrem_lt
  have hoct : WTree.octIdx d fnId = (fnId - 8 ^ (d + 1) * q) / 8 ^ d := by
    rw [WTree.octIdx_eq, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
  have hmod := Nat.div_add_mod (fnId - 8 ^ (d + 1) * q) (8 ^ d)
  have hmod_lt := Nat.mod_lt (fnId - 8 ^ (d + 1) * q) hp0
  have hmul_comm : 8 ^ d * ((fnId - 8 ^ (d + 1) * q) / 8 ^ d) =
      ((fnId - 8 ^ (d + 1) * q) / 8 ^ d) * 8 ^ d := Nat.mul_comm _ _
  refine ⟨WTree.octIdx_lt d fnId, ?_, ?_⟩ <;> rw [hoct] <;> omega

private theorem utblOkAt_getAux {M : Module} {sigs : List SigEntry} {d base : Nat} {t : UTbl}
    (hok : UTblOkAt M sigs d base t) :
    8 ^ d ∣ base →
    ∀ {fnId : Nat} {uf : UFlat},
      base ≤ fnId → fnId < base + 8 ^ d →
      UTbl.getAux d t fnId = some uf →
      ∃ fn ∈ M.fns, sigs[fnId]? = some fn.sig ∧ fn.Wf ∧
        compileU sigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf := by
  induction hok with
  | empty d base => intro _ _ _ _ _ h; cases d <;> cases h
  | @leaf base _ fn hmem hsig hwf hcomp =>
    intro _ fnId uf hlo hhi hget
    have heq : fnId = base := by omega
    subst heq
    dsimp only [UTbl.getAux] at hget; cases hget
    exact ⟨fn, hmem, hsig, hwf, hcomp⟩
  | @node d base c0 c1 c2 c3 c4 c5 c6 c7 _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro hdvd fnId uf hlo hhi hget
    have hdvd_child : ∀ r, 8 ^ d ∣ base + r * 8 ^ d := fun r => by
      rcases hdvd with ⟨q, rfl⟩
      refine ⟨8 * q + r, ?_⟩
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm r (8 ^ d)]
    obtain ⟨hr_lt, hlo', hhi'⟩ := octIdx_of_aligned_range hdvd hlo hhi
    dsimp only [UTbl.getAux] at hget
    have hcases : WTree.octIdx d fnId = 0 ∨ WTree.octIdx d fnId = 1 ∨ WTree.octIdx d fnId = 2 ∨
        WTree.octIdx d fnId = 3 ∨ WTree.octIdx d fnId = 4 ∨ WTree.octIdx d fnId = 5 ∨
        WTree.octIdx d fnId = 6 ∨ WTree.octIdx d fnId = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · rw [h] at hget hlo' hhi'; exact ih0 (hdvd_child 0) hlo' hhi' hget
    · rw [h] at hget hlo' hhi'; exact ih1 (hdvd_child 1) hlo' hhi' hget
    · rw [h] at hget hlo' hhi'; exact ih2 (hdvd_child 2) hlo' hhi' hget
    · rw [h] at hget hlo' hhi'; exact ih3 (hdvd_child 3) hlo' hhi' hget
    · rw [h] at hget hlo' hhi'; exact ih4 (hdvd_child 4) hlo' hhi' hget
    · rw [h] at hget hlo' hhi'; exact ih5 (hdvd_child 5) hlo' hhi' hget
    · rw [h] at hget hlo' hhi'; exact ih6 (hdvd_child 6) hlo' hhi' hget
    · rw [h] at hget hlo' hhi'; exact ih7 (hdvd_child 7) hlo' hhi' hget

/-- Assemble `UTblCompiles` from a leaf-by-leaf `UTblOkAt M sigs tblD 0 utbl` certificate. -/
theorem utblCompiles_of_okAt {M : Module} {tblD : Nat} {sigs : List SigEntry} {utbl : UTbl}
    (hok : UTblOkAt M sigs tblD 0 utbl) : UTblCompiles M tblD sigs utbl := by
  intro fnId uf hget
  dsimp only [UTbl.get] at hget
  cases hsh : Nat.beq (Nat.shiftRight fnId (Nat.mul 3 tblD)) 0
  · rw [hsh] at hget; cases hget
  · rw [hsh] at hget; dsimp only at hget
    have hdiv0 : fnId / 8 ^ tblD = 0 := by
      have h0 : Nat.shiftRight fnId (Nat.mul 3 tblD) = 0 := Nat.eq_of_beq_eq_true hsh
      have hsh_eq : Nat.shiftRight fnId (Nat.mul 3 tblD) = fnId / 2 ^ (3 * tblD) :=
        Nat.shiftRight_eq_div_pow fnId (3 * tblD)
      have hpow : 2 ^ (3 * tblD) = 8 ^ tblD := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
      rw [hsh_eq, hpow] at h0
      exact h0
    have hlt : fnId < 8 ^ tblD := by
      have hp0 : 0 < 8 ^ tblD := Nat.pow_pos (by decide)
      exact Nat.lt_of_not_le fun hge => by
        have := Nat.div_pos hge hp0; omega
    exact utblOkAt_getAux hok (Nat.dvd_zero _) (Nat.zero_le _) (by simpa using hlt) hget

/-! ## 5. Checkpointed Call-Memo Interpreter (`UCallMemo`, `interpUMemo`) -/

/-- Memoized call checkpoint `(fnId, args, memIn) ↦ (rets, memOut)`. -/
structure UCallMemo where
  fnId : Nat
  args : List Nat
  memIn : WSlab
  rets : List Nat
  memOut : WSlab
  deriving Repr

/-- Boolean equality on `List Nat`. -/
def listNatBeq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && listNatBeq xs ys
  | _, _ => false

theorem listNatBeq_eq : {a b : List Nat} → listNatBeq a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    dsimp only [listNatBeq] at h; simp only [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, listNatBeq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

/-- Look up a matching memoized call checkpoint in `cache`. -/
def lookupUMemo : List UCallMemo → Nat → List Nat → WSlab → Option (List Nat × WSlab)
  | [], _, _, _ => none
  | e :: rest, fnId, args, s =>
    match Nat.beq e.fnId fnId && listNatBeq e.args args && e.memIn.beq s with
    | true => some (e.rets, e.memOut)
    | false => lookupUMemo rest fnId args s

theorem lookupUMemo_some {cache : List UCallMemo} {fnId : Nat} {args : List Nat} {s : WSlab}
    {rets : List Nat} {s' : WSlab}
    (h : lookupUMemo cache fnId args s = some (rets, s')) :
    ∃ e ∈ cache, e.fnId = fnId ∧ e.args = args ∧ e.memIn = s ∧ e.rets = rets ∧ e.memOut = s' := by
  induction cache with
  | nil => cases h
  | cons e rest ih =>
    dsimp only [lookupUMemo] at h
    cases hm : (Nat.beq e.fnId fnId && listNatBeq e.args args && e.memIn.beq s)
    · rw [hm] at h; dsimp only at h
      obtain ⟨e', hmem, hrest⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem e hmem, hrest⟩
    · rw [hm] at h; cases h
      simp only [Bool.and_eq_true] at hm
      exact ⟨e, List.mem_cons_self, Nat.eq_of_beq_eq_true hm.1.1, listNatBeq_eq hm.1.2,
        WSlab.beq_eq hm.2, rfl, rfl⟩

/-- Lexical group frame for untyped evaluation. -/
structure UFrame where
  entries : List UFlat
  vs : List Nat

/-- Direct `List Nat` lookup without `GetElem?`. -/
def listGetNat : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetNat xs n

/-- Direct `List UFlat` lookup without `GetElem?`. -/
def listGetUFlat : List UFlat → Nat → Option UFlat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetUFlat xs n

/-- Push a `List Nat` in reverse order onto `acc` (matching `pushTup`). -/
def pushListRev : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => pushListRev xs (x :: acc)

/-- Evaluate an untyped operand `UArg` in `vs`. -/
def evalUArg (vs : List Nat) : UArg → Option Nat
  | .var i => listGetNat vs i
  | .imm c => some c

/-- Evaluate a list of untyped operands in `vs`. -/
def evalUArgs (vs : List Nat) : List UArg → Option (List Nat)
  | [] => some []
  | a :: as =>
    match evalUArg vs a with
    | some v =>
      match evalUArgs vs as with
      | some vs' => some (v :: vs')
      | none => none
    | none => none

/-- Look up label `j` in the lexical `UFrame` stack. -/
def lookupULabel : List UFrame → Nat → Option (UFlat × List Nat × List UFrame)
  | [], _ => none
  | frame :: rest, j =>
    match Nat.ble (Nat.add j 1) frame.entries.length with
    | true =>
      match listGetUFlat frame.entries j with
      | some b => some (b, frame.vs, frame :: rest)
      | none => none
    | false => lookupULabel rest (Nat.sub j frame.entries.length)

/-- Structural straight-line step of `interpUMemo`: recurses structurally on `uf : UFlat`
and invokes the fuel-decremented continuation `go` only on `.call` and `.jump`. -/
def interpUMemoStep (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo)
    (go : List UFrame → List Nat → UFlat → WSlab → Option (List Nat × WSlab))
    (ls : List UFrame) (vs : List Nat) (uf : UFlat) (s : WSlab) : Option (List Nat × WSlab) :=
  match uf with
  | .let1 op a k =>
    match evalUArg vs a with
    | some av => interpUMemoStep tblD utbl cache go ls (evalUOp1 op av :: vs) k s
    | none => none
  | .let2 op a b k =>
    match evalUArg vs a with
    | some av =>
      match evalUArg vs b with
      | some bv => interpUMemoStep tblD utbl cache go ls (evalUOp2 op av bv :: vs) k s
      | none => none
    | none => none
  | .let2D op a b k =>
    match evalUArg vs a with
    | some av =>
      match evalUArg vs b with
      | some bv =>
        match evalUOp2D op av bv with
        | some r => interpUMemoStep tblD utbl cache go ls (r :: vs) k s
        | none => none
      | none => none
    | none => none
  | .let2_2 op a b k =>
    match evalUArg vs a with
    | some av =>
      match evalUArg vs b with
      | some bv =>
        let (r0, r1) := evalUOp2R2 op av bv
        interpUMemoStep tblD utbl cache go ls (r1 :: r0 :: vs) k s
      | none => none
    | none => none
  | .let3 op c a b k =>
    match evalUArg vs c with
    | some cv =>
      match evalUArg vs a with
      | some av =>
        match evalUArg vs b with
        | some bv => interpUMemoStep tblD utbl cache go ls (evalUOp3 op cv av bv :: vs) k s
        | none => none
      | none => none
    | none => none
  | .let3_2 op a b c k =>
    match evalUArg vs a with
    | some av =>
      match evalUArg vs b with
      | some bv =>
        match evalUArg vs c with
        | some cv =>
          let (r0, r1) := evalUOp3R2 op av bv cv
          interpUMemoStep tblD utbl cache go ls (r1 :: r0 :: vs) k s
        | none => none
      | none => none
    | none => none
  | .load nb a k =>
    match evalUArg vs a with
    | some av =>
      match s.load nb av with
      | some v => interpUMemoStep tblD utbl cache go ls (v :: vs) k s
      | none => none
    | none => none
  | .store nb v a k =>
    match evalUArg vs v with
    | some vv =>
      match evalUArg vs a with
      | some av =>
        match s.store nb av vv with
        | some s' => interpUMemoStep tblD utbl cache go ls vs k s'
        | none => none
      | none => none
    | none => none
  | .call fnId args k =>
    match evalUArgs vs args with
    | some vargs =>
      match lookupUMemo cache fnId vargs s with
      | some (rets, s1) =>
        interpUMemoStep tblD utbl cache go ls (pushListRev rets vs) k s1
      | none =>
        match UTbl.get tblD utbl fnId with
        | some callee =>
          match go [] (pushListRev vargs []) callee s with
          | some (rets, s1) =>
            interpUMemoStep tblD utbl cache go ls (pushListRev rets vs) k s1
          | none => none
        | none => none
    | none => none
  | .jnz c t e =>
    match evalUArg vs c with
    | some cv =>
      match Nat.beq cv 0 with
      | true => interpUMemoStep tblD utbl cache go ls vs e s
      | false => interpUMemoStep tblD utbl cache go ls vs t s
    | none => none
  | .jump j args =>
    match evalUArgs vs args with
    | some vargs =>
      match lookupULabel ls j with
      | some (b, vs_tgt, ls_tgt) => go ls_tgt (pushListRev vargs vs_tgt) b s
      | none => none
    | none => none
  | .ret vs' =>
    match evalUArgs vs vs' with
    | some rets => some (rets, s)
    | none => none
  | .hlt => none
  | .group bodies k =>
    interpUMemoStep tblD utbl cache go (⟨bodies, vs⟩ :: ls) vs k s

/-- `Nat.rec`-based checkpointed untyped kernel evaluator (avoids `Nat.brecOn` / `Nat.below`
allocation; `interpUMemo_succ` is `rfl`). -/
def interpUMemo (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo) :
    Nat → List UFrame → List Nat → UFlat → WSlab → Option (List Nat × WSlab) :=
  Nat.rec
    (fun _ _ _ _ => none)
    (fun _ go ls vs uf s => interpUMemoStep tblD utbl cache go ls vs uf s)

theorem interpUMemo_zero (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo)
    (ls : List UFrame) (vs : List Nat) (uf : UFlat) (s : WSlab) :
    interpUMemo tblD utbl cache 0 ls vs uf s = none := rfl

theorem interpUMemo_succ (tblD : Nat) (utbl : UTbl) (cache : List UCallMemo) (fuel : Nat)
    (ls : List UFrame) (vs : List Nat) (uf : UFlat) (s : WSlab) :
    interpUMemo tblD utbl cache (fuel + 1) ls vs uf s =
      interpUMemoStep tblD utbl cache (interpUMemo tblD utbl cache fuel) ls vs uf s := rfl

/-- Erase one function entry from a depth-`d` 8-way `UTbl` (for negative fallback witnesses). -/
def utblErase : Nat → UTbl → Nat → UTbl
  | _, .empty, _ => .empty
  | 0, _, _ => .empty
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, idx =>
    let shift := 8 ^ d
    let branch := idx / shift
    let rem := idx % shift
    match branch with
    | 0 => .node (utblErase d c0 rem) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (utblErase d c1 rem) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (utblErase d c2 rem) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (utblErase d c3 rem) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (utblErase d c4 rem) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (utblErase d c5 rem) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (utblErase d c6 rem) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (utblErase d c7 rem)
  | _ + 1, .leaf _, _ => .empty

end

end LeanQbe.T.NvKit
