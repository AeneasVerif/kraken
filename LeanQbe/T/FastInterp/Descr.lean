module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.Ops

/-!
# Proof-Level Semantic Descriptors and Abstract Bytecode Machine (`AVM`)

Defines:
* `Descr` (~14 instruction shapes) and `Instr.sem : Instr → Descr`.
* `encVal` / `encTup` / `decVal` / `decTup` bridging `LeanQbe.T.Val` (`.bool` and `.bits n`,
  `n ≤ 64`) to 64-bit zero-extended slot values.
* `AVM`: the specification abstract bytecode machine over a functional `List UInt64` frame,
  call stack, PC, and `Kraken.Mem 64` memory (`AVM.State`, `AVM.dstep`, `AVM.step`, `AVM.init`,
  `AVM.run`), used by `compile_sound` (PR-FI4) and `vm_refines` (PR-FI5).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Scalar Word Semantics Helpers -/

/-- Sign-extend a `64 - sh` bit value (zero-extended in `UInt64`) to `Int64`. -/
def sext64 (sh : UInt8) (x : UInt64) : Int64 :=
  let s := sh.toUInt64
  ((x <<< s).toInt64) >>> s.toInt64

/-- Masked arithmetic right shift of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
def evalAshr (n : UInt8) (m a b : UInt64) : UInt64 :=
  let nw := n.toUInt64
  let sh := 64 - nw
  let amt := b % nw
  (((a <<< sh).toInt64) >>> (sh + amt).toInt64).toUInt64 &&& m

/-- Immediate masked arithmetic right shift (`sh = 64 - n`, `amt + sh < 64`). -/
def evalAshrI (amt sh : UInt8) (m a : UInt64) : UInt64 :=
  (((a <<< sh.toUInt64).toInt64) >>> (sh.toUInt64 + amt.toUInt64).toInt64).toUInt64 &&& m

/-- Masked rotate left of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
def evalRotl (n : UInt8) (m a b : UInt64) : UInt64 :=
  let nw := n.toUInt64
  let amt := b % nw
  ((a <<< amt) ||| (a >>> (nw - amt))) &&& m

/-- Masked rotate right of width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
def evalRotr (n : UInt8) (m a b : UInt64) : UInt64 :=
  let nw := n.toUInt64
  let amt := b % nw
  ((a >>> amt) ||| (a <<< (nw - amt))) &&& m

/-- Immediate masked rotate left (`amt < n`, `1 ≤ n ≤ 64`). -/
def evalRotlI (amt n : UInt8) (m a : UInt64) : UInt64 :=
  ((a <<< amt.toUInt64) ||| (a >>> (n - amt).toUInt64)) &&& m

/-- Immediate masked rotate right (`amt < n`, `1 ≤ n ≤ 64`). -/
def evalRotrI (amt n : UInt8) (m a : UInt64) : UInt64 :=
  ((a >>> amt.toUInt64) ||| (a <<< (n - amt).toUInt64)) &&& m

/-- Sign extension from `64 - sh` bits masked to `m`. -/
def evalSext (sh : UInt8) (m a : UInt64) : UInt64 :=
  (sext64 sh a).toUInt64 &&& m

/-- Integer comparison predicate evaluation (`sh = 64 - n` for signed predicates). -/
def evalCmpBool (o : CmpCode) (sh : UInt8) (a b : UInt64) : Bool :=
  match o with
  | 0 => a == b
  | 1 => a != b
  | 2 => a < b
  | 3 => a ≤ b
  | 4 => b < a
  | 5 => b ≤ a
  | 6 => sext64 sh a < sext64 sh b
  | 7 => sext64 sh a ≤ sext64 sh b
  | 8 => sext64 sh b < sext64 sh a
  | 9 => sext64 sh b ≤ sext64 sh a
  | _ => false

/-- Integer comparison returning `1` (`true`) or `0` (`false`). -/
def evalCmp (o : CmpCode) (sh : UInt8) (a b : UInt64) : UInt64 :=
  if evalCmpBool o sh a b then 1 else 0

/-- Add with carry `(sum, cout)` at width `n` (`n ≤ 64`, `m = 2^n - 1`). -/
def evalAddc (n : UInt8) (m a b c : UInt64) : UInt64 × UInt64 :=
  let cin : UInt64 := if c != 0 then 1 else 0
  if n == 64 then
    let s1 := a + b
    let s2 := s1 + cin
    let cout : UInt64 := if s1 < a || s2 < s1 then 1 else 0
    (s2, cout)
  else
    let s := a + b + cin
    (s &&& m, if s > m then 1 else 0)

/-- Subtract with borrow `(diff, bout)` masked by `m`. -/
def evalSubb (m a b c : UInt64) : UInt64 × UInt64 :=
  let cin : UInt64 := if c != 0 then 1 else 0
  let bout : UInt64 := if a < b || (a == b && cin != 0) then 1 else 0
  ((a - b - cin) &&& m, bout)

/-- Full 64×64 → 128-bit unsigned multiplication `(lo, hi)` using four 32-bit products. -/
def umul64 (a b : UInt64) : UInt64 × UInt64 :=
  let lo := a * b
  let a0 := a &&& 0xffffffff
  let a1 := a >>> 32
  let b0 := b &&& 0xffffffff
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xffffffff) + (p10 &&& 0xffffffff)
  let hi := p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
  (lo, hi)

/-- Unsigned widening multiply `(lo, hi)` at width `n` (`1 ≤ n ≤ 64`, `m = 2^n - 1`). -/
def evalUmulw (n : UInt8) (m a b : UInt64) : UInt64 × UInt64 :=
  if n == 64 then umul64 a b
  else if n ≤ 32 then
    let p := a * b
    (p &&& m, p >>> n.toUInt64)
  else
    let (lo64, hi64) := umul64 a b
    let nw := n.toUInt64
    let hi := ((hi64 <<< (64 - nw)) ||| (lo64 >>> nw)) &&& m
    (lo64 &&& m, hi)

/-- Signed widening multiply `(lo, hi)` at width `n` (`1 ≤ n ≤ 64`, `sh = 64 - n`). -/
def evalSmulw (n sh : UInt8) (m a b : UInt64) : UInt64 × UInt64 :=
  let sa := (sext64 sh a).toUInt64
  let sb := (sext64 sh b).toUInt64
  let (lo64, uhi64) := umul64 sa sb
  let shi64 :=
    uhi64 - (if sa.toInt64 < 0 then sb else 0) - (if sb.toInt64 < 0 then sa else 0)
  if n == 64 then (lo64, shi64)
  else
    let lo := lo64 &&& m
    let hi := ((shi64 <<< sh.toUInt64) ||| (lo64 >>> n.toUInt64)) &&& m
    (lo, hi)

/-- Signed division trapping on `b == 0` or `intMin / -1`. -/
def evalSdiv (sh : UInt8) (m a b : UInt64) : Option UInt64 :=
  let intMin := (m >>> 1) + 1
  if b == 0 || (a == intMin && b == m) then none
  else some (((sext64 sh a / sext64 sh b).toUInt64) &&& m)

/-- Signed remainder trapping on `b == 0` or `intMin % -1`. -/
def evalSrem (sh : UInt8) (m a b : UInt64) : Option UInt64 :=
  let intMin := (m >>> 1) + 1
  if b == 0 || (a == intMin && b == m) then none
  else some (((sext64 sh a % sext64 sh b).toUInt64) &&& m)

/-- Total signed division (`a / 0 = 0`, `intMin / -1 = intMin`). -/
def evalSdiv0 (sh : UInt8) (m a b : UInt64) : UInt64 :=
  if b == 0 then 0 else ((sext64 sh a / sext64 sh b).toUInt64) &&& m

/-- Pure 64-bit count leading zeros. -/
def clz64 (x : UInt64) : UInt64 :=
  if x == 0 then 64
  else
    let b32 := x >>> 32 == 0
    let n1 : UInt64 := if b32 then 32 else 0
    let x1 : UInt64 := if b32 then x else x >>> 32
    let b16 := x1 >>> 16 == 0
    let n2 := if b16 then n1 + 16 else n1
    let x2 := if b16 then x1 else x1 >>> 16
    let b8 := x2 >>> 8 == 0
    let n3 := if b8 then n2 + 8 else n2
    let x3 := if b8 then x2 else x2 >>> 8
    let b4 := x3 >>> 4 == 0
    let n4 := if b4 then n3 + 4 else n3
    let x4 := if b4 then x3 else x3 >>> 4
    let b2 := x4 >>> 2 == 0
    let n5 := if b2 then n4 + 2 else n4
    let x5 := if b2 then x4 else x4 >>> 2
    if x5 >>> 1 == 0 then n5 + 1 else n5

/-- Pure 64-bit count trailing zeros. -/
def ctz64 (x : UInt64) : UInt64 :=
  if x == 0 then 64
  else
    let b32 := x &&& 0x00000000ffffffff == 0
    let n1 : UInt64 := if b32 then 32 else 0
    let x1 : UInt64 := if b32 then x >>> 32 else x
    let b16 := x1 &&& 0x000000000000ffff == 0
    let n2 := if b16 then n1 + 16 else n1
    let x2 := if b16 then x1 >>> 16 else x1
    let b8 := x2 &&& 0x00000000000000ff == 0
    let n3 := if b8 then n2 + 8 else n2
    let x3 := if b8 then x2 >>> 8 else x2
    let b4 := x3 &&& 0x000000000000000f == 0
    let n4 := if b4 then n3 + 4 else n3
    let x4 := if b4 then x3 >>> 4 else x3
    let b2 := x4 &&& 0x0000000000000003 == 0
    let n5 := if b2 then n4 + 2 else n4
    let x5 := if b2 then x4 >>> 2 else x4
    if x5 &&& 1 == 0 then n5 + 1 else n5

/-- Pure 64-bit population count. -/
def popcnt64 (x : UInt64) : UInt64 :=
  let x := x - ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
  let x := (x &&& (0x3333333333333333 : UInt64)) +
    ((x >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
  let x := (x + (x >>> (4 : UInt64))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  (x * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)

/-- Pure 64-bit byte swap. -/
def bswap64 (x : UInt64) : UInt64 :=
  ((x &&& 0x00000000000000ff) <<< 56) |||
  ((x &&& 0x000000000000ff00) <<< 40) |||
  ((x &&& 0x0000000000ff0000) <<< 24) |||
  ((x &&& 0x00000000ff000000) <<< 8)  |||
  ((x &&& 0x000000ff00000000) >>> 8)  |||
  ((x &&& 0x0000ff0000000000) >>> 24) |||
  ((x &&& 0x00ff000000000000) >>> 40) |||
  ((x &&& 0xff00000000000000) >>> 56)

/-- Count trailing zeros clamped to width `n`. -/
def evalCtz (n : UInt8) (a : UInt64) : UInt64 :=
  let c := ctz64 a
  let nw := n.toUInt64
  if c > nw then nw else c

/-- Signed 8-bit `> 0` predicate via `UInt64` bitmask (`1 ≤ (x &&& 0xff) ≤ 127`). -/
@[inline] def isSgt8 (x : UInt64) : Bool :=
  (x &&& 0xff) - 1 < 0x7f

/-- Signed 8-bit `≥ 0` predicate via `UInt64` bitmask (`(x &&& 0x80) == 0`). -/
@[inline] def isSge8 (x : UInt64) : Bool :=
  (x &&& 0x80) == 0

/-- Signed 8-bit `< 0` predicate via `UInt64` bitmask (`(x &&& 0x80) != 0`). -/
@[inline] def isSlt8 (x : UInt64) : Bool :=
  (x &&& 0x80) != 0

/-! ## Proof-Level Semantic Descriptor (`Descr`) -/

/-- Proof-level instruction shapes factoring `Instr` into semantic forms. -/
inductive Descr where
  | const (d : Slot) (v : UInt64)
  | un (f : UInt64 → UInt64) (d a : Slot)
  | bin (f : UInt64 → UInt64 → UInt64) (d a b : Slot)
  | binI (f : UInt64 → UInt64 → UInt64) (d a : Slot) (imm : UInt64)
  | binTrap (f : UInt64 → UInt64 → Option UInt64) (d a b : Slot)
  | tern (f : UInt64 → UInt64 → UInt64 → UInt64) (d a b c : Slot)
  | bin2 (f : UInt64 → UInt64 → UInt64 × UInt64) (d0 d1 a b : Slot)
  | tern2 (f : UInt64 → UInt64 → UInt64 → UInt64 × UInt64) (d0 d1 a b c : Slot)
  | ld (bytes : Nat) (isBool : Bool) (d a : Slot) (m : UInt64)
  | st (bytes : Nat) (v a : Slot)
  | br (cond : Option Slot) (tgt : UInt32)
  | call (fn : UInt32) (argBase retBase : Slot)
  | ret (resBase : Slot)
  | trap
  | ldx (bytes : Nat) (scale : UInt64) (d b i : Slot) (disp mask : UInt64)
  | stx (bytes : Nat) (scale : UInt64) (v b i : Slot) (disp : UInt64)
  | ldd (bytes : Nat) (d b : Slot) (disp mask : UInt64)
  | std (bytes : Nat) (v b : Slot) (disp : UInt64)
  | brc (p : UInt64 → UInt64 → Bool) (a b : Slot) (tgt : UInt32)
  | brcI (p : UInt64 → UInt64 → Bool) (a : Slot) (imm : UInt64) (tgt : UInt32)
  | brv (p : UInt64 → Bool) (b i : Slot) (tgt : UInt32)
  | incbr (i lim : Slot) (tgt : UInt32)

/-- Map every `Instr` constructor to its proof-level `Descr`. -/
def Instr.sem : Instr → Descr
  | .addM d a b m => .bin (fun x y => (x + y) &&& m) d a b
  | .subM d a b m => .bin (fun x y => (x - y) &&& m) d a b
  | .mulM d a b m => .bin (fun x y => (x * y) &&& m) d a b
  | .negM d a m => .un (fun x => (0 - x) &&& m) d a
  | .and d a b => .bin (· &&& ·) d a b
  | .or d a b => .bin (· ||| ·) d a b
  | .xor d a b => .bin (· ^^^ ·) d a b
  | .notM d a m => .un (fun x => (~~~x) &&& m) d a
  | .shlM d a b n m => .bin (fun x y => (x <<< (y % n.toUInt64)) &&& m) d a b
  | .lshr d a b n => .bin (fun x y => x >>> (y % n.toUInt64)) d a b
  | .ashr d a b n m => .bin (evalAshr n m) d a b
  | .rotl d a b n m => .bin (evalRotl n m) d a b
  | .rotr d a b n m => .bin (evalRotr n m) d a b
  | .addI d a imm m => .binI (fun x y => (x + y) &&& m) d a imm
  | .subI d a imm m => .binI (fun x y => (x - y) &&& m) d a imm
  | .mulI d a imm m => .binI (fun x y => (x * y) &&& m) d a imm
  | .andI d a imm => .binI (· &&& ·) d a imm
  | .orI d a imm => .binI (· ||| ·) d a imm
  | .xorI d a imm => .binI (· ^^^ ·) d a imm
  | .shlI d a amt m => .un (fun x => (x <<< amt.toUInt64) &&& m) d a
  | .lshrI d a amt => .un (fun x => x >>> amt.toUInt64) d a
  | .ashrI d a amt sh m => .un (evalAshrI amt sh m) d a
  | .rotlI d a amt n m => .un (evalRotlI amt n m) d a
  | .rotrI d a amt n m => .un (evalRotrI amt n m) d a
  | .mov d a => .un id d a
  | .movI d imm => .const d imm
  | .cmp o d a b sh => .bin (evalCmp o sh) d a b
  | .cmpI o d a imm sh => .binI (evalCmp o sh) d a imm
  | .select d c a b => .tern (fun cv av bv => if cv != 0 then av else bv) d c a b
  | .zext d a => .un id d a
  | .sext d a sh m => .un (evalSext sh m) d a
  | .trunc d a m => .un (· &&& m) d a
  | .addc d0 d1 a b c n m => .tern2 (evalAddc n m) d0 d1 a b c
  | .subb d0 d1 a b c m => .tern2 (evalSubb m) d0 d1 a b c
  | .umulw d0 d1 a b n m => .bin2 (evalUmulw n m) d0 d1 a b
  | .smulw d0 d1 a b n sh m => .bin2 (evalSmulw n sh m) d0 d1 a b
  | .udiv d a b => .binTrap (fun x y => if y == 0 then none else some (x / y)) d a b
  | .sdiv d a b sh m => .binTrap (evalSdiv sh m) d a b
  | .urem d a b => .binTrap (fun x y => if y == 0 then none else some (x % y)) d a b
  | .srem d a b sh m => .binTrap (evalSrem sh m) d a b
  | .udiv0 d a b => .bin (fun x y => if y == 0 then 0 else x / y) d a b
  | .sdiv0 d a b sh m => .bin (evalSdiv0 sh m) d a b
  | .clz d a sh => .un (fun x => clz64 x - sh.toUInt64) d a
  | .ctz d a n => .un (evalCtz n) d a
  | .popcnt d a => .un popcnt64 d a
  | .bswap d a sh => .un (fun x => bswap64 x >>> sh.toUInt64) d a
  | .ld1 d a m => .ld 1 false d a m
  | .ld2 d a m => .ld 2 false d a m
  | .ld4 d a m => .ld 4 false d a m
  | .ld8 d a m => .ld 8 false d a m
  | .ldBool d a => .ld 1 true d a 1
  | .st1 v a => .st 1 v a
  | .st2 v a => .st 2 v a
  | .st4 v a => .st 4 v a
  | .st8 v a => .st 8 v a
  | .jmp tgt => .br none tgt
  | .jnz c tgt => .br (some c) tgt
  | .call fn argBase retBase => .call fn argBase retBase
  | .ret resBase => .ret resBase
  | .trap => .trap
  | .ld4x d b i disp m => .ldx 4 2 d b i disp m
  | .st4x v b i disp => .stx 4 2 v b i disp
  | .ld1x d b i disp m => .ldx 1 0 d b i disp m
  | .st1x v b i disp => .stx 1 0 v b i disp
  | .ld8d d b disp m => .ldd 8 d b disp m
  | .st8d v b disp => .std 8 v b disp
  | .ld8x d b i disp m => .ldx 8 3 d b i disp m
  | .st8x v b i disp => .stx 8 3 v b i disp
  | .ld4d d b disp m => .ldd 4 d b disp m
  | .st4d v b disp => .std 4 v b disp
  | .ld1d d b disp m => .ldd 1 d b disp m
  | .st1d v b disp => .std 1 v b disp
  | .jeq a b tgt => .brc (· == ·) a b tgt
  | .jne a b tgt => .brc (· != ·) a b tgt
  | .jult a b tgt => .brc (· < ·) a b tgt
  | .juge a b tgt => .brc (· ≥ ·) a b tgt
  | .jeqI a imm tgt => .brcI (· == ·) a imm tgt
  | .jneI a imm tgt => .brcI (· != ·) a imm tgt
  | .jtst a imm tgt => .brcI (fun x m => (x &&& m) != 0) a imm tgt
  | .jntst a imm tgt => .brcI (fun x m => (x &&& m) == 0) a imm tgt
  | .jvgt b i tgt => .brv isSgt8 b i tgt
  | .jvge b i tgt => .brv isSge8 b i tgt
  | .jsgt8 a tgt => .brcI (fun x _ => isSgt8 x) a 0 tgt
  | .jslt8 a tgt => .brcI (fun x _ => isSlt8 x) a 0 tgt
  | .incjlt i lim tgt => .incbr i lim tgt

/-! ## IR Value Encoding / Decoding -/

/-- Encode a typed IR value (`.bool` or `.bits n` with `n ≤ 64`) as a 64-bit slot word. -/
def encVal : {t : Ty} → Val t → UInt64
  | .bool, b => if b then 1 else 0
  | .bits _, x => UInt64.ofNat x.toNat
  | .float _, _ => 0
  | .pair _ _, _ => 0

/-- Encode a tuple of typed IR values into a list of 64-bit slot words. -/
def encTup : {ts : List Ty} → Tup Val ts → List UInt64
  | [], () => []
  | _ :: _, (x, xs) => encVal x :: encTup xs

/-- Decode a 64-bit slot word back into a typed IR value (`.bool` or `.bits n`). -/
def decVal : (t : Ty) → UInt64 → Option (Val t)
  | .bool, u => if u == 0 then some false else if u == 1 then some true else none
  | .bits n, u => some (BitVec.ofNat n u.toNat)
  | .float _, _ => none
  | .pair _ _, _ => none

/-- Decode a list of 64-bit slot words into a typed IR tuple. -/
def decTup : (ts : List Ty) → List UInt64 → Option (Tup Val ts)
  | [], [] => some ()
  | t :: ts, u :: us => do
    let v ← decVal t u
    let vs ← decTup ts us
    some (v, vs)
  | _, _ => none

/-! ## Abstract Bytecode Machine (`AVM`) -/

namespace AVM

/-- Saved caller continuation on the abstract call stack. -/
structure SavedFrame where
  pc : Nat
  frame : List UInt64
  retCount : Nat
  retBase : Slot
  deriving Repr, Inhabited

/-- Abstract bytecode machine state over `List UInt64` frame and `Kraken.Mem 64`. -/
structure State where
  pc : Nat
  frame : List UInt64
  retCount : Nat
  mem : Mem 64
  stk : List SavedFrame

/-- Single-step transition outcome of `AVM`. -/
inductive StepResult where
  | next (s : State)
  | done (res : List UInt64) (m : Mem 64)
  | trap

/-- Fuel-bounded execution outcome of `AVM`. -/
inductive RunResult where
  | done (res : List UInt64) (m : Mem 64)
  | outOfFuel
  | trap

/-- Read a slot from an abstract frame (`0` if out of bounds). -/
def frameGet (f : List UInt64) (s : Slot) : UInt64 :=
  f.getD s.toNat 0

/-- Write a slot in an abstract frame. -/
def frameSet (f : List UInt64) (s : Slot) (v : UInt64) : List UInt64 :=
  f.set s.toNat v

/-- Initialize a frame of length `numSlots` from argument list `args` (zero-padded). -/
def initFrame (numSlots : Nat) (args : List UInt64) : List UInt64 :=
  args.take numSlots ++ List.replicate (numSlots - args.length) 0

/-- Read `count` consecutive slots starting at `base`. -/
def readSlice (f : List UInt64) (base : Nat) : Nat → List UInt64
  | 0 => []
  | k + 1 => f.getD base 0 :: readSlice f (base + 1) k

/-- Write a list of values into consecutive slots starting at `base`. -/
def writeSlice (f : List UInt64) (base : Nat) : List UInt64 → List UInt64
  | [] => f
  | v :: vs => writeSlice (f.set base v) (base + 1) vs

/-- Exact little-endian load against `Mem 64` matching `LeanQbe.T.loadVal`. -/
def memLoad (m : Mem 64) (bytes : Nat) (isBool : Bool) (addr mask : UInt64) :
    Option UInt64 :=
  (m.loadInt addr.toBitVec bytes).bind fun i =>
    if isBool then
      if i == 0 || i == 1 then some (if i == 1 then 1 else 0) else none
    else
      some (UInt64.ofNat i.toNat &&& mask)

/-- Exact little-endian store against `Mem 64` matching `LeanQbe.T.storeOk` / `storeMem`. -/
def memStore (m : Mem 64) (bytes : Nat) (addr val : UInt64) : Option (Mem 64) :=
  match m.loadInt addr.toBitVec bytes with
  | some _ => some (m.storeInt addr.toBitVec bytes val.toNat)
  | none => none

/-- Execute one semantic descriptor `d` in `P` from state `s`. -/
def dstep (P : Prog) (d : Descr) (s : State) : StepResult :=
  match d with
  | .const dst v =>
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .un f dst a =>
    let av := frameGet s.frame a
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (f av) }
  | .bin f dst a b =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (f av bv) }
  | .binI f dst a imm =>
    let av := frameGet s.frame a
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (f av imm) }
  | .binTrap f dst a b =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    match f av bv with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .tern f dst a b c =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    let cv := frameGet s.frame c
    .next { s with pc := s.pc + 1, frame := frameSet s.frame dst (f av bv cv) }
  | .bin2 f d0 d1 a b =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    let (r0, r1) := f av bv
    let f1 := frameSet s.frame d0 r0
    let f2 := frameSet f1 d1 r1
    .next { s with pc := s.pc + 1, frame := f2 }
  | .tern2 f d0 d1 a b c =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    let cv := frameGet s.frame c
    let (r0, r1) := f av bv cv
    let f1 := frameSet s.frame d0 r0
    let f2 := frameSet f1 d1 r1
    .next { s with pc := s.pc + 1, frame := f2 }
  | .ld bytes isBool dst a mask =>
    let addr := frameGet s.frame a
    match memLoad s.mem bytes isBool addr mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .st bytes v a =>
    let vv := frameGet s.frame v
    let addr := frameGet s.frame a
    match memStore s.mem bytes addr vv with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .br none tgt =>
    .next { s with pc := tgt.toNat }
  | .br (some c) tgt =>
    let cv := frameGet s.frame c
    .next { s with pc := if cv != 0 then tgt.toNat else s.pc + 1 }
  | .call fnIdx argBase retBase =>
    match P.fns[fnIdx.toNat]? with
    | none => .trap
    | some callee =>
      let args := readSlice s.frame argBase.toNat callee.arity.toNat
      let saved : SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
      .next {
        pc := callee.entry.toNat
        frame := initFrame callee.numSlots.toNat args
        retCount := callee.retCount.toNat
        mem := s.mem
        stk := saved :: s.stk
      }
  | .ret resBase =>
    let res := readSlice s.frame resBase.toNat s.retCount
    match s.stk with
    | [] => .done res s.mem
    | saved :: rest =>
      let frame' := writeSlice saved.frame saved.retBase.toNat res
      .next {
        pc := saved.pc
        frame := frame'
        retCount := saved.retCount
        mem := s.mem
        stk := rest
      }
  | .trap => .trap
  | .ldx bytes scale dst b i disp mask =>
    let addr := frameGet s.frame b + (frameGet s.frame i <<< scale) + disp
    match memLoad s.mem bytes false addr mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .stx bytes scale v b i disp =>
    let vv := frameGet s.frame v
    let addr := frameGet s.frame b + (frameGet s.frame i <<< scale) + disp
    match memStore s.mem bytes addr vv with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .ldd bytes dst b disp mask =>
    let addr := frameGet s.frame b + disp
    match memLoad s.mem bytes false addr mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := frameSet s.frame dst v }
  | .std bytes v b disp =>
    let vv := frameGet s.frame v
    let addr := frameGet s.frame b + disp
    match memStore s.mem bytes addr vv with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .brc p a b tgt =>
    let av := frameGet s.frame a
    let bv := frameGet s.frame b
    .next { s with pc := if p av bv then tgt.toNat else s.pc + 1 }
  | .brcI p a imm tgt =>
    let av := frameGet s.frame a
    .next { s with pc := if p av imm then tgt.toNat else s.pc + 1 }
  | .brv p b i tgt =>
    let addr := frameGet s.frame b + frameGet s.frame i
    match memLoad s.mem 1 false addr 0xff with
    | none => .trap
    | some v => .next { s with pc := if p v then tgt.toNat else s.pc + 1 }
  | .incbr i lim tgt =>
    let vi := frameGet s.frame i + 1
    let f' := frameSet s.frame i vi
    let vlim := frameGet f' lim
    .next { s with pc := if vi < vlim then tgt.toNat else s.pc + 1, frame := f' }

/-- Single-step execution of `AVM` via `Instr.sem`. -/
def step (P : Prog) (s : State) : StepResult :=
  match P.code[s.pc]? with
  | none => .trap
  | some ins => dstep P ins.sem s

/-- Initialize `AVM` at entry symbol `entry` with encoded arguments `args` and memory `m`.
Returns a trapping state if `entry` is not found in `P`. -/
def init (P : Prog) (entry : String) (args : List UInt64) (m : Mem 64) : State :=
  match P.findFn entry with
  | none => { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] }
  | some idx =>
    match P.fns[idx]? with
    | none => { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] }
    | some fn =>
      {
        pc := fn.entry.toNat
        frame := initFrame fn.numSlots.toNat args
        retCount := fn.retCount.toNat
        mem := m
        stk := []
      }

/-- Fuel-indexed execution of `AVM`. -/
def run (P : Prog) : Nat → State → RunResult
  | 0, _ => .outOfFuel
  | fuel + 1, s =>
    match step P s with
    | .next s' => run P fuel s'
    | .done res m => .done res m
    | .trap => .trap

end AVM

end LeanQbe.T.FastInterp
