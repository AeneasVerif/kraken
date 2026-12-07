/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Legal
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.Legal

/-!
# Deterministic Seeded Multi-Block `TFlat` IR Generator (`IRFuzzGen`)

Constructs well-formed (`TFlat.wfCheck = true`, `noHlt = true`) multi-block `TFlatFn` functions
from deterministic PRNG seeds across two complementary test profiles:
* `genCoreFn seed`: scalar + memory multi-block programs (`i8`/`i16`/`i32`/`i64`/`.bool`,
  all `10` `CmpOp`s, `select`, `zext`/`sext`/`trunc`/`ofBool`, `shl`/`lshr`/`ashr`/`rotl`/`rotr`,
  `fshl`/`fshr`, `bswap`, `clz`/`cls`/`ctz`, `addc`/`subb`/`umulw`/`smulw`, safe `udiv`/`sdiv`/
  `urem`/`srem`, bounded in-bounds `load`/`store`) targeting `FlatInterp`, `PrintCpp`, x64, and
  Arm64 backends.
* `genFloatBitcntFn seed`: IEEE-754 `f32`/`f64`, `Ty.pair`, `.mkpair`/`.unpair`/`.blend`,
  `.fadd`/`.fsub`/`.fmul`/`.fdiv`/`.ffma`/`.fsqrt`/`.fneg`/`.fabs`/`.fcmp`/float casts, plus
  `popcnt`/`rbit`/`udiv0`/`sdiv0` targeting `FlatInterp` + NaN-tolerant `PrintCpp`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.IRFuzz

open LeanQbe.T

/-! ## 1. Deterministic SplitMix64 PRNG & Value Samplers -/

structure Rng where
  state : BitVec 64
  deriving Repr, Inhabited

def Rng.seed (s : Nat) : Rng :=
  { state := BitVec.ofNat 64 s ^^^ 0x9E3779B97F4A7C15#64 }

def Rng.next (r : Rng) : BitVec 64 × Rng :=
  let z0 := r.state + 0x9E3779B97F4A7C15#64
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xBF58476D1CE4E5B9#64
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94D049BB133111EB#64
  let z3 := z2 ^^^ (z2 >>> 31)
  (z3, { state := z0 })

def Rng.nextNat (r : Rng) (bound : Nat) : Nat × Rng :=
  let (x, r') := r.next
  if bound == 0 then (0, r') else (x.toNat % bound, r')

def Rng.nextBool (r : Rng) : Bool × Rng :=
  let (x, r') := r.next
  ((x &&& 1#64) == 1#64, r')

def Rng.pick? {α : Type} (xs : List α) (r : Rng) : Option α × Rng :=
  match xs with
  | [] => (none, r)
  | _ =>
    let (idx, r') := r.nextNat xs.length
    (xs[idx]?, r')

def randBits (n : Nat) (r : Rng) : BitVec n × Rng :=
  let (x, r') := r.next
  let (kind, r'') := r'.nextNat 12
  let raw : BitVec n :=
    match kind with
    | 0 => 0#n
    | 1 => 1#n
    | 2 => ~~~(0#n)
    | 3 => (1#n <<< (n - 1))
    | 4 => BitVec.ofNat n (1 <<< (x.toNat % max 1 n))
    | 5 => BitVec.ofNat n 0x5555555555555555
    | _ => BitVec.ofNat n x.toNat
  (raw, r'')

def randF32 (r : Rng) : BitVec 32 × Rng :=
  let (k, r1) := r.nextNat 16
  let (x, r2) := r1.next
  let bits : BitVec 32 :=
    match k with
    | 0 => 0x00000000#32
    | 1 => 0x80000000#32
    | 2 => 0x3F800000#32
    | 3 => 0xBF800000#32
    | 4 => 0x40490FDB#32
    | 5 => 0x7F800000#32
    | 6 => 0xFF800000#32
    | 7 => 0x7FC00000#32
    | 8 => 0xFFE01234#32
    | 9 => 0x7F800001#32
    | 10 => 0x00000001#32
    | _ =>
      let x32 : BitVec 32 := x.setWidth 32
      let s := x32 &&& 0x80000000#32
      let e := BitVec.ofNat 32 (96 + (x32.toNat >>> 8) % 62) <<< 23
      let m := (x32 >>> 16) &&& 0x007FFFFF#32
      s ||| e ||| m
  (bits, r2)

def randF64 (r : Rng) : BitVec 64 × Rng :=
  let (k, r1) := r.nextNat 16
  let (x, r2) := r1.next
  let bits : BitVec 64 :=
    match k with
    | 0 => 0x0000000000000000#64
    | 1 => 0x8000000000000000#64
    | 2 => 0x3FF0000000000000#64
    | 3 => 0xBFF0000000000000#64
    | 4 => 0x400921FB54442D18#64
    | 5 => 0x7FF0000000000000#64
    | 6 => 0xFFF0000000000000#64
    | 7 => 0x7FF8000000000000#64
    | 8 => 0xFFF0000000000042#64
    | 9 => 0x7FF0000000000001#64
    | 10 => 0x0000000000000001#64
    | _ =>
      let s := x &&& 0x8000000000000000#64
      let e := BitVec.ofNat 64 (990 + (x.toNat >>> 8) % 64) <<< 52
      let m := (x >>> 12) &&& 0x000FFFFFFFFFFFFF#64
      s ||| e ||| m
  (bits, r2)

def randVal : (t : Ty) → Rng → Val t × Rng
  | .bool, r => r.nextBool
  | .bits n, r => randBits n r
  | .float .s, r => randF32 r
  | .float .d, r => randF64 r
  | .float .h, r =>
    let (u, r') := randBits 16 r
    (u, r')
  | .float .q, r =>
    let (u, r') := randBits 128 r
    (u, r')
  | .pair a b, r =>
    let (va, r1) := randVal a r
    let (vb, r2) := randVal b r1
    ((va, vb), r2)

/-! ## 2. Context-Indexed `TFlat` Builder Helpers -/

/-- Track pointer-tainted de Bruijn levels (`0` = `memPtr`, bottom of `Γ`) so pointer addresses
never leak into pure integer/return expressions while remaining valid in `load`/`store`. -/
def varLevel (Γ : List Ty) (idx : Nat) : Nat :=
  Γ.length - 1 - idx

def findValIdxs (Γ : List Ty) (t : Ty) (ptrLvls : List Nat) : List Nat :=
  let rec go (i : Nat) : List Ty → List Nat
    | [] => []
    | ty :: rest =>
      let restIdxs := go (i + 1) rest
      let lvl := varLevel Γ i
      if ty == t && !ptrLvls.contains lvl then i :: restIdxs else restIdxs
  go 0 Γ

/-- Pick a typed non-pointer `Arg K t` from `Γ` (`20%` immediate, `80%` variable). -/
def pickArg (Γ : List Ty) (t : Ty) (ptrLvls : List Nat) (r : Rng) : Arg K t × Rng :=
  let idxs := findValIdxs Γ t ptrLvls
  let (useVar, r1) := r.nextNat 5
  if useVar != 0 && !idxs.isEmpty then
    let (chosen, r2) := r1.pick? idxs
    match chosen with
    | some i => (.var i, r2)
    | none =>
      let (v, r3) := randVal t r2
      (.imm v, r3)
  else
    let (v, r2) := randVal t r1
    (.imm v, r2)

/-- Pick a typed non-pointer variable from `Γ` (never an immediate), falling back to `fallback`. -/
def pickVar (Γ : List Ty) (t : Ty) (ptrLvls : List Nat) (fallback : Nat) (r : Rng) :
    Arg K t × Rng :=
  let idxs := findValIdxs Γ t ptrLvls
  let (chosen, r') := r.pick? idxs
  (.var (chosen.getD fallback), r')

def pickCmpOp (r : Rng) : CmpOp × Rng :=
  let ops : List CmpOp :=
    [.eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge]
  let (op?, r') := r.pick? ops
  (op?.getD .eq, r')

def pickFCmpOp (r : Rng) : FCmpOp × Rng :=
  let ops : List FCmpOp := [.eq, .ne, .lt, .le, .gt, .ge, .ord, .uno]
  let (op?, r') := r.pick? ops
  (op?.getD .eq, r')

def bindOp {rs : List Ty} (Γ : List Ty) {ts : List Ty} (op : Op K ts)
    (k : List Ty → Rng → TFlat rs × Rng) (r : Rng) : TFlat rs × Rng :=
  let (body, r') := k (pushTypes ts Γ) r
  (.let_ op body, r')

def shiftArg {t : Ty} (d : Nat) : Arg K t → Arg K t
  | .var i => .var (i + d)
  | .imm c => .imm c

/-- Build a dynamic branch condition from distinct entry parameters (`p1`, `p2 : i64` and
`p4 : .bool` at `Γ.length - 2`, `Γ.length - 3`, `Γ.length - 5`) so `foldFlat` cannot collapse
`.jnz` branches into constants that leave unreachable blocks in `-O0`. -/
def bindDynCond {rs : List Ty} (Γ : List Ty) (_ptrLvls : List Nat)
    (k : List Ty → Arg K .bool → Rng → TFlat rs × Rng) (r : Rng) : TFlat rs × Rng :=
  let p1Idx := Γ.length - 2
  let p2Idx := Γ.length - 3
  let p4Idx := Γ.length - 5
  let (kind, r1) := r.nextNat 4
  match kind with
  | 0 => k Γ (.var p4Idx) r1
  | 1 =>
    bindOp Γ (op2 (.cmp .ult i64 .bool rfl) (.var p1Idx) (.var p2Idx)) (fun Γ1 rA =>
      bindOp Γ1 (op2 (.xor .bool) (.var 0) (.var (p4Idx + 1)))
        (fun Γ2 rB => k Γ2 (.var 0) rB) rA) r1
  | 2 =>
    bindOp Γ (op2 (.cmp .slt i64 .bool rfl) (.var p1Idx) (.var p2Idx)) (fun Γ1 rA =>
      bindOp Γ1 (op2 (.xor .bool) (.var 0) (.var (p4Idx + 1)))
        (fun Γ2 rB => k Γ2 (.var 0) rB) rA) r1
  | _ =>
    bindOp Γ (op1 (.not .bool) (.var p4Idx))
      (fun Γ1 rA => k Γ1 (.var 0) rA) r1

/-! ## 3. Core Scalar + Memory Multi-Block Generator (`x64` & `Arm64` Compatible) -/

/-- In every closed core fuzzed function (`as = [i64, i64, i64, i32, .bool]`), parameter 0
(`memPtr`) always sits at the bottom of `Γ`, i.e., index `Γ.length - 1`. -/
def ptrIdxOf (Γ : List Ty) : Nat := Γ.length - 1

/-- Compute `memPtr + ((off &&& 7#64) <<< 3)` so loads/stores of `<= 8` bytes always remain
within `[memPtr, memPtr + 64)`. Appends the address variable's level to `ptrLvls`. -/
def emitSafePtr {rs : List Ty} (Γ : List Ty) (ptrLvls : List Nat)
    (k : List Ty → List Nat → Arg K i64 → Rng → TFlat rs × Rng) (r : Rng) : TFlat rs × Rng :=
  let (off, r1) := pickArg Γ i64 ptrLvls r
  bindOp Γ (op2 (.and i64) off (.imm 7#64)) (fun Γ1 rA =>
    bindOp Γ1 (op2 (.shl i64) (.var 0) (.imm 3#64)) (fun Γ2 rB =>
      bindOp Γ2 (op2 (.add i64) (.var (ptrIdxOf Γ2)) (.var 0)) (fun Γ3 rC =>
        let ptrLvls' := (Γ3.length - 1) :: ptrLvls
        k Γ3 ptrLvls' (.var 0) rC) rB) rA) r1

/-- Append `count` random core scalar/memory ops preserving `wfCheck = true`, `noHlt = true`,
and zero UB (in-bounds `[memPtr, memPtr + 64)` and divisor bits clear bit 1 / set bit 0). -/
def emitCoreOps {rs : List Ty} :
    Nat → List Ty → List Nat → (List Ty → List Nat → Rng → TFlat rs × Rng) → Rng → TFlat rs × Rng
  | 0, Γ, ptrLvls, k, r => k Γ ptrLvls r
  | n + 1, Γ, ptrLvls, k, r =>
    let (kind, r1) := r.nextNat 18
    let widths : List Nat := [8, 16, 32, 64]
    let (w?, r2) := r1.pick? widths
    let w := w?.getD 64
    let (a, r3) := pickArg Γ (.bits w) ptrLvls r2
    let (b, r4) := pickArg Γ (.bits w) ptrLvls r3
    let cont := fun Γ' pl' r' => emitCoreOps n Γ' pl' k r'
    match kind with
    | 0 => bindOp Γ (op2 (.add (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r4
    | 1 => bindOp Γ (op2 (.sub (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r4
    | 2 => bindOp Γ (op2 (.mul (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r4
    | 3 =>
      let (subK, r5) := r4.nextNat 4
      match subK with
      | 0 => bindOp Γ (op2 (.and (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
      | 1 => bindOp Γ (op2 (.or (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
      | 2 => bindOp Γ (op2 (.xor (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
      | _ => bindOp Γ (op1 (.not (.bits w)) a) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
    | 4 =>
      let (shK, r5) := r4.nextNat 5
      match shK with
      | 0 => bindOp Γ (op2 (.shl (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
      | 1 => bindOp Γ (op2 (.lshr (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
      | 2 => bindOp Γ (op2 (.ashr (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
      | 3 => bindOp Γ (op2 (.rotl (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
      | _ => bindOp Γ (op2 (.rotr (.bits w)) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
    | 5 =>
      let (co, r5) := pickCmpOp r4
      bindOp Γ (op2 (.cmp co (.bits w) .bool rfl) a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
    | 6 =>
      let (c, r5) := pickArg Γ .bool ptrLvls r4
      bindOp Γ (op3 (.select (.bits w)) c a b) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
    | 7 =>
      let safeMask : BitVec w := ~~~(2#w)
      let (isSigned, r5) := r4.nextBool
      let (isRem, r6) := r5.nextBool
      bindOp Γ (op2 (.and (.bits w)) b (.imm safeMask)) (fun Γ1 rA =>
        bindOp Γ1 (op2 (.or (.bits w)) (.var 0) (.imm 1#w)) (fun Γ2 rB =>
          let aSh := shiftArg 2 a
          let code : OpCode [.bits w, .bits w] [.bits w] :=
            match isSigned, isRem with
            | false, false => .udiv w
            | false, true => .urem w
            | true, false => .sdiv w
            | true, true => .srem w
          bindOp Γ2 (op2 code aSh (.var 0)) (fun Γ3 r' => cont Γ3 ptrLvls r') rB) rA) r6
    | 8 =>
      let (c, r5) := pickArg Γ .bool ptrLvls r4
      bindOp Γ (op1 (.ofBool w) c) (fun Γ1 r' => cont Γ1 ptrLvls r') r5
    | 9 =>
      let (extK, r5) := r4.nextNat 6
      match extK with
      | 0 =>
        let (v, r6) := pickArg Γ i8 ptrLvls r5
        bindOp Γ (op1 (.zext 8 64) v) (fun Γ1 r' => cont Γ1 ptrLvls r') r6
      | 1 =>
        let (v, r6) := pickArg Γ i16 ptrLvls r5
        bindOp Γ (op1 (.sext 16 64) v) (fun Γ1 r' => cont Γ1 ptrLvls r') r6
      | 2 =>
        let (v, r6) := pickArg Γ i32 ptrLvls r5
        bindOp Γ (op1 (.sext 32 64) v) (fun Γ1 r' => cont Γ1 ptrLvls r') r6
      | 3 =>
        let (v, r6) := pickArg Γ i64 ptrLvls r5
        bindOp Γ (op1 (.trunc 64 32) v) (fun Γ1 r' => cont Γ1 ptrLvls r') r6
      | 4 =>
        let (v, r6) := pickArg Γ i32 ptrLvls r5
        bindOp Γ (op1 (.trunc 32 8) v) (fun Γ1 r' => cont Γ1 ptrLvls r') r6
      | _ =>
        let (v, r6) := pickArg Γ i32 ptrLvls r5
        bindOp Γ (op1 (.zext 32 64) v) (fun Γ1 r' => cont Γ1 ptrLvls r') r6
    | 10 =>
      let (is64, r5) := r4.nextBool
      let bw := if is64 then 64 else 32
      let (x, r6) := pickArg Γ (.bits bw) ptrLvls r5
      let (y, r7) := pickArg Γ (.bits bw) ptrLvls r6
      let (sh, r8) := pickArg Γ (.bits bw) ptrLvls r7
      let (bk, r9) := r8.nextNat 6
      match bk with
      | 0 => bindOp Γ (op1 (.bswap (.bits bw)) x) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
      | 1 => bindOp Γ (op1 (.clz bw) x) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
      | 2 => bindOp Γ (op1 (.cls bw) x) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
      | 3 => bindOp Γ (op1 (.ctz bw) x) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
      | 4 => bindOp Γ (op3 (.fshl bw) x y sh) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
      | _ => bindOp Γ (op3 (.fshr bw) x y sh) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
    | 11 =>
      let (is64, r5) := r4.nextBool
      let bw := if is64 then 64 else 32
      let (x, r6) := pickArg Γ (.bits bw) ptrLvls r5
      let (y, r7) := pickArg Γ (.bits bw) ptrLvls r6
      let (cin, r8) := pickArg Γ .bool ptrLvls r7
      let (mk, r9) := r8.nextNat 4
      match mk with
      | 0 => bindOp Γ (op3 (.addc bw) x y cin) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
      | 1 => bindOp Γ (op3 (.subb bw) x y cin) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
      | 2 => bindOp Γ (op2 (.umulw bw) x y) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
      | _ => bindOp Γ (op2 (.smulw bw) x y) (fun Γ1 r' => cont Γ1 ptrLvls r') r9
    | 12 =>
      let (v64, r5) := pickArg Γ i64 ptrLvls r4
      bindOp Γ (op1 (.neg i64) v64) (fun Γ1 rA =>
        let vSh := shiftArg 1 v64
        bindOp Γ1 (op1 (.copy i64) vSh) (fun Γ2 rB =>
          bindOp Γ2 (op2 (.xor i64) (.var 1) (.var 0))
            (fun Γ3 r' => cont Γ3 ptrLvls r') rB) rA) r5
    | 13 =>
      let (b1, r5) := pickArg Γ .bool ptrLvls r4
      let (b2, r6) := pickArg Γ .bool ptrLvls r5
      let (bk, r7) := r6.nextNat 4
      match bk with
      | 0 => bindOp Γ (op2 (.and .bool) b1 b2) (fun Γ1 r' => cont Γ1 ptrLvls r') r7
      | 1 => bindOp Γ (op2 (.or .bool) b1 b2) (fun Γ1 r' => cont Γ1 ptrLvls r') r7
      | 2 => bindOp Γ (op2 (.xor .bool) b1 b2) (fun Γ1 r' => cont Γ1 ptrLvls r') r7
      | _ => bindOp Γ (op1 (.not .bool) b1) (fun Γ1 r' => cont Γ1 ptrLvls r') r7
    | 14 =>
      let lt : Ty := .bits w
      emitSafePtr Γ ptrLvls (fun Γp pl' addr r' =>
        let (body, r'') := cont (lt :: Γp) pl' r'
        (.load lt addr body, r'')) r4
    | 15 =>
      emitSafePtr Γ ptrLvls (fun Γp pl' addr r' =>
        let (val, r'') := pickArg Γp (.bits w) pl' r'
        let (body, r''') := cont Γp pl' r''
        (.store val addr body, r''')) r4
    | 16 =>
      emitSafePtr Γ ptrLvls (fun Γp pl' addr r' =>
        let (val, r'') := pickArg Γp i64 pl' r'
        let (body, r''') := cont (i64 :: Γp) pl' r''
        (.store val addr (.load i64 addr body), r''')) r4
    | _ =>
      let (v, r5) := pickArg Γ i64 ptrLvls r4
      let (imm, r6) := randBits 64 r5
      bindOp Γ (op2 (.cmp .ult i64 .bool rfl) v (.imm imm))
        (fun Γ1 r' => cont Γ1 ptrLvls r') r6

def pickRet64 (Γ : List Ty) (ptrLvls : List Nat) (r : Rng) : TFlat [i64] × Rng :=
  let (v, r1) := pickArg Γ i64 ptrLvls r
  (.ret (v, ()), r1)

/-- Build a multi-block `TFlat [i64]` using `5` distinct structured CFG topologies (`topo = 0..4`).
Params entering are `as = [i64, i64, i64, i32, .bool]` (`memPtr` has level `0`). -/
def buildCoreMultiBlock (seed : Nat) : TFlat [i64] :=
  let asInit : List Ty := [i64, i64, i64, i32, .bool]
  let Γ0 := pushTypes asInit []
  let pl0 : List Nat := [0]
  let r0 := Rng.seed seed
  let (topo, r1) := r0.nextNat 5
  let res : TFlat [i64] × Rng :=
    match topo with
    | 0 =>
      let joinSig : List Ty := [i64, i32, .bool]
      emitCoreOps (rs := [i64]) 4 Γ0 pl0 (fun Γp plP rA =>
        let Γj := pushTypes joinSig Γp
        let (joinB, rB) := emitCoreOps (rs := [i64]) 3 Γj plP (fun Γe plE rB1 =>
          bindDynCond Γe plE (fun Γe' c rB2 =>
            let (v0, rB3) := pickArg Γe' i64 plE rB2
            let (v1, rB4) := pickArg Γe' i64 plE rB3
            (.jnz c (.ret (v0, ())) (.ret (v1, ())), rB4)) rB1) rA
        let (entryK, rE) := bindDynCond Γp plP (fun Γp' cond rC =>
          let (thenArm, rD) := emitCoreOps (rs := [i64]) 3 Γp' plP (fun Γt plT rD1 =>
            let (a64, rD2) := pickArg Γt i64 plT rD1
            let (a32, rD3) := pickArg Γt i32 plT rD2
            (.jump (ts := joinSig) 0 (a64, a32, .imm true, ()), rD3)) rC
          let (elseArm, rE) := emitCoreOps (rs := [i64]) 3 Γp' plP (fun Γel plEl rE1 =>
            let (b64, rE2) := pickArg Γel i64 plEl rE1
            let (b32, rE3) := pickArg Γel i32 plEl rE2
            (.jump (ts := joinSig) 0 (b64, b32, .imm false, ()), rE3)) rD
          (.jnz cond thenArm elseArm, rE)) rB
        (.group (sig := [joinSig]) (.cons joinB .nil) entryK, rE)) r1
    | 1 =>
      let outerSig : List Ty := [i64, .bool]
      let innerSig : List Ty := [i64]
      emitCoreOps (rs := [i64]) 3 Γ0 pl0 (fun Γp plP rA =>
        let Γo := pushTypes outerSig Γp
        let (outerB, rB) := emitCoreOps (rs := [i64]) 3 Γo plP (fun Γoe plOe rB1 =>
          bindDynCond Γoe plOe (fun Γoe' cf rB2 =>
            let (rv, rB3) := pickArg Γoe' i64 plOe rB2
            let Γi := pushTypes innerSig Γoe'
            let (inB, rB4) := emitCoreOps (rs := [i64]) 2 Γi plOe pickRet64 rB3
            let innerGrp : TFlat [i64] :=
              .group (sig := [innerSig]) (.cons inB .nil) (.jump (ts := innerSig) 0 (rv, ()))
            (.jnz cf (.ret (rv, ())) innerGrp, rB4)) rB1) rA
        let (entryK, rE) := bindDynCond Γp plP (fun Γp' c0 rC =>
          let (t1, rD) := emitCoreOps (rs := [i64]) 3 Γp' plP (fun Γt plT rD1 =>
            let (x64, rD2) := pickArg Γt i64 plT rD1
            let (bc, rD3) := pickArg Γt .bool plT rD2
            (.jump (ts := outerSig) 0 (x64, bc, ()), rD3)) rC
          let (e1, rE) := emitCoreOps (rs := [i64]) 3 Γp' plP pickRet64 rD
          (.jnz c0 t1 e1, rE)) rB
        (.group (sig := [outerSig]) (.cons outerB .nil) entryK, rE)) r1
    | 2 =>
      let exitSig : List Ty := [i64]
      let loopSig : List Ty := [i64, i64, i64]
      emitCoreOps (rs := [i64]) 3 Γ0 pl0 (fun Γp plP rA =>
        let Γe := pushTypes exitSig Γp
        let (exitB, rB) := emitCoreOps (rs := [i64]) 2 Γe plP pickRet64 rA
        let Γl := pushTypes loopSig Γp
        let (loopB, rC) := emitCoreOps (rs := [i64]) 3 Γl plP (fun Γlb plLb rC1 =>
          let dL := Γlb.length - Γl.length
          let ivIdx := dL + 2
          let accIdx := dL + 1
          let limIdx := dL + 0
          let (stepVal, rC2) := pickArg Γlb i64 plLb rC1
          bindOp Γlb (op2 (.add i64) (.var ivIdx) (.imm 1#64)) (fun Γ1 r1' =>
            let accSh := accIdx + 1
            let limSh := limIdx + 1
            let stepSh := shiftArg 1 stepVal
            bindOp Γ1 (op2 (.xor i64) (.var accSh) stepSh) (fun Γ2 r2' =>
              let limSh2 := limSh + 1
              bindOp Γ2 (op2 (.cmp .ult i64 .bool rfl) (.var 1) (.var limSh2)) (fun _ r3' =>
                (.jnz (.var 0)
                  (.jump (ts := loopSig) 0 (.var 2, .var 1, .var (limSh2 + 1), ()))
                  (.jump (ts := exitSig) 1 (.var 1, ())), r3')) r2') r1') rC2) rB
        let (seedAcc, rD) := pickArg Γp i64 plP rC
        let (limSeed, rE) := pickVar Γp i64 plP (Γp.length - 2) rD
        let (enterBody, _) :=
          bindOp Γp (op2 (.and i64) limSeed (.imm 3#64)) (fun Γl1 rL1 =>
            bindOp Γl1 (op2 (.add i64) (.var 0) (.imm 2#64)) (fun _ rL2 =>
              let accSh := shiftArg 2 seedAcc
              (.jump (ts := loopSig) 0 (.imm 0#64, accSh, .var 0, ()), rL2)) rL1) rE
        let loopGrp : TFlat [i64] := .group (sig := [loopSig]) (.cons loopB .nil) enterBody
        (.group (sig := [exitSig]) (.cons exitB .nil) loopGrp, rE)) r1
    | 3 =>
      let b0Sig : List Ty := [i64, i32]
      let b1Sig : List Ty := [i64, .bool]
      let b2Sig : List Ty := [i64]
      let sigAll : List (List Ty) := [b0Sig, b1Sig, b2Sig]
      emitCoreOps (rs := [i64]) 3 Γ0 pl0 (fun Γp plP rA =>
        let Γb0 := pushTypes b0Sig Γp
        let (b0, rB) := emitCoreOps (rs := [i64]) 3 Γb0 plP (fun Γe plE rB1 =>
          bindDynCond Γe plE (fun Γe' c rB2 =>
            let (v, rB3) := pickArg Γe' i64 plE rB2
            (.jnz c (.jump (ts := b1Sig) 1 (v, c, ())) (.jump (ts := b2Sig) 0 (v, ())), rB3))
            rB1) rA
        let Γb1 := pushTypes b1Sig Γp
        let (b1, rC) := emitCoreOps (rs := [i64]) 3 Γb1 plP (fun Γe plE rC1 =>
          bindDynCond Γe plE (fun Γe' c rC2 =>
            let (v, rC3) := pickArg Γe' i64 plE rC2
            (.jnz c (.ret (v, ())) (.jump (ts := b2Sig) 0 (v, ())), rC3)) rC1) rB
        let Γb2 := pushTypes b2Sig Γp
        let (b2, rD) := emitCoreOps (rs := [i64]) 3 Γb2 plP pickRet64 rC
        let (iv64, rE) := pickArg Γp i64 plP rD
        let (iv32, rF) := pickArg Γp i32 plP rE
        let blocks : TBlocks [i64] sigAll := .cons b0 (.cons b1 (.cons b2 .nil))
        (.group (sig := sigAll) blocks (.jump (ts := b0Sig) 2 (iv64, iv32, ())), rF)) r1
    | _ =>
      let jSig : List Ty := [i64, .bool]
      emitCoreOps (rs := [i64]) 4 Γ0 pl0 (fun Γp plP rA =>
        let Γj := pushTypes jSig Γp
        let (jBlk, rB) := emitCoreOps (rs := [i64]) 3 Γj plP (fun Γe plE rB1 =>
          bindDynCond Γe plE (fun Γe' c rB2 =>
            let (v, rB3) := pickArg Γe' i64 plE rB2
            (.jnz c (.ret (v, ()))
              (.let_ (op2 (.udiv 64) v (.imm 8#64)) (.ret (.var 0, ()))), rB3)) rB1) rA
        let (x, rC) := pickVar Γp i64 plP (Γp.length - 2) rB
        let (start, _) :=
          bindOp Γp (op2 (.cmp .eq i64 .bool rfl) x (.imm 0#64)) (fun _ r1' =>
            let xSh := shiftArg 1 x
            (.jnz (.var 0)
              (.jump (ts := jSig) 0 (.imm 42#64, .imm true, ()))
              (.jump (ts := jSig) 0 (xSh, .imm false, ())), r1')) rC
        (.group (sig := [jSig]) (.cons jBlk .nil) start, rC)) r1
  res.1

def genCoreTFlatFn (seed : Nat) (pfx : String := "fuzz") : TFlatFn where
  name := s!"{pfx}_{seed}"
  as := [i64, i64, i64, i32, .bool]
  rs := [i64]
  body := buildCoreMultiBlock seed

/-! ## 4. Float (`f32`/`f64`) + `Ty.pair` + Extended Bit-Count Multi-Block Generator -/

/-- Guard a finite float-to-int conversion by checking `|x| < 1e9` (`fcmp .lt`) before `.fptoui`/
`.fptosi`, keeping `FlatInterp` and `PrintCpp` UB-free while still testing real FP casts. -/
def emitFloatOps {rs : List Ty} :
    Nat → List Ty → (List Ty → Rng → TFlat rs × Rng) → Rng → TFlat rs × Rng
  | 0, Γ, k, r => k Γ r
  | n + 1, Γ, k, r =>
    let (kind, r1) := r.nextNat 15
    let cont := fun Γ' r' => emitFloatOps n Γ' k r'
    match kind with
    | 0 | 1 | 2 =>
      let (a, r2) := pickArg Γ f32 [] r1
      let (b, r3) := pickArg Γ f32 [] r2
      let (c, r4) := pickArg Γ f32 [] r3
      let (opK, r5) := r4.nextNat 8
      match opK with
      | 0 => bindOp Γ (op2 (.fadd f32) a b) cont r5
      | 1 => bindOp Γ (op2 (.fsub f32) a b) cont r5
      | 2 => bindOp Γ (op2 (.fmul f32) a b) cont r5
      | 3 => bindOp Γ (op2 (.fdiv f32) a b) cont r5
      | 4 => bindOp Γ (op3 (.ffma f32) a b c) cont r5
      | 5 => bindOp Γ (op1 (.fsqrt f32) a) cont r5
      | 6 => bindOp Γ (op1 (.fneg f32) a) cont r5
      | _ => bindOp Γ (op1 (.fabs f32) a) cont r5
    | 3 | 4 | 5 =>
      let (a, r2) := pickArg Γ f64 [] r1
      let (b, r3) := pickArg Γ f64 [] r2
      let (c, r4) := pickArg Γ f64 [] r3
      let (opK, r5) := r4.nextNat 8
      match opK with
      | 0 => bindOp Γ (op2 (.fadd f64) a b) cont r5
      | 1 => bindOp Γ (op2 (.fsub f64) a b) cont r5
      | 2 => bindOp Γ (op2 (.fmul f64) a b) cont r5
      | 3 => bindOp Γ (op2 (.fdiv f64) a b) cont r5
      | 4 => bindOp Γ (op3 (.ffma f64) a b c) cont r5
      | 5 => bindOp Γ (op1 (.fsqrt f64) a) cont r5
      | 6 => bindOp Γ (op1 (.fneg f64) a) cont r5
      | _ => bindOp Γ (op1 (.fabs f64) a) cont r5
    | 6 =>
      let (is64, r2) := r1.nextBool
      let (co, r3) := pickFCmpOp r2
      if is64 then
        let (a, r4) := pickArg Γ f64 [] r3
        let (b, r5) := pickArg Γ f64 [] r4
        bindOp Γ (op2 (.fcmp co f64 .bool rfl) a b) cont r5
      else
        let (a, r4) := pickArg Γ f32 [] r3
        let (b, r5) := pickArg Γ f32 [] r4
        bindOp Γ (op2 (.fcmp co f32 .bool rfl) a b) cont r5
    | 7 =>
      let (ck, r2) := r1.nextNat 4
      match ck with
      | 0 =>
        let (a, r3) := pickArg Γ f32 [] r2
        bindOp Γ (op1 (.fcvt .s .d) a) cont r3
      | 1 =>
        let (a, r3) := pickArg Γ f64 [] r2
        bindOp Γ (op1 (.fcvt .d .s) a) cont r3
      | 2 =>
        let (u, r3) := pickArg Γ i64 [] r2
        bindOp Γ (op1 (.uitofp 64 .d) u) cont r3
      | _ =>
        let (s, r3) := pickArg Γ i64 [] r2
        bindOp Γ (op1 (.sitofp 64 .s) s) cont r3
    | 8 =>
      -- Safe range-guarded f64 -> s64 conversion
      let (a, r2) := pickArg Γ f64 [] r1
      let bound : BitVec 64 := 0x41D0000000000000#64 -- 2^30
      let (body, _) :=
        bindOp Γ (op1 (.fabs f64) a) (fun Γ1 rA =>
          bindOp Γ1 (op2 (.fcmp .lt f64 .bool rfl) (.var 0) (.imm bound)) (fun Γ2 rB =>
            let aSh := shiftArg 2 a
            let (thenB, rC) := bindOp Γ2 (op1 (.fptosi .d 64) aSh) cont rB
            let (elseB, rD) := bindOp Γ2 (op1 (.copy i64) (.imm 0#64)) cont rC
            (.jnz (.var 0) thenB elseB, rD)) rA) r2
      (body, r2)
    | 9 | 10 =>
      -- Extended bitcnt + udiv0 / sdiv0 (`i64`)
      let (x, r2) := pickArg Γ i64 [] r1
      let (y, r3) := pickArg Γ i64 [] r2
      let (bk, r4) := r3.nextNat 7
      match bk with
      | 0 => bindOp Γ (op1 (.popcnt 64) x) cont r4
      | 1 => bindOp Γ (op1 (.rbit 64) x) cont r4
      | 2 => bindOp Γ (op1 (.clz 64) x) cont r4
      | 3 => bindOp Γ (op1 (.ctz 64) x) cont r4
      | 4 => bindOp Γ (op1 (.cls 64) x) cont r4
      | 5 => bindOp Γ (op2 (.udiv0 64) x y) cont r4
      | _ => bindOp Γ (op2 (.sdiv0 64) x y) cont r4
    | 11 | 12 =>
      -- Pair f32 × f32 arithmetic + blend + unpair
      let pTy : Ty := .pair f32 f32
      let (p0, r2) := pickArg Γ pTy [] r1
      let (p1, r3) := pickArg Γ pTy [] r2
      let (m0, r4) := pickArg Γ (.pair .bool .bool) [] r3
      let (pk, r5) := r4.nextNat 4
      match pk with
      | 0 => bindOp Γ (op2 (.fadd pTy) p0 p1) cont r5
      | 1 => bindOp Γ (op3 (.blend pTy (.pair .bool .bool) rfl) m0 p0 p1) cont r5
      | 2 => bindOp Γ (op1 (.unpair f32 f32) p0) cont r5
      | _ =>
        let (f0, r6) := pickArg Γ f32 [] r5
        let (f1, r7) := pickArg Γ f32 [] r6
        bindOp Γ (op2 (.mkpair f32 f32) f0 f1) cont r7
    | _ =>
      -- Bitcast i64 <-> f64 and select
      let (x, r2) := pickArg Γ f64 [] r1
      let (y, r3) := pickArg Γ f64 [] r2
      let (c, r4) := pickArg Γ .bool [] r3
      bindOp Γ (op3 (.select f64) c x y) cont r4

def buildFloatMultiBlock (seed : Nat) : TFlat [i64, f32, f64, .pair f32 f32] :=
  let asInit : List Ty := [i64, f32, f64, .pair f32 f32, .bool]
  let Γ0 := pushTypes asInit []
  let r0 := Rng.seed (seed + 0xF00D)
  let joinSig : List Ty := [i64, f32, f64, .bool]
  let (body, _) := emitFloatOps 5 Γ0 (fun Γp rA =>
    let Γj := pushTypes joinSig Γp
    let (joinB, rB) := emitFloatOps 4 Γj (fun Γe rB1 =>
      let (o64, rB2) := pickArg Γe i64 [] rB1
      let (o32, rB3) := pickArg Γe f32 [] rB2
      let (o64f, rB4) := pickArg Γe f64 [] rB3
      let (op, rB5) := pickArg Γe (.pair f32 f32) [] rB4
      (.ret (o64, o32, o64f, op, ()), rB5)) rA
    let (cond, rC) := pickArg Γp .bool [] rB
    let (tArm, rD) := emitFloatOps 3 Γp (fun Γt rD1 =>
      let (v64, rD2) := pickArg Γt i64 [] rD1
      let (v32, rD3) := pickArg Γt f32 [] rD2
      let (vf64, rD4) := pickArg Γt f64 [] rD3
      (.jump (ts := joinSig) 0 (v64, v32, vf64, .imm true, ()), rD4)) rC
    let (eArm, rE) := emitFloatOps 3 Γp (fun Γel rE1 =>
      let (v64, rE2) := pickArg Γel i64 [] rE1
      let (v32, rE3) := pickArg Γel f32 [] rE2
      let (vf64, rE4) := pickArg Γel f64 [] rE3
      (.jump (ts := joinSig) 0 (v64, v32, vf64, .imm false, ()), rE4)) rD
    (.group (sig := [joinSig]) (.cons joinB .nil) (.jnz cond tArm eArm), rE)) r0
  body

def genFloatBitcntTFlatFn (seed : Nat) (pfx : String := "ffuzz") : TFlatFn where
  name := s!"{pfx}_{seed}"
  as := [i64, f32, f64, .pair f32 f32, .bool]
  rs := [i64, f32, f64, .pair f32 f32]
  body := buildFloatMultiBlock seed

end LeanQbeTest.T.IRFuzz
