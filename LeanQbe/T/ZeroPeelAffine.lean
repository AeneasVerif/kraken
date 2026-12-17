module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.TFlatShiftKit

/-!
# Mid-End `u32` Affine / Iota Store Widening (`ZeroPeelAffine`)

Detects single-block counted loops (`i32` or `i64` induction variable) storing one or more
affine `u32` sequences `a[i] = k * (u32)i + c` (`a[i] = i + c`, `i - 1`, `(u32)i`, `i * k + c`)
to `base + ((off + i) <<< 2)` and widens consecutive pairs `(i, i + 1)` into unrolled `i64`
stores stepping each packed `i64` cursor by `((2 * k) <<< 32) ||| (2 * k)` (`0x0000000200000002`
for `k = 1`).

Runtime guards at wide-loop entry verify:
1. Initial bound `cmpOp initArg bound` and at least one wide step `rem ≥u stepK`.
2. Safe `rem64 < 2^60` (when `w = 64`), address no-wrap, and pairwise disjointness when
   `stores.length ≥ 2`.
3. No 32-bit low-word carry into bit 32 (`v0 + rem * k < 2^32`) for each non-constant stream.

When `rem < stepK` (including odd-element tails and unsafe/overlapping fallbacks), control transfers
cleanly to the original scalar loop at label `1`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

public section

namespace LeanQbe.T

namespace ZeroPeelAffine

export TFlatShiftKit (shiftArgAbove tArgShift)

/-- True iff `c` is a deterministic, total (UB-free) bitvector/pair/bool opcode whose
weakest precondition unconditionally supplies its computed output tuple. -/
@[expose] def isTotalPureOp {as rs : List Ty} (c : OpCode as rs) : Bool :=
  let nf : Ty → Bool := fun t => !t.hasFloat
  let tT : Ty → Bool := fun _ => true
  let fT : Ty → Bool := fun _ => false
  let tN : Nat → Bool := fun _ => true
  let fN : Nat → Bool := fun _ => false
  let tT2 : Ty → Ty → Bool := fun _ _ => true
  let fT2 : Ty → Ty → Bool := fun _ _ => false
  let fT8 : Ty → BitVec 8 → Bool := fun _ _ => false
  let fT2N : Ty → Ty → Nat → Bool := fun _ _ _ => false
  let fFN : Fmt → Nat → Bool := fun _ _ => false
  let fNF : Nat → Fmt → Bool := fun _ _ => false
  OpCode.casesOn (motive := fun _ _ _ => Bool) c
    tT nf nf nf nf tT tT tT tT (fun _ _ => true)
    nf nf nf nf nf tN tN fT tN tN
    tN tN tN (fun _ t _ _ => !t.hasFloat) tT (fun _ _ _ => true)
    (fun m n => decide (m ≤ n)) (fun m n => decide (m ≤ n)) (fun m n => decide (n ≤ m)) tN
    tN tN tN tN fN fN fN fN tN tN
    fN fN tT2 tT2 (fun _ _ _ => false) fT8 fT fT8 fT8 false
    false false (fun _ _ => false) fT fT2 fT2N fT2N fT8 fT2 fT
    fT fT fT fT fT fT fT (fun _ _ _ _ => false) fFN fFN
    fNF fNF (fun _ _ => false) fT2 (fun _ => false) fT

/-- Induction-variable type for `is32 : Bool` (`i32` when `true`, `i64` when `false`). -/
abbrev affIvTy (is32 : Bool) : Ty :=
  if is32 then i32 else i64

/-- Immediate value at `affIvTy is32`. -/
@[expose] def affImm (is32 : Bool) (n : Nat) : Val (affIvTy is32) :=
  Bool.casesOn (motive := fun b => Val (affIvTy b)) is32 (BitVec.ofNat 64 n) (BitVec.ofNat 32 n)

set_option genCtorIdx true in
/-- Symbolic expression relative to a single-argument (`i : affIvTy is32`) loop body,
tracking affine `i32` expressions `k * i32(i) + varBias? + c` alongside 64-bit address forms. -/
inductive SymAff
  | loopI
  | loopZext64
  | aff32 (k : BitVec 32) (varIdx0? : Option Nat) (c : BitVec 32)
  | outer64 (idx0 : Nat)
  | outer32 (idx0 : Nat)
  | const64 (v : BitVec 64)
  | const32 (v : BitVec 32)
  | add64 (a b : SymAff)
  | shlConst64 (a : SymAff) (s : Nat)
  | cmpU64 (isLt : Bool) (bound : Arg K i64)
  | cmpU32 (isLt : Bool) (bound : Arg K i32)
  | other
  deriving Inhabited

set_option backward.match.sparseCases true in
/-- Resolve an operand against loop-local `env` (`loopI` of width `32`/`64` at `env.size`). -/
@[expose] def argToSymAff (is32 : Bool) (env : Array SymAff) : {t : Ty} → Arg K t → SymAff
  | .bits 64, .imm v => .const64 v
  | .bits 32, .imm v => .const32 v
  | t, .var idx =>
    let d := env.size
    if idx < d then env[d - 1 - idx]!
    else if idx == d then
      if (is32 && t == i32) || (!is32 && t == i64) then .loopI else .other
    else if t == i64 then .outer64 (idx - (d + 1))
    else if t == i32 then .outer32 (idx - (d + 1))
    else .other
  | _, .imm _ => .other

/-- Convert a loop-invariant symbolic value to an `Arg K i64` in `.group`-enclosing scope. -/
@[expose] def symToOuterArg64 (s : SymAff) : Option (Arg K i64) :=
  SymAff.casesOn s none none (fun _ _ _ => none) (fun idx0 => some (.var idx0)) (fun _ => none)
    (fun v => some (.imm v)) (fun _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) none

/-- Convert a loop-invariant symbolic value to an `Arg K i32` in `.group`-enclosing scope. -/
@[expose] def symToOuterArg32 (s : SymAff) : Option (Arg K i32) :=
  SymAff.casesOn s none none (fun _ _ _ => none) (fun _ => none) (fun idx0 => some (.var idx0))
    (fun _ => none) (fun v => some (.imm v)) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) none

/-- Interpret a `SymAff` as an `i32` affine expression `(k, varIdx0?, c)` denoting
`k * i32(i) + varBias + c`. -/
@[expose] def asAff32 (is32 : Bool) (s : SymAff) : Option (BitVec 32 × Option Nat × BitVec 32) :=
  SymAff.casesOn s
    (if is32 then some (1#32, none, 0#32) else none) none
    (fun k v? c => some (k, v?, c)) (fun _ => none) (fun idx0 => some (0#32, some idx0, 0#32))
    (fun _ => none) (fun c => some (0#32, none, c)) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) none

/-- Match the widened 64-bit loop index (`loopZext64` when `is32`, `loopI` when `!is32`). -/
@[expose] def isLoopIdx64 (is32 : Bool) (s : SymAff) : Bool :=
  SymAff.casesOn s (!is32) is32 (fun _ _ _ => false) (fun _ => false) (fun _ => false)
    (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false) false

/-- Match `loopIdx64` or `off + loopIdx64` / `loopIdx64 + off` with loop-invariant `off`. -/
@[expose] def matchOffLoop (is32 : Bool) (s : SymAff) : Option (Option (Arg K i64)) :=
  let fb := if isLoopIdx64 is32 s then some none else none
  SymAff.casesOn s fb fb (fun _ _ _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb) (fun _ => fb)
    (fun a b =>
      if isLoopIdx64 is32 a then (symToOuterArg64 b).map some
      else if isLoopIdx64 is32 b then (symToOuterArg64 a).map some
      else none)
    (fun _ _ => fb) (fun _ _ => fb) (fun _ _ => fb) fb

set_option backward.match.sparseCases true in
/-- Match `base + (idx <<< 2)` (or `idx <<< 2 + base`) for `u32` stores. -/
@[expose] def matchAddrU32 (is32 : Bool) : SymAff → Option (Arg K i64 × Option (Arg K i64))
  | .add64 x y =>
    let check (p idx : SymAff) : Option (Arg K i64 × Option (Arg K i64)) :=
      match symToOuterArg64 p, idx with
      | some base, .shlConst64 inner 2 => (matchOffLoop is32 inner).map (base, ·)
      | _, _ => none
    match check x y with
    | some r => some r
    | none => check y x
  | _ => none

/-- Match `loopI + 1` or `1 + loopI` at the IV width (`i32` or `i64`). -/
@[expose] def matchInc1 (is32 : Bool) (s : SymAff) : Bool :=
  if is32 then
    Option.casesOn (asAff32 true s) false fun p =>
      Option.casesOn p.2.1 (p.1 == 1#32 && p.2.2 == 1#32) fun _ => false
  else
    let isLoopI (x : SymAff) : Bool :=
      SymAff.casesOn x true false (fun _ _ _ => false) (fun _ => false) (fun _ => false)
        (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
        (fun _ _ => false) (fun _ _ => false) false
    let isOne64 (x : SymAff) : Bool :=
      SymAff.casesOn x false false (fun _ _ _ => false) (fun _ => false) (fun _ => false)
        (fun v => v == 1#64) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
        (fun _ _ => false) (fun _ _ => false) false
    SymAff.casesOn s false false (fun _ _ _ => false) (fun _ => false) (fun _ => false)
      (fun _ => false) (fun _ => false)
      (fun a b => (isLoopI a && isOne64 b) || (isOne64 a && isLoopI b))
      (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) false

set_option backward.match.sparseCases true in
/-- Symbolic evaluator for single-result `i32`/`i64` affine, addressing, and compare ops. -/
@[expose] def evalSymAff1 (is32 : Bool) (env : Array SymAff) {ts : List Ty} (op : Op K ts) :
    Option SymAff :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option SymAff := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option SymAff := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option SymAff := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option SymAff := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option SymAff := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option SymAff := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option SymAff := fun _ _ => none
  let isLoopI (s : SymAff) : Bool :=
    SymAff.casesOn (motive := fun _ => Bool) s true false (fun _ _ _ => false) (fun _ => false)
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ => false)
      (fun _ _ => false) (fun _ _ => false) false
  let asC64 (s : SymAff) : Option (BitVec 64) :=
    SymAff.casesOn (motive := fun _ => Option (BitVec 64)) s none none (fun _ _ _ => none)
      (fun _ => none) (fun _ => none) some (fun _ => none) (fun _ _ => none) (fun _ _ => none)
      (fun _ _ => none) (fun _ _ => none) none
  let asC32 (s : SymAff) : Option (BitVec 32) :=
    SymAff.casesOn (motive := fun _ => Option (BitVec 32)) s none none (fun _ _ _ => none)
      (fun _ => none) (fun _ => none) (fun _ => none) some (fun _ _ => none) (fun _ _ => none)
      (fun _ _ => none) (fun _ _ => none) none
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option SymAff) op.code
    (fun t args =>
      if h : t = i64 then some (argToSymAff is32 env (h ▸ args).1)
      else if h : t = i32 then some (argToSymAff is32 env (h ▸ args).1)
      else none)
    (fun t args =>
      if h : t = i64 then
        let (a, b, ()) := h ▸ args
        some (.add64 (argToSymAff is32 env a) (argToSymAff is32 env b))
      else if h : t = i32 then
        let (a, b, ()) := h ▸ args
        Option.casesOn (asAff32 is32 (argToSymAff is32 env a)) none fun p1 =>
          Option.casesOn p1.2.1
            (Option.casesOn (asAff32 is32 (argToSymAff is32 env b)) none fun p2 =>
              some (.aff32 (p1.1 + p2.1) p2.2.1 (p1.2.2 + p2.2.2)))
            (fun v1 => Option.casesOn (asAff32 is32 (argToSymAff is32 env b)) none fun p2 =>
              Option.casesOn p2.2.1 (some (.aff32 (p1.1 + p2.1) (some v1) (p1.2.2 + p2.2.2)))
                fun _ => none)
      else none)
    (fun t args =>
      if h : t = i32 then
        let (a, b, ()) := h ▸ args
        Option.casesOn (asAff32 is32 (argToSymAff is32 env a)) none fun p1 =>
          Option.casesOn (asAff32 is32 (argToSymAff is32 env b)) none fun p2 =>
            Option.casesOn p2.2.1 (some (.aff32 (p1.1 - p2.1) p1.2.1 (p1.2.2 - p2.2.2)))
              fun _ => none
      else none)
    (fun t args =>
      if h : t = i32 then
        let (a, b, ()) := h ▸ args
        Option.casesOn (asAff32 is32 (argToSymAff is32 env a)) none fun p1 =>
          Option.casesOn p1.2.1
            (Option.casesOn (asAff32 is32 (argToSymAff is32 env b)) none fun p2 =>
              Nat.casesOn p2.1.toNat
                (Option.casesOn p2.2.1
                  (some (.aff32 (p1.1 * p2.2.2) none (p1.2.2 * p2.2.2)))
                  fun _ => none)
                (fun _ => Nat.casesOn p1.1.toNat
                  (Option.casesOn p2.2.1
                    (some (.aff32 (p1.2.2 * p2.1) none (p1.2.2 * p2.2.2)))
                    fun _ => none)
                  (fun _ => none)))
            fun _ => none
      else none)
    d1t d2t d2t d2t d1t (fun _ _ _ => none)
    (fun t args =>
      if h : t = i64 then
        let (a, b, ()) := h ▸ args
        some (Option.casesOn (asC64 (argToSymAff is32 env b)) .other fun v =>
          .shlConst64 (argToSymAff is32 env a) (v.toNat % 64))
      else if h : t = i32 then
        let (a, b, ()) := h ▸ args
        Option.casesOn (asAff32 is32 (argToSymAff is32 env a)) none fun p1 =>
          Option.casesOn p1.2.1
            (Option.casesOn (asC32 (argToSymAff is32 env b)) none fun s =>
              let sh := s.toNat % 32
              some (.aff32 (p1.1 <<< sh) none (p1.2.2 <<< sh)))
            fun _ => none
      else none)
    d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun o t _ _ args =>
      if h : t = i64 then
        if is32 then none
        else
          let (a, b, ()) := h ▸ args
          let sa := argToSymAff false env a
          let sb := argToSymAff false env b
          some <| (match o, sa, sb with
            | .ult, .loopI, _ => (symToOuterArg64 sb).map (SymAff.cmpU64 true)
            | .ule, .loopI, _ => (symToOuterArg64 sb).map (SymAff.cmpU64 false)
            | .ugt, _, .loopI => (symToOuterArg64 sa).map (SymAff.cmpU64 true)
            | .uge, _, .loopI => (symToOuterArg64 sa).map (SymAff.cmpU64 false)
            | _, _, _ => none).getD .other
      else if h : t = i32 then
        if !is32 then none
        else
          let (a, b, ()) := h ▸ args
          let sa := argToSymAff true env a
          let sb := argToSymAff true env b
          some <| (match o, sa, sb with
            | .ult, .loopI, _ => (symToOuterArg32 sb).map (SymAff.cmpU32 true)
            | .ule, .loopI, _ => (symToOuterArg32 sb).map (SymAff.cmpU32 false)
            | .ugt, _, .loopI => (symToOuterArg32 sa).map (SymAff.cmpU32 true)
            | .uge, _, .loopI => (symToOuterArg32 sa).map (SymAff.cmpU32 false)
            | _, _, _ => none).getD .other
      else none)
    (fun _ _ => none) (fun _ _ _ _ => none)
    (fun m n args =>
      if hm : m = 32 then
        if n == 64 then
          if isLoopI (argToSymAff is32 env (hm ▸ args).1) = true then
            if is32 then some .loopZext64 else none
          else none
        else none
      else none)
    (fun _ _ _ => none)
    (fun m n args =>
      if hm : m = 64 then
        if n == 32 then
          if !is32 then
            SymAff.casesOn (argToSymAff false env (hm ▸ args).1)
              (some (.aff32 1#32 none 0#32)) none (fun _ _ _ => none) (fun _ => none)
              (fun _ => none) (fun c => some (.const32 (c.truncate 32))) (fun _ => none)
              (fun x y =>
                SymAff.casesOn (motive := fun _ => Option SymAff) x
                  ((asC64 y).map fun c => .aff32 1#32 none (c.truncate 32))
                  none (fun _ _ _ => none) (fun _ => none) (fun _ => none)
                  (fun c => SymAff.casesOn (motive := fun _ => Option SymAff) y
                    (some (.aff32 1#32 none (c.truncate 32))) none (fun _ _ _ => none)
                    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
                    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) none)
                  (fun _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
                  (fun _ _ => none) none)
              (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) none
          else none
        else none
      else none)
    (fun _ _ => none)
    dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t
    op.args

set_option backward.match.sparseCases true in
/-- Abstractly evaluate `op` to a list of `SymAff` values matching `ts.length`. -/
@[expose] def evalSymAff (is32 : Bool) (env : Array SymAff) {ts : List Ty} (op : Op K ts) :
    List SymAff :=
  match ts, evalSymAff1 is32 env op with
  | [_], some s => [s]
  | _, _ => ts.map fun _ => .other

/-- One affine `u32` store stream `a[i] = k * i32(i) + varIdx0? + c`
at `base + ((i + off?) <<< 2)`. -/
structure AffStoreSpec where
  base : Arg K i64
  off? : Option (Arg K i64)
  k : BitVec 32
  varIdx0? : Option Nat
  c : BitVec 32

set_option genCtorIdx true in
/-- Loop bound descriptor parameterized by IV width (`i32` or `i64`). -/
inductive AffBound
  | b32 (isLt : Bool) (bnd : Arg K i32)
  | b64 (isLt : Bool) (bnd : Arg K i64)

/-- Verify pure `.let_` tail ending in `.jump 0 (loopI + 1)` at IV width `32`/`64`. -/
@[expose] def checkJump0Inc1Aff (is32 : Bool) (env : Array SymAff) {rs : List Ty}
    (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun op k =>
      isTotalPureOp op.code &&
        checkJump0Inc1Aff is32 (env ++ (evalSymAff is32 env op).toArray) k)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ => false)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun {ts} j args =>
      List.casesOn (motive := fun s => Tup (Arg K) s → Bool) ts (fun _ => false)
        (fun t rest =>
          Ty.casesOn (motive := fun t => ∀ r, Tup (Arg K) (t :: r) → Bool) t
            (fun _ _ => false)
            (fun w rest' =>
              List.casesOn (motive := fun s => Tup (Arg K) (.bits w :: s) → Bool) rest'
                (fun xs =>
                  Nat.casesOn j
                    (w == (if is32 then 32 else 64) && matchInc1 is32 (argToSymAff is32 env xs.1))
                    (fun _ => false))
                (fun _ _ _ => false))
            (fun _ _ _ => false) (fun _ _ _ _ => false) rest)
        args)
    (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf

/-- Match `1..8` `i32` affine stores interleaved with pure `.let_`s
ending in `checkJump0Inc1Aff`. -/
@[expose]
def matchAffineBodyTail (is32 : Bool) (env : Array SymAff) (acc : List AffStoreSpec)
    {rs : List Ty} (tf : TFlat rs) : Option (List AffStoreSpec) :=
  TFlat.casesOn (motive_1 := fun _ => Option (List AffStoreSpec)) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchAffineBodyTail is32 (env ++ (evalSymAff is32 env op).toArray) acc k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun {t} valArg addrArg cont =>
      if acc.length ≥ 8 then none
      else if ht : t = i32 then
        Option.casesOn (asAff32 is32 (argToSymAff is32 env (ht ▸ valArg))) none fun p =>
          Option.casesOn (matchAddrU32 is32 (argToSymAff is32 env addrArg)) none fun q =>
            let st : AffStoreSpec :=
              { base := q.1, off? := q.2, k := p.1, varIdx0? := p.2.1, c := p.2.2 }
            if checkJump0Inc1Aff is32 env cont then some (st :: acc).reverse
            else matchAffineBodyTail is32 env (st :: acc) cont
      else none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ => none) (fun _ _ => none)
    (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Match a pure `.let_` prefix + `.jnz` on `i <u bnd` / `i ≤u bnd` + `matchAffineBodyTail`,
requiring at least one non-constant affine stream (`k ≠ 0`). -/
@[expose] def matchAffineBody (is32 : Bool) (env : Array SymAff) {rs : List Ty}
    (tf : TFlat rs) : Option (AffBound × List AffStoreSpec) :=
  TFlat.casesOn (motive_1 := fun _ => Option (AffBound × List AffStoreSpec)) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchAffineBody is32 (env ++ (evalSymAff is32 env op).toArray) k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t _ =>
      let finish (mk : AffBound) : Option (AffBound × List AffStoreSpec) :=
        Option.casesOn (matchAffineBodyTail is32 env [] t) none fun sts =>
          if sts.all (fun s => s.k != 0#32) then some (mk, sts) else none
      SymAff.casesOn (argToSymAff is32 env c)
        none none (fun _ _ _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
        (fun _ => none) (fun _ _ => none) (fun _ _ => none)
        (fun isLt bnd => if !is32 then finish (.b64 isLt bnd) else none)
        (fun isLt bnd => if is32 then finish (.b32 isLt bnd) else none)
        none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Signature of the wide affine loop: `[affIvTy is32, i64, ..., i64]`. -/
@[expose] def affWideSig (is32 : Bool) (stores : List AffStoreSpec) : List Ty :=
  affIvTy is32 :: stores.map fun _ => i64

/-- Packed 64-bit step `((2 * k) <<< 32) ||| (2 * k)` (`0x0000000200000002` when `k = 1`). -/
@[expose] def affStep64 (k : BitVec 32) : BitVec 64 :=
  let k2 := 2#32 * k
  (k2.setWidth 64 <<< 32) ||| k2.setWidth 64

/-- Emit `u` paired `i64` stores for one affine stream, updating `curValLvl` by `affStep64 st.k`
after each store (`r = 0..u-1`) and passing `(dNext, nextCurLvl)` to `cont`. -/
@[expose] def mkAffStoreChain {rs : List Ty} (k : BitVec 32) (ptrLvl : Nat) :
    Nat → Nat → Nat → Nat → (Nat → Nat → TFlat rs) → TFlat rs
  | _, 0, d, curLvl, cont => cont d curLvl
  | r, n + 1, d, curLvl, cont =>
    let step64 := affStep64 k
    let afterAddr (d1 : Nat) (addrVar : Arg K i64) : TFlat rs :=
      .store (t := i64) (.var (d1 - 1 - curLvl)) addrVar
        (.let_ (op2 (.add i64) (.var (d1 - 1 - curLvl)) (.imm step64))
          (mkAffStoreChain k ptrLvl (r + 1) n (d1 + 1) d1 cont))
    if r == 0 then
      afterAddr d (.var (d - 1 - ptrLvl))
    else
      .let_ (op2 (.add i64) (.var (d - 1 - ptrLvl)) (.imm (BitVec.ofNat 64 (8 * r))))
        (afterAddr (d + 1) (.var 0))

/-- Emit `u` paired `i64` stores for every stream in `stores`, collecting updated `cur` arguments
in CPS at depth `dEnd` before jumping back to label `0` with `i + 2 * u`. -/
@[expose] def emitAffineStreams {rs : List Ty} (is32 : Bool) (u stepK i64Lvl : Nat)
    (rem : List AffStoreSpec) : (curIdx d : Nat) →
    ((dEnd : Nat) → Tup (Arg K) (rem.map fun _ => i64) → TFlat rs) → TFlat rs :=
  List.casesOn
    (motive := fun l => Nat → Nat → ((dEnd : Nat) → Tup (Arg K) (l.map fun _ => i64) → TFlat rs) →
      TFlat rs) rem
    (fun _ d cont => cont d ())
    (fun st rest curIdx d cont =>
      let afterOff (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
        .let_ (op2 (.shl i64) idxVar (.imm 2#64))
          (.let_ (op2 (.add i64) (tArgShift (d1 + 1) st.base) (.var 0))
            (mkAffStoreChain st.k (d1 + 1) 0 u (d1 + 2) curIdx fun d2 nextCurLvl =>
              emitAffineStreams is32 u stepK i64Lvl rest (curIdx + 1) d2 fun dEnd restArgs =>
                cont dEnd (.var (dEnd - 1 - nextCurLvl), restArgs)))
      Option.casesOn st.off? (afterOff d (.var (d - 1 - i64Lvl))) fun off =>
        .let_ (op2 (.add i64) (.var (d - 1 - i64Lvl)) (tArgShift d off))
          (afterOff (d + 1) (.var 0)))
termination_by structural rem

/-- Wide affine loop body (`label 0` = wide, `label 1` = outer scalar tail).
Parameters at entry: `(i : affIvTy is32, cur_0 : i64, ..., cur_{m-1} : i64)`. -/
@[expose] def mkAffineWideBody {rs : List Ty} (is32 : Bool) (bound : Arg K (affIvTy is32))
    (stores : List AffStoreSpec) (u : Nat) : TFlat rs :=
  let stepK := 2 * u
  let d0 := 1 + stores.length
  let hMask : Ty.bool = (affIvTy is32).mask := by cases is32 <;> rfl
  let emitTail (d1 i64Lvl : Nat) : TFlat rs :=
    emitAffineStreams is32 u stepK i64Lvl stores 1 d1 fun dEnd nextCurs =>
      .let_ (op2 (.add (affIvTy is32)) (.var (dEnd - 1 - 0)) (.imm (affImm is32 stepK)))
        (.jump (ts := affWideSig is32 stores) 0
          (.var 0,
            TFlatShiftKit.shiftTupAbove 0 1 nextCurs))
  let bodyTrue : TFlat rs :=
    if is32 then
      .let_ (op1 (.zext 32 64) (.var (d0 + 2 - 1 - 0)))
        (emitTail (d0 + 3) (d0 + 2))
    else
      emitTail (d0 + 2) 0
  .let_ (op2 (.sub (affIvTy is32)) (tArgShift d0 bound) (.var (d0 - 1 - 0)))
    (.let_ (op2 (.cmp .uge (affIvTy is32) .bool hMask) (.var 0) (.imm (affImm is32 stepK)))
      (.jnz (.var 0) bodyTrue (.jump (ts := [affIvTy is32]) 1 (.var (d0 + 2 - 1 - 0), ()))))

/-- All unordered pairs `(x, y)` with `x` preceding `y` in `xs`. -/
@[expose] def allIdxPairs {α : Type} (xs : List α) : List (α × α) :=
  List.casesOn xs [] fun x rest => rest.map (x, ·) ++ allIdxPairs rest
termination_by structural xs

/-- Emit pairwise disjointness checks `(hi_a ≤u lo_b) || (hi_b ≤u lo_a)`; jumps to `label 1`
on overlap, or calls `cont d` on success. -/
@[expose] def mkAffPairChecks {rs : List Ty} (is32 : Bool) (initArg : Arg K (affIvTy is32))
    (ps : List ((Nat × Nat) × (Nat × Nat))) (d : Nat) (cont : Nat → TFlat rs) : TFlat rs :=
  List.casesOn ps (cont d) fun p rest =>
    let hM : i64.mask = Ty.bool := rfl
    .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - 1 - p.1.2)) (.var (d - 1 - p.2.1)))
      (.let_ (op2 (.cmp .ule i64 .bool hM) (.var (d - p.2.2)) (.var (d - p.1.1)))
        (.let_ (op2 (.or .bool) (.var 1) (.var 0))
          (.jnz (.var 0)
            (mkAffPairChecks is32 initArg rest (d + 3) cont)
            (.jump (ts := [affIvTy is32]) 1 (tArgShift (d + 3) initArg, ())))))
termination_by structural ps

/-- Compute `[lo, hi)` bounds (`shift = 2`) for each stream, verify `lo ≤u hi`, check pairwise
disjointness, and continue into `cont dEnd`. -/
@[expose] def mkAffStreamBounds {rs : List Ty} (is32 : Bool) (initArg : Arg K (affIvTy is32))
    (rem64Lvl init64Lvl : Nat) (rem : List AffStoreSpec) (d : Nat) (ivs : List (Nat × Nat))
    (cont : Nat → TFlat rs) : TFlat rs :=
  List.casesOn rem (mkAffPairChecks is32 initArg (allIdxPairs ivs) d cont) fun st rest =>
    let hM : i64.mask = Ty.bool := rfl
    let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
      .let_ (op2 (.shl i64) idxVar (.imm 2#64))
        (.let_ (op2 (.add i64) (tArgShift (d1 + 1) st.base) (.var 0))
          (let loLvl := d1 + 1
           let d3 := d1 + 2
           .let_ (op2 (.shl i64) (.var (d3 - 1 - rem64Lvl)) (.imm 2#64))
             (.let_ (op2 (.add i64) (.var (d3 + 1 - 1 - loLvl)) (.var 0))
               (let hiLvl := d3 + 1
                let d5 := d3 + 2
                .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d5 - 1 - loLvl)) (.var 0))
                  (.jnz (.var 0)
                    (mkAffStreamBounds is32 initArg rem64Lvl init64Lvl rest (d5 + 1)
                      ((loLvl, hiLvl) :: ivs) cont)
                    (.jump (ts := [affIvTy is32]) 1 (tArgShift (d5 + 1) initArg, ())))))))
    Option.casesOn st.off? (withIdx d (.var (d - 1 - init64Lvl))) fun off =>
      .let_ (op2 (.add i64) (.var (d - 1 - init64Lvl)) (tArgShift d off))
        (withIdx (d + 1) (.var 0))
termination_by structural rem

/-- For each affine stream `st`: compute `v0 = k * init32 + varBias + c`, verify no 32-bit carry
(`v0 + rem * k < 2^32`) when `k ≠ 0`, and pack `cur0 = zext(v0) ||| (zext(v0 + k) <<< 32)`. -/
@[expose] def mkAffInitAndChecks {rs : List Ty} (is32 : Bool) (initArg : Arg K (affIvTy is32))
    (rem64Lvl init32Lvl : Nat) (rem : List AffStoreSpec) : (d : Nat) →
    ((dEnd : Nat) → Tup (Arg K) (rem.map fun _ => i64) → TFlat rs) → TFlat rs :=
  List.casesOn
    (motive := fun l => Nat → ((dEnd : Nat) → Tup (Arg K) (l.map fun _ => i64) → TFlat rs) →
      TFlat rs) rem
    (fun d cont => cont d ())
    (fun st rest d cont =>
      let hM : i64.mask = Ty.bool := rfl
      let stepV0Mul (k1 : BitVec 32) (next : Nat → Arg K i32 → TFlat rs) : TFlat rs :=
        if k1 == 0#32 then next d (.imm 0#32)
        else if k1 == 1#32 then next d (.var (d - 1 - init32Lvl))
        else
          .let_ (op2 (.mul i32) (.var (d - 1 - init32Lvl)) (.imm k1))
            (next (d + 1) (.var 0))
      let stepVar (d1 : Nat) (term : Arg K i32) (next : Nat → Arg K i32 → TFlat rs) : TFlat rs :=
        match st.varIdx0? with
        | none => next d1 term
        | some idx0 =>
          .let_ (op2 (.add i32) term (.var (d1 + idx0)))
            (next (d1 + 1) (.var 0))
      let stepConst (d2 : Nat) (term : Arg K i32) (next : Nat → Arg K i32 → TFlat rs) : TFlat rs :=
        if st.c == 0#32 then next d2 term
        else
          .let_ (op2 (.add i32) term (.imm st.c))
            (next (d2 + 1) (.var 0))
      let buildCur (d3 : Nat) (v0Arg : Arg K i32) : TFlat rs :=
        let afterMaxCheck (d4 : Nat) (v0Sh : Arg K i32) : TFlat rs :=
          .let_ (op1 (.zext 32 64) v0Sh)
            (let v0_64Lvl := d4
             let d5 := d4 + 1
             let afterSpan (d6 : Nat) (spanArg : Arg K i64) : TFlat rs :=
               .let_ (op2 (.add i64) (.var (d6 - 1 - v0_64Lvl)) spanArg)
                 (.let_ (op2 (.cmp .ule i64 .bool hM) (.var 0) (.imm 0xFFFFFFFF#64))
                   (.jnz (.var 0)
                     (let d7 := d6 + 2
                      .let_ (op2 (.add i32) (shiftArgAbove 0 (d7 - d3) v0Arg) (.imm st.k))
                        (.let_ (op1 (.zext 32 64) (.var 0))
                          (.let_ (op2 (.shl i64) (.var 0) (.imm 32#64))
                            (.let_ (op2 (.or i64) (.var (d7 + 3 - 1 - v0_64Lvl)) (.var 0))
                              (mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl rest (d7 + 4)
                                fun dEnd restCurs =>
                                  cont dEnd (.var (dEnd - 1 - (d7 + 3)), restCurs))))))
                     (.jump (ts := [affIvTy is32]) 1 (tArgShift (d6 + 2) initArg, ()))))
             if st.k == 1#32 then
               afterSpan d5 (.var (d5 - 1 - rem64Lvl))
             else
               .let_ (op2 (.mul i64) (.var (d5 - 1 - rem64Lvl))
                   (.imm (BitVec.ofNat 64 st.k.toNat)))
                 (afterSpan (d5 + 1) (.var 0)))
        if st.k == 1#32 then
          afterMaxCheck d3 v0Arg
        else
          let maxRem := (2 ^ 32 - 1) / st.k.toNat
          .let_ (op2 (.cmp .ule i64 .bool hM) (.var (d3 - 1 - rem64Lvl))
              (.imm (BitVec.ofNat 64 maxRem)))
            (.jnz (.var 0)
              (afterMaxCheck (d3 + 1) (shiftArgAbove 0 1 v0Arg))
              (.jump (ts := [affIvTy is32]) 1 (tArgShift (d3 + 1) initArg, ())))
      stepV0Mul st.k fun d1 term1 =>
        stepVar d1 term1 fun d2 term2 =>
          stepConst d2 term2 buildCur)
termination_by structural rem

/-- Entry guard for affine wide wrapper: verifies `cmpOp initArg bound`, `rem ≥u stepK`,
safe `rem64 < 2^60`, disjointness (if `≥ 2` streams), and no 32-bit carry; otherwise jumps to
scalar tail loop at label `1`. -/
@[expose] def mkAffineEntryCheck {rs : List Ty} (is32 : Bool) (isLt : Bool)
    (initArg bound : Arg K (affIvTy is32)) (stores : List AffStoreSpec) (u : Nat) : TFlat rs :=
  let stepK := 2 * u
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let hMw : Ty.bool = (affIvTy is32).mask := by cases is32 <;> rfl
  let hM64 : Ty.bool = i64.mask := rfl
  let afterPre (d rem64Lvl init64Lvl init32Lvl : Nat) : TFlat rs :=
    let finish (dEnd : Nat) : TFlat rs :=
      mkAffInitAndChecks is32 initArg rem64Lvl init32Lvl stores dEnd fun dJump curs =>
        .jump (ts := affWideSig is32 stores) 0 (tArgShift dJump initArg, curs)
    if stores.length ≤ 1 then finish d
    else mkAffStreamBounds is32 initArg rem64Lvl init64Lvl stores d [] finish
  let afterStep : TFlat rs :=
    Bool.casesOn (motive := fun b => Arg K (affIvTy b) → (Nat → Nat → Nat → Nat → TFlat rs) →
      TFlat rs) is32
      (fun ia ap =>
        .let_ (op2 (.cmp .ule i64 .bool hM64) (.var 1) (.imm (BitVec.ofNat 64 (2 ^ 60 - 1))))
          (.jnz (.var 0)
            (.let_ (op1 (.copy i64) (tArgShift 4 ia))
              (.let_ (op1 (.trunc 64 32) (.var 0))
                (ap 6 1 4 5)))
            (.jump (ts := [affIvTy false]) 1 (tArgShift 4 ia, ()))))
      (fun ia ap =>
        .let_ (op1 (.zext 32 64) (.var 1))
          (.let_ (op1 (.zext 32 64) (tArgShift 4 ia))
            (.let_ (op1 (.copy i32) (tArgShift 5 ia))
              (ap 6 3 4 5))))
      initArg afterPre
  .let_ (op2 (.cmp cmpOp (affIvTy is32) .bool hMw) initArg bound)
    (.jnz (.var 0)
      (.let_ (op2 (.sub (affIvTy is32)) (tArgShift 1 bound) (tArgShift 1 initArg))
        (.let_ (op2 (.cmp .uge (affIvTy is32) .bool hMw) (.var 0)
            (.imm (affImm is32 stepK)))
          (.jnz (.var 0) afterStep (.jump (ts := [affIvTy is32]) 1 (tArgShift 3 initArg, ())))))
      (.jump (ts := [affIvTy is32]) 1 (tArgShift 1 initArg, ())))

/-- Build affine wide wrapper group (`label 0` = paired `i64` wide loop,
`label 1` = scalar tail). -/
@[expose] def mkAffineWideWrapper {rs : List Ty} (is32 : Bool) (isLt : Bool)
    (initArg bound : Arg K (affIvTy is32)) (stores : List AffStoreSpec) (u : Nat) : TFlat rs :=
  let wb := mkAffineWideBody (rs := rs) is32 bound stores u
  let kCheck := mkAffineEntryCheck (rs := rs) is32 isLt initArg bound stores u
  .group (sig := [affWideSig is32 stores]) (.cons wb .nil) kCheck

/-- Choose the unroll factor `u` (`1 ≤ u ≤ 4`, `stepK = 2 * u` elements per iteration) for
affine widening given `unrollN` (`1 ≤ unrollN ≤ 64`) and stream count. -/
@[expose] def computeAffUnroll (unrollN nStreams : Nat) : Nat :=
  if nStreams ≤ 1 then min unrollN 4 else min unrollN 2

set_option backward.match.sparseCases true in
/-- Attempt `u32` affine/iota store widening (`a[i] = k * i + c`) on a single-block group
`(body, k)`. -/
@[expose] def widenAffine (unrollN : Nat) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) :
    Option (TFlat rs) :=
  if unrollN == 0 || unrollN > 64 then none
  else
    match ts0, k with
    | [.bits 32], .jump (ts := [.bits 32]) 0 (initArg, ()) =>
      match matchAffineBody true #[] body with
      | some (.b32 isLt bnd, stores) =>
        if 1 ≤ stores.length && stores.length ≤ 8 then
          let u := computeAffUnroll unrollN stores.length
          some (.group (sig := [[i32]]) (.cons body .nil)
            (mkAffineWideWrapper true isLt initArg bnd stores u))
        else none
      | _ => none
    | [.bits 64], .jump (ts := [.bits 64]) 0 (initArg, ()) =>
      match matchAffineBody false #[] body with
      | some (.b64 isLt bnd, stores) =>
        if 1 ≤ stores.length && stores.length ≤ 8 then
          let u := computeAffUnroll unrollN stores.length
          some (.group (sig := [[i64]]) (.cons body .nil)
            (mkAffineWideWrapper false isLt initArg bnd stores u))
        else none
      | _ => none
    | _, _ => none

end ZeroPeelAffine

namespace ZeroPeelUnroll2

open TFlatShiftKit (shiftArgAbove tArgShift shiftTupAbove shiftTFlat shiftLabelsTFlat)

/-! ## 1. Shared Helpers (Total-Pure Check, 2-Param Signatures & Inlining) -/

/-- True iff `c` is a deterministic, total (UB-free) bitvector/pair/bool opcode. -/
@[expose] def isTotalPureOp {as rs : List Ty} (c : OpCode as rs) : Bool :=
  ZeroPeelAffine.isTotalPureOp c

/-- Bind an operand tuple evaluated at depth `d` via `.copy` instructions before `body`. -/
@[expose] def letBindTup {rs : List Ty} {ts : List Ty} :
    Tup (Arg K) ts → Nat → TFlat rs → TFlat rs :=
  List.casesOn (motive := fun s => Tup (Arg K) s → Nat → TFlat rs → TFlat rs) ts
    (fun _ _ body => body)
    (fun t _ xs d body =>
      .let_ (op1 (.copy t) (shiftArgAbove 0 d xs.1)) (letBindTup xs.2 (d + 1) body))
termination_by structural ts

/-- Extract `header + trueArm` from a counted loop body. -/
@[expose] def stripJnzTrue {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun op k => .let_ op (stripJnzTrue k))
    (fun s k => .roAddr s k) (fun s k => .fnAddr s k) (fun t a k => .load t a k)
    (fun v a k => .store v a k) (fun f _ bs a k h => .call f bs (hint := h) a k)
    (fun tbl _ bs i a k => .callTable tbl bs i a k) (fun fn _ bs a k => .callInd fn bs a k)
    (fun sz al ts b k => .stackalloc sz al ts b k) (fun _ t _ => t)
    (fun j a => .jump j a) (fun vs => .ret vs) (fun f _ a => .exit f a) .hlt
    (fun bs k => .group bs k)
termination_by structural tf

/-- Extract `header + falseArm` from a counted loop body. -/
@[expose] def stripJnzFalse {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun op k => .let_ op (stripJnzFalse k))
    (fun s k => .roAddr s k) (fun s k => .fnAddr s k) (fun t a k => .load t a k)
    (fun v a k => .store v a k) (fun f _ bs a k h => .call f bs (hint := h) a k)
    (fun tbl _ bs i a k => .callTable tbl bs i a k) (fun fn _ bs a k => .callInd fn bs a k)
    (fun sz al ts b k => .stackalloc sz al ts b k) (fun _ _ e => e)
    (fun j a => .jump j a) (fun vs => .ret vs) (fun f _ a => .exit f a) .hlt
    (fun bs k => .group bs k)
termination_by structural tf

mutual
/-- Replace `jump targetL (a0, a1, ())` with `nextBody` bound to `(a0, a1)`. -/
@[expose] def inlineJumpTarget2 {rs : List Ty} (nextBody : TFlat rs) (t0 t1 : Ty)
    (targetL d : Nat) (tf : TFlat rs) : TFlat rs :=
  TFlat.casesOn (motive_1 := fun _ => TFlat rs) tf
    (fun {ts} op k => .let_ op (inlineJumpTarget2 nextBody t0 t1 targetL (d + ts.length) k))
    (fun sym k => .roAddr sym (inlineJumpTarget2 nextBody t0 t1 targetL (d + 1) k))
    (fun sym k => .fnAddr sym (inlineJumpTarget2 nextBody t0 t1 targetL (d + 1) k))
    (fun t a k => .load t a (inlineJumpTarget2 nextBody t0 t1 targetL (d + 1) k))
    (fun v a k => .store v a (inlineJumpTarget2 nextBody t0 t1 targetL d k))
    (fun f _ bs args k h =>
      .call f bs (hint := h) args (inlineJumpTarget2 nextBody t0 t1 targetL (d + bs.length) k))
    (fun tbl _ bs idx args k =>
      .callTable tbl bs idx args (inlineJumpTarget2 nextBody t0 t1 targetL (d + bs.length) k))
    (fun fn _ bs args k =>
      .callInd fn bs args (inlineJumpTarget2 nextBody t0 t1 targetL (d + bs.length) k))
    (fun size align ts body k =>
      .stackalloc size align ts body (inlineJumpTarget2 nextBody t0 t1 targetL (d + ts.length) k))
    (fun c t e =>
      .jnz c (inlineJumpTarget2 nextBody t0 t1 targetL d t)
        (inlineJumpTarget2 nextBody t0 t1 targetL d e))
    (fun {ts} j args =>
      if j == targetL then
        if h : ts = [t0, t1] then
          letBindTup (h ▸ args) 0 (shiftTFlat 2 (d + 2) (shiftLabelsTFlat 0 targetL nextBody))
        else .jump j args
      else .jump j args)
    (fun vs => .ret vs) (fun f _ args => .exit f args) .hlt
    (fun {sig} bs k =>
      .group (inlineJumpTarget2B nextBody t0 t1 (targetL + sig.length) d bs)
        (inlineJumpTarget2 nextBody t0 t1 (targetL + sig.length) d k))
termination_by structural tf

/-- Block-list companion of `inlineJumpTarget2`. -/
@[expose] def inlineJumpTarget2B {rs : List Ty} (nextBody : TFlat rs) (t0 t1 : Ty)
    (targetL d : Nat) {sig : List (List Ty)} (tb : TBlocks rs sig) : TBlocks rs sig :=
  TBlocks.casesOn (motive_2 := fun s _ => TBlocks rs s) tb .nil fun {ts} {_} b bs =>
    .cons (inlineJumpTarget2 nextBody t0 t1 targetL (d + ts.length) b)
      (inlineJumpTarget2B nextBody t0 t1 targetL d bs)
termination_by structural tb
end

/-- Chain `u` sequential inlined copies of 2-param `stepBody`, ending with `jump 0 (p0, p1)`. -/
@[expose] def mkUnrollChain2 {rs : List Ty} (stepBody : TFlat rs) (t0 t1 : Ty) (u : Nat) :
    TFlat rs :=
  Nat.casesOn u (.jump (ts := [t0, t1]) 0 (.var 1, .var 0, ())) fun u' =>
    inlineJumpTarget2 (mkUnrollChain2 stepBody t0 t1 u') t0 t1 0 0 stepBody
termination_by structural u

/-- Signature `[t0, t1]` where one param is `.bits w` and the other is `tAcc`. -/
@[expose, reducible] def pairSig (w : Nat) (tAcc : Ty) (ivIsSecond : Bool) : List Ty :=
  if ivIsSecond then [tAcc, .bits w] else [.bits w, tAcc]

/-- Construct a `pairSig` argument tuple from `(iv, acc)`. -/
@[expose] def mkPairTup (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (iv : Arg K (.bits w)) (acc : Arg K tAcc) : Tup (Arg K) (pairSig w tAcc ivIsSecond) :=
  Bool.casesOn (motive := fun b => Tup (Arg K) (pairSig w tAcc b)) ivIsSecond
    (iv, acc, ()) (acc, iv, ())

/-- Extract the IV argument from a `pairSig` argument tuple. -/
@[expose] def getPairIv (w : Nat) (tAcc : Ty) (ivIsSecond : Bool) :
    Tup (Arg K) (pairSig w tAcc ivIsSecond) → Arg K (.bits w) :=
  Bool.casesOn (motive := fun b => Tup (Arg K) (pairSig w tAcc b) → Arg K (.bits w)) ivIsSecond
    (fun xs => xs.1) (fun xs => xs.2.1)

/-- De Bruijn index of the IV parameter at local depth `d` inside a `pairSig` block. -/
@[expose, reducible] def pairIvIdx (d : Nat) (ivIsSecond : Bool) : Nat :=
  if ivIsSecond then d else d + 1

/-- De Bruijn index of the accumulator parameter at local depth `d` inside a `pairSig` block. -/
@[expose, reducible] def pairAccIdx (d : Nat) (ivIsSecond : Bool) : Nat :=
  if ivIsSecond then d + 1 else d

/-- Convert a matched 2-param counted loop body into a bottom-tested `do-while` scalar tail body
(`label 0` = loop self, `label 1` = shared exit join block). -/
@[expose] def mkDoWhileBody2 {rs : List Ty} (w : Nat) (tAcc : Ty) (ivIsSecond isLt : Bool)
    (bound : Arg K (.bits w)) (body : TFlat rs) : TFlat rs :=
  let hMw : (Ty.bits w).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let t0 := if ivIsSecond then tAcc else .bits w
  let t1 := if ivIsSecond then .bits w else tAcc
  let stepBody := shiftLabelsTFlat 1 1 (stripJnzTrue body)
  let jumpOrExit : TFlat rs :=
    .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) (.var (pairIvIdx 0 ivIsSecond)) (tArgShift 2 bound))
      (.jnz (.var 0)
        (.jump (ts := [t0, t1]) 0 (.var 2, .var 1, ()))
        (.jump (ts := [t0, t1]) 1 (.var 2, .var 1, ())))
  inlineJumpTarget2 jumpOrExit t0 t1 0 0 stepBody

/-- Wrap `innerK` in `[exitBlk := stripJnzFalse body]` (`label 1`) and
`[doWhileBody2]` (`label 0`). -/
@[expose] def mkDoWhileTail2 {rs : List Ty} (w : Nat) (tAcc : Ty) (ivIsSecond isLt : Bool)
    (bound : Arg K (.bits w)) (body innerK : TFlat rs) : TFlat rs :=
  let exitBlk := stripJnzFalse body
  let doWhileBody := mkDoWhileBody2 w tAcc ivIsSecond isLt bound body
  .group (sig := [pairSig w tAcc ivIsSecond]) (.cons exitBlk .nil)
    (.group (sig := [pairSig w tAcc ivIsSecond]) (.cons doWhileBody .nil) innerK)

/-! ## 2. 2-Param Symbolic Evaluator & Matchers -/

set_option genCtorIdx true in
/-- Symbolic expression relative to a 2-param loop (`iv : .bits w`, `acc : tAcc`). -/
inductive Sym2
  | iv
  | acc
  | ivZext64
  | outer64 (idx0 : Nat)
  | outer32 (idx0 : Nat)
  | const64 (v : BitVec 64)
  | const32 (v : BitVec 32)
  | add64 (a b : Sym2)
  | add32 (a b : Sym2)
  | shlConst64 (a : Sym2) (s : Nat)
  | cmpU32 (isLt : Bool) (bound : Arg K i32)
  | cmpU64 (isLt : Bool) (bound : Arg K i64)
  | loadedU32 (baseArg : Arg K i64) (baseDisp : BitVec 64) (off? : Option (Arg K i64))
  | eqLoadedU32 (baseArg : Arg K i64) (baseDisp : BitVec 64) (off? : Option (Arg K i64))
      (target : Arg K i32)
  | accOrEqU32 (baseArg : Arg K i64) (baseDisp : BitVec 64) (off? : Option (Arg K i64))
      (target : Arg K i32)
  | accAddLoadedU32 (baseArg : Arg K i64) (baseDisp : BitVec 64) (off? : Option (Arg K i64))
  | other
  deriving Inhabited

set_option backward.match.sparseCases true in
/-- Resolve an operand against local stack `env` (with 2 loop params below it). -/
@[expose] def argToSym2 (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2) :
    {t : Ty} → Arg K t → Sym2
  | .bits 64, .imm v => .const64 v
  | .bits 32, .imm v => .const32 v
  | t, .var idx =>
    let d := env.size
    if idx < d then env[d - 1 - idx]!
    else if idx == pairIvIdx d ivIsSecond then
      if (is32 && t == i32) || (!is32 && t == i64) then .iv else .other
    else if idx == pairAccIdx d ivIsSecond then
      if t == tAcc then .acc else .other
    else if idx ≥ d + 2 then
      if t == i64 then .outer64 (idx - (d + 2))
      else if t == i32 then .outer32 (idx - (d + 2))
      else .other
    else .other
  | _, .imm _ => .other

/-- Convert a loop-invariant symbolic value to an `Arg K i64` in `.group`-enclosing scope. -/
@[expose] def sym2ToOuter64 (s : Sym2) : Option (Arg K i64) :=
  let d3 : Arg K i64 → BitVec 64 → Option (Arg K i64) → Option (Arg K i64) := fun _ _ _ => none
  let d4 : Arg K i64 → BitVec 64 → Option (Arg K i64) → Arg K i32 → Option (Arg K i64) :=
    fun _ _ _ _ => none
  Sym2.casesOn s none none none (fun idx0 => some (.var idx0)) (fun _ => none)
    (fun v => some (.imm v)) (fun _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) d3 d4 d4 d3 none

/-- Convert a loop-invariant symbolic value to an `Arg K i32` in `.group`-enclosing scope. -/
@[expose] def sym2ToOuter32 (s : Sym2) : Option (Arg K i32) :=
  let d3 : Arg K i64 → BitVec 64 → Option (Arg K i64) → Option (Arg K i32) := fun _ _ _ => none
  let d4 : Arg K i64 → BitVec 64 → Option (Arg K i64) → Arg K i32 → Option (Arg K i32) :=
    fun _ _ _ _ => none
  Sym2.casesOn s none none none (fun _ => none) (fun idx0 => some (.var idx0))
    (fun _ => none) (fun v => some (.imm v)) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ _ => none) d3 d4 d4 d3 none

/-- Match a loop-invariant `base + constDisp` pointer expression (`disp = 0` for plain outer). -/
@[expose] def sym2ToBaseDisp (s : Sym2) : Option (Arg K i64 × BitVec 64) :=
  let R := Option (Arg K i64 × BitVec 64)
  let d3 : Arg K i64 → BitVec 64 → Option (Arg K i64) → R := fun _ _ _ => none
  let d4 : Arg K i64 → BitVec 64 → Option (Arg K i64) → Arg K i32 → R := fun _ _ _ _ => none
  let asOut (x : Sym2) : Option Nat :=
    Sym2.casesOn x none none none some (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) none
  let asC64 (x : Sym2) : Option (BitVec 64) :=
    Sym2.casesOn x none none none (fun _ => none) (fun _ => none) some (fun _ => none)
      (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
      (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ => none) none
  Sym2.casesOn s none none none (fun idx0 => some (.var idx0, 0#64)) (fun _ => none)
    (fun v => some (.imm v, 0#64)) (fun _ => none)
    (fun a b =>
      Option.casesOn (asOut a)
        (Option.casesOn (asC64 a) none fun c => Option.casesOn (asOut b) none fun i =>
          some (.var i, c))
        fun i => Option.casesOn (asC64 b) none fun c => some (.var i, c))
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) d3 d4 d4 d3 none

/-- Match `iv64` (`ivZext64` if `is32`, `iv` if `!is32`) or `iv64 + off` / `off + iv64`. -/
@[expose] def matchIdxOff (is32 : Bool) (s : Sym2) : Option (Option (Arg K i64)) :=
  let R := Option (Option (Arg K i64))
  let d3 : Arg K i64 → BitVec 64 → Option (Arg K i64) → R := fun _ _ _ => none
  let d4 : Arg K i64 → BitVec 64 → Option (Arg K i64) → Arg K i32 → R := fun _ _ _ _ => none
  let isIv64 (x : Sym2) : Bool :=
    Sym2.casesOn (motive := fun _ => Bool) x (!is32) false is32 (fun _ => false) (fun _ => false)
      (fun _ => false) (fun _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
      (fun _ _ => false) (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false)
      (fun _ _ _ _ => false) (fun _ _ _ => false) false
  Sym2.casesOn (motive := fun _ => R) s (if !is32 then some none else none) none
    (if is32 then some none else none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => none)
    (fun a b =>
      if isIv64 a = true then (sym2ToOuter64 b).map some
      else if isIv64 b = true then (sym2ToOuter64 a).map some
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) d3 d4 d4 d3 none

set_option backward.match.sparseCases true in
/-- Match `(base + disp) + ((iv64 + off?) <<< 2)` in either addition order. -/
@[expose] def matchAddrU32 (is32 : Bool) :
    Sym2 → Option (Arg K i64 × BitVec 64 × Option (Arg K i64))
  | .add64 x y =>
    let check (p idx : Sym2) : Option (Arg K i64 × BitVec 64 × Option (Arg K i64)) :=
      match sym2ToBaseDisp p, idx with
      | some (b, disp), .shlConst64 inner 2 =>
        (matchIdxOff is32 inner).map fun off? => (b, disp, off?)
      | _, _ => none
    match check x y with
    | some r => some r
    | none => check y x
  | _ => none

/-- Match `iv + 1` or `1 + iv` at width `32` (`is32 = true`) or `64` (`is32 = false`). -/
@[expose] def matchInc1Sym2 (is32 : Bool) (s : Sym2) : Bool :=
  let d1 : Nat → Bool := fun _ => false
  let d2 : Sym2 → Sym2 → Bool := fun _ _ => false
  let d3 : Arg K i64 → BitVec 64 → Option (Arg K i64) → Bool := fun _ _ _ => false
  let d4 : Arg K i64 → BitVec 64 → Option (Arg K i64) → Arg K i32 → Bool := fun _ _ _ _ => false
  let on1_32 (v : BitVec 32) (r : Bool) : Bool :=
    Nat.casesOn v.toNat false fun m => Nat.casesOn m r fun _ => false
  let on1_64 (v : BitVec 64) (r : Bool) : Bool :=
    Nat.casesOn v.toNat false fun m => Nat.casesOn m r fun _ => false
  let ifIv (x : Sym2) (r : Bool) : Bool :=
    Sym2.casesOn (motive := fun _ => Bool) x r false false d1 d1 (fun _ => false) (fun _ => false)
      d2 d2 (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) d3 d4 d4 d3 false
  Sym2.casesOn (motive := fun _ => Bool) s false false false d1 d1 (fun _ => false) (fun _ => false)
    (fun a b =>
      Sym2.casesOn (motive := fun _ => Bool) a
        (Sym2.casesOn (motive := fun _ => Bool) b false false false d1 d1
          (fun v => on1_64 v (!is32)) (fun _ => false) d2 d2 (fun _ _ => false)
          (fun _ _ => false) (fun _ _ => false) d3 d4 d4 d3 false)
        false false d1 d1 (fun v => on1_64 v (ifIv b (!is32))) (fun _ => false)
        d2 d2 (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) d3 d4 d4 d3 false)
    (fun a b =>
      Sym2.casesOn (motive := fun _ => Bool) a
        (Sym2.casesOn (motive := fun _ => Bool) b false false false d1 d1 (fun _ => false)
          (fun v => on1_32 v is32) d2 d2 (fun _ _ => false)
          (fun _ _ => false) (fun _ _ => false) d3 d4 d4 d3 false)
        false false d1 d1 (fun _ => false) (fun v => on1_32 v (ifIv b is32))
        d2 d2 (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) d3 d4 d4 d3 false)
    (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) d3 d4 d4 d3 false

set_option backward.match.sparseCases true in
/-- Symbolic evaluator for single-result 2-param loop ops. -/
@[expose] def evalSym2Op1 (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2) {ts : List Ty}
    (op : Op K ts) : Option Sym2 :=
  let d1t : ∀ t, Tup (Arg K) [t] → Option Sym2 := fun _ _ => none
  let d2t : ∀ t, Tup (Arg K) [t, t] → Option Sym2 := fun _ _ => none
  let d1n : ∀ n, Tup (Arg K) [.bits n] → Option Sym2 := fun _ _ => none
  let d2n : ∀ n, Tup (Arg K) [.bits n, .bits n] → Option Sym2 := fun _ _ => none
  let d3n : ∀ n, Tup (Arg K) [.bits n, .bits n, .bits n] → Option Sym2 := fun _ _ => none
  let d2ti : ∀ t, BitVec 8 → Tup (Arg K) [t, t] → Option Sym2 := fun _ _ _ => none
  let dExt : ∀ m (_ : Nat), Tup (Arg K) [.bits m] → Option Sym2 := fun _ _ _ => none
  let dAddc : ∀ n, Tup (Arg K) [.bits n, .bits n, .bool] → Option Sym2 := fun _ _ => none
  OpCode.casesOn (motive := fun s _ _ => Tup (Arg K) s → Option Sym2) op.code
    (fun t args =>
      if h : t = i64 then some (argToSym2 is32 ivIsSecond tAcc env (h ▸ args).1)
      else if h : t = i32 then some (argToSym2 is32 ivIsSecond tAcc env (h ▸ args).1)
      else if h : t = .bool then some (argToSym2 is32 ivIsSecond tAcc env (h ▸ args).1)
      else none)
    (fun t args =>
      if h : t = i64 then
        let (a, b, ()) := h ▸ args
        some (.add64 (argToSym2 is32 ivIsSecond tAcc env a) (argToSym2 is32 ivIsSecond tAcc env b))
      else if h : t = i32 then
        let (a, b, ()) := h ▸ args
        let sa := argToSym2 is32 ivIsSecond tAcc env a
        let sb := argToSym2 is32 ivIsSecond tAcc env b
        let d32 := Sym2.add32 sa sb
        some (Sym2.casesOn (motive := fun _ => Sym2) sa
          d32
          (Sym2.casesOn (motive := fun _ => Sym2) sb d32 d32 d32 (fun _ => d32) (fun _ => d32)
            (fun _ => d32) (fun _ => d32) (fun _ _ => d32) (fun _ _ => d32) (fun _ _ => d32)
            (fun _ _ => d32) (fun _ _ => d32)
            (fun bd dp of? => .accAddLoadedU32 bd dp of?)
            (fun _ _ _ _ => d32) (fun _ _ _ _ => d32) (fun _ _ _ => d32) d32)
          d32 (fun _ => d32) (fun _ => d32) (fun _ => d32) (fun _ => d32) (fun _ _ => d32)
          (fun _ _ => d32) (fun _ _ => d32) (fun _ _ => d32) (fun _ _ => d32)
          (fun bd dp of? => Sym2.casesOn (motive := fun _ => Sym2) sb d32
            (.accAddLoadedU32 bd dp of?) d32 (fun _ => d32) (fun _ => d32) (fun _ => d32)
            (fun _ => d32) (fun _ _ => d32) (fun _ _ => d32) (fun _ _ => d32) (fun _ _ => d32)
            (fun _ _ => d32) (fun _ _ _ => d32) (fun _ _ _ _ => d32) (fun _ _ _ _ => d32)
            (fun _ _ _ => d32) d32)
          (fun _ _ _ _ => d32) (fun _ _ _ _ => d32) (fun _ _ _ => d32) d32)
      else none)
    d2t d2t d1t d2t
    (fun t args =>
      if h : t = .bool then
        let (a, b, ()) := h ▸ args
        let sa := argToSym2 is32 ivIsSecond tAcc env a
        let sb := argToSym2 is32 ivIsSecond tAcc env b
        some (Sym2.casesOn (motive := fun _ => Sym2) sa
          .other
          (Sym2.casesOn (motive := fun _ => Sym2) sb .other .other .other (fun _ => .other)
            (fun _ => .other) (fun _ => .other) (fun _ => .other) (fun _ _ => .other)
            (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other)
            (fun _ _ _ => .other) (fun b d o tgt => .accOrEqU32 b d o tgt)
            (fun _ _ _ _ => .other) (fun _ _ _ => .other) .other)
          .other (fun _ => .other) (fun _ => .other) (fun _ => .other) (fun _ => .other)
          (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other)
          (fun _ _ => .other) (fun _ _ _ => .other)
          (fun b d o tgt => Sym2.casesOn (motive := fun _ => Sym2) sb .other
            (.accOrEqU32 b d o tgt) .other (fun _ => .other) (fun _ => .other) (fun _ => .other)
            (fun _ => .other) (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other)
            (fun _ _ => .other) (fun _ _ => .other) (fun _ _ _ => .other) (fun _ _ _ _ => .other)
            (fun _ _ _ _ => .other) (fun _ _ _ => .other) .other)
          (fun _ _ _ _ => .other) (fun _ _ _ => .other) .other)
      else none)
    d2t d1t (fun _ _ _ => none)
    (fun t args =>
      if h : t = i64 then
        let (a, b, ()) := h ▸ args
        some (Sym2.casesOn (motive := fun _ => Sym2) (argToSym2 is32 ivIsSecond tAcc env b)
          .other .other .other (fun _ => .other) (fun _ => .other)
          (fun v => .shlConst64 (argToSym2 is32 ivIsSecond tAcc env a) (v.toNat % 64))
          (fun _ => .other) (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other)
          (fun _ _ => .other) (fun _ _ => .other) (fun _ _ _ => .other) (fun _ _ _ _ => .other)
          (fun _ _ _ _ => .other) (fun _ _ _ => .other) .other)
      else none)
    d2t d2t d2t d2t d3n d3n d1t d1n d1n d1n d1n d1n
    (fun o t _ _ args =>
      if h : t = i64 then
        if is32 then none
        else
          let (a, b, ()) := h ▸ args
          let sa := argToSym2 false ivIsSecond tAcc env a
          let sb := argToSym2 false ivIsSecond tAcc env b
          some <| (match o, sa, sb with
            | .ult, .iv, _ => (sym2ToOuter64 sb).map (Sym2.cmpU64 true)
            | .ule, .iv, _ => (sym2ToOuter64 sb).map (Sym2.cmpU64 false)
            | .ugt, _, .iv => (sym2ToOuter64 sa).map (Sym2.cmpU64 true)
            | .uge, _, .iv => (sym2ToOuter64 sa).map (Sym2.cmpU64 false)
            | _, _, _ => none).getD .other
      else if h : t = i32 then
        let (a, b, ()) := h ▸ args
        let sa := argToSym2 is32 ivIsSecond tAcc env a
        let sb := argToSym2 is32 ivIsSecond tAcc env b
        some <| (match o, sa, sb with
          | .ult, .iv, _ => if is32 then (sym2ToOuter32 sb).map (Sym2.cmpU32 true) else none
          | .ule, .iv, _ => if is32 then (sym2ToOuter32 sb).map (Sym2.cmpU32 false) else none
          | .ugt, _, .iv => if is32 then (sym2ToOuter32 sa).map (Sym2.cmpU32 true) else none
          | .uge, _, .iv => if is32 then (sym2ToOuter32 sa).map (Sym2.cmpU32 false) else none
          | .eq, .loadedU32 b d o, _ => (sym2ToOuter32 sb).map (Sym2.eqLoadedU32 b d o)
          | .eq, _, .loadedU32 b d o => (sym2ToOuter32 sa).map (Sym2.eqLoadedU32 b d o)
          | _, _, _ => none).getD .other
      else none)
    (fun t args =>
      if h : t = .bool then
        let (c, vt, vf, ()) := h ▸ args
        some (Sym2.casesOn (motive := fun _ => Sym2) (argToSym2 is32 ivIsSecond tAcc env c)
          .other .other .other (fun _ => .other) (fun _ => .other) (fun _ => .other)
          (fun _ => .other) (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other)
          (fun _ _ => .other) (fun _ _ => .other) (fun _ _ _ => .other)
          (fun b d o tgt => Arg.casesOn vt (fun _ => .other) fun bv =>
            Bool.casesOn bv .other
              (Sym2.casesOn (motive := fun _ => Sym2) (argToSym2 is32 ivIsSecond tAcc env vf)
                .other (.accOrEqU32 b d o tgt) .other (fun _ => .other) (fun _ => .other)
                (fun _ => .other) (fun _ => .other) (fun _ _ => .other) (fun _ _ => .other)
                (fun _ _ => .other) (fun _ _ => .other) (fun _ _ => .other) (fun _ _ _ => .other)
                (fun _ _ _ _ => .other) (fun _ _ _ _ => .other) (fun _ _ _ => .other) .other))
          (fun _ _ _ _ => .other) (fun _ _ _ => .other) .other)
      else none)
    (fun _ _ _ _ => none)
    (fun m n args =>
      if hm : m = 32 then
        if n == 64 then
          Sym2.casesOn (motive := fun _ => Option Sym2)
            (argToSym2 is32 ivIsSecond tAcc env (hm ▸ args).1)
            (if is32 then some .ivZext64 else none) none none (fun _ => none) (fun _ => none)
            (fun _ => none) (fun _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
            (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
            (fun _ _ _ _ => none) (fun _ _ _ => none) none
        else none
      else none)
    dExt dExt (fun _ _ => none)
    dAddc dAddc d2n d2n d2n d2n d2n d2n d2n d2n
    d2n d2n (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none)
    (fun _ _ _ => none) d2t d2ti d2ti (fun _ => none)
    (fun _ => none) (fun _ => none) (fun _ _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ => none) (fun _ _ _ _ => none) d2ti (fun _ _ _ => none) d2t
    d2t d2t d2t (fun _ _ => none) d1t d1t d1t (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => none) (fun _ _ => none) d1t
    op.args

/-- Abstractly evaluate `op` to a list of `Sym2` values matching `ts.length`. -/
@[expose] def evalSym2Op (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2) {ts : List Ty}
    (op : Op K ts) : List Sym2 :=
  let fb := ts.map fun _ => .other
  List.casesOn ts fb fun _ rest =>
    List.casesOn rest (Option.casesOn (evalSym2Op1 is32 ivIsSecond tAcc env op) fb fun s => [s])
      fun _ _ => fb

/-! ## 3. Specialized `4×` `u32` Membership-Scan Unroller (`unrollScan4Single`) -/

/-- Specification of a matched 2-param `u32` membership-scan loop
`known' = known || (arr[j] == target); j' = j + 1`. -/
structure Scan4Spec where
  isLt : Bool
  bound : Arg K i32
  baseArg : Arg K i64
  baseDisp : BitVec 64
  off? : Option (Arg K i64)
  target : Arg K i32

set_option backward.match.sparseCases true in
/-- Match the true arm of a pure `u32` membership scan
(`load i32 [arr[j]]`, `eq`, `or`, `jump 0`). -/
@[expose] def matchScan4Tail (ivIsSecond : Bool) (env : Array Sym2) (hasLoad : Bool)
    (isLt : Bool) (bound : Arg K i32) {rs : List Ty} (tf : TFlat rs) : Option Scan4Spec :=
  TFlat.casesOn (motive_1 := fun _ => Option Scan4Spec) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchScan4Tail ivIsSecond (env ++ (evalSym2Op true ivIsSecond .bool env op).toArray)
          hasLoad isLt bound k
      else none)
    (fun _ _ => none) (fun _ _ => none)
    (fun t a k =>
      if hasLoad || t != i32 then none
      else Option.casesOn (matchAddrU32 true (argToSym2 true ivIsSecond .bool env a)) none fun p =>
        matchScan4Tail ivIsSecond (env.push (.loadedU32 p.1 p.2.1 p.2.2)) true isLt bound k)
    (fun _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun {ts} j args =>
      Nat.casesOn j
        (if h : ts = pairSig 32 .bool ivIsSecond then
          let args' := h ▸ args
          let ivA := getPairIv 32 .bool ivIsSecond args'
          let accA : Arg K .bool :=
            Bool.casesOn (motive := fun b => Tup (Arg K) (pairSig 32 .bool b) → Arg K .bool)
              ivIsSecond (fun xs => xs.2.1) (fun xs => xs.1) args'
          if matchInc1Sym2 true (argToSym2 true ivIsSecond .bool env ivA) then
            match argToSym2 true ivIsSecond .bool env accA with
            | .accOrEqU32 baseArg baseDisp off? target =>
              some { isLt, bound, baseArg, baseDisp, off?, target }
            | _ => none
          else none
        else none)
        (fun _ => none))
    (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

set_option backward.match.sparseCases true in
/-- Match a 2-param `[bool, i32]` / `[i32, bool]` `u32` membership-scan loop body. -/
@[expose] def matchScan4Body (ivIsSecond : Bool) (env : Array Sym2) {rs : List Ty}
    (tf : TFlat rs) : Option Scan4Spec :=
  TFlat.casesOn (motive_1 := fun _ => Option Scan4Spec) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchScan4Body ivIsSecond (env ++ (evalSym2Op true ivIsSecond .bool env op).toArray) k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t _ =>
      match argToSym2 true ivIsSecond .bool env c with
      | .cmpU32 isLt bnd => matchScan4Tail ivIsSecond env false isLt bnd t
      | _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Build the `4×` membership-scan wide loop body + bottom-tested scalar tail + shared exit,
hoisting `basePtr = baseArg + baseDisp` and `limit = bound - 4` outside the wide loop, loading
`4` contiguous `u32` elements (`2 × ldp w`), and chaining `4` short-circuit `eq` checks
(`cmp + 3 × ccmp + b.eq`) into a 0-arg `hit` block. -/
@[expose] def mkScan4Wrapper {rs : List Ty} (ivIsSecond : Bool)
    (initArgs : Tup (Arg K) (pairSig 32 .bool ivIsSecond))
    (sp : Scan4Spec) (body : TFlat rs) : TFlat rs :=
  let hM32 : (Ty.bits 32).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if sp.isLt then .ult else .ule
  let initIv := getPairIv 32 .bool ivIsSecond initArgs
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let accIdx0 := pairAccIdx 0 ivIsSecond
  let emitCore (d2 : Nat) : TFlat rs :=
    -- At depth d2: ptr0 is at .var 0, GOuter shifted by d2 + 7.
    let d3 := d2 + 7
    let tgt := tArgShift (d3 + 7) sp.target
    let hitBlk : TFlat rs :=
      if sp.isLt then
        .jump (ts := pairSig 32 .bool ivIsSecond) 3
          (mkPairTup 32 .bool ivIsSecond (tArgShift (d3 + 7) sp.bound) (.imm true))
      else
        .let_ (op2 (.add i32) (.var (d3 + ivIdx0)) (.imm 4#32))
          (.jump (ts := pairSig 32 .bool ivIsSecond) 1
            (mkPairTup 32 .bool ivIsSecond (.var 0) (.imm true)))
    let miss : TFlat rs :=
      .let_ (op2 (.add i32) (.var (d3 + 4 + ivIdx0)) (.imm 4#32))
        (.jump (ts := pairSig 32 .bool ivIsSecond) 1
          (mkPairTup 32 .bool ivIsSecond (.var 0) (.var (d3 + 5 + accIdx0))))
    let cmpChain : TFlat rs :=
      .let_ (op2 (.eq i32) (.var 6) tgt)
        (.jnz (.var 0) (.jump (ts := []) 0 ())
          (.let_ (op2 (.eq i32) (.var 5) (tArgShift 1 tgt))
            (.jnz (.var 0) (.jump (ts := []) 0 ())
              (.let_ (op2 (.eq i32) (.var 4) (tArgShift 2 tgt))
                (.jnz (.var 0) (.jump (ts := []) 0 ())
                  (.let_ (op2 (.eq i32) (.var 3) (tArgShift 3 tgt))
                    (.jnz (.var 0) (.jump (ts := []) 0 ()) miss)))))))
    .load i32 (.var 0)
      (.let_ (op2 (.add i64) (.var 1) (.imm 4#64))
        (.load i32 (.var 0)
          (.let_ (op2 (.add i64) (.var 3) (.imm 8#64))
            (.load i32 (.var 0)
              (.let_ (op2 (.add i64) (.var 5) (.imm 12#64))
                (.load i32 (.var 0)
                  (.group (sig := [[]]) (.cons hitBlk .nil) cmpChain)))))))
  let withIdx (d1 : Nat) : TFlat rs :=
    -- At depth d1: idx64 is at .var 0, basePtr is at .var (d1 + 2).
    .let_ (op2 (.shl i64) (.var 0) (.imm 2#64))
      (.let_ (op2 (.add i64) (.var (d1 + 3)) (.var 0))
        (emitCore (d1 + 2)))
  let wideBody : TFlat rs :=
    -- At depth 1: iv is at .var (ivIdx0 + 1), GOuter shifted by 8.
    .let_ (op1 (.zext 32 64) (.var (ivIdx0 + 1)))
      (Option.casesOn sp.off? (withIdx 2) fun off =>
        .let_ (op2 (.add i64) (.var 0) (tArgShift 9 off))
          (withIdx 3))
  let wb : TFlat rs :=
    -- At wb entry (depth 0): params at 0,1; basePtr at 2; limit at 3; GOuter shifted by 7.
    .let_ (op2 (.cmp .ule i32 .bool hM32) (.var ivIdx0) (.var 3))
      (.jnz (.var 0) wideBody
        (.let_ (op2 (.cmp cmpOp i32 .bool hM32) (.var (ivIdx0 + 1)) (tArgShift 8 sp.bound))
          (.jnz (.var 0)
            (.jump (ts := pairSig 32 .bool ivIsSecond) 1
              (mkPairTup 32 .bool ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2))))
            (.jump (ts := pairSig 32 .bool ivIsSecond) 2
              (mkPairTup 32 .bool ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2)))))))
  let innerK : TFlat rs :=
    .let_ (op2 (.cmp cmpOp i32 .bool hM32) initIv sp.bound)
      (.jnz (.var 0)
        (.let_ (op2 (.sub i32) (tArgShift 1 sp.bound) (tArgShift 1 initIv))
          (.let_ (op2 (.cmp .uge i32 .bool hM32) (.var 0) (.imm 4#32))
            (.jnz (.var 0)
              (.let_ (op2 (.sub i32) (tArgShift 3 sp.bound) (.imm 4#32))
                (.let_ (op2 (.add i64) (tArgShift 4 sp.baseArg) (.imm sp.baseDisp))
                  (.group (sig := [pairSig 32 .bool ivIsSecond]) (.cons wb .nil)
                    (.jump (ts := pairSig 32 .bool ivIsSecond) 0 (shiftTupAbove 0 5 initArgs)))))
              (.jump (ts := pairSig 32 .bool ivIsSecond) 0 (shiftTupAbove 0 3 initArgs)))))
        (.jump (ts := pairSig 32 .bool ivIsSecond) 1 (shiftTupAbove 0 1 initArgs)))
  mkDoWhileTail2 32 .bool ivIsSecond sp.isLt sp.bound body innerK

set_option backward.match.sparseCases true in
/-- Attempt `4×` membership-scan unrolling on a 2-param `[bool, i32]` or `[i32, bool]` loop. -/
@[expose] def unrollScan4Single (unrollN : Nat) (flsJumps0 : Nat) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if unrollN < 4 || unrollN > 64 || flsJumps0 > 0 then none
  else
    match ts0, k with
    | [.bool, .bits 32], .jump (ts := [.bool, .bits 32]) 0 initArgs =>
      match matchScan4Body true #[] body with
      | some sp => some (mkScan4Wrapper true initArgs sp body)
      | none => none
    | [.bits 32, .bool], .jump (ts := [.bits 32, .bool]) 0 initArgs =>
      match matchScan4Body false #[] body with
      | some sp => some (mkScan4Wrapper false initArgs sp body)
      | none => none
    | _, _ => none

/-! ## 3B. Specialized `4×` `u32` Exclusive Prefix-Sum Unroller (`unrollPrefixSum4Single`) -/

/-- Specification of a matched 2-param `[i64, i32]` / `[i32, i64]` `u32` exclusive prefix-sum loop
`c = arr[b]; arr[b] = pos; pos = pos + c; b = b + 1`. -/
structure PrefixSum4Spec where
  isLt : Bool
  bound : Arg K i64
  baseArg : Arg K i64
  baseDisp : BitVec 64
  off? : Option (Arg K i64)

/-- Match the true arm of a `u32` exclusive prefix-sum loop (`load i32 [addr]`, `store i32 acc ->
[addr]`, `acc' = acc + loaded`, `iv' = iv + 1`). -/
@[expose] def matchPrefixSum4Tail (ivIsSecond : Bool) (env : Array Sym2)
    (loadedAddr? : Option (Arg K i64 × BitVec 64 × Option (Arg K i64))) (hasStored : Bool)
    (isLt : Bool) (bound : Arg K i64) {rs : List Ty} (tf : TFlat rs) : Option PrefixSum4Spec :=
  TFlat.casesOn (motive_1 := fun _ => Option PrefixSum4Spec) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchPrefixSum4Tail ivIsSecond (env ++ (evalSym2Op false ivIsSecond i32 env op).toArray)
          loadedAddr? hasStored isLt bound k
      else none)
    (fun _ _ => none) (fun _ _ => none)
    (fun t a k =>
      if loadedAddr?.isSome || hasStored || t != i32 then none
      else Option.casesOn (matchAddrU32 false (argToSym2 false ivIsSecond i32 env a)) none fun p =>
        matchPrefixSum4Tail ivIsSecond (env.push (.loadedU32 p.1 p.2.1 p.2.2))
          (some p) false isLt bound k)
    (fun {t} v a k =>
      if hasStored || t != i32 then none
      else Option.casesOn loadedAddr? none fun lAddr =>
        Sym2.casesOn (argToSym2 false ivIsSecond i32 env v)
          none
          (Option.casesOn
            (matchAddrU32 false (argToSym2 false ivIsSecond i32 env a)) none fun sAddr =>
            if sAddr == lAddr then matchPrefixSum4Tail ivIsSecond env (some lAddr) true isLt bound k
            else none)
          none (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
          (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
          (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
          (fun _ _ _ => none) none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none) (fun _ _ _ => none)
    (fun {ts} j args =>
      Nat.casesOn j
        (if !hasStored then none
         else if h : ts = pairSig 64 i32 ivIsSecond then
           let args' := h ▸ args
           let ivA := getPairIv 64 i32 ivIsSecond args'
           let accA : Arg K i32 :=
             Bool.casesOn (motive := fun b => Tup (Arg K) (pairSig 64 i32 b) → Arg K i32)
               ivIsSecond (fun xs => xs.2.1) (fun xs => xs.1) args'
           if matchInc1Sym2 false (argToSym2 false ivIsSecond i32 env ivA) then
             Option.casesOn loadedAddr? none fun l0 =>
               Sym2.casesOn (argToSym2 false ivIsSecond i32 env accA)
                 none none none (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
                 (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
                 (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
                 (fun b1 d1 o1 =>
                   if l0 == (b1, d1, o1) then
                     some { isLt, bound, baseArg := l0.1, baseDisp := l0.2.1, off? := l0.2.2 }
                   else none)
                 none
           else none
         else none)
        (fun _ => none))
    (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

set_option backward.match.sparseCases true in
/-- Match a 2-param `[i64, i32]` / `[i32, i64]` `u32` exclusive prefix-sum loop body. -/
@[expose] def matchPrefixSum4Body (ivIsSecond : Bool) (env : Array Sym2) {rs : List Ty}
    (tf : TFlat rs) : Option PrefixSum4Spec :=
  TFlat.casesOn (motive_1 := fun _ => Option PrefixSum4Spec) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchPrefixSum4Body ivIsSecond (env ++ (evalSym2Op false ivIsSecond i32 env op).toArray) k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t _ =>
      match argToSym2 false ivIsSecond i32 env c with
      | .cmpU64 isLt bnd => matchPrefixSum4Tail ivIsSecond env none false isLt bnd t
      | _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Build `4×`-unrolled `u32` exclusive prefix-sum wide loop (`4 × load i32` -> `4 × add i32` ->
`4 × store i32`, fusing into `2 × ldp w` + `2 × stp w` on Arm64) + bottom-tested scalar tail. -/
@[expose] def mkPrefixSum4Wrapper {rs : List Ty} (ivIsSecond : Bool)
    (initArgs : Tup (Arg K) (pairSig 64 i32 ivIsSecond))
    (sp : PrefixSum4Spec) (body : TFlat rs) : TFlat rs :=
  let hM64 : (Ty.bits 64).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if sp.isLt then .ult else .ule
  let initIv := getPairIv 64 i32 ivIsSecond initArgs
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let accIdx0 := pairAccIdx 0 ivIsSecond
  let emitCore (d2 : Nat) : TFlat rs :=
    -- At depth d2: ptr0 at .var 0, iv at (d2 + ivIdx0), acc at (d2 + accIdx0).
    .load i32 (.var 0)
      (.let_ (op2 (.add i64) (.var 1) (.imm 4#64))
        (.load i32 (.var 0)
          (.let_ (op2 (.add i64) (.var 3) (.imm 8#64))
            (.load i32 (.var 0)
              (.let_ (op2 (.add i64) (.var 5) (.imm 12#64))
                (.load i32 (.var 0)
                  (.let_ (op2 (.add i32) (.var (d2 + 7 + accIdx0)) (.var 6))
                    (.let_ (op2 (.add i32) (.var 0) (.var 5))
                      (.let_ (op2 (.add i32) (.var 0) (.var 4))
                        (.let_ (op2 (.add i32) (.var 0) (.var 3))
                          (.store (t := i32) (.var (d2 + 11 + accIdx0)) (.var 11)
                            (.store (t := i32) (.var 3) (.var 9)
                              (.store (t := i32) (.var 2) (.var 7)
                                (.store (t := i32) (.var 1) (.var 5)
                                  (.let_ (op2 (.add i64) (.var (d2 + 11 + ivIdx0)) (.imm 4#64))
                                    (.jump (ts := pairSig 64 i32 ivIsSecond) 0
                                      (mkPairTup 64 i32 ivIsSecond
                                        (.var 0) (.var 1))))))))))))))))))
  let withIdx (d1 : Nat) (idxVar : Arg K i64) : TFlat rs :=
    .let_ (op2 (.shl i64) idxVar (.imm 2#64))
      (.let_ (op2 (.add i64) (.var (d1 + 3)) (.var 0))
        (emitCore (d1 + 2)))
  let wideBody : TFlat rs :=
    Option.casesOn sp.off? (withIdx 1 (.var (ivIdx0 + 1))) fun off =>
      .let_ (op2 (.add i64) (.var (ivIdx0 + 1)) (tArgShift 8 off))
        (withIdx 2 (.var 0))
  let wb : TFlat rs :=
    .let_ (op2 (.cmp .ule i64 .bool hM64) (.var ivIdx0) (.var 3))
      (.jnz (.var 0) wideBody
        (.let_ (op2 (.cmp cmpOp i64 .bool hM64) (.var (ivIdx0 + 1)) (tArgShift 8 sp.bound))
          (.jnz (.var 0)
            (.jump (ts := pairSig 64 i32 ivIsSecond) 1
              (mkPairTup 64 i32 ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2))))
            (.jump (ts := pairSig 64 i32 ivIsSecond) 2
              (mkPairTup 64 i32 ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2)))))))
  let innerK : TFlat rs :=
    .let_ (op2 (.cmp cmpOp i64 .bool hM64) initIv sp.bound)
      (.jnz (.var 0)
        (.let_ (op2 (.sub i64) (tArgShift 1 sp.bound) (tArgShift 1 initIv))
          (.let_ (op2 (.cmp .uge i64 .bool hM64) (.var 0) (.imm 4#64))
            (.jnz (.var 0)
              (.let_ (op2 (.sub i64) (tArgShift 3 sp.bound) (.imm 4#64))
                (.let_ (op2 (.add i64) (tArgShift 4 sp.baseArg) (.imm sp.baseDisp))
                  (.group (sig := [pairSig 64 i32 ivIsSecond]) (.cons wb .nil)
                    (.jump (ts := pairSig 64 i32 ivIsSecond) 0 (shiftTupAbove 0 5 initArgs)))))
              (.jump (ts := pairSig 64 i32 ivIsSecond) 0 (shiftTupAbove 0 3 initArgs)))))
        (.jump (ts := pairSig 64 i32 ivIsSecond) 1 (shiftTupAbove 0 1 initArgs)))
  mkDoWhileTail2 64 i32 ivIsSecond sp.isLt sp.bound body innerK

set_option backward.match.sparseCases true in
/-- Attempt `4×` exclusive prefix-sum unrolling on a 2-param `[i64, i32]` or `[i32, i64]` loop. -/
@[expose] def unrollPrefixSum4Single (unrollN : Nat) (flsJumps0 : Nat) {rs : List Ty}
    (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if unrollN < 4 || unrollN > 64 || flsJumps0 > 0 then none
  else
    match ts0, k with
    | [.bits 64, .bits 32], .jump (ts := [.bits 64, .bits 32]) 0 initArgs =>
      match matchPrefixSum4Body false #[] body with
      | some sp => some (mkPrefixSum4Wrapper false initArgs sp body)
      | none => none
    | [.bits 32, .bits 64], .jump (ts := [.bits 32, .bits 64]) 0 initArgs =>
      match matchPrefixSum4Body true #[] body with
      | some sp => some (mkPrefixSum4Wrapper true initArgs sp body)
      | none => none
    | _, _ => none

/-! ## 4. General 2-Param Order-Preserving `4×` Counted Loop Unrolling (`unrollCounted2Single`) -/

set_option genCtorIdx true in
/-- Recognized loop bound for a 2-param counted loop. -/
inductive Bound2
  | b32 (isLt : Bool) (bnd : Arg K i32)
  | b64 (isLt : Bool) (bnd : Arg K i64)

/-- Verify straight-line true arm of a 2-param counted loop: total-pure `.let_`s, loads, stores,
ending in a single `jump 0 (next0, next1)` stepping the IV by `+1`. -/
@[expose] def checkTrueArm2 (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {rs : List Ty} (tf : TFlat rs) : Bool :=
  TFlat.casesOn (motive_1 := fun _ => Bool) tf
    (fun op k =>
      isTotalPureOp op.code &&
        checkTrueArm2 is32 ivIsSecond tAcc
          (env ++ (evalSym2Op is32 ivIsSecond tAcc env op).toArray) k)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ k => checkTrueArm2 is32 ivIsSecond tAcc (env.push .other) k)
    (fun _ _ k => checkTrueArm2 is32 ivIsSecond tAcc env k)
    (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ => false)
    (fun {ts} j args =>
      if j == 0 then
        let w := if is32 then 32 else 64
        if h : ts = pairSig w tAcc ivIsSecond then
          let ivA := getPairIv w tAcc ivIsSecond (h ▸ args)
          matchInc1Sym2 is32 (argToSym2 is32 ivIsSecond tAcc env ivA)
        else false
      else false)
    (fun _ => false) (fun _ _ _ => false) false (fun _ _ => false)
termination_by structural tf

/-- Match a 2-param counted loop body (`header + jnz cond trueArm falseArm`). -/
@[expose] def matchCountedBody2 (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {rs : List Ty} (tf : TFlat rs) : Option Bound2 :=
  TFlat.casesOn (motive_1 := fun _ => Option Bound2) tf
    (fun op k =>
      if isTotalPureOp op.code then
        matchCountedBody2 is32 ivIsSecond tAcc
          (env ++ (evalSym2Op is32 ivIsSecond tAcc env op).toArray) k
      else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
    (fun _ _ _ _ _ => none)
    (fun c t _ =>
      if checkTrueArm2 is32 ivIsSecond tAcc env t then
        Sym2.casesOn (argToSym2 is32 ivIsSecond tAcc env c)
          none none none (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
          (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
          (fun isLt bnd => if is32 then some (.b32 isLt bnd) else none)
          (fun isLt bnd => if !is32 then some (.b64 isLt bnd) else none)
          (fun _ _ _ => none) (fun _ _ _ _ => none) (fun _ _ _ _ => none)
          (fun _ _ _ => none) none
      else none)
    (fun _ _ => none) (fun _ => none) (fun _ _ _ => none) none (fun _ _ => none)
termination_by structural tf

/-- Build `u×`-unrolled 2-param loop body + bottom-tested scalar tail + shared exit. -/
@[expose] def mkUnrollWrapper2 {rs : List Ty} (w : Nat) (tAcc : Ty) (ivIsSecond isLt : Bool)
    (initArgs : Tup (Arg K) (pairSig w tAcc ivIsSecond)) (bound : Arg K (.bits w))
    (body : TFlat rs) (u : Nat) : TFlat rs :=
  let hMw : (Ty.bits w).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if isLt then .ult else .ule
  let t0 := if ivIsSecond then tAcc else .bits w
  let t1 := if ivIsSecond then .bits w else tAcc
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let initIv := getPairIv w tAcc ivIsSecond initArgs
  let stepBody := stripJnzTrue body
  let chain : TFlat rs :=
    .let_ (op1 (.copy t0) (.var 2))
      (.let_ (op1 (.copy t1) (.var 2))
        (shiftTFlat 2 7 (mkUnrollChain2 stepBody t0 t1 u)))
  let wb : TFlat rs :=
    -- At wb entry (depth 0): params (p0, p1) at (1, 0), limit at 2, GOuter shifted by 6.
    .let_ (op2 (.cmp .ule (.bits w) .bool hMw) (.var ivIdx0) (.var 2))
      (.jnz (.var 0) chain
        (.let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) (.var (ivIdx0 + 1)) (tArgShift 7 bound))
          (.jnz (.var 0)
            (.jump (ts := [t0, t1]) 1 (.var 3, .var 2, ()))
            (.jump (ts := [t0, t1]) 2 (.var 3, .var 2, ())))))
  let innerK : TFlat rs :=
    .let_ (op2 (.cmp cmpOp (.bits w) .bool hMw) initIv bound)
      (.jnz (.var 0)
        (.let_ (op2 (.sub (.bits w)) (tArgShift 1 bound) (tArgShift 1 initIv))
          (.let_ (op2 (.cmp .uge (.bits w) .bool hMw) (.var 0) (.imm (BitVec.ofNat w u)))
            (.jnz (.var 0)
              (.let_ (op2 (.sub (.bits w)) (tArgShift 3 bound) (.imm (BitVec.ofNat w u)))
                (.group (sig := [pairSig w tAcc ivIsSecond]) (.cons wb .nil)
                  (.jump (ts := pairSig w tAcc ivIsSecond) 0 (shiftTupAbove 0 4 initArgs))))
              (.jump (ts := pairSig w tAcc ivIsSecond) 0 (shiftTupAbove 0 3 initArgs)))))
        (.jump (ts := pairSig w tAcc ivIsSecond) 1 (shiftTupAbove 0 1 initArgs)))
  mkDoWhileTail2 w tAcc ivIsSecond isLt bound body innerK

set_option backward.match.sparseCases true in
/-- Try matching either param 0 or param 1 as the counted IV of a 2-param loop `[t0, t1]`. -/
@[expose] def tryUnroll2Arms {rs : List Ty} (t0 t1 : Ty)
    (initArgs : Tup (Arg K) [t0, t1]) (body : TFlat rs) (u : Nat) : Option (TFlat rs) :=
  let arm0 : Option (TFlat rs) :=
    match t0, initArgs with
    | .bits 32, args =>
      match matchCountedBody2 true false t1 #[] body with
      | some (.b32 isLt bnd) => some (mkUnrollWrapper2 32 t1 false isLt args bnd body u)
      | _ => none
    | .bits 64, args =>
      match matchCountedBody2 false false t1 #[] body with
      | some (.b64 isLt bnd) => some (mkUnrollWrapper2 64 t1 false isLt args bnd body u)
      | _ => none
    | _, _ => none
  match arm0 with
  | some g => some g
  | none =>
    match t1, initArgs with
    | .bits 32, args =>
      match matchCountedBody2 true true t0 #[] body with
      | some (.b32 isLt bnd) => some (mkUnrollWrapper2 32 t0 true isLt args bnd body u)
      | _ => none
    | .bits 64, args =>
      match matchCountedBody2 false true t0 #[] body with
      | some (.b64 isLt bnd) => some (mkUnrollWrapper2 64 t0 true isLt args bnd body u)
      | _ => none
    | _, _ => none

/-- True iff `[t0, t1]` is an eligible 2-param loop signature (`!hasSt`: any scalar pair;
`hasSt`: mixed `[i64, i32]` / `[i32, i64]` prefix-sum shape, disjoint from `CopyWiden`). -/
@[expose] def isEligibleSig2 (hasSt : Bool) (t0 t1 : Ty) : Bool :=
  if hasSt then
    (t0 == i64 && t1 == i32) || (t0 == i32 && t1 == i64)
  else
    let isScalar (t : Ty) : Bool := t == .bool || t == i32 || t == i64
    isScalar t0 && isScalar t1

set_option backward.match.sparseCases true in
/-- Attempt 2-param counted loop `4×` unrolling (first specialized `u32` membership scan, then
general order-preserving `4×` unrolling for read-only reductions and `[i64, i32]` prefix sums). -/
@[expose] def unrollCounted2Single (unrollN sz loops jnz flsJ0 : Nat)
    (hasSt hasInd : Bool) {rs : List Ty} (ts0 : List Ty) (body k : TFlat rs) : Option (TFlat rs) :=
  if unrollN < 2 || unrollN > 64 || loops > 0 || jnz > 0 || flsJ0 > 0 ||
      (hasSt && hasInd) || sz > 16 then none
  else
    let spec? :=
      if !hasSt then unrollScan4Single unrollN flsJ0 ts0 body k
      else unrollPrefixSum4Single unrollN flsJ0 ts0 body k
    match spec? with
    | some g => some g
    | none =>
      let u := min unrollN 4
      if u < 2 then none
      else
        match ts0, k with
        | [t0, t1], .jump (ts := [t0', t1']) 0 initArgs =>
          if h : t0' = t0 ∧ t1' = t1 then
            if isEligibleSig2 hasSt t0 t1 then
              have hEq : [t0', t1'] = [t0, t1] := by rw [h.1, h.2]
              tryUnroll2Arms t0 t1 (hEq ▸ initArgs) body u
            else none
          else none
        | _, _ => none

end ZeroPeelUnroll2

end LeanQbe.T
