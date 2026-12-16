/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Live

/-!
# Symbolic Block AST & Normalizers (`LeanQbe.T.FastInterp.RB64.BlockOptSym`)

M1-clean, A7-clean (`0` `FastInterp.Instr`/`CallBank` imports, `0` proof imports) symbolic AST,
equality, canonical algebraic normalizers (`mkAdd`, `mkShlI`, `mkAndI`, `storeValNorm`,
`mkCondOfNonZero`), and live-slot predicates consumed by `RB64.BlockOptCheck`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

@[expose] public section

/-! ## 1. Symbolic Expression, Event, and Branch Condition ASTs -/

/-- Non-fusable unary pure operations recorded as O(1) `SymEvent.pure1` events. -/
inductive UnOpTag where
  | ori (imm : UInt64)
  | xori (imm : UInt64)
  | sraiw (amt : UInt8)
  | srli (amt : UInt8)
  | srai (amt : UInt8)
  | rori (amt : UInt8)
  | neg
  | not
  | sextb
  | sexth
  | sextw
  | clz
  | ctz
  | cpop
  | rev8
  | muli (imm : UInt64)
  | mulizw (imm : UInt64)
  | subi (imm : UInt64)
  | subizw (imm : UInt64)
  | negzw
  | clzw (sh : UInt8)
  | ctzw (n : UInt8)
  | bswapw (sh : UInt8)

/-- O(n) structural equality on `UnOpTag` (avoids quadratic `deriving DecidableEq` bloat). -/
def UnOpTag.beq (x y : UnOpTag) : Bool :=
  match x with
  | .ori a => match y with | .ori b => a == b | _ => false
  | .xori a => match y with | .xori b => a == b | _ => false
  | .sraiw a => match y with | .sraiw b => a == b | _ => false
  | .srli a => match y with | .srli b => a == b | _ => false
  | .srai a => match y with | .srai b => a == b | _ => false
  | .rori a => match y with | .rori b => a == b | _ => false
  | .neg => match y with | .neg => true | _ => false
  | .not => match y with | .not => true | _ => false
  | .sextb => match y with | .sextb => true | _ => false
  | .sexth => match y with | .sexth => true | _ => false
  | .sextw => match y with | .sextw => true | _ => false
  | .clz => match y with | .clz => true | _ => false
  | .ctz => match y with | .ctz => true | _ => false
  | .cpop => match y with | .cpop => true | _ => false
  | .rev8 => match y with | .rev8 => true | _ => false
  | .muli a => match y with | .muli b => a == b | _ => false
  | .mulizw a => match y with | .mulizw b => a == b | _ => false
  | .subi a => match y with | .subi b => a == b | _ => false
  | .subizw a => match y with | .subizw b => a == b | _ => false
  | .negzw => match y with | .negzw => true | _ => false
  | .clzw a => match y with | .clzw b => a == b | _ => false
  | .ctzw a => match y with | .ctzw b => a == b | _ => false
  | .bswapw a => match y with | .bswapw b => a == b | _ => false

instance : BEq UnOpTag := ⟨UnOpTag.beq⟩

/-- Non-fusable binary pure operations recorded as O(1) `SymEvent.pure2` events. -/
inductive BinOpTag where
  | sub | and | or | xor | sll | srl | sra | mul | rol | ror
  | subzw | mulzw | sllzw | srazw | srlzw
  | udivz | sdivz (w : Width)

/-- O(n) structural equality on `BinOpTag` (avoids quadratic `deriving DecidableEq` bloat). -/
def BinOpTag.beq (x y : BinOpTag) : Bool :=
  match x with
  | .sub => match y with | .sub => true | _ => false
  | .and => match y with | .and => true | _ => false
  | .or => match y with | .or => true | _ => false
  | .xor => match y with | .xor => true | _ => false
  | .sll => match y with | .sll => true | _ => false
  | .srl => match y with | .srl => true | _ => false
  | .sra => match y with | .sra => true | _ => false
  | .mul => match y with | .mul => true | _ => false
  | .rol => match y with | .rol => true | _ => false
  | .ror => match y with | .ror => true | _ => false
  | .subzw => match y with | .subzw => true | _ => false
  | .mulzw => match y with | .mulzw => true | _ => false
  | .sllzw => match y with | .sllzw => true | _ => false
  | .srazw => match y with | .srazw => true | _ => false
  | .srlzw => match y with | .srlzw => true | _ => false
  | .udivz => match y with | .udivz => true | _ => false
  | .sdivz w1 => match y with | .sdivz w2 => w1 == w2 | _ => false

instance : BEq BinOpTag := ⟨BinOpTag.beq⟩

/-- Eliminable 32-bit unary pure operations kept in `SymVal` (`isElimPure` can drop if dead). -/
inductive ElimUnTag where
  | addizw (imm : UInt64)
  | sllizw (amt : UInt8)
  deriving DecidableEq

/-- Trapping division/remainder operation tag recorded in `SymEvent.div`. -/
inductive DivKind where
  | udiv | urem | sdiv (w : Width) | srem (w : Width)
  deriving DecidableEq

/-- Symbolic 64-bit value expression over initial block slots, constants, and O(1) event handles. -/
inductive SymVal where
  | slot (s : Slot)
  | imm (v : UInt64)
  | sp
  | loadRes (id : Nat) (bytes : Nat)
  | divRes (id : Nat)
  | pureRes (id : Nat) (bytes : Nat)
  | add (terms : List (SymVal × UInt64)) (off : UInt64)
  | shlI (a : SymVal) (amt : UInt8)
  | andI (a : SymVal) (imm : UInt64)
  | cmp (o : CmpCode) (w : Width) (a b : SymVal)
  | elim1 (tag : ElimUnTag) (a : SymVal)
  | elim2 (a b : SymVal) -- `addzw` (eliminable if dead)

instance : Inhabited SymVal := ⟨.imm 0⟩

mutual
/-- Exposed structural equality on `SymVal` (nested match avoids `O(n^2)` wildcard splitters). -/
def SymVal.beq (x y : SymVal) : Bool :=
  match x with
  | .slot a => match y with | .slot b => a == b | _ => false
  | .imm a => match y with | .imm b => a == b | _ => false
  | .sp => match y with | .sp => true | _ => false
  | .loadRes i1 b1 => match y with | .loadRes i2 b2 => i1 == i2 && b1 == b2 | _ => false
  | .divRes i1 => match y with | .divRes i2 => i1 == i2 | _ => false
  | .pureRes i1 b1 => match y with | .pureRes i2 b2 => i1 == i2 && b1 == b2 | _ => false
  | .add ts1 o1 => match y with | .add ts2 o2 => SymVal.beqTerms ts1 ts2 && o1 == o2 | _ => false
  | .shlI a1 s1 => match y with | .shlI a2 s2 => SymVal.beq a1 a2 && s1 == s2 | _ => false
  | .andI a1 m1 => match y with | .andI a2 m2 => SymVal.beq a1 a2 && m1 == m2 | _ => false
  | .cmp o1 w1 a1 b1 =>
    match y with
    | .cmp o2 w2 a2 b2 => o1 == o2 && w1 == w2 && SymVal.beq a1 a2 && SymVal.beq b1 b2
    | _ => false
  | .elim1 t1 a1 => match y with | .elim1 t2 a2 => t1 == t2 && SymVal.beq a1 a2 | _ => false
  | .elim2 a1 b1 =>
    match y with | .elim2 a2 b2 => SymVal.beq a1 a2 && SymVal.beq b1 b2 | _ => false

/-- Exposed structural equality on weighted term lists. -/
def SymVal.beqTerms (xs ys : List (SymVal × UInt64)) : Bool :=
  match xs with
  | [] => match ys with | [] => true | _ => false
  | (a, c) :: xs' =>
    match ys with
    | (b, d) :: ys' => SymVal.beq a b && c == d && SymVal.beqTerms xs' ys'
    | _ => false
end

instance : BEq SymVal := ⟨SymVal.beq⟩

/-- Side-effecting or non-fusable pure event executed in exact order during a basic block. -/
inductive SymEvent where
  | load (bytes : Nat) (addr : SymVal)
  | store (bytes : Nat) (addr : SymVal) (val : SymVal)
  | div (kind : DivKind) (a b : SymVal)
  | pure1 (tag : UnOpTag) (a : SymVal)
  | pure2 (tag : BinOpTag) (a b : SymVal)
  | select (c a b : SymVal)
  | umulw (a b : SymVal)
  | addc (a b c : SymVal)
  | subb (a b c : SymVal)
  | roAddr (off : UInt32)

/-- Exposed structural equality on `SymEvent` (nested match avoids `O(n^2)` splitters). -/
def SymEvent.beq (x y : SymEvent) : Bool :=
  match x with
  | .load b1 a1 => match y with | .load b2 a2 => b1 == b2 && SymVal.beq a1 a2 | _ => false
  | .store b1 a1 v1 =>
    match y with
    | .store b2 a2 v2 => b1 == b2 && SymVal.beq a1 a2 && SymVal.beq v1 v2
    | _ => false
  | .div k1 a1 b1 =>
    match y with
    | .div k2 a2 b2 => k1 == k2 && SymVal.beq a1 a2 && SymVal.beq b1 b2
    | _ => false
  | .pure1 t1 a1 => match y with | .pure1 t2 a2 => t1 == t2 && SymVal.beq a1 a2 | _ => false
  | .pure2 t1 a1 b1 =>
    match y with
    | .pure2 t2 a2 b2 => t1 == t2 && SymVal.beq a1 a2 && SymVal.beq b1 b2
    | _ => false
  | .select c1 a1 b1 =>
    match y with
    | .select c2 a2 b2 => SymVal.beq c1 c2 && SymVal.beq a1 a2 && SymVal.beq b1 b2
    | _ => false
  | .umulw a1 b1 =>
    match y with | .umulw a2 b2 => SymVal.beq a1 a2 && SymVal.beq b1 b2 | _ => false
  | .addc a1 b1 c1 =>
    match y with
    | .addc a2 b2 c2 => SymVal.beq a1 a2 && SymVal.beq b1 b2 && SymVal.beq c1 c2
    | _ => false
  | .subb a1 b1 c1 =>
    match y with
    | .subb a2 b2 c2 => SymVal.beq a1 a2 && SymVal.beq b1 b2 && SymVal.beq c1 c2
    | _ => false
  | .roAddr o1 =>
    match y with | .roAddr o2 => o1 == o2 | _ => false

instance : BEq SymEvent := ⟨SymEvent.beq⟩

/-- True iff `ev` does not write memory (so a terminating source block with only `isNoStore`
events leaves linear memory unchanged even when elided to `0` destination steps). -/
def SymEvent.isNoStore : SymEvent → Bool
  | .store .. => false
  | _ => true

/-- Canonical symbolic branch predicate with exact involution `SymCond.neg`. -/
inductive SymCond where
  | eq (a b : SymVal)
  | ne (a b : SymVal)
  | ult (a b : SymVal)
  | uge (a b : SymVal)
  | sgt8 (a : SymVal)
  | sle8 (a : SymVal)
  | sge8 (a : SymVal)
  | slt8 (a : SymVal)
  | cmp (o : CmpCode) (w : Width) (a b : SymVal)
  | ncmp (o : CmpCode) (w : Width) (a b : SymVal)

/-- Exposed structural equality on `SymCond` (nested match avoids `O(n^2)` splitters). -/
def SymCond.beq (x y : SymCond) : Bool :=
  match x with
  | .eq a1 b1 => match y with | .eq a2 b2 => SymVal.beq a1 a2 && SymVal.beq b1 b2 | _ => false
  | .ne a1 b1 => match y with | .ne a2 b2 => SymVal.beq a1 a2 && SymVal.beq b1 b2 | _ => false
  | .ult a1 b1 => match y with | .ult a2 b2 => SymVal.beq a1 a2 && SymVal.beq b1 b2 | _ => false
  | .uge a1 b1 => match y with | .uge a2 b2 => SymVal.beq a1 a2 && SymVal.beq b1 b2 | _ => false
  | .sgt8 a1 => match y with | .sgt8 a2 => SymVal.beq a1 a2 | _ => false
  | .sle8 a1 => match y with | .sle8 a2 => SymVal.beq a1 a2 | _ => false
  | .sge8 a1 => match y with | .sge8 a2 => SymVal.beq a1 a2 | _ => false
  | .slt8 a1 => match y with | .slt8 a2 => SymVal.beq a1 a2 | _ => false
  | .cmp o1 w1 a1 b1 =>
    match y with
    | .cmp o2 w2 a2 b2 => o1 == o2 && w1 == w2 && SymVal.beq a1 a2 && SymVal.beq b1 b2
    | _ => false
  | .ncmp o1 w1 a1 b1 =>
    match y with
    | .ncmp o2 w2 a2 b2 => o1 == o2 && w1 == w2 && SymVal.beq a1 a2 && SymVal.beq b1 b2
    | _ => false

instance : BEq SymCond := ⟨SymCond.beq⟩

/-! ## 2. Deterministic Ordering & Canonical Constructors for `SymVal` / `SymCond` -/

/-- Numeric code for `Width` used in deterministic term ordering. -/
private def Width.ordCode : Width → Nat
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

/-- Numeric code for `ElimUnTag` used in deterministic term ordering. -/
private def ElimUnTag.ordCode : ElimUnTag → Nat × UInt64
  | .addizw c => (0, c) | .sllizw a => (1, a.toUInt64)

/-- Numeric constructor tag for `SymVal`. -/
private def SymVal.ctorCode : SymVal → Nat
  | .slot _ => 0 | .imm _ => 1 | .sp => 2 | .loadRes _ _ => 3 | .divRes _ => 4
  | .pureRes _ _ => 5 | .add _ _ => 6 | .shlI _ _ => 7 | .andI _ _ => 8
  | .cmp _ _ _ _ => 9 | .elim1 _ _ => 10 | .elim2 _ _ => 11

/-- Lexicographic comparator on `UInt64`. -/
private def cmpU64 (a b : UInt64) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

/-- Lexicographic comparator on `Nat`. -/
private def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

/-- Combine two `Ordering`s lexicographically. -/
private def ordThen (o1 o2 : Ordering) : Ordering :=
  match o1 with | .eq => o2 | _ => o1

/-- Lexicographic comparator on weighted term lists parameterized by an element comparator. -/
private def SymVal.cmpTermsWith (cmp : SymVal → SymVal → Ordering) :
    List (SymVal × UInt64) → List (SymVal × UInt64) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (x, cx) :: xs, (y, cy) :: ys =>
    ordThen (cmp x y) (ordThen (cmpU64 cx cy) (SymVal.cmpTermsWith cmp xs ys))

/-- Fuel-bounded structural comparator on `SymVal` (plain `Nat` recursion, zero `_unsafe_rec`). -/
private def SymVal.cmpValFuel : Nat → SymVal → SymVal → Ordering
  | 0, x, y => cmpNat x.ctorCode y.ctorCode
  | fuel + 1, x, y =>
    match x, y with
    | .slot a, .slot b => cmpNat a.toNat b.toNat
    | .imm a, .imm b => cmpU64 a b
    | .sp, .sp => .eq
    | .loadRes i1 b1, .loadRes i2 b2 => ordThen (cmpNat i1 i2) (cmpNat b1 b2)
    | .divRes i1, .divRes i2 => cmpNat i1 i2
    | .pureRes i1 b1, .pureRes i2 b2 => ordThen (cmpNat i1 i2) (cmpNat b1 b2)
    | .add ts1 o1, .add ts2 o2 =>
      ordThen (cmpU64 o1 o2) (SymVal.cmpTermsWith (SymVal.cmpValFuel fuel) ts1 ts2)
    | .shlI a1 s1, .shlI a2 s2 =>
      ordThen (cmpNat s1.toNat s2.toNat) (SymVal.cmpValFuel fuel a1 a2)
    | .andI a1 m1, .andI a2 m2 =>
      ordThen (cmpU64 m1 m2) (SymVal.cmpValFuel fuel a1 a2)
    | .cmp o1 w1 a1 b1, .cmp o2 w2 a2 b2 =>
      ordThen (cmpNat o1.toNat o2.toNat) <|
        ordThen (cmpNat w1.ordCode w2.ordCode) <|
          ordThen (SymVal.cmpValFuel fuel a1 a2) (SymVal.cmpValFuel fuel b1 b2)
    | .elim1 t1 a1, .elim1 t2 a2 =>
      let (c1, v1) := t1.ordCode
      let (c2, v2) := t2.ordCode
      ordThen (cmpNat c1 c2) (ordThen (cmpU64 v1 v2) (SymVal.cmpValFuel fuel a1 a2))
    | .elim2 a1 b1, .elim2 a2 b2 =>
      ordThen (SymVal.cmpValFuel fuel a1 a2) (SymVal.cmpValFuel fuel b1 b2)
    | x, y => cmpNat x.ctorCode y.ctorCode

/-- Deterministic total comparator on `SymVal` for canonical additive term sorting. -/
private def SymVal.cmpVal (a b : SymVal) : Ordering :=
  SymVal.cmpValFuel 64 a b

end -- close `@[expose] public section` briefly so `SymVal.leVal` is public-opaque

public section
/-- Return `true` iff `a ≤ b` under `SymVal.cmpVal` (opaque to proofs). -/
@[inline] def SymVal.leVal (a b : SymVal) : Bool :=
  SymVal.cmpVal a b != .gt
end

@[expose] public section

/-- Merge two weighted term lists, combining coefficients on equal terms (prevents `2^k` blowup
on repeated `x + x`). -/
def mergeTerms : List (SymVal × UInt64) → List (SymVal × UInt64) → List (SymVal × UInt64)
  | [], ys => ys
  | xs, [] => xs
  | (x, cx) :: xs, (y, cy) :: ys =>
    if x == y then
      let c := cx + cy
      if c == 0 then mergeTerms xs ys else (x, c) :: mergeTerms xs ys
    else if SymVal.leVal x y then (x, cx) :: mergeTerms xs ((y, cy) :: ys)
    else (y, cy) :: mergeTerms ((x, cx) :: xs) ys

/-- Decompose a `SymVal` into weighted additive `(terms, constantOffset)`. -/
def splitAdd : SymVal → List (SymVal × UInt64) × UInt64
  | .imm c => ([], c)
  | .add ts off => (ts, off)
  | e => ([(e, 1)], 0)

/-- Canonical wrapping 64-bit sum constructor normalizing associativity, commutativity,
`+ 0`, constant folding, and duplicate-term coefficient merging. -/
def mkAdd (e1 e2 : SymVal) : SymVal :=
  let (ts1, o1) := splitAdd e1
  let (ts2, o2) := splitAdd e2
  let ts := mergeTerms ts1 ts2
  let off := o1 + o2
  match ts with
  | [] => .imm off
  | [(t, c)] => if c == 1 && off == 0 then t else .add [(t, c)] off
  | _ => .add ts off

/-- Canonical 64-bit left-shift immediate constructor normalizing `amt &&& 63`, `<<< 0`,
constant shifts, and `(e + off) <<< a = (e <<< a) + (off <<< a)`. -/
def mkShlI (e : SymVal) (amt : UInt8) : SymVal :=
  let a := amt &&& 63
  if a == 0 then e
  else
    match e with
    | .imm c => .imm (c <<< a.toUInt64)
    | .add ts off =>
      let base :=
        match ts with
        | [] => .imm 0
        | [(t, c)] => if c == 1 then .shlI t a else .shlI (.add [(t, c)] 0) a
        | _ => .shlI (.add ts 0) a
      if off == 0 then base else mkAdd base (.imm (off <<< a.toUInt64))
    | _ => .shlI e a

/-- Canonical 64-bit bitwise AND immediate constructor normalizing `&&& mask64`,
constant folding, associativity of nested `andI`, and redundant masks on zero-extended `loadRes`,
width-bounded `pureRes`, boolean `cmp`, and 32-bit `elim1`/`elim2`. -/
def mkAndI (e : SymVal) (imm : UInt64) : SymVal :=
  if imm == 0xffffffffffffffff then e
  else
    match e with
    | .imm c => .imm (c &&& imm)
    | .andI e0 m0 =>
      let m := m0 &&& imm
      if m == 0xffffffffffffffff then e0 else .andI e0 m
    | .loadRes _ 1 | .pureRes _ 1 => if (imm &&& 0xff) == 0xff then e else .andI e imm
    | .loadRes _ 2 | .pureRes _ 2 => if (imm &&& 0xffff) == 0xffff then e else .andI e imm
    | .loadRes _ 4 | .pureRes _ 4 => if (imm &&& 0xffffffff) == 0xffffffff then e else .andI e imm
    | .cmp _ _ _ _ => if (imm &&& 1) == 1 then e else .imm 0
    | .elim1 _ _ | .elim2 _ _ =>
      if (imm &&& 0xffffffff) == 0xffffffff then e else .andI e imm
    | _ => .andI e imm

/-- Canonical 32-bit zero-extended add-immediate constructor normalizing `imm` modulo `2^32`. -/
@[inline] def mkAddizw (e : SymVal) (imm : UInt64) : SymVal :=
  .elim1 (.addizw (imm &&& 0xffffffff)) e

/-- Canonical immediate comparison constructor normalizing `.w64` `ule`/`ugt`/`== mask64`/
`!= mask64` into packable `Pack64` comparison codes `{0, 1, 2, 5}` (or constant `0`/`1`). -/
def mkCmpI (o : CmpCode) (w : Width) (a : SymVal) (imm : UInt64) : SymVal :=
  if w == .w64 then
    if o == 0 && imm == 0xffffffffffffffff then
      .cmp 5 .w64 a (.imm 0xffffffffffffffff)
    else if o == 1 && imm == 0xffffffffffffffff then
      .cmp 2 .w64 a (.imm 0xffffffffffffffff)
    else if o == 3 then
      if imm == 0xffffffffffffffff then .imm 1
      else if imm == 0 then .cmp 0 .w64 a (.imm 0)
      else .cmp 2 .w64 a (.imm (imm + 1))
    else if o == 4 then
      if imm == 0xffffffffffffffff then .imm 0
      else if imm == 0 then .cmp 1 .w64 a (.imm 0)
      else .cmp 5 .w64 a (.imm (imm + 1))
    else .cmp o w a (.imm imm)
  else .cmp o w a (.imm imm)

/-- Strip redundant outer bitmasks that do not affect the low `bytes` stored by `AVM.memStore`
(validates `FUSEAMODE-TRUNC-ST4` `zextw → sw/st4x` and `andi 0xff → sb/st1x` automatically). -/
def storeValNorm (bytes : Nat) : SymVal → SymVal
  | .andI e m =>
    if bytes == 1 && (m &&& 0xff) == 0xff then storeValNorm 1 e
    else if bytes == 2 && (m &&& 0xffff) == 0xffff then storeValNorm 2 e
    else if bytes == 4 && (m &&& 0xffffffff) == 0xffffffff then storeValNorm 4 e
    else .andI e m
  | e => e

/-- Canonical symmetric equality predicate. -/
def mkEq (a b : SymVal) : SymCond :=
  if SymVal.leVal a b then .eq a b else .eq b a

/-- Canonical symmetric inequality predicate. -/
def mkNe (a b : SymVal) : SymCond :=
  if SymVal.leVal a b then .ne a b else .ne b a

/-- Canonical unsigned `<` predicate (`0 < b ↔ b ≠ 0`, `a < mask64 ↔ a ≠ mask64`). -/
def mkUlt (a b : SymVal) : SymCond :=
  match a with
  | .imm va =>
    if va == 0 then mkNe b (.imm 0)
    else
      match b with
      | .imm vb => if vb == 0xffffffffffffffff then mkNe a (.imm 0xffffffffffffffff) else .ult a b
      | _ => .ult a b
  | _ =>
    match b with
    | .imm vb => if vb == 0xffffffffffffffff then mkNe a (.imm 0xffffffffffffffff) else .ult a b
    | _ => .ult a b

/-- Canonical unsigned `≥` predicate (`0 ≥ b ↔ b = 0`, `a ≥ mask64 ↔ a = mask64`). -/
def mkUge (a b : SymVal) : SymCond :=
  match a with
  | .imm va =>
    if va == 0 then mkEq b (.imm 0)
    else
      match b with
      | .imm vb => if vb == 0xffffffffffffffff then mkEq a (.imm 0xffffffffffffffff) else .uge a b
      | _ => .uge a b
  | _ =>
    match b with
    | .imm vb => if vb == 0xffffffffffffffff then mkEq a (.imm 0xffffffffffffffff) else .uge a b
    | _ => .uge a b

/-- Exact logical negation of a `SymCond`. -/
def SymCond.neg : SymCond → SymCond
  | .eq a b => .ne a b
  | .ne a b => .eq a b
  | .ult a b => .uge a b
  | .uge a b => .ult a b
  | .sgt8 a => .sle8 a
  | .sle8 a => .sgt8 a
  | .sge8 a => .slt8 a
  | .slt8 a => .sge8 a
  | .cmp o w a b => .ncmp o w a b
  | .ncmp o w a b => .cmp o w a b

/-- Canonical branch condition for `v != 0`, normalizing fused `cmp`/`cmpi` + `beqz`/`bnez`. -/
def mkCondOfNonZero : SymVal → SymCond
  | .cmp o w a b =>
    if o == 0 then mkEq a b
    else if o == 1 then mkNe a b
    else if o == 2 then mkUlt a b
    else if o == 3 then mkUge b a
    else if o == 4 then mkUlt b a
    else if o == 5 then mkUge a b
    else if o == 6 && w == .w8 && b == .imm 0 then .slt8 a
    else if o == 8 && w == .w8 && b == .imm 0 then .sgt8 a
    else if o == 9 && w == .w8 && b == .imm 0 then .sge8 a
    else if o == 9 && w == .w8 && b == .imm 1 then .sgt8 a
    else .cmp o w a b
  | v => mkNe v (.imm 0)

/-! ## 3. Live-Slot Predicates on `SymVal` / `SymEvent` / `SymCond` -/

mutual
/-- Check that every `.slot s` leaf in `e` has bit `s` set in packed bitset `row`. -/
def SymVal.allSlotsLive (row : Array UInt64) : SymVal → Bool
  | .slot s => liveBitGet row s.toNat
  | .imm _ | .sp | .loadRes _ _ | .divRes _ | .pureRes _ _ => true
  | .add ts _ => SymVal.allSlotsLiveTerms row ts
  | .shlI a _ | .andI a _ | .elim1 _ a => a.allSlotsLive row
  | .cmp _ _ a b | .elim2 a b => a.allSlotsLive row && b.allSlotsLive row

/-- Check `SymVal.allSlotsLive` over a weighted term list. -/
def SymVal.allSlotsLiveTerms (row : Array UInt64) : List (SymVal × UInt64) → Bool
  | [] => true
  | (e, _) :: es => e.allSlotsLive row && SymVal.allSlotsLiveTerms row es
end

/-- Check that every `.slot s` leaf in `ev` is live in `row`. -/
def SymEvent.allSlotsLive (row : Array UInt64) : SymEvent → Bool
  | .load _ a | .pure1 _ a => a.allSlotsLive row
  | .store _ a v | .div _ a v | .pure2 _ a v | .umulw a v =>
    a.allSlotsLive row && v.allSlotsLive row
  | .select c a b | .addc c a b | .subb c a b =>
    c.allSlotsLive row && a.allSlotsLive row && b.allSlotsLive row
  | .roAddr _ => true

/-- Check that every `.slot s` leaf in `c` is live in `row`. -/
def SymCond.allSlotsLive (row : Array UInt64) : SymCond → Bool
  | .eq a b | .ne a b | .ult a b | .uge a b | .cmp _ _ a b | .ncmp _ _ a b =>
    a.allSlotsLive row && b.allSlotsLive row
  | .sgt8 a | .sle8 a | .sge8 a | .slt8 a => a.allSlotsLive row

end

end LeanQbe.T.FastInterp.RB64
