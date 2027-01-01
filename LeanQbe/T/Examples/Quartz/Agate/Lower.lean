/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Agate.Interval
public import LeanQbe.T.Examples.Quartz.Agate.Syntax
public import LeanQbe.T.Examples.Quartz.DbWf

/-!
# Agate Certified Compiler (`Agate.Lower`)

Pure, computable, zero-TCB compiler lowering Agate (`QHigh`) de Bruijn programs (`AFns` / `AEExpr`)
directly into Quartz `DbWf.FlatQFns` / `FlatQEExpr` (which `toPhoas` turns into standard
`BitVec`-Quartz `QFns` with automatic `QFns.Wf`):
- **Closed-interval static width synthesis:** minimal unsigned/signed bit-widths (`Interval.width`,
  `Interval.isSigned`) with configurable width cap (`maxWidth := 256`).
- **Top-down modular demand propagation (`Demand.mod k`):** ring ops (`+`, `-`, `*`, unary `-`,
  power-of-two `shl`, `ite`, `letE`, `bind`) under `ofNat w` / `ofInt w` / `% 2^k` compute directly
  at width `k` with **zero spurious carry/sign bits**.
- **Branch-sensitive interval refinement:** narrows `let`-bound `Nat`/`Int` variables across
  `x < c`, `x <= c`, `x == c`, `x != c`, `!`, `&&`, `||` in `ite` (eliminating `Nat.sub` underflow
  muxes on guarded decrements and extra bits on saturating counters, and pruning unreachable arms).
- **Zero-gate strength reductions:** singleton constant folding, disjoint comparison folding,
  power-of-two `mul`/`ediv`/`emod`/`shl` bit-wiring, and tight one-sided `clampU`/`clampS`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Agate

open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. Compile-Time Diagnostics (`AgateErr`) & Lowering Environment (`LEnv`) -/

/-- Structured compile-time error for rejected/unbounded Agate expressions. -/
inductive AgateErr where
  | unboundVar (idx : Nat)
  | varTypeMismatch (idx : Nat) (expected actual : AType)
  | modeMismatch (idx : Nat) (msg : String)
  | fitOutOfBounds (op : String) (width : Nat) (lo hi : Int)
  | widthExceeded (lo hi : Int) (width maxWidth : Nat)
  | shiftTooWide (k maxWidth : Nat)
  deriving DecidableEq

/-- Human-readable diagnostic message for `AgateErr`. -/
def AgateErr.toMessage : AgateErr → String
  | .unboundVar idx => s!"agate: unbound variable index {idx}"
  | .varTypeMismatch idx _ _ => s!"agate: variable type mismatch at index {idx}"
  | .modeMismatch idx msg => s!"agate: precision mode mismatch at variable {idx}: {msg}"
  | .fitOutOfBounds op w lo hi =>
    s!"agate: `{op}({w}, ...)` failed static range check — " ++
    s!"inferred interval [{lo}, {hi}] does not fit in {w} bits"
  | .widthExceeded lo hi w mx =>
    s!"agate: inferred interval [{lo}, {hi}] requires {w} bits " ++
    s!"(exceeds cap {mx}); wrap explicitly with `.toBv w`"
  | .shiftTooWide k mx =>
    s!"agate: constant shift amount {k} exceeds width cap {mx}"

/-- Default maximum inferred exact bit-width before requiring an explicit `.toBv w` wrap. -/
def defaultMaxWidth : Nat := 256

/-- Lowering environment entry for each in-scope de Bruijn variable. -/
inductive LEntry where
  | base (t : QType)
  | math (t : AType) (rng : Interval) (mode : ValMode)
  deriving DecidableEq

/-- Lowering variable environment (indexed by de Bruijn index `0 = innermost`). -/
abbrev LEnv := List LEntry

/-- Corresponding Quartz `QType` of an `LEntry`. -/
def LEntry.toQType : LEntry → QType
  | .base t => t
  | .math _ _ m => .bits m.width

/-- Corresponding `AType` of an `LEntry`. -/
def LEntry.toAType : LEntry → AType
  | .base t => .base t
  | .math t _ _ => t

/-- Lowered mathematical expression result bundling inferred interval, mode, and `FlatQExpr`. -/
structure MathLowered where
  rng  : Interval
  mode : ValMode
  expr : FlatQExpr (.bits mode.width)

/-- Lowered result indexed by `AType`. -/
@[reducible] def Lowered : AType → Type
  | .base t => FlatQExpr t
  | .nat    => MathLowered
  | .int    => MathLowered

/-- Lowered extended expression result. -/
structure MathELowered where
  rng  : Interval
  mode : ValMode
  expr : FlatQEExpr (.bits mode.width)

/-- Lowered `AEExpr` result indexed by `AType`. -/
@[reducible] def ELowered : AType → Type
  | .base t => FlatQEExpr t
  | .nat    => MathELowered
  | .int    => MathELowered

/-! ## 2. Low-Level `FlatQExpr` Coercion & Constant Helpers -/

/-- Resize a `FlatQExpr (.bits w1)` to `w2` bits, eliding the op when `w1 = w2`. -/
def mkResize (signed : Bool) {w1 : Nat} (w2 : Nat) (e : FlatQExpr (.bits w1)) :
    FlatQExpr (.bits w2) :=
  if h : w1 = w2 then h ▸ e else .unop (.resize signed (m := w2)) e

/-- Coerce a lowered `MathLowered` into exact width `w` (requires `.exact` mode). -/
def coerceExact (w : Nat) (ml : MathLowered) : Except AgateErr (FlatQExpr (.bits w)) :=
  match ml with
  | ⟨_, .exact _ s1, e⟩ => .ok (mkResize s1 w e)
  | ⟨_, .mod _, _⟩ => .error (.modeMismatch 0 "expected exact representation, found modular")

/-- Coerce a lowered `MathLowered` into modular width `k` (`BitVec.ofInt k v`). -/
def coerceMod (k : Nat) (ml : MathLowered) : Except AgateErr (FlatQExpr (.bits k)) :=
  match ml with
  | ⟨_, .exact _ s1, e⟩ => .ok (mkResize s1 k e)
  | ⟨_, .mod k1, e⟩ =>
    if h : k1 = k then .ok (h ▸ e)
    else if k ≤ k1 then .ok (.unop (.resize false (m := k)) e)
    else .error (.modeMismatch 0 s!"cannot widen modular {k1}b value to {k}b")

/-- Coerce a `MathELowered` into exact width `w` (wrapping `ret` or `bind` cleanly). -/
def coerceEExact (w : Nat) (ml : MathELowered) :
    Except AgateErr (FlatQEExpr (.bits w)) :=
  match ml with
  | ⟨_, .exact w1 s1, e⟩ =>
    if h : w1 = w then .ok (h ▸ e)
    else .ok (.bind "_w" e (.ret (.unop (.resize s1 (m := w)) (.var (.bits w1) 0))))
  | ⟨_, .mod _, _⟩ => .error (.modeMismatch 0 "expected exact extended representation")

/-- Coerce a `MathELowered` into modular width `k`. -/
def coerceEMod (k : Nat) (ml : MathELowered) : Except AgateErr (FlatQEExpr (.bits k)) :=
  match ml with
  | ⟨_, .exact w1 s1, e⟩ =>
    if h : w1 = k then .ok (h ▸ e)
    else .ok (.bind "_m" e (.ret (.unop (.resize s1 (m := k)) (.var (.bits w1) 0))))
  | ⟨_, .mod k1, e⟩ =>
    if h : k1 = k then .ok (h ▸ e)
    else if k ≤ k1 then
      .ok (.bind "_m" e (.ret (.unop (.resize false (m := k)) (.var (.bits k1) 0))))
    else .error (.modeMismatch 0 s!"cannot widen modular {k1}b extended value to {k}b")

/-- Check whether `n : Nat` is an exact power of two `2^k` (for `n ≥ 1`), returning `some k`. -/
def exactPow2? (n : Nat) : Option Nat :=
  if n == 0 then none
  else
    let k := Nat.log2 n
    if 2 ^ k == n then some k else none

/-- Check whether an interval is a singleton `[c, c]`. -/
def Interval.isConst? (r : Interval) : Option Int :=
  if r.lo == r.hi then some r.lo else none

/-- Constant-fold a singleton interval `[c, c]` under demand `d` into a `MathLowered`. -/
def mkConstMath (c : Int) (d : Demand) : MathLowered :=
  let r := Interval.const c
  match d with
  | .mod k => ⟨r, .mod k, .const (BitVec.ofInt k c)⟩
  | .exact =>
    let w := r.width
    let s := r.isSigned
    ⟨r, .exact w s, .const (BitVec.ofInt w c)⟩

/-- Check inferred exact width against `maxWidth`. -/
def checkWidth (maxW : Nat) (r : Interval) : Except AgateErr Unit :=
  if r.width ≤ maxW then .ok ()
  else .error (.widthExceeded r.lo r.hi r.width maxW)

/-- Emit `e * 2^k` (exact or modular) using zero-gate `QBinop.app` with `0#k`. -/
def lowerShlConstVal (maxW : Nat) (k : Nat) (d : Demand) (ml : MathLowered) :
    Except AgateErr MathLowered :=
  let r := ml.rng.shlConst k
  match r.isConst? with
  | some c => .ok (mkConstMath c d)
  | none =>
    if k == 0 then .ok ml
    else match d with
    | .mod m =>
      if hk : k < m then
        match coerceMod (m - k) ml with
        | .error e => .error e
        | .ok fe =>
          have hsum : k + (m - k) = m := by omega
          let shifted : FlatQExpr (.bits (k + (m - k))) := .binop .app (.const 0#k) fe
          .ok ⟨r, .mod m, hsum ▸ shifted⟩
      else
        .ok ⟨r, .mod m, .const 0#m⟩
    | .exact =>
      if k > maxW then .error (.shiftTooWide k maxW)
      else match checkWidth maxW r with
      | .error e => .error e
      | .ok () =>
        match ml with
        | ⟨_, .exact w1 s1, fe⟩ =>
          if k + w1 ≤ maxW then
            .ok ⟨r, .exact (k + w1) s1, .binop .app (.const 0#k) fe⟩
          else
            .error (.widthExceeded r.lo r.hi (k + w1) maxW)
        | ⟨_, .mod _, _⟩ => .error (.modeMismatch 0 "shlConst exact needs exact operand")

/-! ## 3. Branch-Sensitive Interval Refinement (`refineLEnv`) -/

/-- Update the interval of variable `idx` (type `ty`) in `LEnv`; returns `none` if unreachable. -/
def updateLEnvInterval (env : LEnv) (idx : Nat) (ty : AType)
    (f : Interval → Option Interval) : Option LEnv :=
  match env, idx with
  | [], _ => some []
  | .math t r m :: tl, 0 =>
    if t == ty then
      match f r with
      | some r' => some (.math t r' m :: tl)
      | none    => none
    else some (.math t r m :: tl)
  | hd :: tl, 0 => some (hd :: tl)
  | hd :: tl, n + 1 =>
    match updateLEnvInterval tl n ty f with
    | some tl' => some (hd :: tl')
    | none     => none

/-- Extract variable index if `e` is `AExpr.var .nat idx`. -/
def asNatVar? : AExpr .nat → Option Nat
  | .var .nat idx => some idx
  | _ => none

/-- Extract literal if `e` is `AExpr.natLit k`. -/
def asNatLit? : AExpr .nat → Option Nat
  | .natLit k => some k
  | _ => none

/-- Extract variable index if `e` is `AExpr.var .int idx`. -/
def asIntVar? : AExpr .int → Option Nat
  | .var .int idx => some idx
  | _ => none

/-- Extract literal if `e` is `AExpr.intLit k`. -/
def asIntLit? : AExpr .int → Option Int
  | .intLit k => some k
  | _ => none

/-- Refine `LEnv` for a binary `Nat` comparison (`kind`: `0 = eq`, `1 = lt`, `2 = le`). -/
def refineNatCmp (env : LEnv) (kind : Nat) (truth : Bool) (a b : AExpr .nat) : Option LEnv :=
  match asNatVar? a, asNatLit? b with
  | some idx, some k =>
    let f : Interval → Option Interval :=
      if kind == 0 then (if truth then (·.refineEq k) else (·.refineNe k))
      else if kind == 1 then (if truth then (·.refineLt k) else (·.refineGe k))
      else (if truth then (·.refineLe k) else (·.refineGt k))
    updateLEnvInterval env idx .nat f
  | _, _ =>
    match asNatLit? a, asNatVar? b with
    | some k, some idx =>
      let f : Interval → Option Interval :=
        if kind == 0 then (if truth then (·.refineEq k) else (·.refineNe k))
        else if kind == 1 then (if truth then (·.refineGt k) else (·.refineLe k))
        else (if truth then (·.refineGe k) else (·.refineLt k))
      updateLEnvInterval env idx .nat f
    | _, _ => some env

/-- Refine `LEnv` for a binary `Int` comparison (`kind`: `0 = eq`, `1 = lt`, `2 = le`). -/
def refineIntCmp (env : LEnv) (kind : Nat) (truth : Bool) (a b : AExpr .int) : Option LEnv :=
  match asIntVar? a, asIntLit? b with
  | some idx, some k =>
    let f : Interval → Option Interval :=
      if kind == 0 then (if truth then (·.refineEq k) else (·.refineNe k))
      else if kind == 1 then (if truth then (·.refineLt k) else (·.refineGe k))
      else (if truth then (·.refineLe k) else (·.refineGt k))
    updateLEnvInterval env idx .int f
  | _, _ =>
    match asIntLit? a, asIntVar? b with
    | some k, some idx =>
      let f : Interval → Option Interval :=
        if kind == 0 then (if truth then (·.refineEq k) else (·.refineNe k))
        else if kind == 1 then (if truth then (·.refineGt k) else (·.refineLe k))
        else (if truth then (·.refineGe k) else (·.refineLt k))
      updateLEnvInterval env idx .int f
    | _, _ => some env

/-- Refine `LEnv` assuming boolean condition `c` evaluates to `truth`.
Returns `none` iff the branch is statically proved unreachable! -/
def refineLEnvAux (env : LEnv) (truth : Bool) : {t : AType} → AExpr t → Option LEnv
  | _, .const (t := t) b =>
    match t, b with
    | .bits 1, bv => if (bv != 0#1) == truth then some env else none
    | _, _ => some env
  | _, .qUnop op c1 =>
    match op, c1 with
    | .not (n := 1), c1 => refineLEnvAux env (!truth) c1
    | _, _ => some env
  | _, .qBinop op c1 c2 =>
    match op, c1, c2 with
    | .and (n := 1), c1, c2 =>
      if truth then
        match refineLEnvAux env true c1 with
        | some env1 => refineLEnvAux env1 true c2
        | none => none
      else some env
    | .or (n := 1), c1, c2 =>
      if !truth then
        match refineLEnvAux env false c1 with
        | some env1 => refineLEnvAux env1 false c2
        | none => none
      else some env
    | _, _, _ => some env
  | _, .natEq a b => refineNatCmp env 0 truth a b
  | _, .natLt a b => refineNatCmp env 1 truth a b
  | _, .natLe a b => refineNatCmp env 2 truth a b
  | _, .intEq a b => refineIntCmp env 0 truth a b
  | _, .intLt a b => refineIntCmp env 1 truth a b
  | _, .intLe a b => refineIntCmp env 2 truth a b
  | _, _ => some env

abbrev refineLEnv (env : LEnv) (c : AExpr (.base .bool)) (truth : Bool) : Option LEnv :=
  refineLEnvAux env truth c

/-! ## 4. Demand Analysis for `letE`/`bind` Variable Precision (`varDemand`) -/

/-- Join two optional demands (`none` = unused). -/
def joinOptDemand : Option Demand → Option Demand → Option Demand
  | none, y => y
  | x, none => x
  | some a, some b => some (a.join b)

/-- Compute the upper-bound demand on de Bruijn variable `idx` inside `AExpr`.
Pure optimization hint; soundness is enforced independently during lowering! -/
def varDemandExpr (idx : Nat) (d : Demand) : {t : AType} → AExpr t → Option Demand
  | _, .const _ => none
  | _, .natLit _ => none
  | _, .intLit _ => none
  | .base _, .var _ _ => none
  | .nat, .var _ i => if i == idx then some d else none
  | .int, .var _ i => if i == idx then some d else none
  | _, .toNat e => varDemandExpr idx .exact e
  | _, .toInt e => varDemandExpr idx .exact e
  | _, .natToInt e => varDemandExpr idx d e
  | _, .ofNat w e => varDemandExpr idx (.mod w) e
  | _, .ofInt w e => varDemandExpr idx (.mod w) e
  | _, .fitU _ e => varDemandExpr idx .exact e
  | _, .fitS _ e => varDemandExpr idx .exact e
  | _, .clampU _ e => varDemandExpr idx .exact e
  | _, .clampS _ e => varDemandExpr idx .exact e
  | _, .natAdd a b => joinOptDemand (varDemandExpr idx d a) (varDemandExpr idx d b)
  | _, .natSub a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .natMul a b => joinOptDemand (varDemandExpr idx d a) (varDemandExpr idx d b)
  | _, .natMin a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .natMax a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .natDivPow2 _ e => varDemandExpr idx .exact e
  | _, .natModPow2 k e => if k == 0 then none else varDemandExpr idx (.mod k) e
  | _, .natShlConst k e =>
    match d with
    | .mod m => if k < m then varDemandExpr idx (.mod (m - k)) e else none
    | .exact => varDemandExpr idx .exact e
  | _, .intAdd a b => joinOptDemand (varDemandExpr idx d a) (varDemandExpr idx d b)
  | _, .intSub a b => joinOptDemand (varDemandExpr idx d a) (varDemandExpr idx d b)
  | _, .intMul a b => joinOptDemand (varDemandExpr idx d a) (varDemandExpr idx d b)
  | _, .intMin a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .intMax a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .intNeg e => varDemandExpr idx d e
  | _, .intNatAbs e => varDemandExpr idx .exact e
  | _, .intEdivPow2 _ e => varDemandExpr idx .exact e
  | _, .intEmodPow2 k e => if k == 0 then none else varDemandExpr idx (.mod k) e
  | _, .intShlConst k e =>
    match d with
    | .mod m => if k < m then varDemandExpr idx (.mod (m - k)) e else none
    | .exact => varDemandExpr idx .exact e
  | _, .natEq a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .natLt a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .natLe a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .intEq a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .intLt a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .intLe a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .get _ r i => joinOptDemand (varDemandExpr idx .exact r) (varDemandExpr idx .exact i)
  | _, .getNat arr i => joinOptDemand (varDemandExpr idx .exact arr) (varDemandExpr idx .exact i)
  | _, .shNat _ x sh => joinOptDemand (varDemandExpr idx .exact x) (varDemandExpr idx .exact sh)
  | _, .qUnop _ e => varDemandExpr idx .exact e
  | _, .qBinop _ a b => joinOptDemand (varDemandExpr idx .exact a) (varDemandExpr idx .exact b)
  | _, .ite c a b =>
    joinOptDemand (varDemandExpr idx .exact c)
      (joinOptDemand (varDemandExpr idx d a) (varDemandExpr idx d b))
  | _, .call _ e => varDemandExpr idx .exact e

/-- Compute the upper-bound demand on de Bruijn variable `idx` inside `AEExpr` in linear time
(with bounded `fuel` for chained math-to-math `let` demand forwarding). -/
def varDemandEExpr (fuel : Nat) (idx : Nat) (d : Demand) : {t : AType} → AEExpr t → Option Demand
  | _, .ret e => varDemandExpr idx d e
  | _, .letE _ (tx := tx) a body =>
    match tx with
    | .base _ =>
      joinOptDemand (varDemandExpr idx .exact a) (varDemandEExpr fuel (idx + 1) d body)
    | _ =>
      let dBody := varDemandEExpr fuel (idx + 1) d body
      match varDemandExpr idx (.mod 0) a with
      | none => dBody
      | some _ =>
        let dA := match fuel with
          | 0 => .exact
          | f + 1 => (varDemandEExpr f 0 d body).getD .exact
        joinOptDemand (varDemandExpr idx dA a) dBody
  | _, .bind _ (tx := tx) a body =>
    match tx with
    | .base _ =>
      joinOptDemand (varDemandEExpr fuel idx .exact a) (varDemandEExpr fuel (idx + 1) d body)
    | _ =>
      let dBody := varDemandEExpr fuel (idx + 1) d body
      match varDemandEExpr fuel idx (.mod 0) a with
      | none => dBody
      | some _ =>
        let dA := match fuel with
          | 0 => .exact
          | f + 1 => (varDemandEExpr f 0 d body).getD .exact
        joinOptDemand (varDemandEExpr fuel idx dA a) dBody
  | _, .ite c a b =>
    joinOptDemand (varDemandExpr idx .exact c)
      (joinOptDemand (varDemandEExpr fuel idx d a) (varDemandEExpr fuel idx d b))
  | _, .case s onL onR =>
    joinOptDemand (varDemandExpr idx .exact s)
      (joinOptDemand (varDemandEExpr fuel (idx + 1) d onL) (varDemandEExpr fuel (idx + 1) d onR))
  | _, .upd _ i s v =>
    joinOptDemand (varDemandExpr idx .exact i)
      (joinOptDemand (varDemandExpr idx .exact s) (varDemandExpr idx .exact v))
  | _, .updNat i arr v =>
    joinOptDemand (varDemandExpr idx .exact i)
      (joinOptDemand (varDemandExpr idx .exact arr) (varDemandExpr idx .exact v))

/-! ## 5. Core Expression Lowering (`lowerExpr`, `lowerEExpr`, `compileAgate`) -/

/-- Look up de Bruijn variable `idx` in `LEnv`. -/
def lookupLEnv : LEnv → Nat → Option LEntry
  | [], _ => none
  | hd :: _, 0 => some hd
  | _ :: tl, n + 1 => lookupLEnv tl n

/-- General comparison lowering after disjoint-interval constant-folding checks. -/
def lowerCmpGeneral (kind : Nat) (a b : MathLowered) : Except AgateErr (FlatQExpr .bool) :=
  let rj := a.rng.join b.rng
  let w := rj.width
  let s := rj.isSigned
  match coerceExact w a, coerceExact w b with
  | .ok fa, .ok fb =>
    if kind == 0 then .ok (.binop .eqBits fa fb)
    else if kind == 1 then .ok (.binop (.compare s .lt) fa fb)
    else .ok (.binop (.compare s .le) fa fb)
  | .error e, _ => .error e
  | _, .error e => .error e

/-- Lower exact comparison (`eq`, `lt`, `le`) on two `MathLowered` values with disjoint folding. -/
def lowerCmp (kind : Nat) (a b : MathLowered) : Except AgateErr (FlatQExpr .bool) :=
  if kind == 0 then
    if a.rng.hi < b.rng.lo || b.rng.hi < a.rng.lo then .ok (.const 0#1)
    else if a.rng.lo == a.rng.hi && b.rng.lo == b.rng.hi && a.rng.lo == b.rng.lo then
      .ok (.const 1#1)
    else lowerCmpGeneral 0 a b
  else if kind == 1 then
    if a.rng.hi < b.rng.lo then .ok (.const 1#1)
    else if a.rng.lo ≥ b.rng.hi then .ok (.const 0#1)
    else lowerCmpGeneral 1 a b
  else
    if a.rng.hi ≤ b.rng.lo then .ok (.const 1#1)
    else if a.rng.lo > b.rng.hi then .ok (.const 0#1)
    else lowerCmpGeneral 2 a b

/-- Lower binary ring add/sub (`isSub = false` → `+`, `isSub = true` → `-`) under demand `d`. -/
def lowerAddSub (maxW : Nat) (isSub : Bool) (d : Demand) (a b : MathLowered) :
    Except AgateErr MathLowered :=
  let r := if isSub then a.rng.intSub b.rng else a.rng.add b.rng
  match r.isConst? with
  | some c => .ok (mkConstMath c d)
  | none =>
    match d with
    | .mod k =>
      match coerceMod k a, coerceMod k b with
      | .ok fa, .ok fb =>
        let op : QBinop (.bits k) (.bits k) (.bits k) := if isSub then .sub else .add
        .ok ⟨r, .mod k, .binop op fa fb⟩
      | .error e, _ => .error e
      | _, .error e => .error e
    | .exact =>
      match checkWidth maxW r with
      | .error e => .error e
      | .ok () =>
        let w := r.width; let s := r.isSigned
        match coerceExact w a, coerceExact w b with
        | .ok fa, .ok fb =>
          let op : QBinop (.bits w) (.bits w) (.bits w) := if isSub then .sub else .add
          .ok ⟨r, .exact w s, .binop op fa fb⟩
        | .error e, _ => .error e
        | _, .error e => .error e

/-- General binary `mul` lowering (after constant / power-of-two strength reductions). -/
def lowerMulGeneral (maxW : Nat) (d : Demand) (a b : MathLowered) : Except AgateErr MathLowered :=
  let r := a.rng.mul b.rng
  match d with
  | .mod k =>
    match coerceMod k a, coerceMod k b with
    | .ok fa, .ok fb => .ok ⟨r, .mod k, .binop (.mul (z := k)) fa fb⟩
    | .error e, _ => .error e
    | _, .error e => .error e
  | .exact =>
    match checkWidth maxW r with
    | .error e => .error e
    | .ok () =>
      let w := r.width; let s := r.isSigned
      match coerceExact w a, coerceExact w b with
      | .ok fa, .ok fb => .ok ⟨r, .exact w s, .binop (.mul (z := w)) fa fb⟩
      | .error e, _ => .error e
      | _, .error e => .error e

/-- Lower binary `mul` under demand `d`, strength-reducing constants and powers of two. -/
def lowerMul (maxW : Nat) (d : Demand) (a b : MathLowered) : Except AgateErr MathLowered :=
  let r := a.rng.mul b.rng
  match r.isConst? with
  | some c => .ok (mkConstMath c d)
  | none =>
    match b.rng.isConst? with
    | some cb =>
      if cb == 0 then .ok (mkConstMath 0 d)
      else if cb == 1 then .ok a
      else if cb > 0 then
        match exactPow2? cb.toNat with
        | some k => lowerShlConstVal maxW k d a
        | none => lowerMulGeneral maxW d a b
      else lowerMulGeneral maxW d a b
    | none =>
      match a.rng.isConst? with
      | some ca =>
        if ca == 0 then .ok (mkConstMath 0 d)
        else if ca == 1 then .ok b
        else if ca > 0 then
          match exactPow2? ca.toNat with
          | some k => lowerShlConstVal maxW k d b
          | none => lowerMulGeneral maxW d a b
        else lowerMulGeneral maxW d a b
      | none => lowerMulGeneral maxW d a b

/-- General `min`/`max` lowering (after non-overlapping constant elimination). -/
def lowerMinMaxGeneral (maxW : Nat) (isMax : Bool) (a b : MathLowered) :
    Except AgateErr MathLowered :=
  let r := if isMax then a.rng.maxI b.rng else a.rng.minI b.rng
  let rj := a.rng.join b.rng
  match checkWidth maxW rj with
  | .error e => .error e
  | .ok () =>
    let w := rj.width; let s := rj.isSigned
    match coerceExact w a, coerceExact w b with
    | .ok fa, .ok fb =>
      let cmp : FlatQExpr .bool :=
        if isMax then .binop (.compare s .ge) fa fb else .binop (.compare s .le) fa fb
      .ok ⟨r, .exact w s, .ite cmp fa fb⟩
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Lower `min` (`isMax = false`) or `max` (`isMax = true`). -/
def lowerMinMax (maxW : Nat) (isMax : Bool) (a b : MathLowered) : Except AgateErr MathLowered :=
  let r := if isMax then a.rng.maxI b.rng else a.rng.minI b.rng
  match r.isConst? with
  | some c => .ok (mkConstMath c .exact)
  | none =>
    if isMax then
      if a.rng.lo ≥ b.rng.hi then .ok a
      else if b.rng.lo ≥ a.rng.hi then .ok b
      else lowerMinMaxGeneral maxW true a b
    else
      if a.rng.hi ≤ b.rng.lo then .ok a
      else if b.rng.hi ≤ a.rng.lo then .ok b
      else lowerMinMaxGeneral maxW false a b

/-- Lower `clampU w` on an exact lowered `Nat` value. -/
def lowerClampUVal (w : Nat) (ml : MathLowered) : Except AgateErr (FlatQExpr (.bits w)) :=
  let hiW : Int := ((2 ^ w : Nat) : Int) - 1
  if ml.rng.hi ≤ hiW then coerceMod w ml
  else if ml.rng.lo ≥ hiW then .ok (.const (BitVec.ofNat w (2 ^ w - 1)))
  else
    let w0 := max ml.rng.width (minUnsignedWidth (2 ^ w - 1))
    match coerceExact w0 ml with
    | .error err => .error err
    | .ok fe =>
      let lim : FlatQExpr (.bits w0) := .const (BitVec.ofNat w0 (2 ^ w - 1))
      let gt : FlatQExpr .bool := .binop (.compare false .gt) fe lim
      let tr := mkResize false w fe
      .ok (.ite gt (.const (BitVec.ofNat w (2 ^ w - 1))) tr)

/-- Lower `clampS w` on an exact lowered `Int` value. -/
def lowerClampSVal (maxW w : Nat) (ml : MathLowered) : Except AgateErr (FlatQExpr (.bits w)) :=
  if w == 0 then .ok (.const 0#w)
  else
    let loW : Int := -((2 ^ (w - 1) : Nat) : Int)
    let hiW : Int := ((2 ^ (w - 1) : Nat) : Int) - 1
    let canLo := ml.rng.lo < loW
    let canHi := ml.rng.hi > hiW
    if !canLo && !canHi then coerceMod w ml
    else
      let rCmp := ml.rng.join (Interval.ofBvSigned w)
      match checkWidth maxW rCmp with
      | .error err => .error err
      | .ok () =>
        let w0 := rCmp.width; let s0 := rCmp.isSigned
        match coerceExact w0 ml with
        | .error err => .error err
        | .ok fe =>
          let tr := mkResize s0 w fe
          let res1 :=
            if canHi then
              .ite (.binop (.compare s0 .gt) fe (.const (BitVec.ofInt w0 hiW)))
                (.const (BitVec.ofInt w hiW)) tr
            else tr
          let res2 :=
            if canLo then
              .ite (.binop (.compare s0 .lt) fe (.const (BitVec.ofInt w0 loW)))
                (.const (BitVec.ofInt w loW)) res1
            else res1
          .ok res2

/-- Lower saturating `Nat` subtraction on two exact lowered `Nat` values. -/
def lowerNatSubVal (maxW : Nat) (d : Demand) (la lb : MathLowered) :
    Except AgateErr MathLowered :=
  let r := la.rng.natSub lb.rng
  match r.isConst? with
  | some c => .ok (mkConstMath c d)
  | none =>
    if la.rng.lo ≥ lb.rng.hi then
      match d with
      | .mod k =>
        match coerceMod k la, coerceMod k lb with
        | .ok fa, .ok fb => .ok ⟨r, .mod k, .binop .sub fa fb⟩
        | .error e, _ => .error e | _, .error e => .error e
      | .exact =>
        let rj := la.rng.join lb.rng
        match checkWidth maxW rj with
        | .error e => .error e
        | .ok () =>
          let w := rj.width
          match coerceExact w la, coerceExact w lb with
          | .ok fa, .ok fb =>
            let diff : FlatQExpr (.bits w) := .binop .sub fa fb
            let wr := r.width
            .ok ⟨r, .exact wr false, mkResize false wr diff⟩
          | .error e, _ => .error e | _, .error e => .error e
    else
      let rj := la.rng.join lb.rng
      match checkWidth maxW rj with
      | .error e => .error e
      | .ok () =>
        let w := rj.width
        match coerceExact w la, coerceExact w lb with
        | .ok fa, .ok fb =>
          let lt : FlatQExpr .bool := .binop (.compare false .lt) fa fb
          let sat : FlatQExpr (.bits w) := .ite lt (.const 0#w) (.binop .sub fa fb)
          let wr := r.width
          .ok ⟨r, .exact wr false, mkResize false wr sat⟩
        | .error e, _ => .error e | _, .error e => .error e

/-- Lower `Nat` power-of-two division on an exact lowered `Nat` value. -/
def lowerNatDivPow2Val (k : Nat) (d : Demand) (le : MathLowered) :
    Except AgateErr MathLowered :=
  let r := le.rng.edivPow2 k
  match r.isConst? with
  | some c => .ok (mkConstMath c d)
  | none =>
    if k == 0 then .ok le
    else match le with
    | ⟨_, .exact w1 false, fe⟩ =>
      if k < w1 then .ok ⟨r, .exact (w1 - k) false, .unop (.slice k (w1 - k)) fe⟩
      else .ok (mkConstMath 0 d)
    | ⟨_, .exact _ true, _⟩ =>
      let w := le.rng.width
      match coerceExact w le with
      | .error err => .error err
      | .ok fe =>
        if k < w then .ok ⟨r, .exact (w - k) false, .unop (.slice k (w - k)) fe⟩
        else .ok (mkConstMath 0 d)
    | ⟨_, .mod _, _⟩ => .error (.modeMismatch 0 "natDivPow2 requires exact operand")

/-- Lower `Int.natAbs` on an exact lowered `Int` value. -/
def lowerIntNatAbsVal (maxW : Nat) (d : Demand) (le : MathLowered) :
    Except AgateErr MathLowered :=
  let r := le.rng.natAbs
  match r.isConst? with
  | some c => .ok (mkConstMath c d)
  | none =>
    if le.rng.lo ≥ 0 then .ok le
    else match checkWidth maxW r with
    | .error err => .error err
    | .ok () =>
      let w := r.width
      if le.rng.hi ≤ 0 then
        match coerceExact w le with
        | .error err => .error err
        | .ok fe => .ok ⟨r, .exact w false, .unop .opp fe⟩
      else
        let wCmp := max le.rng.width w
        match coerceExact wCmp le with
        | .error err => .error err
        | .ok fe =>
          let isNeg : FlatQExpr .bool := .binop (.compare true .lt) fe (.const 0#wCmp)
          let absE : FlatQExpr (.bits wCmp) := .ite isNeg (.unop .opp fe) fe
          .ok ⟨r, .exact w false, mkResize false w absE⟩

/-- Lower Euclidean `Int` power-of-two division on an exact lowered `Int` value. -/
def lowerIntEdivPow2Val (k : Nat) (d : Demand) (le : MathLowered) :
    Except AgateErr MathLowered :=
  let r := le.rng.edivPow2 k
  match r.isConst? with
  | some c => .ok (mkConstMath c d)
  | none =>
    if k == 0 then .ok le
    else match le with
    | ⟨_, .exact w1 false, fe⟩ =>
      if k < w1 then .ok ⟨r, .exact (w1 - k) false, .unop (.slice k (w1 - k)) fe⟩
      else .ok (mkConstMath 0 d)
    | ⟨_, .exact w1 true, fe⟩ =>
      if k < w1 then .ok ⟨r, .exact (w1 - k) true, .unop (.slice k (w1 - k)) fe⟩
      else if w1 > 0 then .ok ⟨r, .exact 1 true, .unop (.slice (w1 - 1) 1) fe⟩
      else .ok (mkConstMath 0 d)
    | ⟨_, .mod _, _⟩ => .error (.modeMismatch 0 "intEdivPow2 requires exact operand")

/-- Lower `Nat`-amount bitvector shift (`shNat`). -/
def lowerShNatVal (kind : AShiftKind) {w : Nat}
    (fx : FlatQExpr (.bits w)) (lsh : MathLowered) : Except AgateErr (FlatQExpr (.bits w)) :=
  if w == 0 then .ok (.const 0#w)
  else match lsh.rng.isConst? with
  | some ck =>
    let k := ck.toNat
    if k == 0 then .ok fx
    else match kind with
    | .shl =>
      if hk : k < w then
        have hsum : k + (w - k) = w := by omega
        let lo : FlatQExpr (.bits (w - k)) := .unop (.slice 0 (w - k)) fx
        let appE : FlatQExpr (.bits (k + (w - k))) := .binop .app (.const 0#k) lo
        .ok (hsum ▸ appE)
      else .ok (.const 0#w)
    | .lshr =>
      if k < w then .ok (.unop (.slice k w) fx) else .ok (.const 0#w)
    | .ashr =>
      if k < w then
        .ok (.unop (.resize true (m := w)) (.unop (.slice k (w - k)) fx))
      else
        .ok (.unop (.resize true (m := w)) (.unop (.slice (w - 1) 1) fx))
  | none =>
    let op : QBinop (.bits w) (.bits w) (.bits w) :=
      match kind with | .shl => .slu | .lshr => .sru | .ashr => .srs
    if lsh.rng.hi < ((2 ^ w : Nat) : Int) then
      match coerceExact w lsh with
      | .error err => .error err
      | .ok fsh => .ok (.binop op fx fsh)
    else
      let cw := max lsh.rng.width (minUnsignedWidth w)
      match coerceExact cw lsh with
      | .error err => .error err
      | .ok fshC =>
        let inB : FlatQExpr .bool :=
          .binop (.compare false .lt) fshC (.const (BitVec.ofNat cw w))
        let fshW := mkResize false w fshC
        let fallback : FlatQExpr (.bits w) :=
          match kind with
          | .ashr => .unop (.resize true (m := w)) (.unop (.slice (w - 1) 1) fx)
          | _ => .const 0#w
        .ok (.ite inB (.binop op fx fshW) fallback)

/-- Combine two lowered math `ite` branches under condition `fc` and demand `d`. -/
def lowerIteMathVal (maxW : Nat) (d : Demand) (fc : FlatQExpr .bool)
    (la lb : MathLowered) : Except AgateErr MathLowered :=
  let r := la.rng.join lb.rng
  match r.isConst? with
  | some cv => .ok (mkConstMath cv d)
  | none =>
    match d with
    | .mod k =>
      match coerceMod k la, coerceMod k lb with
      | .ok fa, .ok fb => .ok ⟨r, .mod k, .ite fc fa fb⟩
      | .error e, _ => .error e | _, .error e => .error e
    | .exact =>
      match checkWidth maxW r with
      | .error e => .error e
      | .ok () =>
        let w := r.width; let s := r.isSigned
        match coerceExact w la, coerceExact w lb with
        | .ok fa, .ok fb => .ok ⟨r, .exact w s, .ite fc fa fb⟩
        | .error e, _ => .error e | _, .error e => .error e

/-- Lower `AExpr` into Quartz `FlatQExpr` under `LEnv` and top-down `Demand`. -/
def lowerExpr (maxW : Nat) (env : LEnv) (d : Demand) :
    {t : AType} → AExpr t → Except AgateErr (Lowered t)
  | _, .const c => .ok (.const c)
  | _, .natLit n => .ok (mkConstMath (n : Int) d)
  | _, .intLit z => .ok (mkConstMath z d)
  | _, .var t idx =>
    match t with
    | .base qt =>
      match lookupLEnv env idx with
      | some (.base t') =>
        if _h : t' = qt then .ok (.var qt idx)
        else .error (.varTypeMismatch idx (.base qt) (.base t'))
      | some e => .error (.varTypeMismatch idx (.base qt) e.toAType)
      | none => .error (.unboundVar idx)
    | .nat =>
      match lookupLEnv env idx with
      | some (.math .nat r m) => .ok ⟨r, m, .var (.bits m.width) idx⟩
      | some e => .error (.varTypeMismatch idx .nat e.toAType)
      | none => .error (.unboundVar idx)
    | .int =>
      match lookupLEnv env idx with
      | some (.math .int r m) => .ok ⟨r, m, .var (.bits m.width) idx⟩
      | some e => .error (.varTypeMismatch idx .int e.toAType)
      | none => .error (.unboundVar idx)
  -- Conversions
  | _, .toNat (w := w) e =>
    match lowerExpr maxW env .exact e with
    | .ok fe => .ok ⟨Interval.ofBvUnsigned w, .exact w false, fe⟩
    | .error err => .error err
  | _, .toInt (w := w) e =>
    match lowerExpr maxW env .exact e with
    | .ok fe => .ok ⟨Interval.ofBvSigned w, .exact w true, fe⟩
    | .error err => .error err
  | _, .natToInt e =>
    match lowerExpr maxW env d e with
    | .ok ml => .ok ml
    | .error err => .error err
  | _, .ofNat w e =>
    match lowerExpr maxW env (.mod w) e with
    | .ok ml => coerceMod w ml
    | .error err => .error err
  | _, .ofInt w e =>
    match lowerExpr maxW env (.mod w) e with
    | .ok ml => coerceMod w ml
    | .error err => .error err
  | _, .fitU w e =>
    match lowerExpr maxW env .exact e with
    | .ok ml =>
      if ml.rng.fitsUnsigned w then coerceMod w ml
      else .error (.fitOutOfBounds "fitU" w ml.rng.lo ml.rng.hi)
    | .error err => .error err
  | _, .fitS w e =>
    match lowerExpr maxW env .exact e with
    | .ok ml =>
      if ml.rng.fitsSigned w then coerceMod w ml
      else .error (.fitOutOfBounds "fitS" w ml.rng.lo ml.rng.hi)
    | .error err => .error err
  | _, .clampU w e =>
    match lowerExpr maxW env .exact e with
    | .error err => .error err
    | .ok ml => lowerClampUVal w ml
  | _, .clampS w e =>
    match lowerExpr maxW env .exact e with
    | .error err => .error err
    | .ok ml => lowerClampSVal maxW w ml
  -- Exact Nat operations
  | _, .natAdd a b =>
    match lowerExpr maxW env d a, lowerExpr maxW env d b with
    | .ok la, .ok lb => lowerAddSub maxW false d la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .natSub a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerNatSubVal maxW d la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .natMul a b =>
    match lowerExpr maxW env d a, lowerExpr maxW env d b with
    | .ok la, .ok lb => lowerMul maxW d la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .natMin a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerMinMax maxW false la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .natMax a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerMinMax maxW true la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .natDivPow2 k e =>
    match lowerExpr maxW env .exact e with
    | .error err => .error err
    | .ok le => lowerNatDivPow2Val k d le
  | _, .natModPow2 k e =>
    if k == 0 then .ok (mkConstMath 0 d)
    else match lowerExpr maxW env (.mod k) e with
    | .error err => .error err
    | .ok le =>
      let r := le.rng.emodPow2 k
      match r.isConst? with
      | some c => .ok (mkConstMath c d)
      | none =>
        match coerceMod k le with
        | .error err => .error err
        | .ok fk => .ok ⟨r, .exact k false, fk⟩
  | _, .natShlConst k e =>
    let dIn : Demand :=
      match d with | .mod m => if k < m then .mod (m - k) else .mod 0 | .exact => .exact
    match lowerExpr maxW env dIn e with
    | .ok le => lowerShlConstVal maxW k d le
    | .error err => .error err
  -- Exact Int operations
  | _, .intAdd a b =>
    match lowerExpr maxW env d a, lowerExpr maxW env d b with
    | .ok la, .ok lb => lowerAddSub maxW false d la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .intSub a b =>
    match lowerExpr maxW env d a, lowerExpr maxW env d b with
    | .ok la, .ok lb => lowerAddSub maxW true d la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .intMul a b =>
    match lowerExpr maxW env d a, lowerExpr maxW env d b with
    | .ok la, .ok lb => lowerMul maxW d la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .intMin a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerMinMax maxW false la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .intMax a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerMinMax maxW true la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .intNeg e =>
    match lowerExpr maxW env d e with
    | .error err => .error err
    | .ok le =>
      let r := le.rng.neg
      match r.isConst? with
      | some c => .ok (mkConstMath c d)
      | none =>
        match d with
        | .mod k =>
          match coerceMod k le with
          | .error err => .error err
          | .ok fe => .ok ⟨r, .mod k, .unop .opp fe⟩
        | .exact =>
          match checkWidth maxW r with
          | .error err => .error err
          | .ok () =>
            let w := r.width; let s := r.isSigned
            match coerceExact w le with
            | .error err => .error err
            | .ok fe => .ok ⟨r, .exact w s, .unop .opp fe⟩
  | _, .intNatAbs e =>
    match lowerExpr maxW env .exact e with
    | .error err => .error err
    | .ok le => lowerIntNatAbsVal maxW d le
  | _, .intEdivPow2 k e =>
    match lowerExpr maxW env .exact e with
    | .error err => .error err
    | .ok le => lowerIntEdivPow2Val k d le
  | _, .intEmodPow2 k e =>
    if k == 0 then .ok (mkConstMath 0 d)
    else match lowerExpr maxW env (.mod k) e with
    | .error err => .error err
    | .ok le =>
      let r := le.rng.emodPow2 k
      match r.isConst? with
      | some c => .ok (mkConstMath c d)
      | none =>
        match coerceMod k le with
        | .error err => .error err
        | .ok fk => .ok ⟨r, .exact k false, fk⟩
  | _, .intShlConst k e =>
    let dIn : Demand :=
      match d with | .mod m => if k < m then .mod (m - k) else .mod 0 | .exact => .exact
    match lowerExpr maxW env dIn e with
    | .ok le => lowerShlConstVal maxW k d le
    | .error err => .error err
  -- Comparisons
  | _, .natEq a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerCmp 0 la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .natLt a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerCmp 1 la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .natLe a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerCmp 2 la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .intEq a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerCmp 0 la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .intLt a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerCmp 1 la lb
    | .error e, _ => .error e | _, .error e => .error e
  | _, .intLe a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok la, .ok lb => lowerCmp 2 la lb
    | .error e, _ => .error e | _, .error e => .error e
  -- Hardware ops & Nat-indexed upgrades
  | _, .get p r i =>
    match lowerExpr maxW env .exact r, lowerExpr maxW env .exact i with
    | .ok fr, .ok fi => .ok (.get p fr fi)
    | .error e, _ => .error e | _, .error e => .error e
  | _, .getNat (n := n) arr i =>
    match lowerExpr maxW env .exact arr, lowerExpr maxW env .exact i with
    | .ok farr, .ok li =>
      let wi := li.rng.width
      match coerceExact wi li with
      | .ok fi => .ok (.get (.array n .hole wi) farr (.binop .mkPair fi (.const 0#0)))
      | .error err => .error err
    | .error e, _ => .error e | _, .error e => .error e
  | _, .shNat kind x sh =>
    match lowerExpr maxW env .exact x, lowerExpr maxW env .exact sh with
    | .ok fx, .ok lsh => lowerShNatVal kind fx lsh
    | .error err, _ => .error err | _, .error err => .error err
  | _, .qUnop op e =>
    match lowerExpr maxW env .exact e with
    | .ok fe => .ok (.unop op fe)
    | .error err => .error err
  | _, .qBinop op a b =>
    match lowerExpr maxW env .exact a, lowerExpr maxW env .exact b with
    | .ok fa, .ok fb => .ok (.binop op fa fb)
    | .error e, _ => .error e | _, .error e => .error e
  | t, .ite c a b =>
    match t, a, b with
    | .base qt, a, b =>
      match refineLEnv env c true, refineLEnv env c false with
      | none, none => .ok (.const qt.default)
      | none, some envF => lowerExpr maxW envF .exact b
      | some envT, none => lowerExpr maxW envT .exact a
      | some envT, some envF =>
        match lowerExpr maxW env .exact c,
              lowerExpr maxW envT .exact a, lowerExpr maxW envF .exact b with
        | .ok fc, .ok fa, .ok fb => .ok (.ite fc fa fb)
        | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
    | .nat, a, b =>
      match refineLEnv env c true, refineLEnv env c false with
      | none, none => .ok (mkConstMath 0 d)
      | none, some envF => lowerExpr maxW envF d b
      | some envT, none => lowerExpr maxW envT d a
      | some envT, some envF =>
        match lowerExpr maxW env .exact c, lowerExpr maxW envT d a, lowerExpr maxW envF d b with
        | .ok fc, .ok la, .ok lb => lowerIteMathVal maxW d fc la lb
        | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
    | .int, a, b =>
      match refineLEnv env c true, refineLEnv env c false with
      | none, none => .ok (mkConstMath 0 d)
      | none, some envF => lowerExpr maxW envF d b
      | some envT, none => lowerExpr maxW envT d a
      | some envT, some envF =>
        match lowerExpr maxW env .exact c, lowerExpr maxW envT d a, lowerExpr maxW envF d b with
        | .ok fc, .ok la, .ok lb => lowerIteMathVal maxW d fc la lb
        | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
  | _, .call fidx e =>
    match lowerExpr maxW env .exact e with
    | .ok fe => .ok (.call fidx fe)
    | .error err => .error err

/-- Helper to combine two `ELowered` math branches under `ite` or `case`. -/
def joinMathE (maxW : Nat) (d : Demand)
    (mkNode : ∀ {qt}, FlatQEExpr qt → FlatQEExpr qt → FlatQEExpr qt)
    (la lb : MathELowered) : Except AgateErr MathELowered :=
  let r := la.rng.join lb.rng
  match d with
  | .mod k =>
    match coerceEMod k la, coerceEMod k lb with
    | .ok fa, .ok fb => .ok ⟨r, .mod k, mkNode fa fb⟩
    | .error e, _ => .error e | _, .error e => .error e
  | .exact =>
    match checkWidth maxW r with
    | .error e => .error e
    | .ok () =>
      let w := r.width; let s := r.isSigned
      match coerceEExact w la, coerceEExact w lb with
      | .ok fa, .ok fb => .ok ⟨r, .exact w s, mkNode fa fb⟩
      | .error e, _ => .error e | _, .error e => .error e

/-- Wrap a `letE` around an `ELowered` body. -/
def wrapLetE (h : String) {qt : QType} (a : FlatQExpr qt) :
    {t : AType} → ELowered t → ELowered t
  | .base _, b => .letE h a b
  | .nat,    b => ⟨b.rng, b.mode, .letE h a b.expr⟩
  | .int,    b => ⟨b.rng, b.mode, .letE h a b.expr⟩

/-- Wrap a `bind` around an `ELowered` body. -/
def wrapBind (h : String) {qt : QType} (a : FlatQEExpr qt) :
    {t : AType} → ELowered t → ELowered t
  | .base _, b => .bind h a b
  | .nat,    b => ⟨b.rng, b.mode, .bind h a b.expr⟩
  | .int,    b => ⟨b.rng, b.mode, .bind h a b.expr⟩

/-- Lower `AEExpr` into Quartz `FlatQEExpr` under `LEnv` and top-down `Demand`. -/
def lowerEExpr (maxW : Nat) (env : LEnv) (d : Demand) :
    {t : AType} → AEExpr t → Except AgateErr (ELowered t)
  | t, .ret e =>
    match t, e with
    | .base _, e =>
      match lowerExpr maxW env .exact e with
      | .ok fe => .ok (.ret fe)
      | .error err => .error err
    | .nat, e =>
      match lowerExpr maxW env d e with
      | .ok ml => .ok ⟨ml.rng, ml.mode, .ret ml.expr⟩
      | .error err => .error err
    | .int, e =>
      match lowerExpr maxW env d e with
      | .ok ml => .ok ⟨ml.rng, ml.mode, .ret ml.expr⟩
      | .error err => .error err
  | _, .letE h (tx := tx) a body =>
    match tx, a with
    | .base qt, a =>
      match lowerExpr maxW env .exact a, lowerEExpr maxW (.base qt :: env) d body with
      | .ok fa, .ok fb => .ok (wrapLetE h fa fb)
      | .error e, _ => .error e | _, .error e => .error e
    | .nat, a =>
      let dA := (varDemandEExpr 4 0 d body).getD .exact
      match lowerExpr maxW env dA a with
      | .error err => .error err
      | .ok la =>
        match lowerEExpr maxW (.math .nat la.rng la.mode :: env) d body with
        | .ok fb => .ok (wrapLetE h la.expr fb)
        | .error err => .error err
    | .int, a =>
      let dA := (varDemandEExpr 4 0 d body).getD .exact
      match lowerExpr maxW env dA a with
      | .error err => .error err
      | .ok la =>
        match lowerEExpr maxW (.math .int la.rng la.mode :: env) d body with
        | .ok fb => .ok (wrapLetE h la.expr fb)
        | .error err => .error err
  | _, .bind h (tx := tx) a body =>
    match tx, a with
    | .base qt, a =>
      match lowerEExpr maxW env .exact a, lowerEExpr maxW (.base qt :: env) d body with
      | .ok fa, .ok fb => .ok (wrapBind h fa fb)
      | .error e, _ => .error e | _, .error e => .error e
    | .nat, a =>
      let dA := (varDemandEExpr 4 0 d body).getD .exact
      match lowerEExpr maxW env dA a with
      | .error err => .error err
      | .ok la =>
        match lowerEExpr maxW (.math .nat la.rng la.mode :: env) d body with
        | .ok fb => .ok (wrapBind h la.expr fb)
        | .error err => .error err
    | .int, a =>
      let dA := (varDemandEExpr 4 0 d body).getD .exact
      match lowerEExpr maxW env dA a with
      | .error err => .error err
      | .ok la =>
        match lowerEExpr maxW (.math .int la.rng la.mode :: env) d body with
        | .ok fb => .ok (wrapBind h la.expr fb)
        | .error err => .error err
  | t, .ite c a b =>
    match t, a, b with
    | .base qt, a, b =>
      match refineLEnv env c true, refineLEnv env c false with
      | none, none => .ok (.ret (.const qt.default))
      | none, some envF => lowerEExpr maxW envF .exact b
      | some envT, none => lowerEExpr maxW envT .exact a
      | some envT, some envF =>
        match lowerExpr maxW env .exact c,
              lowerEExpr maxW envT .exact a, lowerEExpr maxW envF .exact b with
        | .ok fc, .ok fa, .ok fb => .ok (.ite fc fa fb)
        | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
    | .nat, a, b =>
      match refineLEnv env c true, refineLEnv env c false with
      | none, none =>
        let mc := mkConstMath 0 d
        .ok ⟨mc.rng, mc.mode, .ret mc.expr⟩
      | none, some envF => lowerEExpr maxW envF d b
      | some envT, none => lowerEExpr maxW envT d a
      | some envT, some envF =>
        match lowerExpr maxW env .exact c, lowerEExpr maxW envT d a, lowerEExpr maxW envF d b with
        | .ok fc, .ok la, .ok lb => joinMathE maxW d (fun fa fb => .ite fc fa fb) la lb
        | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
    | .int, a, b =>
      match refineLEnv env c true, refineLEnv env c false with
      | none, none =>
        let mc := mkConstMath 0 d
        .ok ⟨mc.rng, mc.mode, .ret mc.expr⟩
      | none, some envF => lowerEExpr maxW envF d b
      | some envT, none => lowerEExpr maxW envT d a
      | some envT, some envF =>
        match lowerExpr maxW env .exact c, lowerEExpr maxW envT d a, lowerEExpr maxW envF d b with
        | .ok fc, .ok la, .ok lb => joinMathE maxW d (fun fa fb => .ite fc fa fb) la lb
        | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
  | t, .case (l := l) (r := r) s onL onR =>
    match t, onL, onR with
    | .base _, onL, onR =>
      match lowerExpr maxW env .exact s, lowerEExpr maxW (.base l :: env) .exact onL,
            lowerEExpr maxW (.base r :: env) .exact onR with
      | .ok fs, .ok fL, .ok fR => .ok (.case fs fL fR)
      | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
    | .nat, onL, onR =>
      match lowerExpr maxW env .exact s, lowerEExpr maxW (.base l :: env) d onL,
            lowerEExpr maxW (.base r :: env) d onR with
      | .ok fs, .ok fL, .ok fR => joinMathE maxW d (fun fa fb => .case fs fa fb) fL fR
      | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
    | .int, onL, onR =>
      match lowerExpr maxW env .exact s, lowerEExpr maxW (.base l :: env) d onL,
            lowerEExpr maxW (.base r :: env) d onR with
      | .ok fs, .ok fL, .ok fR => joinMathE maxW d (fun fa fb => .case fs fa fb) fL fR
      | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
  | _, .upd p i s v =>
    match lowerExpr maxW env .exact i, lowerExpr maxW env .exact s, lowerExpr maxW env .exact v with
    | .ok fi, .ok fs, .ok fv => .ok (.upd p fi fs fv)
    | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e
  | _, .updNat (n := n) i arr v =>
    match lowerExpr maxW env .exact i,
          lowerExpr maxW env .exact arr, lowerExpr maxW env .exact v with
    | .ok li, .ok farr, .ok fv =>
      let wi := li.rng.width
      match coerceExact wi li with
      | .ok fi => .ok (.upd (.array n .hole wi) (.binop .mkPair fi (.const 0#0)) farr fv)
      | .error err => .error err
    | .error e, _, _ => .error e | _, .error e, _ => .error e | _, _, .error e => .error e

/-- Compile an `AEExpr (.base b)` function body taking a single `QType` argument `a`. -/
def compileAgateBody (maxW : Nat := defaultMaxWidth) {a b : QType}
    (body : AEExpr (.base b)) : Except AgateErr (FlatQEExpr b) :=
  lowerEExpr maxW [.base a] .exact body

/-- Compile an entire Agate `AFns a b` telescope into Quartz `DbWf.FlatQFns a b`. -/
def compileAgate (maxW : Nat := defaultMaxWidth) :
    {a b : QType} → AFns a b → Except AgateErr (FlatQFns a b)
  | _, _, .letFn (fa := fa) fnH argH body cont =>
    match lowerEExpr maxW [.base fa] .exact body, compileAgate maxW cont with
    | .ok fbody, .ok fcont => .ok (.letFn (fa := fa) fnH argH fbody fcont)
    | .error e, _ => .error e | _, .error e => .error e
  | _, _, .retFn (a := a) fnH argH body =>
    match lowerEExpr maxW [.base a] .exact body with
    | .ok fbody => .ok (.retFn fnH argH fbody)
    | .error err => .error err

end

end LeanQbe.T.Examples.Quartz.Agate
