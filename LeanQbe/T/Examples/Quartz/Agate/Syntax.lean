/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.DbWf

/-!
# Agate (`QHigh`) High-Level Hardware IR & Mathematical Semantics (`Agate.Syntax`)

First-order de Bruijn frontend IR layered strictly above Quartz's core `QType`/`QExpr`/`QFns`:
- **Types (`AType`):** every Quartz hardware type (`base t`) plus exact mathematical `nat` (`Nat`)
  and `int` (`Int`) combinational intermediates; module boundaries (`AFns`) remain `QType`.
- **Operations:** exact `Nat`/`Int` arithmetic (`+`, `-`, `*`, `min`, `max`, unary `-`, `natAbs`),
  zero-gate power-of-two `ediv`/`emod`/`shl`, comparisons, checked/wrapping/saturating conversions
  (`toNat`, `toInt`, `ofNat`, `ofInt`, `fitU`, `fitS`, `clampU`, `clampS`), `Nat`-indexed array
  reads/updates (`getNat`, `updNat`), and `Nat`-amount shifts (`shNat`), alongside full Quartz
  `QUnop`, `QBinop`, `QPath`, `ite`, `letE`, `bind`, `case`, and submodule `call`.
- **Semantics (`interp`):** direct exact Lean `Nat`/`Int` + `BitVec` denotational semantics.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Agate

open LeanQbe.T.Examples.Quartz

@[expose] public section

/-! ## 1. High-Level Types (`AType`) -/

/-- Agate type universe: Quartz hardware types plus mathematical `Nat` and `Int`. -/
inductive AType where
  | base (t : QType)
  | nat
  | int
  deriving DecidableEq

/-- Denotational Lean type of an `AType`. -/
@[reducible] def AType.interp : AType → Type
  | .base t => t.interp
  | .nat    => Nat
  | .int    => Int

/-- Default value of an `AType`. -/
def AType.default : (t : AType) → t.interp
  | .base t => t.default
  | .nat    => 0
  | .int    => 0

/-- Shift direction selector for `Nat`-amount hardware shifts (`shNat`). -/
inductive AShiftKind where
  | shl | lshr | ashr
  deriving DecidableEq, BEq

/-- Semantic evaluation of `AShiftKind` on a `BitVec w` and exact `Nat` shift amount. -/
def AShiftKind.eval {w : Nat} : AShiftKind → BitVec w → Nat → BitVec w
  | .shl,  x, s => x <<< s
  | .lshr, x, s => x >>> s
  | .ashr, x, s => x.sshiftRight s

/-- Saturating unsigned clamp of `n : Nat` into `[0, 2^w - 1]`. -/
def clampNatVal (w n : Nat) : BitVec w :=
  BitVec.ofNat w (min n (2 ^ w - 1))

/-- Saturating signed clamp of `z : Int` into `[-2^(w-1), 2^(w-1) - 1]` (or `0#0` for `w = 0`). -/
def clampIntVal (w : Nat) (z : Int) : BitVec w :=
  if w == 0 then 0#w
  else
    let lo : Int := -((2 ^ (w - 1) : Nat) : Int)
    let hi : Int := ((2 ^ (w - 1) : Nat) : Int) - 1
    BitVec.ofInt w (min (max z lo) hi)

/-! ## 2. First-Order De Bruijn AST (`AExpr`, `AEExpr`, `AFns`) -/

section
set_option genSizeOf false
set_option genSizeOfSpec false

/-- Purely combinational Agate expression indexed by `AType`. -/
inductive AExpr : AType → Type where
  | const       {t : QType} (c : t.interp) : AExpr (.base t)
  | natLit      (n : Nat) : AExpr .nat
  | intLit      (z : Int) : AExpr .int
  | var         (t : AType) (idx : Nat) : AExpr t
  -- Conversions between BitVec and Nat/Int
  | toNat       {w : Nat} (e : AExpr (.base (.bits w))) : AExpr .nat
  | toInt       {w : Nat} (e : AExpr (.base (.bits w))) : AExpr .int
  | natToInt    (e : AExpr .nat) : AExpr .int
  | ofNat       (w : Nat) (e : AExpr .nat) : AExpr (.base (.bits w))
  | ofInt       (w : Nat) (e : AExpr .int) : AExpr (.base (.bits w))
  | fitU        (w : Nat) (e : AExpr .nat) : AExpr (.base (.bits w))
  | fitS        (w : Nat) (e : AExpr .int) : AExpr (.base (.bits w))
  | clampU      (w : Nat) (e : AExpr .nat) : AExpr (.base (.bits w))
  | clampS      (w : Nat) (e : AExpr .int) : AExpr (.base (.bits w))
  -- Exact Nat operations
  | natAdd      (a b : AExpr .nat) : AExpr .nat
  | natSub      (a b : AExpr .nat) : AExpr .nat
  | natMul      (a b : AExpr .nat) : AExpr .nat
  | natMin      (a b : AExpr .nat) : AExpr .nat
  | natMax      (a b : AExpr .nat) : AExpr .nat
  | natDivPow2  (k : Nat) (e : AExpr .nat) : AExpr .nat
  | natModPow2  (k : Nat) (e : AExpr .nat) : AExpr .nat
  | natShlConst (k : Nat) (e : AExpr .nat) : AExpr .nat
  -- Exact Int operations
  | intAdd      (a b : AExpr .int) : AExpr .int
  | intSub      (a b : AExpr .int) : AExpr .int
  | intMul      (a b : AExpr .int) : AExpr .int
  | intMin      (a b : AExpr .int) : AExpr .int
  | intMax      (a b : AExpr .int) : AExpr .int
  | intNeg      (e : AExpr .int) : AExpr .int
  | intNatAbs   (e : AExpr .int) : AExpr .nat
  | intEdivPow2 (k : Nat) (e : AExpr .int) : AExpr .int
  | intEmodPow2 (k : Nat) (e : AExpr .int) : AExpr .nat
  | intShlConst (k : Nat) (e : AExpr .int) : AExpr .int
  -- Comparisons (producing Quartz bool = BitVec 1)
  | natEq       (a b : AExpr .nat) : AExpr (.base .bool)
  | natLt       (a b : AExpr .nat) : AExpr (.base .bool)
  | natLe       (a b : AExpr .nat) : AExpr (.base .bool)
  | intEq       (a b : AExpr .int) : AExpr (.base .bool)
  | intLt       (a b : AExpr .int) : AExpr (.base .bool)
  | intLe       (a b : AExpr .int) : AExpr (.base .bool)
  -- Hardware operations & Nat-indexed upgrades
  | get         {t : QType} (p : QPath) (r : AExpr (.base (p.plug t)))
      (idx : AExpr (.base p.indices)) : AExpr (.base t)
  | getNat      {t : QType} {n : Nat} (arr : AExpr (.base (.array t n)))
      (idx : AExpr .nat) : AExpr (.base t)
  | shNat       (kind : AShiftKind) {w : Nat} (x : AExpr (.base (.bits w)))
      (sh : AExpr .nat) : AExpr (.base (.bits w))
  | qUnop       {t1 t : QType} (op : QUnop t1 t) (e : AExpr (.base t1)) : AExpr (.base t)
  | qBinop      {t1 t2 t : QType} (op : QBinop t1 t2 t)
      (a : AExpr (.base t1)) (b : AExpr (.base t2)) : AExpr (.base t)
  | ite         {t : AType} (c : AExpr (.base .bool)) (a b : AExpr t) : AExpr t
  | call        {a t : QType} (fidx : Nat) (e : AExpr (.base a)) : AExpr (.base t)

/-- Extended Agate expression (`letE`, `bind`, `ite`, `case`, `upd`, `updNat`). -/
inductive AEExpr : AType → Type where
  | ret    {t : AType} (e : AExpr t) : AEExpr t
  | letE   (h : String) {tx t : AType} (a : AExpr tx) (body : AEExpr t) : AEExpr t
  | bind   (h : String) {tx t : AType} (a : AEExpr tx) (body : AEExpr t) : AEExpr t
  | ite    {t : AType} (c : AExpr (.base .bool)) (a b : AEExpr t) : AEExpr t
  | case   {l r : QType} {t : AType} (s : AExpr (.base (.either l r)))
      (onL onR : AEExpr t) : AEExpr t
  | upd    {t : QType} (p : QPath) (i : AExpr (.base p.indices))
      (s : AExpr (.base (p.plug t))) (v : AExpr (.base t)) : AEExpr (.base (p.plug t))
  | updNat {t : QType} {n : Nat} (i : AExpr .nat)
      (arr : AExpr (.base (.array t n))) (v : AExpr (.base t)) : AEExpr (.base (.array t n))

/-- Non-recursive telescope of Agate functions with fixed-width `QType` module boundaries. -/
inductive AFns : QType → QType → Type where
  | letFn {fa fb a b : QType} (fnH argH : String)
      (body : AEExpr (.base fb)) (cont : AFns a b) : AFns a b
  | retFn {a b : QType} (fnH argH : String) (body : AEExpr (.base b)) : AFns a b

end

/-! ## 3. Exact Mathematical Denotational Semantics (`interp`) -/

/-- Variable valuation environment for `AExpr`/`AEExpr`. -/
abbrev AVarEnv := List (Σ t : AType, t.interp)

/-- Function valuation environment matching `DbWf.FlatFnEnv QType.interpFn`. -/
abbrev AFnEnv := FlatFnEnv QType.interpFn

/-- Look up de Bruijn variable `idx` in `envV`, returning `t.default` on mismatch. -/
def lookupAVar (envV : AVarEnv) (idx : Nat) (t : AType) : t.interp :=
  match envV, idx with
  | [], _ => t.default
  | hd :: _, 0 => if h : hd.1 = t then h ▸ hd.2 else t.default
  | _ :: tl, n + 1 => lookupAVar tl n t

/-- Look up de Bruijn function `fidx` in `envF` and apply to `arg`. -/
def lookupACall (envF : AFnEnv) (fidx : Nat) {a t : QType} (arg : a.interp) : t.interp :=
  match envF, fidx with
  | [], _ => t.default
  | hd :: _, 0 =>
    if ha : hd.1.1 = a then
      if ht : hd.1.2 = t then (ha ▸ ht ▸ hd.2) arg else t.default
    else t.default
  | _ :: tl, n + 1 => lookupACall tl n arg

/-- Exact mathematical interpreter for `AExpr`. -/
def AExpr.interp (envV : AVarEnv) (envF : AFnEnv) : {t : AType} → AExpr t → t.interp
  | _, .const c          => c
  | _, .natLit n         => n
  | _, .intLit z         => z
  | _, .var t idx        => lookupAVar envV idx t
  | _, .toNat e          => (e.interp envV envF).toNat
  | _, .toInt e          => (e.interp envV envF).toInt
  | _, .natToInt e       => (e.interp envV envF : Int)
  | _, .ofNat w e        => BitVec.ofNat w (e.interp envV envF)
  | _, .ofInt w e        => BitVec.ofInt w (e.interp envV envF)
  | _, .fitU w e         => BitVec.ofNat w (e.interp envV envF)
  | _, .fitS w e         => BitVec.ofInt w (e.interp envV envF)
  | _, .clampU w e       => clampNatVal w (e.interp envV envF)
  | _, .clampS w e       => clampIntVal w (e.interp envV envF)
  | _, .natAdd a b       => a.interp envV envF + b.interp envV envF
  | _, .natSub a b       => a.interp envV envF - b.interp envV envF
  | _, .natMul a b       => a.interp envV envF * b.interp envV envF
  | _, .natMin a b       => min (a.interp envV envF) (b.interp envV envF)
  | _, .natMax a b       => max (a.interp envV envF) (b.interp envV envF)
  | _, .natDivPow2 k e   => e.interp envV envF / 2 ^ k
  | _, .natModPow2 k e   => e.interp envV envF % 2 ^ k
  | _, .natShlConst k e  => e.interp envV envF * 2 ^ k
  | _, .intAdd a b       => a.interp envV envF + b.interp envV envF
  | _, .intSub a b       => a.interp envV envF - b.interp envV envF
  | _, .intMul a b       => a.interp envV envF * b.interp envV envF
  | _, .intMin a b       => min (a.interp envV envF) (b.interp envV envF)
  | _, .intMax a b       => max (a.interp envV envF) (b.interp envV envF)
  | _, .intNeg e         => -(e.interp envV envF)
  | _, .intNatAbs e      => (e.interp envV envF).natAbs
  | _, .intEdivPow2 k e  => e.interp envV envF / ((2 ^ k : Nat) : Int)
  | _, .intEmodPow2 k e  => (e.interp envV envF % ((2 ^ k : Nat) : Int)).toNat
  | _, .intShlConst k e  => e.interp envV envF * ((2 ^ k : Nat) : Int)
  | _, .natEq a b        => BitVec.ofBool (a.interp envV envF == b.interp envV envF)
  | _, .natLt a b        => BitVec.ofBool (decide (a.interp envV envF < b.interp envV envF))
  | _, .natLe a b        => BitVec.ofBool (decide (a.interp envV envF ≤ b.interp envV envF))
  | _, .intEq a b        => BitVec.ofBool (a.interp envV envF == b.interp envV envF)
  | _, .intLt a b        => BitVec.ofBool (decide (a.interp envV envF < b.interp envV envF))
  | _, .intLe a b        => BitVec.ofBool (decide (a.interp envV envF ≤ b.interp envV envF))
  | _, .get p r i        => p.get (r.interp envV envF) (i.interp envV envF)
  | _, .getNat (t := t) arr i => (arr.interp envV envF).getD t.default (i.interp envV envF)
  | _, .shNat kind x sh  => kind.eval (x.interp envV envF) (sh.interp envV envF)
  | _, .qUnop op e       => op.interp (e.interp envV envF)
  | _, .qBinop op a b    => op.interp (a.interp envV envF) (b.interp envV envF)
  | _, .ite c a b        =>
    if c.interp envV envF != 0#1 then a.interp envV envF else b.interp envV envF
  | _, .call fidx e      => lookupACall envF fidx (e.interp envV envF)

/-- Exact mathematical interpreter for `AEExpr`. -/
def AEExpr.interp (envV : AVarEnv) (envF : AFnEnv) : {t : AType} → AEExpr t → t.interp
  | _, .ret e => e.interp envV envF
  | _, .letE _ (tx := tx) a body =>
    let v := a.interp envV envF
    body.interp (⟨tx, v⟩ :: envV) envF
  | _, .bind _ (tx := tx) a body =>
    let v := a.interp envV envF
    body.interp (⟨tx, v⟩ :: envV) envF
  | _, .ite c a b =>
    if c.interp envV envF != 0#1 then a.interp envV envF else b.interp envV envF
  | _, .case (l := l) (r := r) s onL onR =>
    match s.interp envV envF with
    | .inl v => onL.interp (⟨.base l, v⟩ :: envV) envF
    | .inr v => onR.interp (⟨.base r, v⟩ :: envV) envF
  | _, .upd p i s v =>
    p.upd (s.interp envV envF) (i.interp envV envF) (fun _ => v.interp envV envF)
  | _, .updNat i arr v =>
    (arr.interp envV envF).set (i.interp envV envF) (v.interp envV envF)

/-- Exact mathematical interpreter for `AFns`. -/
def AFns.interp (envF : AFnEnv) : {a b : QType} → AFns a b → a.interp → b.interp
  | _, _, .letFn (fa := fa) (fb := fb) _ _ body cont =>
    let f : QType.interpFn fa fb := fun x => body.interp [⟨.base fa, x⟩] envF
    cont.interp (⟨(fa, fb), f⟩ :: envF)
  | _, _, .retFn (a := a) _ _ body =>
    fun x => body.interp [⟨.base a, x⟩] envF

end

end LeanQbe.T.Examples.Quartz.Agate
