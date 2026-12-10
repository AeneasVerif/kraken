/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Reify
import Init.Omega
public meta import Lean
public meta import SundanceTactic.Reify

/-!
# Pre-reification `Nat → Int` normalization for `by sundance` (`SundanceTactic/Preprocess.lean`)

Runs in pure `MetaM` (`SymM` with `Sym.ExprPtr` memoization) between `negateGoal` and `reifyHyps`
when `sundance.preprocessNat` is `true` (the default), emitting zero new `CPC1` `PROB` opcodes:
* `Nat` literals, `Nat.succ`, `+`, and linear `k * a` / `a * k` lift directly to `Int` LIA terms;
* truncated `a - b` (`Nat`) lifts to an `Int` atom `@natAtom (a - b)` constrained by one
  deduplicated `natSub_spec` disjunction and non-negativity;
* unary `f : Nat → Nat`, `f : Nat → Int`, and `P : Nat → Prop` applications lift to `Int → Int`
  function symbols (`@natLiftNatFn f`, `@natLiftIntFn f`, `@natLiftPred P`) with implicit heads so
  `Reify.reifyApp` registers zero `usort`s;
* `ite`, non-dependent `dite` and `cond` have their condition and branches lifted (`cond (decide p)`
  and `Nat`-valued `ite`/`dite` become an `Int` `ite` with instance `liftDec`); `max`/`min`
  on `Int` lift their arguments. None of these is recorded as a UF call;
* remaining `Nat` terms and `Nat`-domain propositions/terms become `@natAtom`, `@natPropAtom`, or
  `@natIntAtom` atoms (with deduplicated `0 ≤ @natAtom e`), keeping `Nat` out of `Goal.sorts`.
-/

set_option autoImplicit false

namespace SundanceTactic

/-! ## Kernel-facing lifting helpers (`<= std3`) -/

/-- Opaque `Int` atom for a `Nat` term outside `{lit, succ, +, k * ·, f a}`. Keeping `n`
implicit prevents `Reify.reifyApp` from registering `Nat` as an uninterpreted sort. -/
public def natAtom {n : Nat} : Int := Int.ofNat n

public theorem natAtom_eq (n : Nat) : Int.ofNat n = @natAtom n := by
  unfold natAtom; rfl

public theorem natAtom_nonneg (n : Nat) : Int.ofNat 0 ≤ @natAtom n := by
  unfold natAtom; exact Int.natCast_nonneg n

/-- Truncated `Nat` subtraction specification over lifted `Int` operands (using `≤`/`<` so zero
`Int` disequality splits are needed). -/
public theorem natSub_spec {a b : Nat} {za zb : Int}
    (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    ((zb ≤ za ∧ (@natAtom (a - b) ≤ za - zb ∧ za - zb ≤ @natAtom (a - b))) ∨
      (za < zb ∧ @natAtom (a - b) ≤ Int.ofNat 0)) := by
  subst ha hb; unfold natAtom
  change (((b : Int) ≤ (a : Int) ∧
      (((a - b : Nat) : Int) ≤ (a : Int) - (b : Int) ∧
        (a : Int) - (b : Int) ≤ ((a - b : Nat) : Int))) ∨
    ((a : Int) < (b : Int) ∧ ((a - b : Nat) : Int) ≤ 0))
  omega

/-- `Int → Int` lifting of a unary `Nat → Int` function (`f` implicit so `Reify.reifyApp`
registers `@natLiftIntFn f : Int → Int` with zero uninterpreted sorts). -/
public def natLiftIntFn {f : Nat → Int} (z : Int) : Int := f z.toNat

public theorem natLiftIntFn_eq {f : Nat → Int} {a : Nat} {za : Int}
    (ha : Int.ofNat a = za) : f a = @natLiftIntFn f za := by
  subst ha; unfold natLiftIntFn; rfl

/-- `Int → Int` lifting of a unary `Nat → Nat` function (`f` implicit so `Reify.reifyApp`
registers `@natLiftNatFn f : Int → Int` with zero uninterpreted sorts). -/
public def natLiftNatFn {f : Nat → Nat} (z : Int) : Int := Int.ofNat (f z.toNat)

public theorem natLiftNatFn_eq {f : Nat → Nat} {a : Nat} {za : Int}
    (ha : Int.ofNat a = za) : Int.ofNat (f a) = @natLiftNatFn f za := by
  subst ha; unfold natLiftNatFn; rfl

public theorem natLiftNatFn_nonneg (f : Nat → Nat) (z : Int) :
    Int.ofNat 0 ≤ @natLiftNatFn f z := by
  unfold natLiftNatFn; exact Int.natCast_nonneg (f z.toNat)

/-- `Int → Int` indicator lifting of a unary `Nat → Prop` predicate (`P` implicit so
`Reify.reifyApp` registers `@natLiftPred P : Int → Int` with zero uninterpreted sorts). -/
public noncomputable def natLiftPred {P : Nat → Prop} (z : Int) : Int :=
  @ite _ (P z.toNat) (Classical.propDecidable (P z.toNat)) (Int.ofNat 1) (Int.ofNat 0)

public theorem natLiftPred_eq {P : Nat → Prop} {a : Nat} {za : Int}
    (ha : Int.ofNat a = za) : P a = (Int.ofNat 1 ≤ @natLiftPred P za) := by
  subst ha; apply propext; dsimp only [natLiftPred, Int.toNat]; split <;> simp [*]

/-- Opaque `Prop` atom wrapper for multi-argument `Nat`-domain predicates outside LIA/unary UF. -/
public def natPropAtom {p : Prop} : Prop := p

public theorem natPropAtom_eq (p : Prop) : p = @natPropAtom p := by
  unfold natPropAtom; rfl

/-- Opaque `Int` atom wrapper for multi-argument `Nat`-domain `Int` applications. -/
public def natIntAtom {z : Int} : Int := z

public theorem natIntAtom_eq (z : Int) : z = @natIntAtom z := by
  unfold natIntAtom; rfl

public theorem lift_natSucc {a : Nat} {za : Int} (ha : Int.ofNat a = za) :
    Int.ofNat (Nat.succ a) = za + Int.ofNat 1 := by
  subst ha; change ((a + 1 : Nat) : Int) = (a : Int) + 1; omega

public theorem lift_natAdd {a b : Nat} {za zb : Int}
    (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    Int.ofNat (a + b) = za + zb := by
  subst ha hb; change ((a + b : Nat) : Int) = (a : Int) + (b : Int); omega

public theorem lift_natMul {a b : Nat} {za zb : Int}
    (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    Int.ofNat (a * b) = za * zb := by
  subst ha hb; exact Int.natCast_mul a b

public theorem lift_natLe {a b : Nat} {za zb : Int}
    (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    (a ≤ b) = (za ≤ zb) := by
  subst ha hb; apply propext; change (a ≤ b) ↔ ((a : Int) ≤ (b : Int)); omega

public theorem lift_natLt {a b : Nat} {za zb : Int}
    (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    (a < b) = (za < zb) := by
  subst ha hb; apply propext; change (a < b) ↔ ((a : Int) < (b : Int)); omega

public theorem lift_natEq {a b : Nat} {za zb : Int}
    (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    (a = b) = (za ≤ zb ∧ zb ≤ za) := by
  subst ha hb; apply propext
  change (a = b) ↔ ((a : Int) ≤ (b : Int) ∧ (b : Int) ≤ (a : Int))
  omega

public theorem lift_intEq {a₁ a₂ b₁ b₂ : Int} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (a₁ = b₁) = (a₂ ≤ b₂ ∧ b₂ ≤ a₂) := by
  subst ha hb; apply propext; omega

public theorem int_trichotomy (u v : Int) : (u = v) ∨ (u < v ∨ v < u) := by
  omega

public theorem congr_imp {a₁ a₂ b₁ b₂ : Prop} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (a₁ → b₁) = (a₂ → b₂) := by
  subst ha hb; rfl

public theorem hyp_cast {p p' : Prop} (h : p = p') (hp : p) : p' :=
  h ▸ hp

universe u

/-- A `Decidable` instance transported along a rewrite `c = c'` of an `if` condition. -/
public def liftDec {c c' : Prop} (h : c = c') (i : Decidable c) : Decidable c' := h ▸ i

public theorem lift_ite {α : Sort u} {c c' : Prop} {i : Decidable c} {a a' b b' : α}
    (hc : c = c') (ha : a = a') (hb : b = b') :
    @ite α c i a b = @ite α c' (liftDec hc i) a' b' := by
  subst hc ha hb; rfl

public theorem lift_dite {α : Sort u} {c c' : Prop} {i : Decidable c} {a a' b b' : α}
    (hc : c = c') (ha : a = a') (hb : b = b') :
    @dite α c i (fun _ => a) (fun _ => b) = @ite α c' (liftDec hc i) a' b' := by
  subst hc ha hb; rfl

public theorem lift_condDecide {α : Sort u} {p p' : Prop} {i : Decidable p} {a a' b b' : α}
    (hp : p = p') (ha : a = a') (hb : b = b') :
    cond (@decide p i) a b = @ite α p' (liftDec hp i) a' b' := by
  subst hp ha hb; cases i <;> rfl

public theorem lift_natIte {c c' : Prop} {i : Decidable c} {a b : Nat} {za zb : Int}
    (hc : c = c') (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    Int.ofNat (@ite Nat c i a b) = @ite Int c' (liftDec hc i) za zb := by
  subst hc ha hb; cases i <;> rfl

public theorem lift_natCondDecide {p p' : Prop} {i : Decidable p} {a b : Nat} {za zb : Int}
    (hp : p = p') (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    Int.ofNat (cond (@decide p i) a b) = @ite Int p' (liftDec hp i) za zb := by
  subst hp ha hb; cases i <;> rfl

public theorem lift_natCond {c : Bool} {a b : Nat} {za zb : Int}
    (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    Int.ofNat (cond c a b) = cond c za zb := by
  subst ha hb; cases c <;> rfl

public theorem lift_natDite {c c' : Prop} {i : Decidable c} {a b : Nat} {za zb : Int}
    (hc : c = c') (ha : Int.ofNat a = za) (hb : Int.ofNat b = zb) :
    Int.ofNat (@dite Nat c i (fun _ => a) (fun _ => b)) = @ite Int c' (liftDec hc i) za zb := by
  subst hc ha hb; cases i <;> rfl

/-! ## MetaM `Nat → Int` preprocessor -/

public meta section

open Lean Meta

register_option sundance.preprocessNat : Bool := {
  defValue := true
  descr := "normalize `Nat` arithmetic, comparisons, and unary functions to `Int` before \
    `sundance` reification"
}

/-- Pre-shared canonical `Int` operator instances, synthesized lazily on first `Nat` hit. -/
structure PreprocessInsts where
  leInt : Expr
  ltInt : Expr
  hAddInt : Expr
  hSubInt : Expr
  hMulInt : Expr

/-- Recorded `Int`-domain UF call `(head, intArgs, retInt?)` for pairwise trichotomy emission. -/
structure UfCall where
  head : Expr
  intArgs : List Expr
  retInt? : Option Expr

/-- `O(size)` `Sym.ExprPtr`-memoized state for `Nat → Int` normalization. -/
structure PreprocessState where
  insts? : Option PreprocessInsts := none
  natCache : Std.HashMap Sym.ExprPtr (Expr × Expr) := {}
  intCache : Std.HashMap Sym.ExprPtr (Option (Expr × Expr)) := {}
  propCache : Std.HashMap Sym.ExprPtr (Option (Expr × Expr)) := {}
  canonInst : Std.HashMap Sym.ExprPtr (Option Expr) := {}
  sideSeen : Std.HashSet Expr := {}
  sideHyps : Array (Expr × Expr) := #[]
  ufCalls : Array UfCall := #[]
  otherCache : Std.HashMap Sym.ExprPtr (Option (Expr × Expr)) := {}

abbrev PreprocessM := StateRefT PreprocessState Sym.SymM

def isNat (e : Expr) : Bool := e.isConstOf ``Nat

def intZeroE : Expr := mkApp (mkConst ``Int.ofNat) (mkRawNatLit 0)

def intOneE : Expr := mkApp (mkConst ``Int.ofNat) (mkRawNatLit 1)

def mkIntNatLit (n : Nat) : Expr := mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)

def mkIntEq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) Int.mkType a b

def hintIntEq (lhs rhs pf : Expr) : Expr :=
  mkApp2 (mkConst ``id [Level.zero]) (mkIntEq lhs rhs) pf

def getPreprocessInsts : PreprocessM PreprocessInsts := do
  if let some insts := (← get).insts? then return insts
  let intT := Int.mkType
  let sh (ty : Expr) : Sym.SymM Expr := do
    Sym.shareCommon (← synthInstance ty)
  let z := Level.zero
  let insts : PreprocessInsts := {
    leInt := ← sh (mkApp (mkConst ``LE [z]) intT)
    ltInt := ← sh (mkApp (mkConst ``LT [z]) intT)
    hAddInt := ← sh (mkApp3 (mkConst ``HAdd [z, z, z]) intT intT intT)
    hSubInt := ← sh (mkApp3 (mkConst ``HSub [z, z, z]) intT intT intT)
    hMulInt := ← sh (mkApp3 (mkConst ``HMul [z, z, z]) intT intT intT)
  }
  modify fun st => { st with insts? := some insts }
  return insts

def mkIntLe (a b : Expr) : PreprocessM Expr := do
  return mkApp4 (mkConst ``LE.le [Level.zero]) Int.mkType (← getPreprocessInsts).leInt a b

def mkIntLt (a b : Expr) : PreprocessM Expr := do
  return mkApp4 (mkConst ``LT.lt [Level.zero]) Int.mkType (← getPreprocessInsts).ltInt a b

def mkIntAdd (a b : Expr) : PreprocessM Expr := do
  let intT := Int.mkType
  let z := Level.zero
  return mkAppN (mkConst ``HAdd.hAdd [z, z, z])
    #[intT, intT, intT, (← getPreprocessInsts).hAddInt, a, b]

def mkIntSub (a b : Expr) : PreprocessM Expr := do
  let intT := Int.mkType
  let z := Level.zero
  return mkAppN (mkConst ``HSub.hSub [z, z, z])
    #[intT, intT, intT, (← getPreprocessInsts).hSubInt, a, b]

def mkIntMul (a b : Expr) : PreprocessM Expr := do
  let intT := Int.mkType
  let z := Level.zero
  return mkAppN (mkConst ``HMul.hMul [z, z, z])
    #[intT, intT, intT, (← getPreprocessInsts).hMulInt, a, b]

def addSideHyp (prop pf : Expr) : PreprocessM Unit := do
  if (← get).sideSeen.contains prop then return
  modify fun st =>
    { st with sideSeen := st.sideSeen.insert prop, sideHyps := st.sideHyps.push (prop, pf) }

def recordUfCall (head : Expr) (intArgs : List Expr) (retInt? : Option Expr) :
    PreprocessM Unit := do
  if intArgs.isEmpty && retInt?.isNone then return
  modify fun st => { st with ufCalls := st.ufCalls.push { head, intArgs, retInt? } }

def emitTrichotomy (u v : Expr) : PreprocessM Unit := do
  if u == v then return
  let prop := mkApp2 (mkConst ``Or) (mkIntEq u v)
    (mkApp2 (mkConst ``Or) (← mkIntLt u v) (← mkIntLt v u))
  addSideHyp prop (mkApp2 (mkConst ``int_trichotomy) u v)

/-- Emit pairwise `Int` trichotomy clauses for distinct calls of the same `Int` UF symbol so
`LiraSmt2`'s lazy Ackermann congruence never needs `ws_cpcp_assume_tautology` (`q.asserts`
stays identical to `p.asserts`). -/
def emitUfTrichotomies : PreprocessM Unit := do
  let calls := (← get).ufCalls
  let mut byHead : Std.HashMap Expr (Array UfCall) := {}
  for c in calls do
    let prev := byHead.getD c.head #[]
    if prev.size < 32 && !prev.any (fun p => p.intArgs == c.intArgs && p.retInt? == c.retInt?) then
      for p in prev do
        for (u, v) in p.intArgs.zip c.intArgs do
          emitTrichotomy u v
        if let (some r1, some r2) := (p.retInt?, c.retInt?) then
          emitTrichotomy r1 r2
      byHead := byHead.insert c.head (prev.push c)

/-- Check that `inst` is definitionally equal to the canonical synthesized instance. -/
def preInstOk (inst : Expr) : PreprocessM Bool := do
  let ty ← Sym.inferType inst
  let canon ← match (← get).canonInst[(⟨ty⟩ : Sym.ExprPtr)]? with
    | some c => pure c
    | none =>
      let c ← (← synthInstance? ty).mapM fun i => (Sym.shareCommon i : Sym.SymM Expr)
      modify fun st => { st with canonInst := st.canonInst.insert ⟨ty⟩ c }
      pure c
  let some canon := canon | return false
  Sym.isDefEqI inst canon

/-- Value of a `Nat` numeral (`rawNatLit`, `Nat.zero`, or canonical `OfNat.ofNat Nat n inst`). -/
def natLit? (e : Expr) : PreprocessM (Option Nat) := do
  if let some n := e.rawNatLit? then return some n
  match_expr e with
  | Nat.zero => return some 0
  | OfNat.ofNat α n inst =>
    let some n := n.rawNatLit? | return none
    return if isNat α && (← preInstOk inst) then some n else none
  | _ => return none

/-- Value of a pure `Int` literal (without `Nat` variables). -/
partial def pureIntLit? (e : Expr) : PreprocessM (Option Int) := do
  match_expr e with
  | OfNat.ofNat α n inst =>
    let some n := n.rawNatLit? | return none
    return if isInt α && (← preInstOk inst) then some n else none
  | Int.ofNat n => return n.rawNatLit?.map Int.ofNat
  | Neg.neg α inst a =>
    unless isInt α && (← preInstOk inst) do return none
    return (← pureIntLit? a).map (- ·)
  | _ => return none

/-- Match a binary `Nat` arithmetic operator in heterogeneous, homogeneous, or `Nat.*` form. -/
def natBinOp? (e : Expr) (hName opName natName : Name) : PreprocessM (Option (Expr × Expr)) := do
  if e.isAppOfArity hName 6 then
    let args := e.getAppArgs
    if isNat args[0]! && isNat args[1]! && isNat args[2]! && (← preInstOk args[3]!) then
      return some (args[4]!, args[5]!)
  if e.isAppOfArity opName 4 then
    let args := e.getAppArgs
    if isNat args[0]! && (← preInstOk args[1]!) then
      return some (args[2]!, args[3]!)
  if e.isAppOfArity natName 2 then
    return some (e.appFn!.appArg!, e.appArg!)
  return none

/-- First `k` explicit, non-dependent domain binders of `t`, plus residual return type. -/
def preArrows? (t : Expr) : Nat → PreprocessM (Option (List Expr × Expr))
  | 0 => return some ([], t)
  | k + 1 => do
    let t ← if t.isForall then pure t else Sym.share (← whnf t)
    let .forallE _ d b bi := t | return none
    if b.hasLooseBVars || !bi.isExplicit then return none
    let some (ds, r) ← preArrows? b k | return none
    return some (d :: ds, r)

/-- Whether `d` is eligible as a fragment/uninterpreted-sort domain in `Reify.sortOf?`. -/
def isFragmentDom (d : Expr) : PreprocessM Bool := do
  if d.isProp || isInt d || isNat d then return true
  if d.hasLooseBVars || d.hasMVar then return false
  match ← whnfD (← Sym.inferType d) with
  | .sort u => return (← instantiateLevelMVars u).normalize == Level.one
  | _ => return false

/-- Maximal suffix `(head, doms, as)` of explicit, non-dependent fragment-domain arguments of `e`,
matching `Reify.reifyApp`'s head selection. -/
def maxExplicitApp? (e : Expr) (checkRet : Expr → Bool) :
    PreprocessM (Option (Expr × List Expr × List Expr)) := do
  let fn := e.getAppFn
  unless fn.isConst || fn.isFVar do return none
  let n := e.getAppNumArgs
  if n == 0 then return none
  let args := e.getAppArgs
  let mut heads := #[e]
  for _ in [:n] do heads := heads.push heads.back!.appFn!
  for k' in [:n] do
    let k := n - k'
    let head := heads[k]!
    let some (doms, ret) ← preArrows? (← Sym.inferType head) k | continue
    unless checkRet ret do continue
    unless ← doms.allM isFragmentDom do continue
    let as := (args.extract (n - k) n).toList
    return some (head, doms, as)
  return none

/-- Congruence for `op a b` given optional rewrites of `a` and `b`. -/
def liftBinCongr (op a b : Expr) (ca? cb? : Option (Expr × Expr)) :
    MetaM (Option (Expr × Expr)) := do
  match ca?, cb? with
  | none, none => return none
  | some (a', pfa), none =>
    return some (mkApp2 op a' b, ← mkCongrFun (← mkCongrArg op pfa) b)
  | none, some (b', pfb) =>
    return some (mkApp2 op a b', ← mkCongrArg (mkApp op a) pfb)
  | some (a', pfa), some (b', pfb) =>
    return some (mkApp2 op a' b', ← mkCongr (← mkCongrArg op pfa) pfb)

mutual

/-- Lift `e : Nat` to `(z : Int, pf : Int.ofNat e = z)`, recording deduplicated side-hypotheses. -/
partial def liftNatTerm (e : Expr) : PreprocessM (Expr × Expr) := do
  if let some res := (← get).natCache[(⟨e⟩ : Sym.ExprPtr)]? then return res
  let res ← liftNatTermUncached e
  modify fun st => { st with natCache := st.natCache.insert ⟨e⟩ res }
  return res

partial def liftNatTermUncached (e : Expr) : PreprocessM (Expr × Expr) := do
  if let .fvar id := e then
    if let some (.ldecl _ _ _ _ val false _) := (← getLCtx).find? id then
      if !val.hasMVar then
        let (zv, pfv) ← liftNatTerm (← Sym.shareCommon val)
        return (zv, hintIntEq (mkApp (mkConst ``Int.ofNat) e) zv pfv)
  if let some n ← natLit? e then
    let z := mkIntNatLit n
    return (z, refl1 Int.mkType z)
  match_expr e with
  | Nat.succ a =>
    let (za, pfa) ← liftNatTerm a
    return (← mkIntAdd za intOneE, mkApp3 (mkConst ``lift_natSucc) a za pfa)
  | _ => pure ()
  if let some (a, b) ← natBinOp? e ``HAdd.hAdd ``Add.add ``Nat.add then
    let (za, pfa) ← liftNatTerm a
    let (zb, pfb) ← liftNatTerm b
    return (← mkIntAdd za zb, mkAppN (mkConst ``lift_natAdd) #[a, b, za, zb, pfa, pfb])
  if let some (a, b) ← natBinOp? e ``HMul.hMul ``Mul.mul ``Nat.mul then
    if (← natLit? a).isSome || (← natLit? b).isSome then
      let (za, pfa) ← liftNatTerm a
      let (zb, pfb) ← liftNatTerm b
      return (← mkIntMul za zb, mkAppN (mkConst ``lift_natMul) #[a, b, za, zb, pfa, pfb])
  if let some (a, b) ← natBinOp? e ``HSub.hSub ``Sub.sub ``Nat.sub then
    let (za, pfa) ← liftNatTerm a
    let (zb, pfb) ← liftNatTerm b
    let s := mkApp (mkConst ``natAtom) e
    let diff ← mkIntSub za zb
    let eqDiff := mkApp2 (mkConst ``And) (← mkIntLe s diff) (← mkIntLe diff s)
    let br1 := mkApp2 (mkConst ``And) (← mkIntLe zb za) eqDiff
    let br2 := mkApp2 (mkConst ``And) (← mkIntLt za zb) (← mkIntLe s intZeroE)
    addSideHyp (mkApp2 (mkConst ``Or) br1 br2)
      (mkAppN (mkConst ``natSub_spec) #[a, b, za, zb, pfa, pfb])
    addSideHyp (← mkIntLe intZeroE s) (mkApp (mkConst ``natAtom_nonneg) e)
    return (s, mkApp (mkConst ``natAtom_eq) e)
  match_expr e with
  | ite _ c inst a b => return ← liftNatIte ``lift_natIte c inst a b
  | dite _ c inst t f =>
    if let (.lam _ _ a _, .lam _ _ b _) := (t, f) then
      if !a.hasLooseBVars && !b.hasLooseBVars then
        return ← liftNatIte ``lift_natDite c inst a b
  | cond _ bE a b =>
    match_expr bE with
    | Decidable.decide p inst => return ← liftNatIte ``lift_natCondDecide p inst a b
    | _ =>
      let (za, pfa) ← liftNatTerm a
      let (zb, pfb) ← liftNatTerm b
      return (mkApp4 (mkConst ``cond [Level.one]) Int.mkType bE za zb,
        mkAppN (mkConst ``lift_natCond) #[bE, a, b, za, zb, pfa, pfb])
  | _ => pure ()
  if let some (head, [d], [a]) ← maxExplicitApp? e isNat then
    if isNat d then
      let (za, pfa) ← liftNatTerm a
      let fnE := mkApp (mkConst ``natLiftNatFn) head
      let appE := mkApp fnE za
      recordUfCall fnE [za] (some appE)
      addSideHyp (← mkIntLe intZeroE appE) (mkApp2 (mkConst ``natLiftNatFn_nonneg) head za)
      return (appE, mkApp4 (mkConst ``natLiftNatFn_eq) head a za pfa)
  let s := mkApp (mkConst ``natAtom) e
  addSideHyp (← mkIntLe intZeroE s) (mkApp (mkConst ``natAtom_nonneg) e)
  return (s, mkApp (mkConst ``natAtom_eq) e)

/-- Lift `Nat` subterms inside `e : Int`; returns `none` when `e` is unchanged and `Nat`-free. -/
partial def liftIntTerm (e : Expr) : PreprocessM (Option (Expr × Expr)) := do
  if let some res := (← get).intCache[(⟨e⟩ : Sym.ExprPtr)]? then return res
  let res ← liftIntTermUncached e
  modify fun st => { st with intCache := st.intCache.insert ⟨e⟩ res }
  return res

partial def liftIntTermUncached (e : Expr) : PreprocessM (Option (Expr × Expr)) := do
  if (← pureIntLit? e).isSome then return none
  match_expr e with
  | Int.ofNat a =>
    let (za, pfa) ← liftNatTerm a
    return some (za, pfa)
  | Nat.cast α inst a =>
    if isInt α && (← preInstOk inst) then
      let (za, pfa) ← liftNatTerm a
      return some (za, hintIntEq e za pfa)
  | NatCast.natCast α inst a =>
    if isInt α && (← preInstOk inst) then
      let (za, pfa) ← liftNatTerm a
      return some (za, hintIntEq e za pfa)
  | HAdd.hAdd α β γ _ a b =>
    if isInt α && isInt β && isInt γ then
      return ← liftBinCongr e.appFn!.appFn! a b (← liftIntTerm a) (← liftIntTerm b)
  | HSub.hSub α β γ _ a b =>
    if isInt α && isInt β && isInt γ then
      return ← liftBinCongr e.appFn!.appFn! a b (← liftIntTerm a) (← liftIntTerm b)
  | HMul.hMul α β γ _ a b =>
    if isInt α && isInt β && isInt γ then
      return ← liftBinCongr e.appFn!.appFn! a b (← liftIntTerm a) (← liftIntTerm b)
  | Neg.neg α _ a =>
    if isInt α then
      if let some (a', pfa) ← liftIntTerm a then
        return some (mkApp e.appFn! a', ← mkCongrArg e.appFn! pfa)
      return none
  | Max.max α _ a b =>
    if isInt α then
      return ← liftBinCongr e.appFn!.appFn! a b (← liftIntTerm a) (← liftIntTerm b)
  | Min.min α _ a b =>
    if isInt α then
      return ← liftBinCongr e.appFn!.appFn! a b (← liftIntTerm a) (← liftIntTerm b)
  | _ => pure ()
  if let some r ← liftIteLike liftIntTerm e then return r
  if let some (head, doms, as) ← maxExplicitApp? e isInt then
    match doms, as with
    | [d], [a] =>
      if isNat d then
        let (za, pfa) ← liftNatTerm a
        let fnE := mkApp (mkConst ``natLiftIntFn) head
        let appE := mkApp fnE za
        recordUfCall fnE [za] (some appE)
        return some (appE, mkApp4 (mkConst ``natLiftIntFn_eq) head a za pfa)
    | _, _ => pure ()
    if doms.any isNat then
      return some (mkApp (mkConst ``natIntAtom) e, mkApp (mkConst ``natIntAtom_eq) e)
    let chg? ← liftAppCongr head doms as
    let finalE := (chg?.map (·.1)).getD e
    let finalArgs := finalE.getAppArgs
    let n := finalArgs.size
    let k := doms.length
    let intArgs := (doms.zip (finalArgs.extract (n - k) n).toList).filterMap fun (d, a) =>
      if isInt d then some a else none
    recordUfCall head intArgs (some finalE)
    return chg?
  return none

/-- Lift `Nat` subterms inside `e : Prop`; returns `none` when `e` is unchanged and `Nat`-free. -/
partial def liftProp (e : Expr) : PreprocessM (Option (Expr × Expr)) := do
  if let some res := (← get).propCache[(⟨e⟩ : Sym.ExprPtr)]? then return res
  let res ← liftPropUncached e
  modify fun st => { st with propCache := st.propCache.insert ⟨e⟩ res }
  return res

partial def liftPropUncached (e : Expr) : PreprocessM (Option (Expr × Expr)) := do
  match_expr e with
  | True => return none
  | False => return none
  | Not a =>
    let some (a', pfa) ← liftProp a | return none
    return some (mkApp e.appFn! a', ← mkCongrArg e.appFn! pfa)
  | And a b =>
    return ← liftBinCongr e.appFn!.appFn! a b (← liftProp a) (← liftProp b)
  | Or a b =>
    return ← liftBinCongr e.appFn!.appFn! a b (← liftProp a) (← liftProp b)
  | Iff a b =>
    return ← liftBinCongr e.appFn!.appFn! a b (← liftProp a) (← liftProp b)
  | Eq α a b =>
    if isNat α then
      let (za, pfa) ← liftNatTerm a
      let (zb, pfb) ← liftNatTerm b
      let leConj := mkApp2 (mkConst ``And) (← mkIntLe za zb) (← mkIntLe zb za)
      return some (leConj, mkAppN (mkConst ``lift_natEq) #[a, b, za, zb, pfa, pfb])
    if isInt α then
      let ca? ← liftIntTerm a
      let cb? ← liftIntTerm b
      match ca?, cb? with
      | none, none => return none
      | _, _ =>
        let (a', pfa) := ca?.getD (a, refl1 Int.mkType a)
        let (b', pfb) := cb?.getD (b, refl1 Int.mkType b)
        let leConj := mkApp2 (mkConst ``And) (← mkIntLe a' b') (← mkIntLe b' a')
        return some (leConj, mkAppN (mkConst ``lift_intEq) #[a, a', b, b', pfa, pfb])
    if α.isProp then
      return ← liftBinCongr e.appFn!.appFn! a b (← liftProp a) (← liftProp b)
    return ← liftBinCongr e.appFn!.appFn! a b (← liftOtherTerm a) (← liftOtherTerm b)
  | LE.le α inst a b =>
    if isNat α && (← preInstOk inst) then
      let (za, pfa) ← liftNatTerm a
      let (zb, pfb) ← liftNatTerm b
      return some (← mkIntLe za zb, mkAppN (mkConst ``lift_natLe) #[a, b, za, zb, pfa, pfb])
    if isInt α then
      return ← liftBinCongr e.appFn!.appFn! a b (← liftIntTerm a) (← liftIntTerm b)
  | Nat.le a b =>
    let (za, pfa) ← liftNatTerm a
    let (zb, pfb) ← liftNatTerm b
    return some (← mkIntLe za zb, mkAppN (mkConst ``lift_natLe) #[a, b, za, zb, pfa, pfb])
  | LT.lt α inst a b =>
    if isNat α && (← preInstOk inst) then
      let (za, pfa) ← liftNatTerm a
      let (zb, pfb) ← liftNatTerm b
      return some (← mkIntLt za zb, mkAppN (mkConst ``lift_natLt) #[a, b, za, zb, pfa, pfb])
    if isInt α then
      return ← liftBinCongr e.appFn!.appFn! a b (← liftIntTerm a) (← liftIntTerm b)
  | Nat.lt a b =>
    let (za, pfa) ← liftNatTerm a
    let (zb, pfb) ← liftNatTerm b
    return some (← mkIntLt za zb, mkAppN (mkConst ``lift_natLt) #[a, b, za, zb, pfa, pfb])
  | _ => pure ()
  if let some r ← liftIteLike liftProp e then return r
  if let .forallE nm d b bi := e then
    if !b.hasLooseBVars && (← Sym.inferType d).isProp then
      let cd? ← liftProp d
      let cb? ← liftProp b
      match cd?, cb? with
      | none, none => return none
      | _, _ =>
        let propT := mkSort Level.zero
        let (d', pfd) := cd?.getD (d, refl1 propT d)
        let (b', pfb) := cb?.getD (b, refl1 propT b)
        return some (.forallE nm d' b' bi,
          mkAppN (mkConst ``congr_imp) #[d, d', b, b', pfd, pfb])
  if let some (head, doms, as) ← maxExplicitApp? e Expr.isProp then
    match doms, as with
    | [d], [a] =>
      if isNat d then
        let (za, pfa) ← liftNatTerm a
        let fnE := mkApp (mkConst ``natLiftPred) head
        let appE := mkApp fnE za
        recordUfCall fnE [za] (some appE)
        return some (← mkIntLe intOneE appE,
          mkApp4 (mkConst ``natLiftPred_eq) head a za pfa)
    | _, _ => pure ()
    if doms.any isNat then
      return some (mkApp (mkConst ``natPropAtom) e, mkApp (mkConst ``natPropAtom_eq) e)
    return ← liftAppCongr head doms as
  return none

/-- `Int.ofNat` of a `Nat`-valued `if c then a else b` (`lem` is `lift_natIte`/`lift_natDite`)
as an `Int` `if` over the lifted condition and branches. -/
partial def liftNatIte (lem : Name) (c inst a b : Expr) : PreprocessM (Expr × Expr) := do
  let (c', pc) := (← liftProp c).getD (c, refl1 (mkSort Level.zero) c)
  let (za, pfa) ← liftNatTerm a
  let (zb, pfb) ← liftNatTerm b
  let inst' := mkApp4 (mkConst ``liftDec) c c' pc inst
  return (mkApp5 (mkConst ``ite [Level.one]) Int.mkType c' inst' za zb,
    mkAppN (mkConst lem) #[c, c', inst, a, b, za, zb, pc, pfa, pfb])

/-- Lift the condition and the branches (with `liftBr`) of `ite`, non-dependent `dite`, and
`cond`; `none` if `e` has none of these heads, `some none` if nothing changed. The result is an
`ite` (instance `liftDec`) or a `cond` with lifted branches; no UF call is recorded. -/
partial def liftIteLike (liftBr : Expr → PreprocessM (Option (Expr × Expr))) (e : Expr) :
    PreprocessM (Option (Option (Expr × Expr))) := do
  let us := if e.getAppFn.isConst then e.getAppFn.constLevels! else []
  let toIte (lem α c inst a b : Expr) : PreprocessM (Option (Expr × Expr)) := do
    let (cc, ca, cb) := (← liftProp c, ← liftBr a, ← liftBr b)
    if cc.isNone && ca.isNone && cb.isNone then return none
    let (c', pc) := cc.getD (c, refl1 (mkSort Level.zero) c)
    let (a', pa) := ca.getD (a, mkApp2 (mkConst ``Eq.refl us) α a)
    let (b', pb) := cb.getD (b, mkApp2 (mkConst ``Eq.refl us) α b)
    let inst' := mkApp4 (mkConst ``liftDec) c c' pc inst
    return some (mkApp5 (mkConst ``ite us) α c' inst' a' b',
      mkAppN lem #[α, c, c', inst, a, a', b, b', pc, pa, pb])
  match_expr e with
  | ite α c inst a b => return some (← toIte (mkConst ``lift_ite us) α c inst a b)
  | dite α c inst t f =>
    let (.lam _ _ a _, .lam _ _ b _) := (t, f) | return none
    if a.hasLooseBVars || b.hasLooseBVars then return none
    return some (← toIte (mkConst ``lift_dite us) α c inst a b)
  | cond α bE x y =>
    match_expr bE with
    | Decidable.decide p inst => return some (← toIte (mkConst ``lift_condDecide us) α p inst x y)
    | _ => return some (← liftBinCongr (mkApp2 (mkConst ``cond us) α bE) x y
        (← liftBr x) (← liftBr y))
  | _ => return none

/-- Lift `Nat` inside `ite`/`dite`/`cond` terms of a sort other than `Nat`, `Int`, `Prop`. -/
partial def liftOtherTerm (e : Expr) : PreprocessM (Option (Expr × Expr)) := do
  if let some res := (← get).otherCache[(⟨e⟩ : Sym.ExprPtr)]? then return res
  let res := (← liftIteLike liftOtherTerm e).join
  modify fun st => { st with otherCache := st.otherCache.insert ⟨e⟩ res }
  return res

/-- Lift any `Int` or `Prop` arguments in `head a₁ … aₖ` (`!doms.any isNat`) by congruence. -/
partial def liftAppCongr (head : Expr) (doms : List Expr) (as : List Expr) :
    PreprocessM (Option (Expr × Expr)) := do
  let mut curE := head
  let mut curPf? : Option Expr := none
  for (d, a) in doms.zip as do
    let argChg? ←
      if isInt d then liftIntTerm a
      else if d.isProp then liftProp a
      else pure none
    match curPf?, argChg? with
    | none, none =>
      curE := mkApp curE a
    | some pff, none =>
      curPf? := some (← mkCongrFun pff a)
      curE := mkApp curE a
    | none, some (a', pfa) =>
      curPf? := some (← mkCongrArg curE pfa)
      curE := mkApp curE a'
    | some pff, some (a', pfa) =>
      curPf? := some (← mkCongr pff pfa)
      curE := mkApp curE a'
  return curPf?.map (curE, ·)

end

/-- Normalize all propositional hypotheses of `g`, returning `some (hyps, origPropFVars)` only
when at least one hypothesis changed or emitted side-hypotheses (`none` on pure non-`Nat` goals). -/
def preprocessNatHyps (g : MVarId) :
    MetaM (Option (Array (Expr × Expr) × Array FVarId)) := g.withContext do
  let mut origHyps : Array (FVarId × Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasMVar || !(← isProp ty) then continue
    origHyps := origHyps.push (d.fvarId, ty, d.toExpr)
  if origHyps.isEmpty then return none
  let go : PreprocessM (Bool × Array (Expr × Expr)) := do
    let mut anyChanged := false
    let mut out : Array (Expr × Expr) := Array.mkEmpty origHyps.size
    for (_, ty, hE) in origHyps do
      let tyShared ← Sym.shareCommon ty
      match ← liftProp tyShared with
      | some (p', pf) =>
        anyChanged := true
        out := out.push (p', mkApp4 (mkConst ``hyp_cast) tyShared p' pf hE)
      | none =>
        out := out.push (ty, hE)
    if anyChanged || !(← get).sideHyps.isEmpty then
      emitUfTrichotomies
    return (anyChanged, out)
  let ((anyChanged, lifted), st) ← Sym.SymM.run (go.run {})
  if !anyChanged && st.sideHyps.isEmpty then return none
  return some (lifted ++ st.sideHyps, origHyps.map (·.1))

/-- Substitute temporary root hypothesis fvars `hs` with `proofs` along the `rootsHold_cons`
spine of `r.pf` in `O(roots.length)` without traversing `r.goal`, `r.ctx`, or `nodeTree`. -/
partial def substRootProofs (pf : Expr) (hs proofs : Array Expr) : Expr :=
  let fvarMap : Std.HashMap FVarId Expr := Id.run do
    let mut m : Std.HashMap FVarId Expr := {}
    for h in hs, p in proofs do
      m := m.insert h.fvarId! p
    return m
  let substOne (h : Expr) : Expr :=
    match h with
    | .fvar id => fvarMap.getD id h
    | _ => h.replaceFVars hs proofs
  let rec goSpine (e : Expr) : Expr :=
    match_expr e with
    | rootsHold_cons c r rs h tail =>
      mkApp5 e.getAppFn c r rs (substOne h) (goSpine tail)
    | rootsHold_nil _ => e
    | _ => e.replaceFVars hs proofs
  match_expr pf with
  | goal_holds goalE ctxE pfNE pfRE =>
    mkApp4 pf.getAppFn goalE ctxE pfNE (goSpine pfRE)
  | _ => pf.replaceFVars hs proofs

/-- Introduce non-dependent local declarations `decls` without requiring `[Inhabited α]`. -/
def withHypDecls {α : Type} (decls : Array (Name × Expr)) (k : Array Expr → MetaM α) : MetaM α :=
  let rec loop (i : Nat) (acc : Array Expr) : MetaM α := do
    if h : i < decls.size then
      let (nm, ty) := decls[i]
      withLocalDeclD nm ty fun fv => loop (i + 1) (acc.push fv)
    else
      k acc
  loop 0 (Array.mkEmpty decls.size)

/-- Whether some propositional hypothesis of `g` has a quantifier (a dependent `∀` or an `∃`)
and mentions `Nat`. The `Nat` lifting rewrites ground occurrences only, so it would disconnect
them from the same symbols under the quantifier. -/
def hasQuantNatHyp (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasMVar || !(← isProp ty) then continue
    let quant := (ty.find? fun e => match e with
      | .forallE _ _ b _ => b.hasLooseBVars
      | _ => e.isAppOfArity ``Exists 2).isSome
    if quant && (ty.find? (·.isConstOf ``Nat)).isSome then return true
  return false

/-- Preprocess `Nat` arithmetic in `g` (when `sundance.preprocessNat` is enabled and no quantified
hypothesis mentions `Nat`) and reify via `reifyHyps`, returning a `Reified` bundle valid in `g`'s
local context. -/
def reifyWithNatPreprocess (g : MVarId) (useDts : Bool := true) : MetaM Reified :=
    g.withContext do
  unless sundance.preprocessNat.get (← getOptions) do
    return ← reifyHyps g useDts
  if ← hasQuantNatHyp g then
    return ← reifyHyps g useDts
  let some (hyps, origFVars) ← preprocessNatHyps g
    | return ← reifyHyps g useDts
  let lctxHidden := origFVars.foldl (fun lc id => lc.setKind id .implDetail) (← getLCtx)
  let decls := hyps.mapIdx fun i (ty, _) => (Name.mkSimple s!"_snat{i}", ty)
  let proofs := hyps.map (·.2)
  withLCtx lctxHidden (← getLocalInstances) do
    withHypDecls decls fun hs => do
      let tmp ← mkFreshExprMVar (mkConst ``False)
      let r ← reifyHyps tmp.mvarId! useDts
      return { r with pf := substRootProofs r.pf hs proofs }

end

end SundanceTactic
