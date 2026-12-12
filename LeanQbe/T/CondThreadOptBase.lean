module

public import LeanQbe.T.OptUtil
public import LeanQbe.T.Flat
public import LeanQbe.T.Fold
public import LeanQbe.T.OptFlatPlanKit

/-!
# Conditional Branch Threading & Known-Condition Elimination (`LeanQbe.T.CondThreadOpt`)

Single-pass `O(N)` typed-IR optimizations targeting redundant condition re-tests and constant
boolean/integer block-argument branches:

1. **Path-fact & known-condition elimination (`Func.pathCondOpt`)**:
   Single-pass PHOAS traversal carrying lexical identities (`id : Nat`), `zext`/`sext` symbolic
   keys (`SymBits`), and dominating `.jnz` edge facts (`BoolFact`):
   * Eliminates dominated `.cmp` operations whose outcome is fixed by dominating comparisons
     (identical/swapped operands, `cmpImplies` implication table, unsigned/signed constant-bound
     subsumption `cmpConstImplies`, `x != 0 → x ≥u 1`, and `a <u b → b ≠ 0`), replacing them
     with `.imm true`/`false`.
   * Propagates known `.bool` values (`varEq` and refuted `tf`/`ff` facts) into `.jnz` conditions
     (pruning dead arms), `.select`/`.not`/`.and`/`.or`/`.xor`/`.copy`/`.cmp .bool`, and `.jump`/
     `.ret`/`.exit` arguments.
2. **Constant-arg branch threading & bool-param block splitting (`Func.condThreadPass`)**:
   Two-phase `O(N)` (`TFlat` oracle `CTPlan` + verified PHOAS validator/rewriter):
   * Splits `.jnz`-on-bool-parameter blocks (`splitBool`) into specialized `(b_T, b_F)` blocks
     (omitting dead branches and only keeping a 3-node dispatcher when `≥ 2` dynamic jumps remain).
   * Threads small straight-line jump targets directly into `.jump` sites when constant/known
     arguments resolve a prefix of pure ops + `.jnz` down to `≤ 8` nodes (or tiny `≤ 3`-node
     forwarding blocks), eliminating jump-to-jump chains and constant-arg `test; jcc`.
3. **Combined entrypoints**:
   * `Func.condThreadOpt` / `Fn.condThreadOpt`: `pathCondOpt → condThreadPass`.
   * `Func.condThreadLateOpt`: standalone post-`Legal` wrapper ready for W3 integration.

Correctness (`LeanQbe/T/CondThreadOptLemmas.lean`): `Func.condThreadOpt_wf`,
`Func.condThreadOpt_spec`, `condThread_ok`, `Func.condThreadOpt_callsOk`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

attribute [local instance] Val.inhabited

namespace CondThreadOpt

/-! ## Part 1: Dominating Path-Fact & Known-Condition Elimination (`pathCondOpt`) -/

/-- Extension kind tracked in `SymBits`. -/
inductive ExtKind : Type
  | zext
  | sext
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic bitvector key (`V`-independent): either an `FKey` or a `zext`/`sext` of one. -/
inductive SymBits : Nat → Type
  | fkey {w : Nat} (k : FKey (.bits w)) : SymBits w
  | ext (kind : ExtKind) (m w : Nat) (hle : m ≤ w) (src : FKey (.bits m)) : SymBits w

/-- Kernel-reducible equality on `SymBits w`. -/
def symBitsBeq {w : Nat} : SymBits w → SymBits w → Bool
  | .fkey k₁, .fkey k₂ => fKeyBeq k₁ k₂
  | .ext k₁ m₁ _ _ s₁, .ext k₂ m₂ _ _ s₂ =>
    if h : k₁ = k₂ ∧ m₁ = m₂ then fKeyBeq s₁ (h.2 ▸ s₂) else false
  | _, _ => false

/-- Provenance of a `zext`/`sext` value. -/
structure ExtProv : Type where
  kind : ExtKind
  m : Nat
  w : Nat
  hle : m ≤ w
  src : FKey (.bits m)

/-- A dominating boolean fact active on a path. -/
inductive BoolFact : Type
  | varEq (id : Nat) (b : Bool)
  | cmpBits (o : CmpOp) (w : Nat) (lhs rhs : SymBits w)
  | cmpBool (o : CmpOp) (lhs rhs : FKey .bool)

/-- `V`-independent value metadata for `pathCondOpt`. -/
structure PInfo : Type where
  id : Option Nat := none
  tf : List BoolFact := []
  ff : List BoolFact := []
  ext? : Option ExtProv := none

/-- Value representation during `pathCondOpt`. -/
structure PVal (V : Ty → Type) (t : Ty) : Type where
  out : Arg V t
  info : PInfo

/-- Fresh `PVal` for bound variable `v` with lexical identity `next` (seeding `.varEq next` facts
for `.bool` variables). -/
def PVal.fresh {V : Ty → Type} : (t : Ty) → V t → Nat → PVal V t
  | .bool, v, next =>
    ⟨.var v, ⟨some next, [.varEq next true], [.varEq next false], none⟩⟩
  | _, v, next => ⟨.var v, ⟨some next, [], [], none⟩⟩

/-- Wrap bound variables `xs : Tup V ts` into fresh `PVal V`s starting at `next`. -/
abbrev freshPVals {V : Ty → Type} : (ts : List Ty) → Tup V ts → Nat → Tup (PVal V) ts :=
  tupFreshWith fun {t} x next => PVal.fresh t x next

/-- Extract `PInfo` of an `Arg (PVal V) t`. -/
def pInfo {V : Ty → Type} {t : Ty} : Arg (PVal V) t → PInfo
  | .var p => p.info
  | .imm _ => {}

/-- Extract output `Arg V t` of an `Arg (PVal V) t`. -/
def pOut {V : Ty → Type} {t : Ty} : Arg (PVal V) t → Arg V t
  | .var p => p.out
  | .imm c => .imm c

/-- Promote an `Arg (PVal V) t` to `PVal V t`. -/
def toPVal {V : Ty → Type} {t : Ty} : Arg (PVal V) t → PVal V t
  | .var p => p
  | .imm c => ⟨.imm c, {}⟩

/-- Constant boolean `PVal V .bool`. -/
def pBoolImm {V : Ty → Type} (b : Bool) : PVal V .bool :=
  ⟨.imm b, {}⟩

/-- Extract symbolic `FKey t` of an `Arg (PVal V) t`. -/
def pFKey {V : Ty → Type} {t : Ty} (a : Arg (PVal V) t) : Option (FKey t) :=
  match pOut a with
  | .imm c => some (.imm c)
  | .var _ => (pInfo a).id.map .var

/-- Build `SymBits w` for an `Arg (PVal V) (.bits w)` if it has an identity or immediate. -/
def symBits? {V : Ty → Type} {w : Nat} (a : Arg (PVal V) (.bits w)) : Option (SymBits w) :=
  match pOut a with
  | .imm c => some (.fkey (.imm c))
  | .var _ =>
    let info := pInfo a
    match info.ext? with
    | some e =>
      if h : e.w = w then some (.ext e.kind e.m w (h ▸ e.hle) e.src)
      else info.id.map fun i => .fkey (.var i)
    | none => info.id.map fun i => .fkey (.var i)

/-- Map `pOut` across an operand tuple. -/
abbrev tupPOut {V : Ty → Type} :
    {ts : List Ty} → Tup (Arg (PVal V)) ts → Tup (Arg V) ts :=
  tupMapArg fun _ => pOut

/-! ## Comparison implication and path-fact queries -/

/-- Implication between two `CmpOp`s on the same ordered pair `(x, y)`:
if `x o₁ y = true`, returns `some b` when `x o₂ y` is forced to `b`. -/
def cmpImplies (o₁ o₂ : CmpOp) : Option Bool :=
  if o₁ == o₂ then some true
  else if o₁ == o₂.neg then some false
  else match o₁, o₂ with
  | .eq, .ule | .eq, .uge | .eq, .sle | .eq, .sge => some true
  | .eq, .ult | .eq, .ugt | .eq, .slt | .eq, .sgt => some false
  | .ult, .ule | .ult, .ne => some true
  | .ult, .eq | .ult, .ugt => some false
  | .ugt, .uge | .ugt, .ne => some true
  | .ugt, .eq | .ugt, .ult => some false
  | .slt, .sle | .slt, .ne => some true
  | .slt, .eq | .slt, .sgt => some false
  | .sgt, .sge | .sgt, .ne => some true
  | .sgt, .eq | .sgt, .slt => some false
  | _, _ => none

/-- Unsigned tight upper bound `x.toNat ≤ u` implied by `x o c`. -/
def uUpper? {n : Nat} : CmpOp → BitVec n → Option Nat
  | .ule, c => some c.toNat
  | .ult, c => if c.toNat == 0 then none else some (c.toNat - 1)
  | _, _ => none

/-- Unsigned tight lower bound `l ≤ x.toNat` implied by `x o c`. -/
def uLower? {n : Nat} : CmpOp → BitVec n → Option Nat
  | .uge, c => some c.toNat
  | .ugt, c => some (c.toNat + 1)
  | .ne, c => if c == 0#n then some 1 else none
  | _, _ => none

/-- Signed tight upper bound `x.toInt ≤ u` implied by `x o c`. -/
def sUpper? {n : Nat} : CmpOp → BitVec n → Option Int
  | .sle, c => some c.toInt
  | .slt, c => some (c.toInt - 1)
  | _, _ => none

/-- Signed tight lower bound `l ≤ x.toInt` implied by `x o c`. -/
def sLower? {n : Nat} : CmpOp → BitVec n → Option Int
  | .sge, c => some c.toInt
  | .sgt, c => some (c.toInt + 1)
  | _, _ => none

/-- Check whether `x o₁ c₁ = true` implies `x o₂ c₂ = b`. -/
def cmpConstImplies {n : Nat} (o₁ : CmpOp) (c₁ : BitVec n) (o₂ : CmpOp) (c₂ : BitVec n) :
    Option Bool :=
  if o₁ == .eq then some (CmpOp.evalBits o₂ c₁ c₂)
  else if o₁ == .ne && o₂ == .eq && c₁ == c₂ then some false
  else if o₁ == .ne && o₂ == .ne && c₁ == c₂ then some true
  else
    match uUpper? o₁ c₁ with
    | some u =>
      match o₂ with
      | .ult => if u < c₂.toNat then some true else none
      | .ule => if u ≤ c₂.toNat then some true else none
      | .ugt => if u ≤ c₂.toNat then some false else none
      | .uge => if u < c₂.toNat then some false else none
      | .eq => if u < c₂.toNat then some false else none
      | .ne => if u < c₂.toNat then some true else none
      | _ => none
    | none =>
      match uLower? o₁ c₁ with
      | some l =>
        match o₂ with
        | .ugt => if c₂.toNat < l then some true else none
        | .uge => if c₂.toNat ≤ l then some true else none
        | .ult => if c₂.toNat ≤ l then some false else none
        | .ule => if c₂.toNat < l then some false else none
        | .eq => if c₂.toNat < l then some false else none
        | .ne => if c₂.toNat < l then some true else none
        | _ => none
      | none =>
        match sUpper? o₁ c₁ with
        | some u =>
          match o₂ with
          | .slt => if u < c₂.toInt then some true else none
          | .sle => if u ≤ c₂.toInt then some true else none
          | .sgt => if u ≤ c₂.toInt then some false else none
          | .sge => if u < c₂.toInt then some false else none
          | .eq => if u < c₂.toInt then some false else none
          | .ne => if u < c₂.toInt then some true else none
          | _ => none
        | none =>
          match sLower? o₁ c₁ with
          | some l =>
            match o₂ with
            | .sgt => if c₂.toInt < l then some true else none
            | .sge => if c₂.toInt ≤ l then some true else none
            | .slt => if c₂.toInt ≤ l then some false else none
            | .sle => if c₂.toInt < l then some false else none
            | .eq => if c₂.toInt < l then some false else none
            | .ne => if c₂.toInt < l then some true else none
            | _ => none
          | none => none

/-- Check whether one fact `x₁ o₁ y₁` implies `x o₂ y = b`. -/
def factImpliesCmpBits {w : Nat} (o₁ : CmpOp) (x₁ y₁ : SymBits w)
    (o₂ : CmpOp) (x y : SymBits w) : Option Bool :=
  if symBitsBeq x x₁ && symBitsBeq y y₁ then
    cmpImplies o₁ o₂
  else if symBitsBeq x y₁ && symBitsBeq y x₁ then
    cmpImplies o₁ o₂.swap
  else
    match y₁, y with
    | .fkey (.imm c₁), .fkey (.imm c₂) =>
      if symBitsBeq x x₁ then cmpConstImplies o₁ c₁ o₂ c₂ else none
    | _, .fkey (.imm c₂) =>
      -- `a <u b` (`a >u b`) implies `b >u 0` (`a >u 0`), i.e., `≠ 0` and `≥u 1`
      let matchesHi := (o₁ == .ult && symBitsBeq x y₁) || (o₁ == .ugt && symBitsBeq x x₁)
      if matchesHi then
        if c₂ == 0#w then
          match o₂ with
          | .eq | .ult | .ule => some false
          | .ne | .ugt | .uge => some true
          | _ => none
        else if c₂ == 1#w && 0 < w then
          match o₂ with
          | .uge => some true
          | .ult => some false
          | _ => none
        else none
      else none
    | _, _ => none

/-- Query `facts` for the boolean outcome of `x o y` at `.bits w`. -/
def queryCmpBits (facts : List BoolFact) (o : CmpOp) (w : Nat) (x y : SymBits w) : Option Bool :=
  match facts with
  | [] => none
  | f :: rest =>
    let res := match f with
      | .cmpBits o₁ w₁ x₁ y₁ =>
        if h : w₁ = w then factImpliesCmpBits o₁ (h ▸ x₁) (h ▸ y₁) o x y else none
      | _ => none
    match res with
    | some b => some b
    | none => queryCmpBits rest o w x y

/-- Query `facts` for the boolean outcome of `x o y` at `.bool`. -/
def queryCmpBool (facts : List BoolFact) (o : CmpOp) (x y : FKey .bool) : Option Bool :=
  match facts with
  | [] => none
  | .cmpBool o₁ x₁ y₁ :: rest =>
    let res :=
      if fKeyBeq x x₁ && fKeyBeq y y₁ then cmpImplies o₁ o
      else if fKeyBeq x y₁ && fKeyBeq y x₁ then cmpImplies o₁ o.swap
      else none
    match res with
    | some b => some b
    | none => queryCmpBool rest o x y
  | _ :: rest => queryCmpBool rest o x y

/-- Look up a `varEq` fact for identity `i`. -/
def lookupVarFact (facts : List BoolFact) (i : Nat) : Option Bool :=
  match facts with
  | [] => none
  | .varEq j b :: rest => if i == j then some b else lookupVarFact rest i
  | _ :: rest => lookupVarFact rest i

/-- True iff `facts` directly refutes `f` (`f` must evaluate to `false` under `facts`). -/
def factRefuted (facts : List BoolFact) : BoolFact → Bool
  | .varEq i b => match lookupVarFact facts i with | some b' => b != b' | none => false
  | .cmpBits o w l r => queryCmpBits facts o w l r == some false
  | .cmpBool o l r => queryCmpBool facts o l r == some false

/-- Resolve a `.bool` operand `a` to a known constant `Bool` using `.imm`, `varEq`, or refuted
`tf`/`ff` branch facts. -/
def resolveBool? {V : Ty → Type} (facts : List BoolFact) (a : Arg (PVal V) .bool) : Option Bool :=
  match pOut a with
  | .imm b => some b
  | .var _ =>
    let info := pInfo a
    match info.id.bind (lookupVarFact facts) with
    | some b => some b
    | none =>
      if info.tf.any (factRefuted facts) then some false
      else if info.ff.any (factRefuted facts) then some true
      else none

/-- Resolve a `.bool` operand, replacing known variables with `.imm b`. -/
def resolveBoolArg {V : Ty → Type} (facts : List BoolFact) (a : Arg (PVal V) .bool) :
    Arg (PVal V) .bool :=
  match resolveBool? facts a with
  | some b => .imm b
  | none => a

/-- Resolve any `.bool`-typed elements inside an operand tuple `Tup (Arg (PVal V)) ts` to `.imm`
when known in `facts`. -/
def resolveBoolArgs {V : Ty → Type} (facts : List BoolFact) :
    {ts : List Ty} → Tup (Arg (PVal V)) ts → Tup (Arg (PVal V)) ts
  | [], () => ()
  | .bool :: _, (a, as) => (resolveBoolArg facts a, resolveBoolArgs facts as)
  | _ :: _, (a, as) => (a, resolveBoolArgs facts as)

/-! ## Single-step `let_` simplification (`pcStep`) -/

/-- Outcome of lowering one `let_` binding in `pathCondOpt`. -/
inductive PCStep (V : Ty → Type) (ts : List Ty) : Type
  | elim (res : Tup (PVal V) ts)
  | emit (op : Op V ts) (wrap : Tup V ts → Tup (PVal V) ts)

/-- Build `PVal V .bool` wrapper for a non-eliminated `.let_` binding with `(tf, ff)` facts. -/
def wrapBool {V : Ty → Type} (next : Nat) (tf ff : List BoolFact) :
    Tup V [.bool] → Tup (PVal V) [.bool]
  | (x, ()) =>
    (⟨.var x, ⟨some next, .varEq next true :: tf, .varEq next false :: ff, none⟩⟩, ())

/-- Build `PVal V (.bits w)` wrapper for an emitted `zext`/`sext` binding. -/
def wrapExt {V : Ty → Type} (next : Nat) (kind : ExtKind) (m w : Nat) (hle : m ≤ w)
    (src : FKey (.bits m)) : Tup V [.bits w] → Tup (PVal V) [.bits w]
  | (x, ()) => (⟨.var x, ⟨some next, [], [], some ⟨kind, m, w, hle, src⟩⟩⟩, ())

/-- Lower one `OpCode` + operand tuple under dominating path facts `facts`. -/
def pcStepAux {V : Ty → Type} : {sig ts : List Ty} →
    OpCode sig ts → Tup (Arg (PVal V)) sig → List BoolFact → Nat → PCStep V ts
  | _, _, .copy _, (a, ()), _, _ =>
    match a with
    | .var p => .elim (p, ())
    | .imm c => .elim (⟨.imm c, {}⟩, ())
  | _, _, .not .bool, (a, ()), facts, next =>
    let a' := resolveBoolArg facts a
    match pOut a' with
    | .imm b => .elim (pBoolImm (!b), ())
    | .var _ =>
      let info := pInfo a'
      .emit (op1 (.not .bool) (pOut a')) (wrapBool next info.ff info.tf)
  | _, _, .and .bool, (a, b, ()), facts, next =>
    let a' := resolveBoolArg facts a
    let b' := resolveBoolArg facts b
    match pOut a', pOut b' with
    | .imm false, _ | _, .imm false => .elim (pBoolImm false, ())
    | .imm true, _ => .elim (toPVal b', ())
    | _, .imm true => .elim (toPVal a', ())
    | .var _, .var _ =>
      let ia := pInfo a'
      let ib := pInfo b'
      if ia.id == ib.id && ia.id.isSome then .elim (toPVal a', ())
      else
        .emit (op2 (.and .bool) (pOut a') (pOut b'))
          (wrapBool next (ia.tf ++ ib.tf) [])
  | _, _, .or .bool, (a, b, ()), facts, next =>
    let a' := resolveBoolArg facts a
    let b' := resolveBoolArg facts b
    match pOut a', pOut b' with
    | .imm true, _ | _, .imm true => .elim (pBoolImm true, ())
    | .imm false, _ => .elim (toPVal b', ())
    | _, .imm false => .elim (toPVal a', ())
    | .var _, .var _ =>
      let ia := pInfo a'
      let ib := pInfo b'
      if ia.id == ib.id && ia.id.isSome then .elim (toPVal a', ())
      else
        .emit (op2 (.or .bool) (pOut a') (pOut b'))
          (wrapBool next [] (ia.ff ++ ib.ff))
  | _, _, .xor .bool, (a, b, ()), facts, next =>
    let a' := resolveBoolArg facts a
    let b' := resolveBoolArg facts b
    match pOut a', pOut b' with
    | .imm ca, .imm cb => .elim (pBoolImm (ca != cb), ())
    | .imm false, _ => .elim (toPVal b', ())
    | _, .imm false => .elim (toPVal a', ())
    | .imm true, _ =>
      let info := pInfo b'
      .emit (op2 (.xor .bool) (.imm true) (pOut b')) (wrapBool next info.ff info.tf)
    | _, .imm true =>
      let info := pInfo a'
      .emit (op2 (.xor .bool) (pOut a') (.imm true)) (wrapBool next info.ff info.tf)
    | .var _, .var _ =>
      if (pInfo a').id == (pInfo b').id && (pInfo a').id.isSome then .elim (pBoolImm false, ())
      else
        .emit (op2 (.xor .bool) (pOut a') (pOut b')) (fun xs => freshPVals [.bool] xs next)
  | _, _, .select t, (c, x, y, ()), facts, next =>
    let c' := resolveBoolArg facts c
    match pOut c' with
    | .imm true => .elim (toPVal x, ())
    | .imm false => .elim (toPVal y, ())
    | .var _ =>
      .emit (op3 (.select t) (pOut c') (pOut x) (pOut y)) (fun xs => freshPVals [t] xs next)
  | _, _, .zext m n, (a, ()), _, next =>
    if h : m ≤ n then
      match pFKey a with
      | some sk => .emit (op1 (.zext m n) (pOut a)) (wrapExt next .zext m n h sk)
      | none => .emit (op1 (.zext m n) (pOut a)) (fun xs => freshPVals [.bits n] xs next)
    else .emit (op1 (.zext m n) (pOut a)) (fun xs => freshPVals [.bits n] xs next)
  | _, _, .sext m n, (a, ()), _, next =>
    if h : m ≤ n then
      match pFKey a with
      | some sk => .emit (op1 (.sext m n) (pOut a)) (wrapExt next .sext m n h sk)
      | none => .emit (op1 (.sext m n) (pOut a)) (fun xs => freshPVals [.bits n] xs next)
    else .emit (op1 (.sext m n) (pOut a)) (fun xs => freshPVals [.bits n] xs next)
  | _, _, .cmp o (.bits w) _ rfl, (a, b, ()), facts, next =>
    let (o', a', b') := match (pOut a).imm?, (pOut b).imm? with
      | some _, none => (o.swap, b, a)
      | _, _ => (o, a, b)
    match (pOut a').imm?, (pOut b').imm? with
    | some ca, some cb => .elim (pBoolImm (CmpOp.evalBits o' ca cb), ())
    | _, _ =>
      match symBits? a', symBits? b' with
      | some sa, some sb =>
        if symBitsBeq sa sb then
          .elim (pBoolImm o'.isRefl, ())
        else
          match queryCmpBits facts o' w sa sb with
          | some res => .elim (pBoolImm res, ())
          | none =>
            let tf := [.cmpBits o' w sa sb]
            let ff := [.cmpBits o'.neg w sa sb]
            .emit (op2 (.cmp o' (.bits w)) (pOut a') (pOut b')) (wrapBool next tf ff)
      | _, _ =>
        .emit (op2 (.cmp o (.bits w)) (pOut a) (pOut b))
          (fun xs => freshPVals [.bool] xs next)
  | _, _, .cmp o .bool _ rfl, (a, b, ()), facts, next =>
    let a' := resolveBoolArg facts a
    let b' := resolveBoolArg facts b
    match (pOut a').imm?, (pOut b').imm? with
    | some ca, some cb => .elim (pBoolImm (CmpOp.evalBool o ca cb), ())
    | _, _ =>
      if o == .eq && (pOut b').imm? == some true then .elim (toPVal a', ())
      else if o == .eq && (pOut a').imm? == some true then .elim (toPVal b', ())
      else if o == .ne && (pOut b').imm? == some false then .elim (toPVal a', ())
      else if o == .ne && (pOut a').imm? == some false then .elim (toPVal b', ())
      else
        match pFKey a', pFKey b' with
        | some ka, some kb =>
          if fKeyBeq ka kb then .elim (pBoolImm o.isRefl, ())
          else
            match queryCmpBool facts o ka kb with
            | some res => .elim (pBoolImm res, ())
            | none =>
              let extraTf :=
                if o == .eq && (pOut b').imm? == some false then (pInfo a').ff
                else if o == .eq && (pOut a').imm? == some false then (pInfo b').ff
                else if o == .ne && (pOut b').imm? == some true then (pInfo a').ff
                else if o == .ne && (pOut a').imm? == some true then (pInfo b').ff
                else []
              let extraFf :=
                if o == .eq && (pOut b').imm? == some false then (pInfo a').tf
                else if o == .eq && (pOut a').imm? == some false then (pInfo b').tf
                else if o == .ne && (pOut b').imm? == some true then (pInfo a').tf
                else if o == .ne && (pOut a').imm? == some true then (pInfo b').tf
                else []
              let tf := .cmpBool o ka kb :: extraTf
              let ff := .cmpBool o.neg ka kb :: extraFf
              .emit (op2 (.cmp o .bool) (pOut a') (pOut b')) (wrapBool next tf ff)
        | _, _ =>
          .emit (op2 (.cmp o .bool) (pOut a') (pOut b'))
            (fun xs => freshPVals [.bool] xs next)
  | _, ts, code, args, _, next =>
    .emit ⟨code, tupPOut args⟩ (fun xs => freshPVals ts xs next)

/-- Lower one `Op (PVal V) ts` under dominating path facts `facts`. -/
def pcStep {V : Ty → Type} {ts : List Ty} (op : Op (PVal V) ts)
    (facts : List BoolFact) (next : Nat) : PCStep V ts :=
  pcStepAux op.code op.args facts next

/-- Prepend new dominating facts while bounding list length to `48` to stay strictly linear. -/
def pushFacts (newFs facts : List BoolFact) : List BoolFact :=
  (newFs ++ facts).take 48

mutual
/-- Top-down dominating path-fact and known-condition simplification pass. -/
def pathCondOpt {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) : Expr (PVal V) L rs → Expr V L rs
  | .let_ (ts := ts) op k =>
    match pcStep op facts next with
    | .elim res => pathCondOpt next facts (k res)
    | .emit op' wrap => .let_ op' fun xs => pathCondOpt (next + ts.length) facts (k (wrap xs))
  | .roAddr sym k =>
    .roAddr sym fun p => pathCondOpt (next + 1) facts (k (PVal.fresh i64 p next))
  | .fnAddr sym k =>
    .fnAddr sym fun p => pathCondOpt (next + 1) facts (k (PVal.fresh i64 p next))
  | .load t a k =>
    .load t (pOut a) fun v => pathCondOpt (next + 1) facts (k (PVal.fresh t v next))
  | .store v a k =>
    .store (pOut v) (pOut a) (pathCondOpt next facts k)
  | .call f (bs := bs) (hint := h) args k =>
    .call f (hint := h) (tupPOut args) fun xs =>
      pathCondOpt (next + bs.length) facts (k (freshPVals bs xs next))
  | .callTable tbl (bs := bs) idx args k =>
    .callTable tbl (pOut idx) (tupPOut args) fun xs =>
      pathCondOpt (next + bs.length) facts (k (freshPVals bs xs next))
  | .callInd (bs := bs) fn args k =>
    .callInd (pOut fn) (tupPOut args) fun xs =>
      pathCondOpt (next + bs.length) facts (k (freshPVals bs xs next))
  | .stackalloc size align (ts := ts) body k =>
    .stackalloc size align
      (fun p d => pathCondOpt (next + 1) facts (body (PVal.fresh i64 p next) d))
      (fun xs => pathCondOpt (next + ts.length) facts (k (freshPVals ts xs next)))
  | .jnz c t e =>
    match resolveBool? facts c with
    | some true => pathCondOpt next facts t
    | some false => pathCondOpt next facts e
    | none =>
      let info := pInfo c
      .jnz (pOut c)
        (pathCondOpt next (pushFacts info.tf facts) t)
        (pathCondOpt next (pushFacts info.ff facts) e)
  | .jump j args => .jump j (tupPOut (resolveBoolArgs facts args))
  | .ret vs => .ret (tupPOut (resolveBoolArgs facts vs))
  | .exit f args => .exit f (tupPOut (resolveBoolArgs facts args))
  | .hlt => .hlt
  | .group bodies k =>
    .group (fun Js => pathCondOptB next facts (bodies Js)) (fun Js => pathCondOpt next facts (k Js))

/-- Block-list companion of `pathCondOpt`. -/
def pathCondOptB {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (facts : List BoolFact) :
    {sig : List (List Ty)} → Blocks (PVal V) L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons (ts := ts) b bs =>
    .cons (fun xs => pathCondOpt (next + ts.length) facts (b (freshPVals ts xs next)))
      (pathCondOptB next facts bs)
end

end CondThreadOpt

open CondThreadOpt in
/-- Single-pass intra-block dominating path-fact and known-condition elimination on `Func`. -/
def Func.pathCondOptCore {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs => CondThreadOpt.pathCondOpt as.length [] (f (PVal V) L (freshPVals as xs 0))


namespace CondThreadOpt

/-- Optionalized variable type used by `rewriteCTAux` and `validateInline`, where `.var none`
represents an abstract unknown runtime binding introduced inside `validateInline`. -/
abbrev CTOptV (V : Ty → Type) : Ty → Type := fun t => Option (V t)

/-- Lift `Tup V ts` to `Tup (Arg (CTOptV V)) ts` with `.var (some x)`. -/
def toOptArgTup {V : Ty → Type} : {ts : List Ty} → Tup V ts → Tup (Arg (CTOptV V)) ts
  | [], () => ()
  | _ :: _, (x, xs) => (.var (some x), toOptArgTup xs)

/-- Abstract unknown bindings `Tup (Arg (CTOptV V)) ts` with `.var none` for `validateInline`. -/
def noneArgTup {V : Ty → Type} : (ts : List Ty) → Tup (Arg (CTOptV V)) ts
  | [] => ()
  | _ :: ts => (.var none, noneArgTup ts)

/-- Convert an `Arg (CTOptV V) t` back to `Arg V t` (`none` iff an abstract `none` leaked). -/
def toRealArg? {V : Ty → Type} {t : Ty} : Arg (CTOptV V) t → Option (Arg V t)
  | .imm c => some (.imm c)
  | .var (some v) => some (.var v)
  | .var none => none

/-- Convert `Tup (Arg (CTOptV V)) ts` back to `Tup (Arg V) ts`. -/
def toRealArgs? {V : Ty → Type} : {ts : List Ty} → Tup (Arg (CTOptV V)) ts → Option (Tup (Arg V) ts)
  | [], () => some ()
  | _ :: _, (a, as) => do
    let r ← toRealArg? a
    let rs ← toRealArgs? as
    pure (r, rs)


/-- Unit variable type for `validateCTPlan`. -/
abbrev UnitV : Ty → Type := fun _ => Unit


end CondThreadOpt

end LeanQbe.T
