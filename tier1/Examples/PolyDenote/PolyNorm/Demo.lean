module

public import PolyNorm.Proc
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import PolyNorm.Proc

/-!
# `PolyNorm.Demo`: reflection proofs that run the C0 normalizer

`poly_c0` proves a goal over an arbitrary commutative ring by

1. reifying both polynomials into W16 byte buffers (untrusted),
2. running the verified C0 normalizer `poly_norm` on them through `LeanQbe.Attest.runExec`,
3. applying `polyNorm_eq` or `polyNorm_denote'` to the attested postcondition, and
4. leaving it to the kernel to reduce `denoteK' ctx count n` on the `Nat` literals of the buffers
   to the two sides of the goal.

Two goal shapes are supported.

* `p = q`: the normalizer is run on `p - q` and must return `0` records. Only the two inputs are
  denoted.
* `p - q = r`: `r` must be the normal form the normalizer writes (one record per monomial, in
  order of first occurrence). The kernel also denotes the output buffer.

`poly_c0` runs the C0 code inside the kernel (`ExecPolicy.kernelOnly`): no axiom beyond the
standard three. `poly_c0!` uses the default policy, which runs native code or the compiled
verified interpreter and records the observed run as an axiom.

A polynomial is a sum of terms `m`, `k • m` (`k : Int` a literal other than `1`) and, last, an
optional `Int.cast c`; a monomial `m` is a product of at most four factors `x` or `x ^ n`.
-/

set_option autoImplicit false

namespace PolyNorm.Demo

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native PolyDenote PolyNorm

/-! ## 1. Reification and the tactic -/

meta section

/-- A reified record: monomial slots `(atom, power)` and coefficient. -/
private structure RRec where
  slots : Array (Nat × Nat)
  k : Int

private abbrev ReifyM := StateT (Array Expr) MetaM

private def atom (e : Expr) : ReifyM Nat := do
  let atoms ← get
  for i in [0:atoms.size] do
    if atoms[i]! == e then return i
  set (atoms.push e)
  return atoms.size

private def reifyPow (e : Expr) : ReifyM (Nat × Nat) := do
  if let (``HPow.hPow, #[_, _, _, _, x, n]) := e.getAppFnArgs then
    if let some k := n.nat? then
      if 2 ≤ k && k < 256 then return (← atom x, k)
  return (← atom e, 1)

private partial def reifyMon (e : Expr) : ReifyM (Array (Nat × Nat)) := do
  if let (``HMul.hMul, #[_, _, _, _, a, p]) := e.getAppFnArgs then
    return (← reifyMon a).push (← reifyPow p)
  return #[← reifyPow e]

private def reifyTerm (e : Expr) : ReifyM RRec := do
  match e.getAppFnArgs with
  | (``HSMul.hSMul, #[_, _, _, _, k, m]) =>
    if let some kv := k.int? then return { slots := ← reifyMon m, k := kv }
  | (``IntCast.intCast, #[_, _, c]) | (``Int.cast, #[_, _, c]) =>
    if let some cv := c.int? then return { slots := #[], k := cv }
  | _ => pure ()
  return { slots := ← reifyMon e, k := 1 }

private partial def reifyPoly (e : Expr) : ReifyM (Array RRec) := do
  if let (``HAdd.hAdd, #[_, _, _, _, a, t]) := e.getAppFnArgs then
    return (← reifyPoly a).push (← reifyTerm t)
  return #[← reifyTerm e]

/-- The W16 bytes of a reified polynomial. -/
private def encode (rs : Array RRec) : MetaM ByteArray := do
  let mut out := ByteArray.empty
  for r in rs do
    unless r.slots.size ≤ 4 do throwError "poly_c0: a monomial has more than 4 factors"
    let mut mon : Nat := 0
    let mut sh := 0
    for (v, p) in r.slots do
      unless v < 256 do throwError "poly_c0: more than 256 atoms"
      mon := mon + ((v + 256 * p) <<< sh)
      sh := sh + 16
    unless -(2 ^ 63 : Int) ≤ r.k ∧ r.k < 2 ^ 63 do
      throwError "poly_c0: coefficient {r.k} does not fit in i64"
    let kw := (r.k % (2 ^ 64 : Int)).toNat
    for i in [0:8] do out := out.push ((mon >>> (8 * i)) % 256).toUInt8
    for i in [0:8] do out := out.push ((kw >>> (8 * i)) % 256).toUInt8
  return out

/-- The `SizedBytes` literal the attestation hook states for a buffer. -/
private def sizedLit (b : ByteArray) : Expr :=
  mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit b.size) (mkRawNatLit (encodeByteArray b))

private def polyC0 (cfg : ExecConfig) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (α, lhs, rhs) := ty.eq? | throwError "poly_c0: the goal is not an equation"
  let ring ← synthInstance (mkApp (mkConst ``Lean.Grind.Ring [Level.zero]) α)
  let (isNf, l, r) := match lhs.getAppFnArgs with
    | (``HSub.hSub, #[_, _, _, _, a, b]) => (true, a, b)
    | _ => (false, lhs, rhs)
  let ((ra, rb), atoms) ← (do pure (← reifyPoly l, ← reifyPoly r) : ReifyM _).run #[]
  let atoms := if atoms.isEmpty then #[l] else atoms
  let ctx ← if h : 0 < atoms.size then (RArray.ofArray atoms h).toExpr α id
    else throwError "poly_c0: no atoms"
  let (a, b) := (← encode ra, ← encode rb)
  let cap := max 1 (ra.size + rb.size)
  let capE := mkNatLit cap
  let (res, hPost) ← LeanQbe.Attest.runExec (mkApp (mkConst ``polyNormProc) capE) #[a, b] cfg
  let some out := res.outputs[0]? | throwError "poly_c0: no output buffer"
  let rcE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit res.rc.toNat)
  let args := #[capE, sizedLit a, sizedLit b, sizedLit out, rcE, hPost]
  let proof ←
    if isNf then
      if res.rc == 0xFFFFFFFFFFFFFFFF then throwError "poly_c0: the normalizer failed"
      pure <| mkAppN (mkConst ``polyNorm_denote')
        (args ++ #[← mkEqRefl (mkConst ``Bool.false), α, ring, ctx])
    else
      unless res.rc == 0 do
        throwError "poly_c0: the two sides differ ({res.rc} records left, or failure)"
      pure <| mkAppN (mkConst ``polyNorm_eq) (args ++ #[← mkEqRefl (mkNatLit 0), α, ring, ctx])
  match Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType proof) ty with
  | .ok true => goal.assign proof
  | _ => throwError "poly_c0: the goal is not the term the byte denotation reduces to"

end

public section

/-- Prove `p = q` or `p - q = r` by running the verified C0 normalizer inside the kernel. -/
syntax "poly_c0" : tactic

/-- As `poly_c0`, with the default execution policy (native code or the compiled interpreter). -/
syntax "poly_c0!" : tactic

end

elab_rules : tactic
  | `(tactic| poly_c0) => polyC0 { policy := some .kernelOnly }
  | `(tactic| poly_c0!) => polyC0 {}

/-! ## 2. Examples -/

open Lean.Grind

attribute [local instance] Lean.Grind.Ring.intCast

variable {α : Type} [CommRing α]

/-- Like terms combine and cancel, whatever their order. Only the two inputs are denoted. -/
theorem combine_cancel (x y z : α) :
    x * y + (3 : Int) • z + (2 : Int) • (x * y) + (-3 : Int) • z =
      (3 : Int) • (x * y) := by
  poly_c0!

/-- Powers, a large coefficient that cancels, constants. -/
theorem powers_constants (a b c d : α) :
    a ^ 3 * b + (1000000007 : Int) • (c * d ^ 2) + (-5 : Int) • (a ^ 3 * b) +
        (-1000000007 : Int) • (c * d ^ 2) + Int.cast (12 : Int) =
      (-4 : Int) • (a ^ 3 * b) + Int.cast (12 : Int) := by
  poly_c0!

/-- A normal form: the kernel also denotes the bytes the C0 code wrote. -/
theorem normal_form (x y z : α) :
    x * y + (3 : Int) • z + (2 : Int) • (x * y) + x ^ 2 -
        ((3 : Int) • z + (-2 : Int) • x ^ 2 + Int.cast (-5 : Int)) =
      (3 : Int) • (x * y) + (3 : Int) • x ^ 2 + Int.cast (5 : Int) := by
  poly_c0!

/-- The same pipeline with the C0 code run by the kernel: no axiom beyond the standard three.
The kernel interprets the QBE IR of `poly_norm`; even on this input that takes over a minute. -/
theorem kernel_only (x : α) : x + x = (2 : Int) • x := by
  poly_c0

set_option linter.unusedVariables false in
/-- A false equation is rejected: the normalizer leaves a nonzero record. -/
example (x y : α) : True := by
  fail_if_success
    have : x * y + x = (2 : Int) • (x * y) := by poly_c0!
  trivial

set_option linter.unusedVariables false in
/-- An equation the bytes cannot express (`y * x` is not the monomial word of `x * y`) is
rejected too: W16 compares monomials as words. -/
example (x y : α) : True := by
  fail_if_success
    have : x * y = y * x := by poly_c0!
  trivial

/-! ## 3. Axioms -/

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let isObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 || (n.toString.splitOn "_interp_obs").length > 1
  for thm in [``kernel_only] do
    for ax in ← collectAxioms thm do
      unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
  for thm in [``combine_cancel, ``powers_constants, ``normal_form] do
    let axs ← collectAxioms thm
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{thm}: expected 0 observation axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
    else
      unless (axs.filter isObs).size == 1 do
        throwError "{thm}: expected exactly one observation axiom, got {axs}"
      for ax in axs do
        unless isObs ax || allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"

end PolyNorm.Demo
