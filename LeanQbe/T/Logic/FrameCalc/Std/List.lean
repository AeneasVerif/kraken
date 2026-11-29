module

public import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# `framecalc` standard module: `List`

Generic list support shared by `Bytes` and `Array`:

* `[scoped grind hom]` list length rules (in `LeanQbe.T.FC`), including `length_take_ite`
  (stated with `if` because Grind's arithmetic splits `if` rather than `min`).
* `FC.atomizeHyp`: names every updated list (`xs.set k v`,
  `xs.take off ++ ys ++ xs.drop (off + len)`, or `ys ++ xs.drop len`, regardless of element type)
  in a heap fact as an opaque variable `pk` with `hpk : pk.length = xs.length`, preventing term
  blowup across stores.
* `FC.eqImp`: builds `∀ m, rhsAtomsCanon m → lhs m` from `lhs = rhsAtomsCanon`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.FC

theorem length_take_ite {α : Type _} (n : Nat) (l : List α) :
    (l.take n).length = if n ≤ l.length then n else l.length := by
  rw [List.length_take]; split <;> omega

attribute [scoped grind hom] List.length_append List.length_drop List.length_cons List.length_nil
  List.length_replicate List.length_map List.length_set length_take_ite

/-! An updated list keeps its length (`FC.atomizeHyp` names it with this fact). -/

theorem length_slice_replace {α : Type _} (xs ys : List α) (off len : Nat)
    (hlen : off + len ≤ xs.length) (hy : ys.length = len) :
    (xs.take off ++ ys ++ xs.drop (off + len)).length = xs.length := by
  simp only [List.length_append, List.length_take, List.length_drop, hy]; omega

theorem length_prefix_replace {α : Type _} (xs ys : List α) (len : Nat)
    (hlen : len ≤ xs.length) (hy : ys.length = len) :
    (ys ++ xs.drop len).length = xs.length := by
  simp only [List.length_append, List.length_drop, hy]; omega

end LeanQbe.T.FC

end

public meta section

namespace FC

open Lean Meta

/-- Turn `eq : lhs = rhsAtomsCanon` into `∀ m, rhsAtomsCanon m → lhs m`. -/
def eqImp (memTy : Expr) (rhsAtomsCanon : Expr) (eq : Expr) : MetaM Expr := do
  withLocalDeclD `m memTy fun m => do
    withLocalDeclD `h (mkApp rhsAtomsCanon m) fun hh => do
      mkLambdaFVars #[m, hh] (← mkEqMPR (← mkCongrFun eq m) hh)

/-- A list as repack leaves it after an update (`xs.set k v`,
`xs.take off ++ ys ++ xs.drop (off + len)`, or `ys ++ xs.drop len`): `xs` and a proof that the
updated list has length `xs.length`. -/
def replacedLen? (L : Expr) : FC.GrindContextM (Option (Expr × Expr)) := do
  if L.isAppOfArity ``List.set 4 then
    let α := L.getArg! 0
    let xs := L.getArg! 1
    let i := L.getArg! 2
    let v := L.getArg! 3
    let pf ← FC.withCtx (mkAppOptM ``List.length_set #[α, xs, i, v])
    return some (xs, pf)
  unless L.isAppOfArity ``HAppend.hAppend 6 do return none
  let lhs := L.appFn!.appArg!
  let rhs := L.appArg!
  unless rhs.isAppOfArity ``List.drop 3 do return none
  let k := rhs.appFn!.appArg!
  let xs := rhs.appArg!
  let xsLen ← FC.withCtx (mkAppM ``List.length #[xs])
  if lhs.isAppOfArity ``HAppend.hAppend 6 then
    let pre := lhs.appFn!.appArg!
    let ys := lhs.appArg!
    if pre.isAppOfArity ``List.take 3 && pre.appArg! == xs && k.isAppOfArity ``HAdd.hAdd 6 &&
        k.appFn!.appArg! == pre.appFn!.appArg! then
      let off := pre.appFn!.appArg!
      let len := k.appArg!
      let some p1 ← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[k, xsLen])) | return none
      let some p2 ← FC.discharge? (← FC.withCtx do mkEq (← mkAppM ``List.length #[ys]) len)
        | return none
      let pf ← FC.withCtx (mkAppM ``LeanQbe.T.FC.length_slice_replace #[xs, ys, off, len, p1, p2])
      return some (xs, pf)
  let some p1 ← FC.discharge? (← FC.withCtx (mkAppM ``LE.le #[k, xsLen])) | return none
  let some p2 ← FC.discharge? (← FC.withCtx do mkEq (← mkAppM ``List.length #[lhs]) k) | return none
  return some (xs, ← FC.withCtx (mkAppM ``LeanQbe.T.FC.length_prefix_replace #[xs, lhs, k, p1, p2]))

private def isReplacedShape (e : Expr) : Bool :=
  !e.hasLooseBVars &&
    (e.isAppOfArity ``List.set 4 ||
      (e.isAppOfArity ``HAppend.hAppend 6 && e.appArg!.isAppOfArity ``List.drop 3))

/-- An updated list in a heap fact: the first subterm matching `replacedLen?`'s outer shape
(`xs.set _ _` or `_ ++ xs.drop _`), whichever atom it sits in (`bytes a L`, `array64 a L`,
`Eq (L.At a)`, etc.). -/
def findReplaced? (ty : Expr) : Option Expr :=
  ty.find? isReplacedShape

/-- Client API (§13): name every updated list in a heap fact `h`. Each updated list `L` becomes
an opaque variable `pk` (opened from `∃ pk, pk = L`, so the equation stays available as
`pk_h : pk = L`) with `hpk : pk.length = xs.length`; returns `h` transported to the `pk` spelling.
Heap terms and length goals then stay over atoms however many stores follow. `pk` must not be a
`let`: Grind's preprocessor unfolds local definitions, and every certificate would spell out the
list's whole update history, doubling with each store. -/
partial def atomizeHyp (h : Expr) : FC.GrindContextM Expr := do
  let ty ← FC.withCtx do return (← instantiateMVars (← inferType h)).headBeta
  let some L := findReplaced? ty | return h
  let some (xs, hl) ← replacedLen? L | return h
  let listTy ← FC.withCtx (whnfR (← inferType L))
  let exPf ← FC.withCtx do
    let p ← withLocalDeclD `pk listTy fun x => do mkLambdaFVars #[x] (← mkEq x L)
    mkAppOptM ``Exists.intro #[listTy, p, L, ← mkEqRefl L]
  let (pk, hx) ← FC.openExists exPf m!"updated list" `pk
  FC.addFact (← FC.withCtx (inferType hx)) hx
  let hpkTy ← FC.withCtx do mkEq (← mkAppM ``List.length #[pk]) (← mkAppM ``List.length #[xs])
  let hpkPf ← FC.withCtx do
    mkEqTrans (← mkCongrArg (← mkAppOptM ``List.length #[listTy.appArg!]) hx) hl
  discard <| FC.addHave `hpk hpkTy hpkPf
  let h' ← FC.withCtx do
    let motive := mkLambda `l .default listTy (← kabstract ty L)
    mkEqMPR (← mkCongrArg motive hx) h
  atomizeHyp h'

end FC

end
