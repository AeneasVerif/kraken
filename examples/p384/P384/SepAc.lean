import Lean
import P384.Mem

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Lean Meta Elab Tactic
open Std.ExtHashMap
open Kraken.X64

namespace P384.SepAc

theorem dsep_assoc (p q r : DataMem → Prop) : (p ⋆ q) ⋆ r = p ⋆ (q ⋆ r) :=
  sep_assoc p q r

theorem dsep_comm (p q : DataMem → Prop) : p ⋆ q = q ⋆ p :=
  sep_comm p q

theorem dsep_comm_l (p q r : DataMem → Prop) : p ⋆ (q ⋆ r) = q ⋆ (p ⋆ r) :=
  sep_comm_l p q r

theorem dsep_congr_r (p : DataMem → Prop) {q q' : DataMem → Prop} (h : q = q') :
    p ⋆ q = p ⋆ q' :=
  congrArg (p ⋆ ·) h

theorem dsep_trans {p q r : DataMem → Prop} (h1 : p = q) (h2 : q = r) : p = r :=
  h1.trans h2

theorem dsep_symm {p q : DataMem → Prop} (h : p = q) : q = p :=
  h.symm

theorem dsep_rfl (p : DataMem → Prop) : p = p :=
  rfl

private def mkSep (sepPrefix a b : Expr) : Expr :=
  mkApp2 sepPrefix a b

private def splitSep? (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := e.eta
  let fn := e.getAppFn
  match fn with
  | .const ``Std.ExtHashMap.sep _ =>
    if e.getAppNumArgs == 8 then
      match e with
      | .app (.app pref a) b => some (pref, a, b)
      | _ => none
    else
      none
  | _ => none

private def rightAssoc (sepPrefix : Expr) : List Expr → Expr
  | [x] => x
  | x :: xs => mkSep sepPrefix x (rightAssoc sepPrefix xs)
  | [] => unreachable!

private partial def normRight (sepPrefix e : Expr) : List Expr × Expr :=
  match splitSep? e with
  | some (_, l, r) =>
    match splitSep? l with
    | some (_, x, y) =>
      let step := mkApp3 (mkConst ``dsep_assoc) x y r
      let e' := mkSep sepPrefix x (mkSep sepPrefix y r)
      let (atoms, hrest) := normRight sepPrefix e'
      (atoms, mkApp5 (mkConst ``dsep_trans) e e' (rightAssoc sepPrefix atoms) step hrest)
    | none =>
      let (rs, hr) := normRight sepPrefix r
      let r' := rightAssoc sepPrefix rs
      (l :: rs, mkApp4 (mkConst ``dsep_congr_r) l r r' hr)
  | none =>
    ([e], mkApp (mkConst ``dsep_rfl) e)

private def pullFront (sepPrefix : Expr) : List Expr → Nat → List Expr × Expr
  | xs, 0 => (xs, mkApp (mkConst ``dsep_rfl) (rightAssoc sepPrefix xs))
  | [a, b], 1 => ([b, a], mkApp2 (mkConst ``dsep_comm) a b)
  | a :: b :: rest, 1 =>
    let r := rightAssoc sepPrefix rest
    (b :: a :: rest, mkApp3 (mkConst ``dsep_comm_l) a b r)
  | a :: rest, idx + 1 =>
    let (rest', h1) := pullFront sepPrefix rest idx
    match rest' with
    | b :: tail =>
      let rOrig := rightAssoc sepPrefix rest
      let rMid := rightAssoc sepPrefix (b :: tail)
      let eOrig := mkSep sepPrefix a rOrig
      let eMid := mkSep sepPrefix a rMid
      let eOut := mkSep sepPrefix b (mkSep sepPrefix a (rightAssoc sepPrefix tail))
      let hc := mkApp4 (mkConst ``dsep_congr_r) a rOrig rMid h1
      let hs := mkApp3 (mkConst ``dsep_comm_l) a b (rightAssoc sepPrefix tail)
      (b :: a :: tail, mkApp5 (mkConst ``dsep_trans) eOrig eMid eOut hc hs)
    | [] => unreachable!
  | xs, _ => (xs, mkApp (mkConst ``dsep_rfl) (rightAssoc sepPrefix xs))

private def atomEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withTransparency .reducible <| isDefEq a b

private def findIdxAtom (xs : List Expr) (target : Expr) : MetaM (Option Nat) := do
  let mut i := 0
  for x in xs do
    if x == target then return some i
    i := i + 1
  i := 0
  for x in xs do
    if ← withTransparency .reducible <| isDefEq x target then return some i
    i := i + 1
  return none

private partial def permProof (sepPrefix : Expr) (ls rs : List Expr) : MetaM Expr := do
  match ls, rs with
  | [l], [r] =>
    if ← atomEq l r then
      return mkApp (mkConst ``dsep_rfl) l
    else
      throwError "sep_ac: atom mismatch:\n  {l}\nvs\n  {r}"
  | _, r :: rtail =>
    let some idx ← findIdxAtom ls r
      | throwError "sep_ac: could not find atom\n  {r}\nin remaining LHS atoms:\n  {ls}"
    let (ls', hpull) := pullFront sepPrefix ls idx
    match ls' with
    | lhead :: ltail =>
      let htail ← permProof sepPrefix ltail rtail
      let e0 := rightAssoc sepPrefix ls
      let e1 := mkSep sepPrefix lhead (rightAssoc sepPrefix ltail)
      let e2 := mkSep sepPrefix lhead (rightAssoc sepPrefix rtail)
      let hcong := mkApp4 (mkConst ``dsep_congr_r) lhead
        (rightAssoc sepPrefix ltail) (rightAssoc sepPrefix rtail) htail
      return mkApp5 (mkConst ``dsep_trans) e0 e1 e2 hpull hcong
    | [] => throwError "sep_ac: internal empty list"
  | _, _ =>
    throwError "sep_ac: atom count mismatch ({ls.length} vs {rs.length})"

private def findSepPrefix? (e : Expr) : Option Expr :=
  match splitSep? e with
  | some (pref, _, _) => some pref
  | none => none

elab "sep_ac" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := ty.eq?
      | throwError "sep_ac: expected equality goal, got {ty}"
    let some pref := (findSepPrefix? lhs).orElse (fun _ => findSepPrefix? rhs)
      | if ← atomEq lhs rhs then
          g.assign (mkApp (mkConst ``dsep_rfl) lhs)
          return
        else
          throwError "sep_ac: goal is not a ⋆-equality: {ty}"
    let (ls, hlhs) := normRight pref lhs
    let (rs, hrhs) := normRight pref rhs
    if ls.length != rs.length then
      throwError "sep_ac: atom count mismatch ({ls.length} vs {rs.length}):\n  LHS: {ls}\n  RHS: {rs}"
    let hperm ← permProof pref ls rs
    let lNorm := rightAssoc pref ls
    let rNorm := rightAssoc pref rs
    let hrhsSym := mkApp3 (mkConst ``dsep_symm) rhs rNorm hrhs
    let h12 := mkApp5 (mkConst ``dsep_trans) lhs lNorm rNorm hlhs hperm
    let proof := mkApp5 (mkConst ``dsep_trans) lhs rNorm rhs h12 hrhsSym
    g.assign proof

end P384.SepAc
