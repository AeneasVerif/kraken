module

public import LeanQbe.T.Native.Portable
public meta import Lean
public meta import LeanQbe.T.Native.Portable

/-!
# Tier-1 `NativeProc.post` Proof-Assembly Kit (`Tier1.PostKit`)

Shared non-TCB Tier-1 automation helpers (`0` `LeanQbeAttest`/`LeanQbeNative` imports, `<= std3`
where non-meta) for unpacking `LeanQbe.Attest.runExec` postconditions and building `SizedBytes`
and `∀ x ∈ xs, P x` kernel proofs without byte-by-byte literal unfolding.
-/

set_option autoImplicit false

namespace Tier1.PostKit

open LeanQbe.T.Native

public section

/-- Symbolic first element of `sizedInputs` without unfolding `SizedBytes.toList` literals. -/
public theorem sizedInputs_getElem_zero (a : SizedBytes) (bs : List SizedBytes)
    (h : 0 < (sizedInputs (a :: bs).toArray).size) :
    (sizedInputs (a :: bs).toArray)[0] = a.toList := by
  simp [sizedInputs]

/-- Symbolic second element of `sizedInputs` without unfolding `SizedBytes.toList` literals. -/
public theorem sizedInputs_getElem_one (a b : SizedBytes) (bs : List SizedBytes)
    (h : 1 < (sizedInputs (a :: b :: bs).toArray).size) :
    (sizedInputs (a :: b :: bs).toArray)[1] = b.toList := by
  simp [sizedInputs]

/-- `List.mem_cons` eliminator applied by `buildListForallMem` / `buildListForallGen`. -/
public theorem mem_cons_elim.{u} {α : Type u} {x a : α} {l : List α} (h : x ∈ a :: l) :
    x = a ∨ x ∈ l :=
  List.mem_cons.mp h

end

public meta section

open Lean Meta

/-- Decomposed components of `hPost : NativeProc.post proc (sizedInputs #[...]) ⟨rc, outs⟩`. -/
public structure NativePostParts where
  procE : Expr
  insE : Expr
  obsE : Expr
  inSbs : Array Expr
  inListTail : Expr
  rcE : Expr
  outsE : Expr
  outSbs? : Option (Array Expr) := none
  deriving Inhabited

/-- Peel `count` leading `List.cons` elements from `listE`, returning `(elems, tail)`. -/
public def unpackListPrefix (what : String) (listE : Expr) (count : Nat) :
    MetaM (Array Expr × Expr) := do
  let mut elems : Array Expr := Array.mkEmpty count
  let mut cur := listE
  for idx in [0:count] do
    let_expr List.cons _ hd tl := cur.consumeMData
      | throwError "PostKit: expected {count} {what}, stopped at #{idx}:{indentExpr listE}"
    elems := elems.push hd
    cur := tl
  return (elems, cur)

/-- Validate and unpack `hPost : proc.post (sizedInputs #[...]) ⟨rc, outs⟩`. -/
public def destructNativePost (hPost : Expr) (nIns : Nat) (nOuts? : Option Nat := none) :
    MetaM NativePostParts := do
  let hPostTy := (← inferType hPost).consumeMData
  let_expr NativeProc.post procE insE obsE := hPostTy
    | throwError "PostKit.destructNativePost: expected NativeProc.post, got{indentExpr hPostTy}"
  let_expr sizedInputs inArrE := insE.consumeMData
    | throwError "PostKit.destructNativePost: expected sizedInputs, got{indentExpr insE}"
  let_expr List.toArray _ inListE := inArrE.consumeMData
    | throwError "PostKit.destructNativePost: expected List.toArray in inputs{indentExpr inArrE}"
  let (inSbs, inListTail) ← unpackListPrefix "input(s)" inListE nIns
  let_expr NativeObs.mk rcE outsE := obsE.consumeMData
    | throwError "PostKit.destructNativePost: expected NativeObs.mk, got{indentExpr obsE}"
  let outSbs? ← match nOuts? with
    | none => pure none
    | some nOuts =>
      let_expr sizedOutputs outArrE := outsE.consumeMData
        | throwError "PostKit.destructNativePost: expected sizedOutputs, got{indentExpr outsE}"
      let_expr List.toArray _ outListE := outArrE.consumeMData
        | throwError
          "PostKit.destructNativePost: expected List.toArray in outputs{indentExpr outArrE}"
      let (outSbs, _) ← unpackListPrefix "output(s)" outListE nOuts
      pure (some outSbs)
  return { procE, insE, obsE, inSbs, inListTail, rcE, outsE, outSbs? }

/-- Build a canonical `SizedBytes.mk len n` literal matching `LeanQbe.Attest`. -/
public def mkSbLit (ba : ByteArray) : Expr :=
  mkApp2 (mkConst ``SizedBytes.mk) (mkRawNatLit ba.size) (mkRawNatLit (encodeByteArray ba))

/-- Build a kernel `Eq.refl` cast via `id` for any definitional equality `lhs = rhs`. -/
public def mkDefEqRefl (ty lhs rhs : Expr) : Expr :=
  mkApp2 (mkConst ``id [.zero]) (mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs rhs)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty rhs)

/-- Build a proof of `sb.Valid` (`sb.n >>> (8 * sb.len) = 1`) via a single `Nat.shiftRight`. -/
public def mkSbValidProof (sbE : Expr) : Expr :=
  mkApp2 (mkConst ``id [.zero]) (mkApp (mkConst ``SizedBytes.Valid) sbE)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit 1))

/-- Build a proof of `sb.toList = bytesList` when `sb` is definitionally `SizedBytes.ofList`. -/
public def mkSbToListEqOfList (sbE bytesListE : Expr) : Expr :=
  let sbTy := mkConst ``SizedBytes
  let listUInt8Ty := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
  let sbOfList := mkApp (mkConst ``SizedBytes.ofList) bytesListE
  let hSbEq := mkDefEqRefl sbTy sbE sbOfList
  let hCongr := mkApp6 (mkConst ``congrArg [.succ .zero, .succ .zero])
    sbTy listUInt8Ty sbE sbOfList (mkConst ``SizedBytes.toList) hSbEq
  let hToList := mkApp (mkConst ``SizedBytes.toList_ofList) bytesListE
  mkApp6 (mkConst ``Eq.trans [.succ .zero])
    listUInt8Ty
    (mkApp (mkConst ``SizedBytes.toList) sbE)
    (mkApp (mkConst ``SizedBytes.toList) sbOfList)
    bytesListE hCongr hToList

private partial def buildListForallLoop (elemTy : Expr) (elems prfs : Array Expr)
    (mkProp : Expr → MetaM Expr) (idx : Nat) (remList : Expr) : MetaM Expr := do
  if h : idx < elems.size then
    let hd := elems[idx]
    let w ← whnf remList
    let tl ← match w.consumeMData.getAppFnArgs with
      | (``List.cons, #[_, _, tl]) => pure tl
      | _ => throwError "PostKit.buildListForallMem: list tail mismatch at #{idx}"
    let tailPrf ← buildListForallLoop elemTy elems prfs mkProp (idx + 1) tl
    withLocalDeclD `x elemTy fun xF => do
      let memTy ← mkAppM ``Membership.mem #[remList, xF]
      withLocalDeclD `hx memTy fun hxF => do
        let orPrf ← mkAppM ``mem_cons_elim #[hxF]
        let predLam ← withLocalDeclD `y elemTy fun yF => do
          mkLambdaFVars #[yF] (← mkProp yF)
        let leftCase ← withLocalDeclD `heq (← mkEq xF hd) fun heqF => do
          let body ← mkEqMPR (← mkCongrArg predLam heqF) prfs[idx]!
          mkLambdaFVars #[heqF] body
        let rightCase ← withLocalDeclD `htl (← mkAppM ``Membership.mem #[tl, xF]) fun htlF =>
          mkLambdaFVars #[htlF] (mkApp2 tailPrf xF htlF)
        mkLambdaFVars #[xF, hxF] (← mkAppM ``Or.elim #[orPrf, leftCase, rightCase])
  else
    withLocalDeclD `x elemTy fun xF => do
      let memTy ← mkAppM ``Membership.mem #[remList, xF]
      withLocalDeclD `hx memTy fun hxF => do
        let goalTy ← mkProp xF
        let falsePrf ← mkAppM ``List.not_mem_nil #[hxF]
        mkLambdaFVars #[xF, hxF] (← mkAppOptM ``False.elim #[some goalTy, some falsePrf])

/-- Build a proof of `∀ x ∈ remList, P x` from per-element proofs `prfs[i] : P elems[i]`. -/
public def buildListForallMem (elemTy : Expr) (elems prfs : Array Expr)
    (mkProp : Expr → MetaM Expr) (remList : Expr) : MetaM Expr := do
  unless elems.size == prfs.size do
    throwError "PostKit.buildListForallMem: {elems.size} element(s) vs {prfs.size} proof(s)"
  buildListForallLoop elemTy elems prfs mkProp 0 remList

/-- Construct `(listE, prfE)` with `prfE : ∀ x ∈ listE, P x` over `Type 0` elements `elems`. -/
public def buildListForallGen (elemTy : Expr) (elems prfs : Array Expr)
    (mkProp : Expr → MetaM Expr) : MetaM (Expr × Expr) := do
  let listE := elems.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) elemTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) elemTy)
  return (listE, ← buildListForallMem elemTy elems prfs mkProp listE)

end

end Tier1.PostKit
