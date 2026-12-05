/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.FlatInterp
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Tier3.Core
public import LeanQbe.T.FastInterp.Tier3.CoreLemmas
public meta import Lean
public meta import LeanQbe.T.Ops
public meta import LeanQbe.T.Flat
public meta import LeanQbe.T.FastInterp.Word
public meta import LeanQbe.T.FastInterp.Tier3.Core
public meta import LeanQbe.T.FastInterp.Tier3.CoreLemmas

/-!
# Tier-3 Elaborator Core: Kernel Decoding, `OpCode` Metadata & CFG Flattening (`CoreElab`)

Shared `meta` infrastructure for `LeanQbe.T.FastInterp.Tier3.Elab`:
- Kernel WHNF reduction (`kwhnf`, `natOf`, `strOf`) and `Expr` constructors.
- Word-supported `TyKind` / `ArgSpec` / `OpCode` decoding (`decodeTy`, `decodeArg`, `decodeOpCode`).
- `TFlat` CFG flattening into indexed `BlkEntry` tables and `FlatNode` ASTs (including
  `.call` escape resume blocks for `T3LoopOut.call`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.Tier3

open Lean Meta Elab Command
open LeanQbe.T LeanQbe.T.FastInterp

meta section

/-! ## 1. Kernel Reduction, Literal Decoding, and `Expr` Helpers -/

/-- Reduce `e` to WHNF in the Lean kernel and strip metadata. -/
def kwhnf (cmd : String) (e : Lean.Expr) : MetaM Lean.Expr := do
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok w => return w.consumeMData
  | .error _ => throwError "{cmd}: kernel reduction failed on{indentExpr e}"

/-- Extract a `Nat` literal from `e` via kernel WHNF (with `Meta.evalNat` fallback). -/
def natOf (cmd what : String) (e : Lean.Expr) : MetaM Nat := do
  let w ← kwhnf cmd e
  match w with
  | .lit (.natVal n) => return n
  | _ =>
    if let some n ← Meta.evalNat w then return n
    throwError "{cmd}: {what} did not reduce to a Nat literal:{indentExpr w}"

/-- Extract a `String` literal from `e` via kernel WHNF. -/
def strOf (cmd what : String) (e : Lean.Expr) : MetaM String := do
  let w ← kwhnf cmd e
  match w with
  | .lit (.strVal s) => return s
  | _ => throwError "{cmd}: {what} did not reduce to a String literal:{indentExpr w}"

def mkNatLe (a b : Nat) : Lean.Expr :=
  mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst ``instLENat)
    (mkRawNatLit a) (mkRawNatLit b)

def mkNatLtExpr (a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) a b

def mkNatLt (a b : Nat) : Lean.Expr := mkNatLtExpr (mkRawNatLit a) (mkRawNatLit b)

def mkEqRefl (ty val : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty val

def mkOptSome (ty val : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) ty val

def mkEqBoolTrueRefl : Lean.Expr := mkEqRefl (mkConst ``Bool) (mkConst ``Bool.true)

def mkDecideLe (a b : Nat) : Lean.Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) (mkNatLe a b)
    (mkApp2 (mkConst ``Nat.decLe) (mkRawNatLit a) (mkRawNatLit b)) mkEqBoolTrueRefl

def mkDecideLt (a b : Nat) : Lean.Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) (mkNatLt a b)
    (mkApp2 (mkConst ``Nat.decLt) (mkRawNatLit a) (mkRawNatLit b)) mkEqBoolTrueRefl

def mkU64LitExpr (k : Nat) : Lean.Expr := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit k)
def mkU32LitExpr (k : Nat) : Lean.Expr := mkApp (mkConst ``UInt32.ofNat) (mkRawNatLit k)

def mkU64ListExpr (xs : List Lean.Expr) : Lean.Expr :=
  let u64 := mkConst ``UInt64
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) u64 x acc)
    (mkApp (mkConst ``List.nil [.zero]) u64)

def mkNatListExpr (ns : List Nat) : Lean.Expr :=
  let natTy := mkConst ``Nat
  ns.foldr (fun n acc => mkApp3 (mkConst ``List.cons [.zero]) natTy (mkRawNatLit n) acc)
    (mkApp (mkConst ``List.nil [.zero]) natTy)

def mkU64Tup1 (a : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``UInt64) (mkConst ``PUnit [.succ .zero])
    a (mkConst ``PUnit.unit [.succ .zero])

def mkU64Tup2 (a b : Lean.Expr) : Lean.Expr :=
  let unitTy := mkConst ``PUnit [.succ .zero]
  let u64 := mkConst ``UInt64
  let tailTy := mkApp2 (mkConst ``Prod [.zero, .zero]) u64 unitTy
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) u64 tailTy a (mkU64Tup1 b)

/-- Word-supported IR type classification. -/
inductive TyKind where
  | bool
  | bits (n bytes : Nat)

/-- Decode a closed `Ty` expression into `TyKind`. -/
def decodeTy (cmd : String) (e : Lean.Expr) : MetaM TyKind := do
  let w ← kwhnf cmd e
  if w.isAppOfArity ``Ty.bool 0 then
    return .bool
  if w.isAppOfArity ``Ty.bits 1 then
    let n ← natOf cmd "bits width" (w.getArg! 0)
    unless n ≤ 64 do
      throwError "{cmd}: bit width {n} > 64 is not word-supported"
    return .bits n ((n + 7) / 8)
  throwError "{cmd}: unsupported non-word Ty:{indentExpr w}"

/-- Decode a closed `List Ty` expression into `List TyKind`. -/
def decodeTyList (cmd : String) (e : Lean.Expr) : MetaM (List TyKind) := do
  let mut cur ← kwhnf cmd e
  let mut acc : Array TyKind := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (← decodeTy cmd (cur.getArg! 1))
    cur ← kwhnf cmd (cur.getArg! 2)
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "{cmd}: expected List Ty, got{indentExpr cur}"
  return acc.toList

def tyKindExpr : TyKind → Lean.Expr
  | .bool => mkConst ``Ty.bool | .bits n _ => mkApp (mkConst ``Ty.bits) (mkRawNatLit n)

def tyWordWidth : TyKind → Nat | .bool => 1 | .bits n _ => n
def tyKindStr : TyKind → String | .bool => "bool" | .bits n _ => s!"i{n}"

/-- Normalized operand specification. -/
inductive ArgSpec where
  | var (idx : Nat)
  | imm (val : Nat) (valExpr : Lean.Expr)

/-- Decode an `Arg K ty` expression into `ArgSpec`. -/
def decodeArg (cmd : String) (ty : TyKind) (e : Lean.Expr) : MetaM ArgSpec := do
  let w ← kwhnf cmd e
  if w.isAppOfArity ``Arg.var 3 then
    let idx ← natOf cmd "var index" (w.getArg! 2)
    return .var idx
  if w.isAppOfArity ``Arg.imm 3 then
    let valE := w.getArg! 2
    match ty with
    | .bool =>
      let b ← kwhnf cmd valE
      if b.isAppOfArity ``Bool.true 0 then return .imm 1 b
      if b.isAppOfArity ``Bool.false 0 then return .imm 0 b
      throwError "{cmd}: bool immediate did not reduce:{indentExpr b}"
    | .bits n _ =>
      let k ← natOf cmd "bitvec immediate"
        (mkApp2 (mkConst ``BitVec.toNat) (mkRawNatLit n) valE)
      return .imm k valE
  throwError "{cmd}: malformed Arg:{indentExpr w}"

def mkTyListExpr (ts : List TyKind) : Lean.Expr :=
  let tyTy := mkConst ``Ty
  ts.foldr (fun t acc => mkApp3 (mkConst ``List.cons [.zero]) tyTy (tyKindExpr t) acc)
    (mkApp (mkConst ``List.nil [.zero]) tyTy)

def mkNormArgExpr (t : TyKind) : ArgSpec → Lean.Expr
  | .var idx => mkApp3 (mkConst ``Arg.var) (mkConst ``K) (tyKindExpr t) (mkRawNatLit idx)
  | .imm _ vE => mkApp3 (mkConst ``Arg.imm) (mkConst ``K) (tyKindExpr t) vE

def mkNormTupArgs : List TyKind → List ArgSpec → Lean.Expr
  | [], [] => mkConst ``PUnit.unit [.succ .zero]
  | t :: ts, a :: as =>
    let argK := mkApp (mkConst ``Arg) (mkConst ``K)
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkApp argK (tyKindExpr t))
      (mkApp3 (mkConst ``Tup) (mkConst ``Ty) argK (mkTyListExpr ts))
      (mkNormArgExpr t a) (mkNormTupArgs ts as)
  | _, _ => mkConst ``PUnit.unit [.succ .zero]

/-- Decode a tuple of `Arg K` expressions against expected types. -/
def decodeTupArgs (cmd : String) (tys : List TyKind) (e : Lean.Expr) :
    MetaM (List ArgSpec) := do
  match tys with
  | [] => return []
  | t :: rest =>
    let w ← kwhnf cmd e
    unless w.isAppOfArity ``Prod.mk 4 do
      throwError "{cmd}: expected operand pair for {tyKindStr t}, got{indentExpr w}"
    return (← decodeArg cmd t (w.getArg! 2)) :: (← decodeTupArgs cmd rest (w.getArg! 3))

def gId (n : Name) : Ident := mkCIdent n
def mkNatStx (n : Nat) : Term := Syntax.mkNumLit (toString n)
def mkU64LitStx (n : Nat) : Term := Unhygienic.run `($(gId ``UInt64.ofNat) $(mkNatStx n))

/-! ## 2. `OpCode` Decoding & CFG Flattening -/

/-- Decoded metadata for one word-supported `OpCode`. -/
structure OpInfo where
  isGuarded : Bool := false
  hasDirectPair : Bool := false
  numRes : Nat := 1
  opCodeExpr : Lean.Expr
  mkStx : Array Term → Term
  mkCondStx : Array Term → Term := fun _ => mkCIdent ``Bool.true
  mkCondExpr : Array Lean.Expr → MetaM Lean.Expr := fun _ => pure (mkConst ``Bool.true)
  mkResValStx : Array Term → Term × Option (Term × Term) := fun _ => (mkIdent `_v, none)
  mkEvalWordProof : Array Lean.Expr → Lean.Expr

/-- Decode a `CmpOp` constructor expression. -/
def decodeCmpOp (cmd : String) (e : Lean.Expr) : MetaM (Name × Lean.Expr) := do
  let w ← kwhnf cmd e
  let candidates := [
    ``CmpOp.eq, ``CmpOp.ne, ``CmpOp.ult, ``CmpOp.ule, ``CmpOp.ugt,
    ``CmpOp.uge, ``CmpOp.slt, ``CmpOp.sle, ``CmpOp.sgt, ``CmpOp.sge
  ]
  for nm in candidates do
    if w.isAppOfArity nm 0 then return (nm, mkConst nm)
  throwError "{cmd}: unsupported CmpOp:{indentExpr w}"

/-- Decode any word-supported `OpCode` into operand types and emitter/proof builders. -/
def decodeOpCode (cmd : String) (codeExpr : Lean.Expr) :
    MetaM (List TyKind × OpInfo) := do
  let w ← kwhnf cmd codeExpr
  let mk1 (tE : Lean.Expr) (t : TyKind) (mkS : Term → Term) (ew : Name)
      (ex : Array Lean.Expr := #[]) : MetaM (List TyKind × OpInfo) :=
    return ([t], {
      opCodeExpr := w, mkStx := fun a => mkS a[0]!
      mkEvalWordProof := fun a =>
        mkAppN (mkConst ew) (#[tE, mkEqBoolTrueRefl] ++ ex ++ #[a[0]!]) })
  let mk2 (tE : Lean.Expr) (t : TyKind) (mkS : Term → Term → Term) (ew : Name) :
      MetaM (List TyKind × OpInfo) :=
    return ([t, t], {
      opCodeExpr := w, mkStx := fun a => mkS a[0]! a[1]!
      mkEvalWordProof := fun a => mkAppN (mkConst ew) #[tE, mkEqBoolTrueRefl, a[0]!, a[1]!] })
  let mkB1 (n : Nat) (mkS : Term → Term) (ew : Name) : MetaM (List TyKind × OpInfo) := do
    unless n ≤ 64 do throwError "{cmd}: width {n} > 64"
    return ([.bits n ((n + 7) / 8)], {
      opCodeExpr := w, mkStx := fun a => mkS a[0]!
      mkEvalWordProof := fun a =>
        mkAppN (mkConst ew) #[mkRawNatLit n, mkDecideLe n 64, a[0]!] })
  let mkB2 (n : Nat) (mkS : Term → Term → Term) (ew : Name)
      (guarded : Bool := false) (numRes : Nat := 1) (hasDirectPair : Bool := false)
      (mkCS : Array Term → Term := fun _ => mkCIdent ``Bool.true)
      (mkCE : Array Lean.Expr → MetaM Lean.Expr := fun _ => pure (mkConst ``Bool.true))
      (mkRV : Array Term → Term × Option (Term × Term) := fun _ => (mkIdent `_v, none)) :
      MetaM (List TyKind × OpInfo) := do
    unless n ≤ 64 do throwError "{cmd}: width {n} > 64"
    return ([.bits n ((n + 7) / 8), .bits n ((n + 7) / 8)], {
      isGuarded := guarded, hasDirectPair, numRes, opCodeExpr := w
      mkStx := fun a => mkS a[0]! a[1]!, mkCondStx := mkCS, mkCondExpr := mkCE
      mkResValStx := mkRV
      mkEvalWordProof := fun a =>
        mkAppN (mkConst ew) #[mkRawNatLit n, mkDecideLe n 64, a[0]!, a[1]!] })
  if w.isAppOfArity ``OpCode.copy 1 then
    let tE := w.getArg! 0; return ← mk1 tE (← decodeTy cmd tE) id ``evalWord_copy
  for (opNm, mkB, ewNm) in [
      (``OpCode.add, fun a b => Unhygienic.run `($a + $b), ``evalWord_add),
      (``OpCode.sub, fun a b => Unhygienic.run `($a - $b), ``evalWord_sub),
      (``OpCode.mul, fun a b => Unhygienic.run `($a * $b), ``evalWord_mul)] do
    if w.isAppOfArity opNm 1 then
      let tE := w.getArg! 0; let t ← decodeTy cmd tE; let wi := tyWordWidth t
      let mkS a b := Unhygienic.run `(($(mkB a b)) &&& $(gId ``mask64) $(mkNatStx wi))
      return ← mk2 tE t mkS ewNm
  if w.isAppOfArity ``OpCode.neg 1 then
    let tE := w.getArg! 0; let t ← decodeTy cmd tE; let wi := tyWordWidth t
    let mkS a := Unhygienic.run `(($(mkU64LitStx 0) - $a) &&& $(gId ``mask64) $(mkNatStx wi))
    return ← mk1 tE t mkS ``evalWord_neg
  for (opNm, mkB, ewNm) in [
      (``OpCode.and, fun a b => Unhygienic.run `($a &&& $b), ``evalWord_and),
      (``OpCode.or, fun a b => Unhygienic.run `($a ||| $b), ``evalWord_or),
      (``OpCode.xor, fun a b => Unhygienic.run `($a ^^^ $b), ``evalWord_xor)] do
    if w.isAppOfArity opNm 1 then
      let tE := w.getArg! 0; return ← mk2 tE (← decodeTy cmd tE) mkB ewNm
  if w.isAppOfArity ``OpCode.not 1 then
    let tE := w.getArg! 0; let t ← decodeTy cmd tE; let wi := tyWordWidth t
    let mkS a := Unhygienic.run `((~~~$a) &&& $(gId ``mask64) $(mkNatStx wi))
    return ← mk1 tE t mkS ``evalWord_not
  for (opNm, fnNm, ewNm) in [
      (``OpCode.shl, ``shlWord, ``evalWord_shl), (``OpCode.lshr, ``lshrWord, ``evalWord_lshr),
      (``OpCode.ashr, ``ashrWord, ``evalWord_ashr), (``OpCode.rotl, ``rotlWord, ``evalWord_rotl),
      (``OpCode.rotr, ``rotrWord, ``evalWord_rotr)] do
    if w.isAppOfArity opNm 1 then
      let tE := w.getArg! 0; let t ← decodeTy cmd tE; let wi := tyWordWidth t
      let mkS a b := Unhygienic.run `($(gId fnNm) $(mkNatStx wi) $a $b)
      return ← mk2 tE t mkS ewNm
  if w.isAppOfArity ``OpCode.bswap 1 then
    let tE := w.getArg! 0; let t ← decodeTy cmd tE; let wi := tyWordWidth t
    unless wi == 16 || wi == 32 || wi == 64 do throwError "{cmd}: bswap width {wi} unsupported"
    let mkS a := Unhygienic.run `($(gId ``bswapWord) $(mkNatStx wi) $a)
    return ← mk1 tE t mkS ``evalWord_bswap #[mkEqBoolTrueRefl]
  for (opNm, fnNm, ewNm) in [
      (``OpCode.clz, ``clzAux, ``evalWord_clz), (``OpCode.ctz, ``ctzAux, ``evalWord_ctz),
      (``OpCode.popcnt, ``popcntAux, ``evalWord_popcnt)] do
    if w.isAppOfArity opNm 1 then
      let n ← natOf cmd "bitop width" (w.getArg! 0)
      let mkS a := Unhygienic.run `($(gId fnNm) $(mkNatStx n) $a &&& $(gId ``mask64) $(mkNatStx n))
      return ← mkB1 n mkS ewNm
  if w.isAppOfArity ``OpCode.cmp 4 then
    let (oNm, oE) ← decodeCmpOp cmd (w.getArg! 0)
    let tE := w.getArg! 1; let t ← decodeTy cmd tE; let wi := tyWordWidth t
    return ([t, t], {
      opCodeExpr := w
      mkStx := fun a =>
        Unhygienic.run `($(gId ``cmpWord) $(gId oNm) $(mkNatStx wi) $(a[0]!) $(a[1]!))
      mkEvalWordProof := fun a =>
        mkAppN (mkConst ``evalWord_cmp)
          #[oE, tE, w.getArg! 2, w.getArg! 3, mkEqBoolTrueRefl, a[0]!, a[1]!] })
  if w.isAppOfArity ``OpCode.select 1 then
    let tE := w.getArg! 0; let t ← decodeTy cmd tE
    return ([.bool, t, t], {
      opCodeExpr := w
      mkStx := fun a => Unhygienic.run `(if $(a[0]!) != 0 then $(a[1]!) else $(a[2]!))
      mkEvalWordProof := fun a =>
        mkAppN (mkConst ``evalWord_select) #[tE, mkEqBoolTrueRefl, a[0]!, a[1]!, a[2]!] })
  if w.isAppOfArity ``OpCode.zext 2 then
    let m ← natOf cmd "zext m" (w.getArg! 0); let n ← natOf cmd "zext n" (w.getArg! 1)
    unless m ≤ 64 && n ≤ 64 && m ≤ n do throwError "{cmd}: invalid zext {m}->{n}"
    return ([.bits m ((m + 7) / 8)], {
      opCodeExpr := w, mkStx := fun a => a[0]!
      mkEvalWordProof := fun a => mkAppN (mkConst ``evalWord_zext)
        #[mkRawNatLit m, mkRawNatLit n, mkDecideLe m 64, mkDecideLe n 64, mkDecideLe m n, a[0]!] })
  if w.isAppOfArity ``OpCode.sext 2 then
    let m ← natOf cmd "sext m" (w.getArg! 0); let n ← natOf cmd "sext n" (w.getArg! 1)
    unless m ≤ 64 && n ≤ 64 && m ≤ n do throwError "{cmd}: invalid sext {m}->{n}"
    return ([.bits m ((m + 7) / 8)], {
      opCodeExpr := w
      mkStx := fun a => Unhygienic.run `($(gId ``sextWord) $(mkNatStx m) $(mkNatStx n) $(a[0]!))
      mkEvalWordProof := fun a => mkAppN (mkConst ``evalWord_sext)
        #[mkRawNatLit m, mkRawNatLit n, mkDecideLe m 64, mkDecideLe n 64, mkDecideLe m n, a[0]!] })
  if w.isAppOfArity ``OpCode.trunc 2 then
    let m ← natOf cmd "trunc m" (w.getArg! 0); let n ← natOf cmd "trunc n" (w.getArg! 1)
    unless m ≤ 64 && n ≤ 64 && n ≤ m do throwError "{cmd}: invalid trunc {m}->{n}"
    return ([.bits m ((m + 7) / 8)], {
      opCodeExpr := w
      mkStx := fun a => Unhygienic.run `($(a[0]!) &&& $(gId ``mask64) $(mkNatStx n))
      mkEvalWordProof := fun a => mkAppN (mkConst ``evalWord_trunc)
        #[mkRawNatLit m, mkRawNatLit n, mkDecideLe m 64, mkDecideLe n 64, mkDecideLe n m, a[0]!] })
  if w.isAppOfArity ``OpCode.ofBool 1 then
    let n ← natOf cmd "ofBool n" (w.getArg! 0)
    unless n ≤ 64 do throwError "{cmd}: ofBool width {n} > 64"
    return ([.bool], {
      opCodeExpr := w
      mkStx := fun a => Unhygienic.run `($(a[0]!) &&& $(gId ``mask64) $(mkNatStx n))
      mkEvalWordProof := fun a =>
        mkAppN (mkConst ``evalWord_ofBool) #[mkRawNatLit n, mkDecideLe n 64, a[0]!] })
  for (opNm, fnNm, ewNm) in [
      (``OpCode.addc, ``addcWord, ``evalWord_addc),
      (``OpCode.subb, ``subbWord, ``evalWord_subb)] do
    if w.isAppOfArity opNm 1 then
      let n ← natOf cmd "carryop n" (w.getArg! 0)
      unless n ≤ 64 do throwError "{cmd}: width {n} > 64"
      let tn := TyKind.bits n ((n + 7) / 8)
      return ([tn, tn, .bool], {
        numRes := 2, opCodeExpr := w
        mkStx := fun a =>
          Unhygienic.run `($(gId fnNm) $(mkNatStx n) $(a[0]!) $(a[1]!) $(a[2]!))
        mkEvalWordProof := fun a =>
          mkAppN (mkConst ewNm) #[mkRawNatLit n, mkDecideLe n 64, a[0]!, a[1]!, a[2]!] })
  for (opNm, hiNm, ewNm) in [
      (``OpCode.umulw, ``umulHiWord, ``evalWord_umulw),
      (``OpCode.smulw, ``smulHiWord, ``evalWord_smulw)] do
    if w.isAppOfArity opNm 1 then
      let n ← natOf cmd "mulw n" (w.getArg! 0)
      return ← mkB2 n (fun _ _ => mkIdent `_unused) ewNm false 2 true (mkRV := fun a =>
        (mkIdent `_unused, some (
          Unhygienic.run `(($(a[0]!) * $(a[1]!)) &&& $(gId ``mask64) $(mkNatStx n)),
          Unhygienic.run `($(gId hiNm) $(mkNatStx n) $(a[0]!) $(a[1]!)))))
  for (opNm, ewNm, mkOpS) in [
      (``OpCode.udiv, ``evalWord_udiv, fun a b => Unhygienic.run `($a / $b)),
      (``OpCode.urem, ``evalWord_urem, fun a b => Unhygienic.run `($a % $b))] do
    if w.isAppOfArity opNm 1 then
      let n ← natOf cmd "udiv/rem n" (w.getArg! 0)
      return ← mkB2 n mkOpS ewNm true 1
        (mkCS := fun a => Unhygienic.run `($(a[1]!) != 0))
        (mkCE := fun a => mkAppM ``bne #[a[1]!, mkU64LitExpr 0])
  for (opNm, fnNm, ewNm) in [
      (``OpCode.sdiv, ``sdivWord, ``evalWord_sdiv), (``OpCode.srem, ``sremWord, ``evalWord_srem)] do
    if w.isAppOfArity opNm 1 then
      let n ← natOf cmd "sdiv/rem n" (w.getArg! 0)
      let mkS a b := Unhygienic.run `($(gId fnNm) $(mkNatStx n) $a $b)
      return ← mkB2 n mkS ewNm true 1
        (mkCS := fun a => Unhygienic.run `($(gId ``sdivWordOk) $(mkNatStx n) $(a[0]!) $(a[1]!)))
        (mkCE := fun a => pure (mkApp3 (mkConst ``sdivWordOk) (mkRawNatLit n) a[0]! a[1]!))
  if w.isAppOfArity ``OpCode.udiv0 1 then
    let n ← natOf cmd "udiv0 n" (w.getArg! 0)
    return ← mkB2 n (fun a b => Unhygienic.run
      `(if $b == $(mkU64LitStx 0) then $(mkU64LitStx 0) else $a / $b)) ``evalWord_udiv0
  if w.isAppOfArity ``OpCode.sdiv0 1 then
    let n ← natOf cmd "sdiv0 n" (w.getArg! 0)
    let mkS a b := Unhygienic.run
      `(if $b == $(mkU64LitStx 0) then $(mkU64LitStx 0) else $(gId ``sdivWord) $(mkNatStx n) $a $b)
    return ← mkB2 n mkS ``evalWord_sdiv0
  if w.isAppOfArity ``OpCode.bitcast 3 then
    let tE := w.getArg! 0; let uE := w.getArg! 1; let hE := w.getArg! 2
    let t ← decodeTy cmd tE; let _ ← decodeTy cmd uE
    return ([t], {
      opCodeExpr := w, mkStx := fun a => a[0]!
      mkEvalWordProof := fun a =>
        mkAppN (mkConst ``evalWord_bitcast)
          #[tE, uE, hE, mkEqBoolTrueRefl, mkEqBoolTrueRefl, a[0]!] })
  throwError "{cmd}: unsupported OpCode:{indentExpr w}"

/-- Flattened Tier-3 basic block metadata. -/
structure BlkEntry where
  id : Nat
  savedDepth : Nat
  argTys : List TyKind
  argTysExpr : Lean.Expr
  bodyExpr : Lean.Expr
  visIds : List Nat
  deriving Inhabited

/-- Decoded `TFlat` AST node for Tier-3 code emission and proof synthesis. -/
inductive FlatNode where
  | let_ (opExpr resTysExpr kExpr : Lean.Expr) (resTys : List TyKind)
      (argSpecs : List ArgSpec) (opInfo : OpInfo) (k : FlatNode)
  | load (tyExpr : Lean.Expr) (ty : TyKind) (addr : ArgSpec) (kExpr : Lean.Expr) (k : FlatNode)
  | store (tyExpr : Lean.Expr) (ty : TyKind) (val addr : ArgSpec) (kExpr : Lean.Expr) (k : FlatNode)
  | call (fnm : String) (fnmExpr asExpr bsExpr argsExpr kExpr : Lean.Expr)
      (resumeId : Nat) (bsTys : List TyKind) (argSpecs : List ArgSpec)
  | jnz (cond : ArgSpec) (tExpr eExpr : Lean.Expr) (t e : FlatNode)
  | jump (j tgtId : Nat) (tsExpr argsExpr : Lean.Expr) (argSpecs : List ArgSpec)
  | ret (vsExpr : Lean.Expr) (argSpecs : List ArgSpec)
  | exit (fnmExpr asExpr argsExpr : Lean.Expr)
  | hlt
  | group (sigExpr bodiesExpr kExpr : Lean.Expr) (grpIds : List Nat) (k : FlatNode)
  deriving Inhabited

/-- Accumulated flattened CFG blocks and decoded node trees. -/
structure CfgState where
  blocks : Array BlkEntry
  trees : Array FlatNode

/-- Collect `TBlocks` entries in `pushTBlocks` index order. -/
def collectTBlocks (cmd : String) (e : Lean.Expr) :
    MetaM (List (Lean.Expr × List TyKind × Lean.Expr)) := do
  let mut cur ← kwhnf cmd e
  let mut acc : Array (Lean.Expr × List TyKind × Lean.Expr) := #[]
  while cur.isAppOfArity ``TBlocks.cons 5 do
    let tsE := cur.getArg! 1
    let ts ← decodeTyList cmd tsE
    let bE := cur.getArg! 3
    acc := acc.push (tsE, ts, bE)
    cur ← kwhnf cmd (cur.getArg! 4)
  unless cur.isAppOfArity ``TBlocks.nil 1 do
    throwError "{cmd}: expected TBlocks, got{indentExpr cur}"
  -- `pushTBlocks bodies []` reverses `TBlocks.cons` order.
  return acc.toList.reverse

/-- Parse and kernel-normalize a `TFlat` tree while flattening `.group` blocks into `CfgState`. -/
def parseCfgNode (cmd : String) (rsE : Lean.Expr) (rsTys : List TyKind) (depth : Nat)
    (visIds : List Nat) (nodeE : Lean.Expr) (st : CfgState)
    (fuel : Nat := 100000) : MetaM (FlatNode × Lean.Expr × CfgState) := do
  match fuel with
  | 0 => throwError "{cmd}: TFlat AST depth limit exceeded"
  | fuel + 1 =>
  let w ← kwhnf cmd nodeE
  if w.isAppOfArity ``TFlat.let_ 4 then
    let resTysE := w.getArg! 1; let opE := w.getArg! 2; let kE := w.getArg! 3
    let resTys ← decodeTyList cmd resTysE
    let opW ← kwhnf cmd opE
    unless opW.isAppOfArity ``Op.mk 5 do throwError "{cmd}: expected Op.mk, got{indentExpr opW}"
    let (inTys, opInfo) ← decodeOpCode cmd (opW.getArg! 3)
    let argSpecs ← decodeTupArgs cmd inTys (opW.getArg! 4)
    let normOp := mkApp5 (mkConst ``Op.mk) (mkConst ``K) resTysE (opW.getArg! 2)
      opInfo.opCodeExpr (mkNormTupArgs inTys argSpecs)
    let (kNode, normK, st') ← parseCfgNode cmd rsE rsTys (depth + resTys.length) visIds kE st fuel
    let normNode := mkApp4 (mkConst ``TFlat.let_) rsE resTysE normOp normK
    return (.let_ normOp resTysE normK resTys argSpecs opInfo kNode, normNode, st')
  if w.isAppOfArity ``TFlat.load 4 then
    let tyE := w.getArg! 1; let aE := w.getArg! 2; let kE := w.getArg! 3
    let ty ← decodeTy cmd tyE
    match ty with
    | .bool => pure ()
    | .bits _ b => unless b ∈ [1, 2, 4, 8] do throwError "{cmd}: unsupported load width {b}"
    let addr ← decodeArg cmd (.bits 64 8) aE
    let (kNode, normK, st') ← parseCfgNode cmd rsE rsTys (depth + 1) visIds kE st fuel
    let normNode := mkApp4 (mkConst ``TFlat.load) rsE tyE (mkNormArgExpr (.bits 64 8) addr) normK
    return (.load tyE ty addr normK kNode, normNode, st')
  if w.isAppOfArity ``TFlat.store 5 then
    let tyE := w.getArg! 1; let vE := w.getArg! 2; let aE := w.getArg! 3; let kE := w.getArg! 4
    let ty ← decodeTy cmd tyE
    match ty with
    | .bool => pure ()
    | .bits _ b => unless b ∈ [1, 2, 4, 8] do throwError "{cmd}: unsupported store width {b}"
    let val ← decodeArg cmd ty vE
    let addr ← decodeArg cmd (.bits 64 8) aE
    let (kNode, normK, st') ← parseCfgNode cmd rsE rsTys depth visIds kE st fuel
    let normNode := mkApp5 (mkConst ``TFlat.store) rsE tyE
      (mkNormArgExpr ty val) (mkNormArgExpr (.bits 64 8) addr) normK
    return (.store tyE ty val addr normK kNode, normNode, st')
  if w.isAppOfArity ``TFlat.call 6 then
    let fE := w.getArg! 1; let asE := w.getArg! 2; let bsE := w.getArg! 3
    let argsE := w.getArg! 4; let kE := w.getArg! 5
    let fnm ← strOf cmd "callee name" fE
    let asTys ← decodeTyList cmd asE
    let bsTys ← decodeTyList cmd bsE
    let argSpecs ← decodeTupArgs cmd asTys argsE
    let normF := mkStrLit fnm
    let normAs := mkTyListExpr asTys
    let normBs := mkTyListExpr bsTys
    let normArgs := mkNormTupArgs asTys argSpecs
    let resumeId := st.blocks.size
    let resumeBlk : BlkEntry := {
      id := resumeId, savedDepth := depth, argTys := bsTys, argTysExpr := normBs,
      bodyExpr := kE, visIds := visIds }
    let st1 : CfgState := { blocks := st.blocks.push resumeBlk, trees := st.trees.push .hlt }
    let (kNode, normK, st2) ←
      parseCfgNode cmd rsE rsTys (depth + bsTys.length) visIds kE st1 fuel
    let curBlk := st2.blocks[resumeId]!
    let st3 : CfgState := {
      blocks := st2.blocks.set! resumeId { curBlk with bodyExpr := normK }
      trees := st2.trees.set! resumeId kNode }
    let normNode := mkAppN (mkConst ``TFlat.call) #[rsE, normF, normAs, normBs, normArgs, normK]
    return (.call fnm normF normAs normBs normArgs normK resumeId bsTys argSpecs, normNode, st3)
  if w.isAppOfArity ``TFlat.jnz 4 then
    let cond ← decodeArg cmd .bool (w.getArg! 1)
    let (tNode, normT, st1) ← parseCfgNode cmd rsE rsTys depth visIds (w.getArg! 2) st fuel
    let (eNode, normE, st2) ← parseCfgNode cmd rsE rsTys depth visIds (w.getArg! 3) st1 fuel
    let normNode := mkApp4 (mkConst ``TFlat.jnz) rsE (mkNormArgExpr .bool cond) normT normE
    return (.jnz cond normT normE tNode eNode, normNode, st2)
  if w.isAppOfArity ``TFlat.jump 4 then
    let tsE := w.getArg! 1
    let j ← natOf cmd "jump label" (w.getArg! 2)
    let some tgtId := visIds[j]? | throwError "{cmd}: jump label {j} out of scope"
    let ts ← decodeTyList cmd tsE
    let argSpecs ← decodeTupArgs cmd ts (w.getArg! 3)
    let normArgs := mkNormTupArgs ts argSpecs
    return (.jump j tgtId tsE normArgs argSpecs,
      mkApp4 (mkConst ``TFlat.jump) rsE tsE (mkRawNatLit j) normArgs, st)
  if w.isAppOfArity ``TFlat.ret 2 then
    let argSpecs ← decodeTupArgs cmd rsTys (w.getArg! 1)
    let normVs := mkNormTupArgs rsTys argSpecs
    return (.ret normVs argSpecs, mkApp2 (mkConst ``TFlat.ret) rsE normVs, st)
  if w.isAppOfArity ``TFlat.exit 4 then
    let fnm := w.getArg! 1; let asE := w.getArg! 2; let argsE := w.getArg! 3
    return (.exit fnm asE argsE, mkApp4 (mkConst ``TFlat.exit) rsE fnm asE argsE, st)
  if w.isAppOfArity ``TFlat.hlt 1 then return (.hlt, mkApp (mkConst ``TFlat.hlt) rsE, st)
  if w.isAppOfArity ``TFlat.group 4 then
    let entries ← collectTBlocks cmd (w.getArg! 2)
    let startId := st.blocks.size
    let grpIds := (List.range entries.length).map (startId + ·)
    let newVis := grpIds ++ visIds
    let mut blocks := st.blocks; let mut trees := st.trees
    for ((tsE, ts, bE), idx) in entries.zipIdx do
      blocks := blocks.push {
        id := startId + idx, savedDepth := depth, argTys := ts, argTysExpr := tsE,
        bodyExpr := bE, visIds := newVis }
      trees := trees.push .hlt
    let mut stCur : CfgState := { blocks, trees }
    let mut normPairs : Array (Lean.Expr × Lean.Expr) := Array.mkEmpty entries.length
    for ((tsE, ts, bE), idx) in entries.zipIdx do
      let bid := startId + idx
      let (bNode, normB, stNext) ←
        parseCfgNode cmd rsE rsTys (depth + ts.length) newVis bE stCur fuel
      let curBlk := stNext.blocks[bid]!
      stCur := {
        blocks := stNext.blocks.set! bid { curBlk with bodyExpr := normB },
        trees := stNext.trees.set! bid bNode }
      normPairs := normPairs.push (tsE, normB)
    let listTyTy := mkApp (mkConst ``List [.zero]) (mkConst ``Ty)
    let (normBodies, normSig) := normPairs.toList.reverse.foldr
      (fun (tsE, normB) (accB, accSig) =>
        (mkApp5 (mkConst ``TBlocks.cons) rsE tsE accSig normB accB,
         mkApp3 (mkConst ``List.cons [.zero]) listTyTy tsE accSig))
      (mkApp (mkConst ``TBlocks.nil) rsE, mkApp (mkConst ``List.nil [.zero]) listTyTy)
    let (kNode, normK, stEnd) ← parseCfgNode cmd rsE rsTys depth newVis (w.getArg! 3) stCur fuel
    let normNode := mkApp4 (mkConst ``TFlat.group) rsE normSig normBodies normK
    return (.group normSig normBodies normK grpIds kNode, normNode, stEnd)
  throwError "{cmd}: unexpected TFlat node:{indentExpr w}"

def hasJumpNode : FlatNode → Bool
  | .jump .. => true
  | .jnz _ _ _ t e => hasJumpNode t || hasJumpNode e
  | .group _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k
  | .let_ _ _ _ _ _ _ k => hasJumpNode k
  | _ => false

def hasCallNode : FlatNode → Bool
  | .call .. => true
  | .jnz _ _ _ t e => hasCallNode t || hasCallNode e
  | .group _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k
  | .let_ _ _ _ _ _ _ k => hasCallNode k
  | _ => false

end
end LeanQbe.T.FastInterp.Tier3
