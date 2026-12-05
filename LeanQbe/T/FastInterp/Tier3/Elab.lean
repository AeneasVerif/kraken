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
# Tier-3 Pure-Lean Function Emitter & Translation Validator (`LeanQbe.T.FastInterp.Tier3.Elab`)

Provides the `tier3_fn! <name> := <fnTerm>` command elaborator:
- Normalizes `reifyFunc fn.body` using kernel WHNF (`Lean.Kernel.whnf`, zero `unsafe`).
- Flattens `.group` frames into an indexed CFG block table and computes the register slot width `N`.
- Emits the unboxed `UInt64` + `T3Mem` inner loop `<name>Go` (`termination_by fuel.toNat`), cold
  `T3YieldState` wrapper `<name>Step`, and fuel-free `Acc`-guarded entry `<name>`.
- Constructs a kernel-checked per-function refinement theorem `<name>_refines` (`<= std3`,
  zero `sorry`) directly from the generic `CoreLemmas` translation-validation lemmas.
-/

set_option autoImplicit false
namespace LeanQbe.T.FastInterp.Tier3
open Lean Meta Elab Command
open LeanQbe.T LeanQbe.T.FastInterp
meta section
/-! ## 1. Kernel Reduction, Literal Decoding, and `OpCode` Metadata -/

private def kwhnf (cmd : String) (e : Lean.Expr) : MetaM Lean.Expr := do
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok w => return w.consumeMData
  | .error _ => throwError "{cmd}: kernel reduction failed on{indentExpr e}"

private def natOf (cmd what : String) (e : Lean.Expr) : MetaM Nat := do
  let w ← kwhnf cmd e
  match w with
  | .lit (.natVal n) => return n
  | _ =>
    if let some n ← Meta.evalNat w then return n
    throwError "{cmd}: {what} did not reduce to a Nat literal:{indentExpr w}"

private def mkNatLe (a b : Nat) : Lean.Expr :=
  mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst ``instLENat)
    (mkRawNatLit a) (mkRawNatLit b)
private def mkNatLtExpr (a b : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) a b
private def mkNatLt (a b : Nat) : Lean.Expr := mkNatLtExpr (mkRawNatLit a) (mkRawNatLit b)
private def mkEqRefl (ty val : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty val
private def mkOptSome (ty val : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) ty val
private def mkEqBoolTrueRefl : Lean.Expr := mkEqRefl (mkConst ``Bool) (mkConst ``Bool.true)
private def mkDecideLe (a b : Nat) : Lean.Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) (mkNatLe a b)
    (mkApp2 (mkConst ``Nat.decLe) (mkRawNatLit a) (mkRawNatLit b)) mkEqBoolTrueRefl
private def mkDecideLt (a b : Nat) : Lean.Expr :=
  mkApp3 (mkConst ``of_decide_eq_true) (mkNatLt a b)
    (mkApp2 (mkConst ``Nat.decLt) (mkRawNatLit a) (mkRawNatLit b)) mkEqBoolTrueRefl
private def mkU64LitExpr (k : Nat) : Lean.Expr := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit k)
private def mkU32LitExpr (k : Nat) : Lean.Expr := mkApp (mkConst ``UInt32.ofNat) (mkRawNatLit k)

private def mkU64ListExpr (xs : List Lean.Expr) : Lean.Expr :=
  let u64 := mkConst ``UInt64
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) u64 x acc)
    (mkApp (mkConst ``List.nil [.zero]) u64)

private def mkNatListExpr (ns : List Nat) : Lean.Expr :=
  let natTy := mkConst ``Nat
  ns.foldr (fun n acc => mkApp3 (mkConst ``List.cons [.zero]) natTy (mkRawNatLit n) acc)
    (mkApp (mkConst ``List.nil [.zero]) natTy)

private def mkU64Tup1 (a : Lean.Expr) : Lean.Expr :=
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``UInt64) (mkConst ``PUnit [.succ .zero])
    a (mkConst ``PUnit.unit [.succ .zero])

private def mkU64Tup2 (a b : Lean.Expr) : Lean.Expr :=
  let unitTy := mkConst ``PUnit [.succ .zero]
  let u64 := mkConst ``UInt64
  let tailTy := mkApp2 (mkConst ``Prod [.zero, .zero]) u64 unitTy
  mkApp4 (mkConst ``Prod.mk [.zero, .zero]) u64 tailTy a (mkU64Tup1 b)

private inductive TyKind where
  | bool
  | bits (n bytes : Nat)

private def decodeTy (cmd : String) (e : Lean.Expr) : MetaM TyKind := do
  let w ← kwhnf cmd e
  if w.isAppOfArity ``Ty.bool 0 then
    return .bool
  if w.isAppOfArity ``Ty.bits 1 then
    let n ← natOf cmd "bits width" (w.getArg! 0)
    unless n ≤ 64 do
      throwError "{cmd}: bit width {n} > 64 is not word-supported"
    return .bits n ((n + 7) / 8)
  throwError "{cmd}: unsupported non-word Ty:{indentExpr w}"

private def decodeTyList (cmd : String) (e : Lean.Expr) : MetaM (List TyKind) := do
  let mut cur ← kwhnf cmd e
  let mut acc : Array TyKind := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (← decodeTy cmd (cur.getArg! 1))
    cur ← kwhnf cmd (cur.getArg! 2)
  unless cur.isAppOfArity ``List.nil 1 do
    throwError "{cmd}: expected List Ty, got{indentExpr cur}"
  return acc.toList

private def tyKindExpr : TyKind → Lean.Expr
  | .bool => mkConst ``Ty.bool | .bits n _ => mkApp (mkConst ``Ty.bits) (mkRawNatLit n)
private def tyWordWidth : TyKind → Nat | .bool => 1 | .bits n _ => n
private def tyKindStr : TyKind → String | .bool => "bool" | .bits n _ => s!"i{n}"

private inductive ArgSpec where
  | var (idx : Nat)
  | imm (val : Nat) (valExpr : Lean.Expr)

private def decodeArg (cmd : String) (ty : TyKind) (e : Lean.Expr) : MetaM ArgSpec := do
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

private def mkTyListExpr (ts : List TyKind) : Lean.Expr :=
  let tyTy := mkConst ``Ty
  ts.foldr (fun t acc => mkApp3 (mkConst ``List.cons [.zero]) tyTy (tyKindExpr t) acc)
    (mkApp (mkConst ``List.nil [.zero]) tyTy)

private def mkNormArgExpr (t : TyKind) : ArgSpec → Lean.Expr
  | .var idx => mkApp3 (mkConst ``Arg.var) (mkConst ``K) (tyKindExpr t) (mkRawNatLit idx)
  | .imm _ vE => mkApp3 (mkConst ``Arg.imm) (mkConst ``K) (tyKindExpr t) vE

private def mkNormTupArgs : List TyKind → List ArgSpec → Lean.Expr
  | [], [] => mkConst ``PUnit.unit [.succ .zero]
  | t :: ts, a :: as =>
    let argK := mkApp (mkConst ``Arg) (mkConst ``K)
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkApp argK (tyKindExpr t))
      (mkApp3 (mkConst ``Tup) (mkConst ``Ty) argK (mkTyListExpr ts))
      (mkNormArgExpr t a) (mkNormTupArgs ts as)
  | _, _ => mkConst ``PUnit.unit [.succ .zero]

private def decodeTupArgs (cmd : String) (tys : List TyKind) (e : Lean.Expr) :
    MetaM (List ArgSpec) := do
  match tys with
  | [] => return []
  | t :: rest =>
    let w ← kwhnf cmd e
    unless w.isAppOfArity ``Prod.mk 4 do
      throwError "{cmd}: expected operand pair for {tyKindStr t}, got{indentExpr w}"
    return (← decodeArg cmd t (w.getArg! 2)) :: (← decodeTupArgs cmd rest (w.getArg! 3))

private def gId (n : Name) : Ident := mkCIdent n

/-! ## 2. `OpCode` Decoding & CFG Flattening -/

private structure OpInfo where
  isGuarded : Bool := false
  hasDirectPair : Bool := false
  numRes : Nat := 1
  opCodeExpr : Lean.Expr
  mkStx : Array Term → Term
  mkCondStx : Array Term → Term := fun _ => mkCIdent ``Bool.true
  mkCondExpr : Array Lean.Expr → MetaM Lean.Expr := fun _ => pure (mkConst ``Bool.true)
  mkResValStx : Array Term → Term × Option (Term × Term) := fun _ => (mkIdent `_v, none)
  mkEvalWordProof : Array Lean.Expr → Lean.Expr

private def decodeCmpOp (cmd : String) (e : Lean.Expr) : MetaM (Name × Lean.Expr) := do
  let w ← kwhnf cmd e
  let candidates := [
    ``CmpOp.eq, ``CmpOp.ne, ``CmpOp.ult, ``CmpOp.ule, ``CmpOp.ugt,
    ``CmpOp.uge, ``CmpOp.slt, ``CmpOp.sle, ``CmpOp.sgt, ``CmpOp.sge
  ]
  for nm in candidates do
    if w.isAppOfArity nm 0 then return (nm, mkConst nm)
  throwError "{cmd}: unsupported CmpOp:{indentExpr w}"

private def mkNatStx (n : Nat) : Term := Syntax.mkNumLit (toString n)

private def decodeOpCode (cmd : String) (codeExpr : Lean.Expr) :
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
    let mkS a := Unhygienic.run `((0 - $a) &&& $(gId ``mask64) $(mkNatStx wi))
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
    return ← mkB2 n (fun a b => Unhygienic.run `(if $b == 0 then 0 else $a / $b)) ``evalWord_udiv0
  if w.isAppOfArity ``OpCode.sdiv0 1 then
    let n ← natOf cmd "sdiv0 n" (w.getArg! 0)
    let mkS a b := Unhygienic.run `(if $b == 0 then 0 else $(gId ``sdivWord) $(mkNatStx n) $a $b)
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

private structure BlkEntry where
  id : Nat
  savedDepth : Nat
  argTys : List TyKind
  argTysExpr : Lean.Expr
  bodyExpr : Lean.Expr
  visIds : List Nat
  deriving Inhabited

private inductive FlatNode where
  | let_ (opExpr resTysExpr kExpr : Lean.Expr) (resTys : List TyKind)
      (argSpecs : List ArgSpec) (opInfo : OpInfo) (k : FlatNode)
  | load (tyExpr : Lean.Expr) (ty : TyKind) (addr : ArgSpec) (kExpr : Lean.Expr) (k : FlatNode)
  | store (tyExpr : Lean.Expr) (ty : TyKind) (val addr : ArgSpec) (kExpr : Lean.Expr) (k : FlatNode)
  | jnz (cond : ArgSpec) (tExpr eExpr : Lean.Expr) (t e : FlatNode)
  | jump (j tgtId : Nat) (tsExpr argsExpr : Lean.Expr) (argSpecs : List ArgSpec)
  | ret (vsExpr : Lean.Expr) (argSpecs : List ArgSpec)
  | exit (fnmExpr asExpr argsExpr : Lean.Expr)
  | hlt
  | group (sigExpr bodiesExpr kExpr : Lean.Expr) (grpIds : List Nat) (k : FlatNode)
  deriving Inhabited

private structure CfgState where
  blocks : Array BlkEntry
  trees : Array FlatNode

private def collectTBlocks (cmd : String) (e : Lean.Expr) :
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

private def parseCfgNode (cmd : String) (rsE : Lean.Expr) (rsTys : List TyKind) (depth : Nat)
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
    throwError "{cmd}: .call is not supported in Tier-3 single-function hot loops"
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

/-! ## 3. Pure-Lean `UInt64` + `T3Mem` Code Emitter (`Syntax`) -/

private def regIdent (lvl : Nat) : Ident := mkIdent (Name.mkSimple s!"_x{lvl}")

private def argStx (vars : Array Term) : ArgSpec → Term
  | .var idx => vars[vars.size - 1 - idx]!
  | .imm k _ => mkNatStx k

private def limNameOfBytes : Nat → Name
  | 1 => ``lim1 | 2 => ``lim2 | 4 => ``lim4 | _ => ``lim8

private def ldNameOfBytes : Nat → Name
  | 1 => ``t3Ld1 | 2 => ``t3Ld2 | 4 => ``t3Ld4 | _ => ``t3Ld8

private def stNameOfBytes : Nat → Name
  | 1 => ``t3St1 | 2 => ``t3St2 | 4 => ``t3St4 | _ => ``t3St8

private def bytesOfTyKind : TyKind → Nat
  | .bool => 1 | .bits _ b => b

private def mkListTerm (elems : Array Term) : Term :=
  elems.foldr (fun x acc => Unhygienic.run `($x :: $acc)) (Unhygienic.run `([]))

private def emitNodeStx (goId : Ident) (blocks : Array BlkEntry) (numSlots : Nat)
    (vars : Array Term) (memId : Ident) (freshCtr : Nat) : FlatNode → Term
  | .ret _ args =>
    let retTerms := (args.map (argStx vars)).toArray
    Unhygienic.run `($(gId ``T3LoopOut.done) $(mkListTerm retTerms) $memId)
  | .hlt | .exit _ _ _ => Unhygienic.run `($(gId ``T3LoopOut.trap))
  | .jnz c _ _ t e =>
    let tStx := emitNodeStx goId blocks numSlots vars memId freshCtr t
    let eStx := emitNodeStx goId blocks numSlots vars memId (freshCtr + 1000) e
    Unhygienic.run `(if $(argStx vars c) != 0 then $tStx else $eStx)
  | .group _ _ _ _ k => emitNodeStx goId blocks numSlots vars memId freshCtr k
  | .jump _ tgtId _ _ args =>
    let spec := blocks[tgtId]!; let argTerms := (args.map (argStx vars)).toArray
    let slotTerms := (Array.range numSlots).map fun i =>
      if i < spec.savedDepth then vars[i]!
      else if i < spec.savedDepth + argTerms.size then argTerms[i - spec.savedDepth]!
      else mkNatStx 0
    let blkStx := Unhygienic.run `($(gId ``UInt32.ofNat) $(mkNatStx tgtId))
    Syntax.mkApp goId (#[(mkIdent `_sz : Term),
      Unhygienic.run `($(mkIdent `_fuel) - 1), blkStx] ++ slotTerms ++ #[(memId : Term)])
  | .load _ .bool addr _ k =>
    let szId := mkIdent `_sz; let hbdId := mkIdent (Name.mkSimple s!"_hbd{freshCtr}")
    let xId := mkIdent (Name.mkSimple s!"_v{freshCtr}")
    let kStx := emitNodeStx goId blocks numSlots (vars.push xId) memId (freshCtr + 1) k
    Unhygienic.run `(if $hbdId:ident : $(argStx vars addr) < $(gId ``lim1) $szId then
      let $xId : UInt64 := $(gId ``t3Ld1) $memId $(argStx vars addr) $hbdId
      if $xId ≤ 1 then $kStx else $(gId ``T3LoopOut.trap)
    else $(gId ``T3LoopOut.trap))
  | .load _ (.bits n b) addr _ k =>
    let szId := mkIdent `_sz; let hbdId := mkIdent (Name.mkSimple s!"_hbd{freshCtr}")
    let xId := mkIdent (Name.mkSimple s!"_v{freshCtr}")
    let kStx := emitNodeStx goId blocks numSlots (vars.push xId) memId (freshCtr + 1) k
    Unhygienic.run `(if $hbdId:ident : $(argStx vars addr) < $(gId (limNameOfBytes b)) $szId then
      let $xId : UInt64 :=
        $(gId (ldNameOfBytes b)) $memId $(argStx vars addr) $hbdId &&& $(gId ``mask64) $(mkNatStx n)
      $kStx
    else $(gId ``T3LoopOut.trap))
  | .store _ ty val addr _ k =>
    let szId := mkIdent `_sz; let b := bytesOfTyKind ty
    let hbdId := mkIdent (Name.mkSimple s!"_hbd{freshCtr}")
    let mId := mkIdent (Name.mkSimple s!"_m{freshCtr}")
    let kStx := emitNodeStx goId blocks numSlots vars mId (freshCtr + 1) k
    Unhygienic.run `(if $hbdId:ident : $(argStx vars addr) < $(gId (limNameOfBytes b)) $szId then
      let $mId : $(gId ``T3Mem) $szId :=
        $(gId (stNameOfBytes b)) $memId $(argStx vars addr) $(argStx vars val) $hbdId
      $kStx
    else $(gId ``T3LoopOut.trap))
  | .let_ _ _ _ _ argSpecs opInfo k =>
    let aTerms := (argSpecs.map (argStx vars)).toArray
    if opInfo.isGuarded then
      let xId := mkIdent (Name.mkSimple s!"_v{freshCtr}")
      let kStx := emitNodeStx goId blocks numSlots (vars.push xId) memId (freshCtr + 1) k
      Unhygienic.run `(if $(opInfo.mkCondStx aTerms) then
        (let $xId : UInt64 := $(opInfo.mkStx aTerms); $kStx) else $(gId ``T3LoopOut.trap))
    else if opInfo.numRes == 1 then
      let xId := mkIdent (Name.mkSimple s!"_v{freshCtr}")
      let kStx := emitNodeStx goId blocks numSlots (vars.push xId) memId (freshCtr + 1) k
      Unhygienic.run `(let $xId : UInt64 := $(opInfo.mkStx aTerms); $kStx)
    else
      match (opInfo.mkResValStx aTerms).2 with
      | some (loStx, hiStx) =>
        let x0 := mkIdent (Name.mkSimple s!"_v{freshCtr}")
        let x1 := mkIdent (Name.mkSimple s!"_w{freshCtr}")
        let kStx :=
          emitNodeStx goId blocks numSlots (vars.push x0 |>.push x1) memId (freshCtr + 1) k
        Unhygienic.run `(let $x0 : UInt64 := $loStx; let $x1 : UInt64 := $hiStx; $kStx)
      | none =>
        let pId := mkIdent (Name.mkSimple s!"_p{freshCtr}")
        let p0 : Term := Unhygienic.run `($pId.1); let p1 : Term := Unhygienic.run `($pId.2)
        let kStx :=
          emitNodeStx goId blocks numSlots (vars.push p0 |>.push p1) memId (freshCtr + 1) k
        Unhygienic.run `(let $pId : UInt64 × UInt64 := $(opInfo.mkStx aTerms); $kStx)

private def hasJumpNode : FlatNode → Bool
  | .jump .. => true
  | .jnz _ _ _ t e => hasJumpNode t || hasJumpNode e
  | .group _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k | .let_ _ _ _ _ _ _ k =>
    hasJumpNode k
  | _ => false

private def emitRuntimeDecls (shortNm : Name) (arity numSlots : Nat)
    (blocks : Array BlkEntry) (trees : Array FlatNode) : CommandElabM (Name × Name × Name) := do
  let curNs ← getCurrNamespace
  let goShort := shortNm.appendAfter "Go"; let stepShort := shortNm.appendAfter "Step"
  let goId := mkIdent goShort; let stepId := mkIdent stepShort; let entryId := mkIdent shortNm
  let szId := mkIdent `_sz; let fuelId := mkIdent `_fuel
  let blkId := mkIdent `_blk; let memId := mkIdent `_mem
  let slotIds : Array Ident := (Array.range numSlots).map regIdent
  let slotTerms : Array Term := slotIds.map fun i => i
  let argIds : Array Ident := (Array.range arity).map fun i => mkIdent (Name.mkSimple s!"_a{i}")
  let mut dispatchStx : Term := Unhygienic.run `($(gId ``T3LoopOut.trap))
  for idxRev in [:blocks.size] do
    let k := blocks.size - 1 - idxRev; let spec := blocks[k]!
    let initVars : Array Term := (slotIds[:spec.savedDepth + spec.argTys.length].toArray).map (·)
    let bodyStx := emitNodeStx goId blocks numSlots initVars memId (k * 10000 + 1) trees[k]!
    let kStx := Unhygienic.run `($(gId ``UInt32.ofNat) $(mkNatStx k))
    dispatchStx := Unhygienic.run `(if $blkId == $kStx then $bodyStx else $dispatchStx)
  let hfuelId := mkIdent `_hfuel; let slotListTerm := mkListTerm slotTerms
  let isPub := (← getScope).isPublic
  let mkVis (short : Name) : CommandElabM Name := do
    let env ← getEnv
    return if isPub then curNs ++ short else mkPrivateName env (curNs ++ short)
  let goCmd ← if trees.any hasJumpNode then `(
      def $goId ($szId $fuelId : UInt64) ($blkId : UInt32)
          $[($slotIds : UInt64)]* ($memId : $(gId ``T3Mem) $szId) :
          $(gId ``T3LoopOut) $szId ($(gId ``T3YieldState) $szId) :=
        if $hfuelId:ident : $fuelId == 0 then
          $(gId ``T3LoopOut.yield) ⟨$blkId, $slotListTerm, $memId⟩
        else $dispatchStx
      termination_by $(fuelId).toNat
      decreasing_by all_goals exact $(gId ``fuel_dec_lt) $hfuelId)
    else `(
      def $goId ($szId $fuelId : UInt64) ($blkId : UInt32)
          $[($slotIds : UInt64)]* ($memId : $(gId ``T3Mem) $szId) :
          $(gId ``T3LoopOut) $szId ($(gId ``T3YieldState) $szId) :=
        if $hfuelId:ident : $fuelId == 0 then
          $(gId ``T3LoopOut.yield) ⟨$blkId, $slotListTerm, $memId⟩
        else $dispatchStx)
  elabCommand goCmd
  let sId := mkIdent `_s
  let stepArgs := (Array.range numSlots).map fun i =>
    Unhygienic.run `($(sId).regs.getD $(mkNatStx i) 0)
  let stepBody := Syntax.mkApp goId
    (#[(szId : Term), (fuelId : Term), Unhygienic.run `($(sId).blk)] ++
      stepArgs ++ #[Unhygienic.run `($(sId).mem)])
  elabCommand (← `(
    def $stepId ($szId $fuelId : UInt64) ($sId : $(gId ``T3YieldState) $szId) :
        $(gId ``T3LoopOut) $szId ($(gId ``T3YieldState) $szId) := $stepBody))
  let initPad := (Array.range numSlots).map fun i =>
    if i < arity then (argIds[i]! : Term) else mkNatStx 0
  let fastCall := Syntax.mkApp goId
    (#[(szId : Term), mkNatStx 0xFFFFFFFFFFFFFFFF, mkNatStx 0] ++ initPad ++ #[(memId : Term)])
  elabCommand (← `(
    @[inline] def $entryId {$szId : UInt64} $[($argIds : UInt64)]*
        ($memId : $(gId ``T3Mem) $szId)
        (hSafe : $(gId ``T3Safe) ($stepId $szId) ⟨0, $(mkListTerm initPad), $memId⟩) :
        $(gId ``T3Out) $szId :=
      match hgo : $fastCall with
      | .done resU memOut => $(gId ``T3Out.ok) resU memOut
      | .trap => $(gId ``T3Out.trap)
      | .yield s' => $(gId ``runSafeLoop) ($stepId $szId) s' (hSafe.inv hgo)))
  return (← mkVis goShort, ← mkVis stepShort, ← mkVis shortNm)

/-! ## 4. Direct Kernel-Checked Proof Builder (`MetaM`) -/

private structure ProofEnv where
  M : Lean.Expr
  rsExpr : Lean.Expr
  tableExpr : Lean.Expr
  sz : Lean.Expr
  res : Lean.Expr
  m' : Lean.Expr
  sz0 : Lean.Expr
  invExpr : Lean.Expr
  goConst : Name
  ih : Lean.Expr
  fu : Lean.Expr
  fu1 : Lean.Expr
  hdec : Lean.Expr
  blocks : Array BlkEntry
  numSlots : Nat

private structure PathState where
  vars : Array Lean.Expr
  visIds : List Nat
  fuel : Lean.Expr
  ls : Lean.Expr
  vs : Lean.Expr
  m : Lean.Expr
  mem : Lean.Expr
  hEnv : Lean.Expr
  hChain : Lean.Expr
  hMem : Lean.Expr
  hsz : Lean.Expr
  hInterp : Lean.Expr
  target : Lean.Expr

private def resolveArgExpr (vars : Array Lean.Expr) : ArgSpec → Lean.Expr
  | .var idx => vars[vars.size - 1 - idx]!
  | .imm k _ => mkU64LitExpr k

private def mkBlkSpecExpr (rsExpr : Lean.Expr) (b : BlkEntry) : Lean.Expr :=
  mkApp5 (mkConst ``BlkSpec.mk) rsExpr (mkRawNatLit b.savedDepth)
    b.argTysExpr b.bodyExpr (mkNatListExpr b.visIds)

private def mkLam1 (nm : Name) (ty : Lean.Expr) (f : Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr :=
  withLocalDeclD nm ty fun x => do mkLambdaFVars #[x] (← f x)

private def mkNdrec (motive proof eqProof : Lean.Expr) : MetaM Lean.Expr :=
  mkAppOptM ``Eq.ndrec #[none, none, some motive, some proof, none, some eqProof]

private def mkAndChain : List Lean.Expr → MetaM Lean.Expr
  | [] => pure (mkConst ``True.intro)
  | [x] => pure x
  | x :: xs => do mkAppM ``And.intro #[x, ← mkAndChain xs]

private def unpackAnds : Nat → Lean.Expr → MetaM (Array Lean.Expr)
  | 0, _ => pure #[]
  | 1, e => pure #[e]
  | n + 1, e => do
    let l ← mkAppM ``And.left #[e]
    let r ← mkAppM ``And.right #[e]
    return #[l] ++ (← unpackAnds n r)

private def mkExistsChain : List Lean.Expr → Lean.Expr → Lean.Expr → MetaM Lean.Expr
  | [], _, leaf => pure leaf
  | x :: xs, targetTy, leaf => do
    let tyW ← whnf targetTy
    unless tyW.isAppOfArity ``Exists 2 do
      throwError "tier3_fn!: expected Exists in mkExistsChain, got{indentExpr tyW}"
    let alpha := tyW.getArg! 0
    let pred := tyW.getArg! 1
    let body ← mkExistsChain xs (pred.beta #[x]) leaf
    mkAppOptM ``Exists.intro #[some alpha, some pred, some x, some body]

private def buildHentries (pe : ProofEnv) (hEnvExpr : Lean.Expr)
    (grpIds visIds : List Nat) (hentriesTy : Lean.Expr) : MetaM Lean.Expr := do
  let tyTy := mkConst ``Ty
  let listTyTy := mkApp (mkConst ``List [.zero]) tyTy
  let blkSpecTy := mkApp (mkConst ``BlkSpec) pe.rsExpr
  let optBlkSpecTy := mkApp (mkConst ``Option [.zero]) blkSpecTy
  let sigElemTy := mkApp2 (mkConst ``Sigma [.zero, .zero]) listTyTy
    (mkLambda `ts .default listTyTy (mkApp (mkConst ``TFlat) pe.rsExpr))
  let newVis := grpIds ++ visIds
  let hdep ← mkEqSymm (← mkAppM ``envRefines_length #[hEnvExpr])
  let .forallE _ _ predBody _ ← whnf hentriesTy
    | throwError "tier3_fn!: unexpected hentries type{indentExpr hentriesTy}"
  let pred := mkLambda `idx .default (mkConst ``Nat) predBody
  let rec buildShifted (j : Nat) (curPred : Lean.Expr) : MetaM Lean.Expr := do
    if j < grpIds.length then
      let bid := grpIds[j]!
      let b := pe.blocks[bid]!
      let specE := mkBlkSpecExpr pe.rsExpr b
      let htblEq := mkEqRefl optBlkSpecTy (mkApp2 (mkConst ``Option.some [.zero]) blkSpecTy specE)
      let hvisEq := mkEqRefl (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
        (mkNatListExpr newVis)
      let pairVal := mkApp4 (mkConst ``Sigma.mk [.zero, .zero]) listTyTy
        (mkLambda `ts .default listTyTy (mkApp (mkConst ``TFlat) pe.rsExpr))
        b.argTysExpr b.bodyExpr
      let hEntryEq := mkEqRefl sigElemTy pairVal
      let p1 ← mkAndChain [htblEq, hdep, hvisEq, hEntryEq]
      let hkTy := mkNatLtExpr (mkRawNatLit j) (mkRawNatLit grpIds.length)
      let h0 ← withLocalDeclD `hk hkTy fun hkFVar => do
        let exTy := (curPred.beta #[mkRawNatLit j]).bindingBody!.instantiate1 hkFVar
        mkLambdaFVars #[hkFVar] (← mkExistsChain [specE] exTy p1)
      let nextPred := mkLambda `k .default (mkConst ``Nat)
        (curPred.beta #[mkApp (mkConst ``Nat.succ) (mkBVar 0)])
      let rest ← buildShifted (j + 1) nextPred
      let hs ← withLocalDeclD `k (mkConst ``Nat) fun kFVar =>
        withLocalDeclD `hk (mkNatLtExpr kFVar (mkRawNatLit (grpIds.length - 1 - j))) fun hkFVar =>
          mkLambdaFVars #[kFVar, hkFVar] (mkApp2 rest kFVar hkFVar)
      pure (mkApp4 (mkConst ``nat_forall_lt_succ) (mkRawNatLit (grpIds.length - 1 - j))
        curPred h0 hs)
    else pure (mkApp (mkConst ``nat_forall_lt_zero) curPred)
  let raw ← buildShifted 0 pred
  withLocalDeclD `idx (mkConst ``Nat) fun idxFVar =>
    withLocalDeclD `hk (mkNatLtExpr idxFVar (mkRawNatLit grpIds.length)) fun hkFVar =>
      mkLambdaFVars #[idxFVar, hkFVar] (mkApp3 raw idxFVar hkFVar hkFVar)

private def limConstOfBytes : Nat → Name × Name × Name
  | 1 => (``lim1, ``lt_lim1_of_lt, ``t3Ld1_mask_eq)
  | 2 => (``lim2, ``lt_lim2_of_lt, ``t3Ld2_mask_eq)
  | 4 => (``lim4, ``lt_lim4_of_lt, ``t3Ld4_mask_eq)
  | _ => (``lim8, ``lt_lim8_of_lt, ``t3Ld8_mask_eq)

private def stConstOfBytes : Nat → Name × Name × Name
  | 1 => (``lim1, ``t3St1, ``t3St1_refines) | 2 => (``lim2, ``t3St2, ``t3St2_refines)
  | 4 => (``lim4, ``t3St4, ``t3St4_refines) | _ => (``lim8, ``t3St8, ``t3St8_refines)

private def mkInterpEq (pe : ProofEnv) (f ls vs k m : Lean.Expr) : MetaM Lean.Expr := do
  mkAppM ``Eq #[← mkAppM ``interpFlat #[pe.M, f, ls, vs, k, m],
    ← mkAppM ``InterpResult.ok #[pe.res, pe.m']]

private def withInterpDecl (pe : ProofEnv) (f ls vs k m : Lean.Expr)
    (body : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  withLocalDeclD `hInterp1 (← mkInterpEq pe f ls vs k m) body

mutual
private def proveLoadBool (cmd : String) (pe : ProofEnv) (ps : PathState)
    (kE : Lean.Expr) (kNode : FlatNode) (fuel : Nat) : MetaM Lean.Expr := do
  let tgt := ps.target.consumeMData
  unless tgt.isAppOfArity ``dite 5 do
    throwError "{cmd}: expected dite for .load bool, got{indentExpr tgt}"
  let .lam hbdNm _ (.letE vNm vTy _ iteExpr _) _ := tgt.getArg! 3
    | throwError "{cmd}: unexpected bool load shape"
  let iteW := iteExpr.consumeMData
  unless iteW.isAppOfArity ``ite 5 do
    throwError "{cmd}: expected ite in bool load, got{indentExpr iteW}"
  let bodyTrue := iteW.getArg! 3
  let kOut ← withLocalDeclD vNm vTy fun x => mkLambdaFVars #[x] (bodyTrue.instantiate1 x)
  let hbdTy := tgt.getArg! 1
  let hk ← withLocalDeclD `b (mkConst ``Bool) fun bFVar =>
    withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
    withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 =>
    withLocalDeclD hbdNm hbdTy fun hbdFVar => do
      let ldExpr ← mkAppM ``t3Ld1 #[ps.mem, hbdTy.getAppArgs[2]!, hbdFVar]
      let hbLdTy ← mkAppM ``Eq #[ldExpr, ← mkAppM ``enc #[mkConst ``Ty.bool, bFVar]]
      let hleTy ← mkAppM ``LE.le #[ldExpr, mkU64LitExpr 1]
      withLocalDeclD `hb_ld hbLdTy fun hbLd =>
      withLocalDeclD `hle hleTy fun hle => do
        let pairB := mkApp4 (mkConst ``Sigma.mk [.zero, .zero])
          (mkConst ``Ty) (mkConst ``Val) (mkConst ``Ty.bool) bFVar
        let newVs ← mkAppM ``List.cons #[pairB, ps.vs]
        let hChain1 ← mkAppM ``frameChainOk_cons_vs #[pairB, ps.hChain]
        withInterpDecl pe f1 ps.ls newVs kE ps.m fun hI1 =>
        withLetDecl vNm vTy ldExpr fun xFVar => do
          let hEnv1 ← mkAppM ``envRefines_push #[hbLd, ps.hEnv]
          let nextPs : PathState := {
            ps with vars := ps.vars.push xFVar, fuel := f1, vs := newVs, hEnv := hEnv1,
                    hChain := hChain1, hInterp := hI1, target := bodyTrue.instantiate1 xFVar }
          let pf ← mkLetFVars #[xFVar] (← proveNode cmd pe nextPs kNode fuel)
          mkLambdaFVars #[bFVar, f1, hlt1, hbdFVar, hbLd, hle, hI1] pf
  mkAppOptM ``t3_step_load_bool #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
    some ps.vs, some (mkU64ListExpr ps.vars.toList.reverse), none, some kE, some ps.m,
    some pe.sz, some ps.mem, some pe.res, some pe.m', some pe.sz0, some pe.invExpr,
    some kOut, some ps.hEnv, some ps.hMem, some ps.hInterp, some hk]
termination_by (fuel, 1)

private def proveLoadBits (cmd : String) (pe : ProofEnv) (ps : PathState)
    (n b : Nat) (kE : Lean.Expr) (kNode : FlatNode) (fuel : Nat) : MetaM Lean.Expr := do
  let tgt := ps.target.consumeMData
  unless tgt.isAppOfArity ``dite 5 do
    throwError "{cmd}: expected dite for .load bits, got{indentExpr tgt}"
  let .lam hbdNm _ (.letE vNm vTy _ body _) _ := tgt.getArg! 3
    | throwError "{cmd}: unexpected bits load shape"
  let kOut ← withLocalDeclD vNm vTy fun x => mkLambdaFVars #[x] (body.instantiate1 x)
  let (limNm, hlimNm, hldNm) := limConstOfBytes b; let ldNm := ldNameOfBytes b
  let nLit := mkRawNatLit n; let bLit := mkRawNatLit b
  let hbdTy := tgt.getArg! 1; let addrExpr := hbdTy.getAppArgs[2]!
  let hlim ← mkAppOptM hlimNm #[some pe.sz]
  let hld ← mkAppOptM hldNm #[some pe.sz, some ps.mem, some ps.m, some ps.hMem,
    some nLit, some (mkDecideLe n 64), some (mkEqRefl (mkConst ``Nat) bLit)]
  let bitsTyE := mkApp (mkConst ``Ty.bits) nLit
  let hk ← withLocalDeclD `v (mkApp (mkConst ``BitVec) nLit) fun vFVar =>
    withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
    withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 =>
    withLocalDeclD hbdNm hbdTy fun hbdFVar => do
      let ldCall ← mkAppM ldNm #[ps.mem, addrExpr, hbdFVar]
      let wExpr ← mkAppM ``HAnd.hAnd #[ldCall, mkApp (mkConst ``mask64) nLit]
      let hweqTy ← mkAppM ``Eq #[wExpr, ← mkAppM ``enc #[bitsTyE, vFVar]]
      withLocalDeclD `hweq hweqTy fun hweq => do
        let pairV := mkApp4 (mkConst ``Sigma.mk [.zero, .zero])
          (mkConst ``Ty) (mkConst ``Val) bitsTyE vFVar
        let newVs ← mkAppM ``List.cons #[pairV, ps.vs]
        let hChain1 ← mkAppM ``frameChainOk_cons_vs #[pairV, ps.hChain]
        withInterpDecl pe f1 ps.ls newVs kE ps.m fun hI1 =>
        withLetDecl vNm vTy wExpr fun xFVar => do
          let hEnv1 ← mkAppM ``envRefines_push #[hweq, ps.hEnv]
          let nextPs : PathState := {
            ps with vars := ps.vars.push xFVar, fuel := f1, vs := newVs, hEnv := hEnv1,
                    hChain := hChain1, hInterp := hI1, target := body.instantiate1 xFVar }
          let pf ← mkLetFVars #[xFVar] (← proveNode cmd pe nextPs kNode fuel)
          mkLambdaFVars #[vFVar, f1, hlt1, hbdFVar, hweq, hI1] pf
  mkAppOptM ``t3_step_load_bits #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
    some ps.vs, some (mkU64ListExpr ps.vars.toList.reverse), some nLit, none, some kE,
    some ps.m, some pe.sz, some ps.mem, some pe.res, some pe.m', some pe.sz0, some pe.invExpr,
    some bLit, some (mkConst limNm), some (mkApp (mkConst ldNm) pe.sz), some hlim, some hld,
    some (mkDecideLe 1 b), some (mkEqRefl (mkConst ``Nat) bLit),
    some kOut, some ps.hEnv, some ps.hMem, some ps.hInterp, some hk]
termination_by (fuel, 1)

private def proveStore (cmd : String) (pe : ProofEnv) (ps : PathState)
    (tyE : Lean.Expr) (ty : TyKind) (val addr : ArgSpec) (kE : Lean.Expr)
    (kNode : FlatNode) (fuel : Nat) : MetaM Lean.Expr := do
  let b := bytesOfTyKind ty; let tgt := ps.target.consumeMData
  unless tgt.isAppOfArity ``dite 5 do
    throwError "{cmd}: expected dite for .store, got{indentExpr tgt}"
  let .lam hbdNm _ (.letE mNm mTy _ body _) _ := tgt.getArg! 3
    | throwError "{cmd}: unexpected store shape"
  let kOut ← withLocalDeclD mNm mTy fun memV => mkLambdaFVars #[memV] (body.instantiate1 memV)
  let (limNm, stNm, hstNm) := stConstOfBytes b; let bLit := mkRawNatLit b
  let hlimNm := match b with
    | 1 => ``lt_lim1_of_lt | 2 => ``lt_lim2_of_lt | 4 => ``lt_lim4_of_lt | _ => ``lt_lim8_of_lt
  let hlim ← mkAppOptM hlimNm #[some pe.sz]
  let hst ← mkAppOptM hstNm #[some pe.sz, some tyE, some mkEqBoolTrueRefl,
    some (mkEqRefl (mkConst ``Nat) bLit), some (mkDecideLe (tyWordWidth ty) 64)]
  let aExpr := resolveArgExpr ps.vars addr; let vExpr := resolveArgExpr ps.vars val
  let valTy ← mkAppM ``Val #[tyE]; let hbdTy := tgt.getArg! 1
  let hk ← withLocalDeclD `v_val valTy fun vvFVar =>
    withLocalDeclD `a_val (mkApp (mkConst ``BitVec) (mkRawNatLit 64)) fun avFVar =>
    withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
    withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 =>
    withLocalDeclD hbdNm hbdTy fun hbdFVar => do
      let mem1Expr ← mkAppM stNm #[ps.mem, aExpr, vExpr, hbdFVar]
      let mNext ← mkAppM ``storeMem #[ps.m, tyE, avFVar, vvFVar]
      let hMem1Ty ← mkAppM ``MemRefines #[← mkAppM ``T3Mem.mem #[mem1Expr], mNext]
      let hsz1Ty ← mkAppM ``Eq
        #[← mkAppM ``ByteArray.size #[← mkAppM ``T3Mem.mem #[mem1Expr]], pe.sz0]
      withLocalDeclD `hMem1 hMem1Ty fun hMem1 =>
      withLocalDeclD `hsz1 hsz1Ty fun hsz1 =>
      withInterpDecl pe f1 ps.ls ps.vs kE mNext fun hI1 =>
      withLetDecl mNm mTy mem1Expr fun memFVar => do
        let nextPs : PathState := {
          ps with fuel := f1, m := mNext, mem := memFVar, hMem := hMem1, hsz := hsz1,
                  hInterp := hI1, target := body.instantiate1 memFVar }
        let pf ← mkLetFVars #[memFVar] (← proveNode cmd pe nextPs kNode fuel)
        mkLambdaFVars #[vvFVar, avFVar, f1, hlt1, hbdFVar, hMem1, hsz1, hI1] pf
  mkAppOptM ``t3_step_store #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
    some ps.vs, some (mkU64ListExpr ps.vars.toList.reverse), some tyE, none, none, some kE,
    some ps.m, some pe.sz, some ps.mem, some pe.res, some pe.m', some pe.sz0, some pe.invExpr,
    some bLit, some (mkConst limNm), some (mkApp (mkConst stNm) pe.sz), some hlim, some hst,
    some (mkDecideLe 1 b), some (mkEqRefl (mkConst ``Nat) bLit),
    some kOut, some ps.hEnv, some ps.hMem, some ps.hsz, some ps.hInterp, some hk]
termination_by (fuel, 1)

private def proveLet (cmd : String) (pe : ProofEnv) (ps : PathState)
    (opE resTysE kE : Lean.Expr) (argSpecs : List ArgSpec) (opInfo : OpInfo)
    (kNode : FlatNode) (fuel : Nat) : MetaM Lean.Expr := do
  let argExprs := (argSpecs.map (resolveArgExpr ps.vars)).toArray
  let heval := opInfo.mkEvalWordProof argExprs
  let usE := mkU64ListExpr ps.vars.toList.reverse
  let mkStepTail (resU : Lean.Expr) (newVars : Array Lean.Expr) (kBody kOutExpr : Lean.Expr)
      (isGuarded : Bool) : MetaM Lean.Expr := do
    let rTy ← mkAppM ``Tup #[mkConst ``Val, resTysE]
    let hk ← withLocalDeclD `r rTy fun rFVar =>
      withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 => do
        let vs1 ← mkAppM ``pushTup #[rFVar, ps.vs]
        let hChain1 ← mkAppM ``frameChainOk_pushTup_vs #[rFVar, ps.hChain]
        let us1 ← mkAppOptM ``pushEncTup #[some resTysE, some resU, some usE]
        let hEnv1Ty ← mkAppM ``EnvRefines #[vs1, us1]
        withLocalDeclD `hEnv1 hEnv1Ty fun hEnv1 =>
        withInterpDecl pe f1 ps.ls vs1 kE ps.m fun hI1 => do
          let nextPs : PathState := {
            ps with vars := newVars, fuel := f1, vs := vs1, hEnv := hEnv1,
                    hChain := hChain1, hInterp := hI1, target := kBody }
          mkLambdaFVars #[rFVar, f1, hlt1, hEnv1, hI1] (← proveNode cmd pe nextPs kNode fuel)
    if isGuarded then
      mkAppOptM ``t3_step_let_guarded #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
        some ps.vs, some usE, some resTysE, some opE, some kE, some ps.m, some pe.sz,
        some pe.res, some pe.m', some pe.sz0, some pe.invExpr,
        some (← opInfo.mkCondExpr argExprs), some resU, some kOutExpr,
        some mkEqBoolTrueRefl, some heval, some ps.hEnv, some ps.hInterp, some hk]
    else
      mkAppOptM ``t3_step_let_total #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls,
        some ps.vs, some usE, some resTysE, some opE, some kE, some ps.m, some pe.sz,
        some pe.res, some pe.m', some pe.sz0, some pe.invExpr, some resU, some kOutExpr,
        some mkEqBoolTrueRefl, some heval, some ps.hEnv, some ps.hInterp, some hk]
  let tgt := ps.target.consumeMData
  if opInfo.isGuarded then
    unless tgt.isAppOfArity ``ite 5 do
      throwError "{cmd}: expected ite for guarded .let_, got{indentExpr tgt}"
    let tBr := tgt.getArg! 3
    let .letE xNm xTy xVal body _ := tBr | throwError "{cmd}: expected let in guarded branch"
    withLetDecl xNm xTy xVal fun x => do
      mkLetFVars #[x] (← mkStepTail (mkU64Tup1 x) (ps.vars.push x) (body.instantiate1 x) tBr true)
  else if opInfo.numRes == 1 then
    let .letE xNm xTy xVal body _ := tgt
      | throwError "{cmd}: expected let for 1-res .let_, got{indentExpr tgt}"
    withLetDecl xNm xTy xVal fun x => do
      mkLetFVars #[x]
        (← mkStepTail (mkU64Tup1 x) (ps.vars.push x) (body.instantiate1 x) tgt false)
  else if opInfo.hasDirectPair then
    let .letE x0Nm x0Ty x0Val b0 _ := tgt
      | throwError "{cmd}: expected 1st let for 2-res .let_, got{indentExpr tgt}"
    withLetDecl x0Nm x0Ty x0Val fun x0 => do
      let .letE x1Nm x1Ty x1Val b1 _ := b0.instantiate1 x0
        | throwError "{cmd}: expected 2nd let for 2-res .let_"
      withLetDecl x1Nm x1Ty x1Val fun x1 => do
        let pf ← mkStepTail (mkU64Tup2 x0 x1) (ps.vars.push x0 |>.push x1)
          (b1.instantiate1 x1) tgt false
        mkLetFVars #[x0, x1] pf
  else
    let .letE pNm pTy pVal bp _ := tgt
      | throwError "{cmd}: expected pair let for addc/subb, got{indentExpr tgt}"
    withLetDecl pNm pTy pVal fun p => do
      let x0 := mkProj ``Prod 0 p; let x1 := mkProj ``Prod 1 p
      let pf ← mkStepTail (mkU64Tup2 x0 x1) (ps.vars.push x0 |>.push x1)
        (bp.instantiate1 p) tgt false
      mkLetFVars #[p] pf
termination_by (fuel, 1)

private def proveNode (cmd : String) (pe : ProofEnv) (ps : PathState) (node : FlatNode)
    (fuel : Nat := 100000) : MetaM Lean.Expr := do
  match fuel with
  | 0 => throwError "{cmd}: proof AST depth limit exceeded"
  | fuel + 1 => match node with
  | .ret vsE _ =>
    mkAppOptM ``t3_step_ret #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
      some (mkU64ListExpr ps.vars.toList.reverse), some vsE, some ps.m, some pe.sz, some ps.mem,
      some pe.res, some pe.m', some pe.sz0, some pe.invExpr,
      some ps.hEnv, some ps.hMem, some ps.hsz, some ps.hInterp]
  | .hlt => do
    let postTy ← mkAppM ``T3Post #[pe.res, pe.m', pe.sz0, pe.invExpr, ps.fuel, ps.target]
    mkAppOptM ``t3_step_hlt #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
      some ps.m, some pe.res, some pe.m', some postTy, some ps.hInterp]
  | .exit fnmE asE argsE => do
    let postTy ← mkAppM ``T3Post #[pe.res, pe.m', pe.sz0, pe.invExpr, ps.fuel, ps.target]
    mkAppOptM ``t3_step_exit #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
      some fnmE, some asE, some argsE, some ps.m, some pe.res, some pe.m', some postTy,
      some ps.hInterp]
  | .jnz _ tE eE tNode eNode => do
    let tgt := ps.target.consumeMData
    unless tgt.isAppOfArity ``ite 5 do
      throwError "{cmd}: expected ite for .jnz, got{indentExpr tgt}"
    let tOut := tgt.getArg! 3; let eOut := tgt.getArg! 4
    let mkBr (bE bOut : Lean.Expr) (bNode : FlatNode) : MetaM Lean.Expr :=
      withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 =>
      withInterpDecl pe f1 ps.ls ps.vs bE ps.m fun hI1 => do
        let nextPs := { ps with fuel := f1, hInterp := hI1, target := bOut }
        mkLambdaFVars #[f1, hlt1, hI1] (← proveNode cmd pe nextPs bNode fuel)
    mkAppOptM ``t3_step_jnz #[some pe.M, some ps.fuel, some pe.rsExpr, some ps.ls, some ps.vs,
      some (mkU64ListExpr ps.vars.toList.reverse), none, some tE, some eE, some ps.m,
      some pe.sz, some pe.res, some pe.m', some pe.sz0, some pe.invExpr, some tOut, some eOut,
      some ps.hEnv, some ps.hInterp, some (← mkBr tE tOut tNode), some (← mkBr eE eOut eNode)]
  | .group sigE bodiesE kE grpIds kNode => do
    let newVis := grpIds ++ ps.visIds
    let newFrame ← mkAppM ``GroupFrame.ofTBlocks #[bodiesE, ps.vs]
    let newLs ← mkAppM ``List.cons #[newFrame, ps.ls]
    let hk ← withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 => do
      let hcTy ← mkAppM ``FrameChainOk #[pe.tableExpr, mkNatListExpr newVis, ps.vs, newLs]
      withLocalDeclD `hChain1 hcTy fun hC1 =>
      withInterpDecl pe f1 newLs ps.vs kE ps.m fun hI1 => do
        let nextPs := {
          ps with visIds := newVis, fuel := f1, ls := newLs, hChain := hC1, hInterp := hI1 }
        mkLambdaFVars #[f1, hlt1, hC1, hI1] (← proveNode cmd pe nextPs kNode fuel)
    let partialApp ← mkAppOptM ``t3_step_group #[some pe.M, some ps.fuel, some pe.rsExpr,
      some pe.tableExpr, some (mkNatListExpr ps.visIds), some (mkNatListExpr grpIds), some ps.ls,
      some ps.vs, some sigE, some bodiesE, some kE, some ps.m, some pe.sz, some pe.res,
      some pe.m', some pe.sz0, some pe.invExpr, some ps.target, some ps.hChain,
      some (mkEqRefl (mkConst ``Nat) (mkRawNatLit grpIds.length))]
    let .forallE _ hentriesTy _ _ ← whnf (← inferType partialApp)
      | throwError "{cmd}: expected forall for t3_step_group hentries"
    let he ← buildHentries pe ps.hEnv grpIds ps.visIds hentriesTy
    return mkApp3 partialApp he ps.hInterp hk
  | .jump j tgtId tsE argsE _ => do
    let spec := pe.blocks[tgtId]!; let specE := mkBlkSpecExpr pe.rsExpr spec
    let blkSpecTy := mkApp (mkConst ``BlkSpec) pe.rsExpr
    let hvis := mkEqRefl (mkApp (mkConst ``Option [.zero]) (mkConst ``Nat))
      (mkOptSome (mkConst ``Nat) (mkRawNatLit tgtId))
    let hspec := mkEqRefl (mkApp (mkConst ``Option [.zero]) blkSpecTy) (mkOptSome blkSpecTy specE)
    let hts := mkEqRefl (mkApp (mkConst ``List [.zero]) (mkConst ``Ty)) tsE
    let yExprs := ps.target.consumeMData.getAppArgs.extract 3 (3 + pe.numSlots)
    let usE := mkU64ListExpr ps.vars.toList.reverse
    let vsTgtTy := mkApp (mkConst ``List [.zero])
      (mkApp2 (mkConst ``Sigma [.zero, .zero]) (mkConst ``Ty) (mkConst ``Val))
    let lsTgtTy := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``GroupFrame) pe.rsExpr)
    let vargsTy ← mkAppM ``Tup #[mkConst ``Val, tsE]
    let hk ← withLocalDeclD `fuel1 (mkConst ``Nat) fun f1 =>
      withLocalDeclD `hlt (mkNatLtExpr f1 ps.fuel) fun hlt1 =>
      withLocalDeclD `vargs vargsTy fun vargs =>
      withLocalDeclD `vs_tgt vsTgtTy fun vsTgt =>
      withLocalDeclD `ls_tgt lsTgtTy fun lsTgt => do
        let vsNext ← mkAppM ``pushTup #[vargs, vsTgt]
        let evalUs ← mkAppOptM ``evalArgsU #[some usE, some tsE, some argsE]
        let dropN ← mkAppM ``HSub.hSub #[← mkAppM ``List.length #[usE],
          mkRawNatLit spec.savedDepth]
        let usNext ← mkAppOptM ``pushEncTup
          #[some tsE, some evalUs, some (← mkAppM ``List.drop #[dropN, usE])]
        let hEnvNextTy ← mkAppM ``EnvRefines #[vsNext, usNext]
        let hChainTy ← mkAppM ``FrameChainOk
          #[pe.tableExpr, mkNatListExpr spec.visIds, vsNext, lsTgt]
        withLocalDeclD `hEnvNext hEnvNextTy fun hEnvNext =>
        withLocalDeclD `hChainNext hChainTy fun hChainNext =>
        withInterpDecl pe f1 lsTgt vsNext spec.bodyExpr ps.m fun hINext => do
          let fu1Nat ← mkAppM ``UInt64.toNat #[pe.fu1]
          let ihArgs := #[fu1Nat, pe.hdec, pe.fu1, mkEqRefl (mkConst ``Nat) fu1Nat,
            mkU32LitExpr tgtId] ++ yExprs ++ #[ps.mem, f1, specE, vsNext, lsTgt, ps.m, hspec,
            hEnvNext, hChainNext, ps.hMem, ps.hsz, hINext]
          let postProof ← mkAppOptM ``t3Post_of_loopMatch #[some pe.rsExpr, some pe.sz,
            some pe.res, some pe.m', some pe.sz0, some pe.invExpr, some f1, some ps.fuel,
            some hlt1, some pe.fu1, some ps.target, some (mkAppN pe.ih ihArgs)]
          mkLambdaFVars #[f1, hlt1, vargs, vsTgt, lsTgt, hEnvNext, hChainNext, hINext] postProof
    mkAppOptM ``t3_step_jump #[some pe.M, some ps.fuel, some pe.rsExpr, some pe.tableExpr,
      some (mkNatListExpr ps.visIds), some ps.ls, some ps.vs, some usE, some tsE,
      some (mkRawNatLit j), some (mkRawNatLit tgtId), some argsE, some ps.m, some pe.sz,
      some pe.res, some pe.m', some pe.sz0, some pe.invExpr, some ps.target, some specE,
      some ps.hEnv, some ps.hChain, some hvis, some hspec, some hts, some ps.hInterp, some hk]
  | .load _ .bool _ kE kNode => proveLoadBool cmd pe ps kE kNode fuel
  | .load _ (.bits n b) _ kE kNode => proveLoadBits cmd pe ps n b kE kNode fuel
  | .store tyE ty val addr kE kNode => proveStore cmd pe ps tyE ty val addr kE kNode fuel
  | .let_ opE resTysE kE _ argSpecs opInfo kNode =>
    proveLet cmd pe ps opE resTysE kE argSpecs opInfo kNode fuel
termination_by (fuel, 0)
end

private def extractBlkBodiesFromEq1 (cmd : String) (eq1Type : Lean.Expr)
    (numBlks : Nat) (args : Array Lean.Expr) : MetaM (Lean.Expr × Array Lean.Expr) := do
  let eqInst ← instantiateForall eq1Type args
  let .app (.app (.app _ _) _) rhs := eqInst.consumeMData
    | throwError "{cmd}: unexpected go.eq_1 shape{indentExpr eqInst}"
  unless rhs.isAppOfArity ``dite 5 do
    throwError "{cmd}: expected top-level dite in go.eq_1{indentExpr rhs}"
  let .lam _ _ disp _ := rhs.getArg! 4
    | throwError "{cmd}: expected lambda in else branch of go.eq_1"
  let mut out := Array.mkEmpty numBlks; let mut tree := disp
  for _ in [:numBlks] do
    let w := tree.consumeMData
    unless w.isAppOfArity ``ite 5 do
      throwError "{cmd}: expected dispatch ite in go.eq_1{indentExpr w}"
    out := out.push (w.getArg! 3); tree := w.getArg! 4
  return (rhs, out)

private def mkTupProjEncs (argsE : Lean.Expr) : List TyKind → MetaM (List Lean.Expr)
  | [] => return []
  | t :: rest => do
    return (← mkAppM ``enc #[tyKindExpr t, mkProj ``Prod 0 argsE]) ::
      (← mkTupProjEncs (mkProj ``Prod 1 argsE) rest)

private def addProofThm (isPub : Bool) (declNm : Name) (val : Lean.Expr) : MetaM Unit := do
  let ty ← instantiateMVars (← inferType val); let env ← getEnv
  let nm := if isPub then declNm else mkPrivateName env declNm
  Lean.withExporting (isExporting := isPub) do
    addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := val })
private def addTblDef (isPub : Bool) (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let env ← getEnv; let nm := if isPub then declNm else mkPrivateName env declNm
  Lean.withExporting (isExporting := isPub) do
    addDecl (.defnDecl {
      name := nm, levelParams := [], type := ty,
      value := val, hints := .abbrev, safety := .safe })
  return nm
private def withGoBinders (tblExpr M sz res m' sz0 fuN : Lean.Expr) (rsExpr : Lean.Expr)
    (numSlots : Nat) (k : Array Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let blkSpecTy := mkApp (mkConst ``BlkSpec) rsExpr
  let vsListTy := mkApp (mkConst ``List [.zero])
    (mkApp2 (mkConst ``Sigma [.zero, .zero]) (mkConst ``Ty) (mkConst ``Val))
  let lsListTy := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``GroupFrame) rsExpr)
  withLocalDeclD `fu (mkConst ``UInt64) fun fu => do
  let hfuTy ← mkAppM ``Eq #[← mkAppM ``UInt64.toNat #[fu], fuN]
  withLocalDeclD `hfu hfuTy fun hfu =>
  withLocalDeclD `blk (mkConst ``UInt32) fun blk => do
    let slotDecls := (Array.range numSlots).map fun i =>
      (Name.mkSimple s!"x{i}", fun _ => pure (mkConst ``UInt64))
    withLocalDeclsD slotDecls fun xs =>
    withLocalDeclD `mem (mkApp (mkConst ``T3Mem) sz) fun mem =>
    withLocalDecl `fuel .implicit (mkConst ``Nat) fun fuel =>
    withLocalDecl `spec .implicit blkSpecTy fun spec =>
    withLocalDecl `vs .implicit vsListTy fun vs =>
    withLocalDecl `ls .implicit lsListTy fun ls =>
    withLocalDecl `m .implicit (mkApp (mkConst ``Mem) (mkRawNatLit 64)) fun m => do
      let htblTy ← mkAppM ``Eq #[← mkAppM ``getElem? #[tblExpr, ← mkAppM ``UInt32.toNat #[blk]],
        mkOptSome blkSpecTy spec]
      let depthE ← mkAppM ``HAdd.hAdd #[← mkAppM ``BlkSpec.savedDepth #[spec],
        ← mkAppM ``List.length #[← mkAppM ``BlkSpec.argTys #[spec]]]
      let hEnvTy ← mkAppM ``EnvRefines #[vs, ← mkAppM ``usOfRegs #[mkU64ListExpr xs.toList, depthE]]
      let hChainTy ← mkAppM ``FrameChainOk #[tblExpr, ← mkAppM ``BlkSpec.visIds #[spec], vs, ls]
      let hMemTy ← mkAppM ``MemRefines #[← mkAppM ``T3Mem.mem #[mem], m]
      let hszTy ← mkAppM ``Eq #[← mkAppM ``ByteArray.size #[← mkAppM ``T3Mem.mem #[mem]], sz0]
      let hInterpTy ← mkAppM ``Eq #[
        ← mkAppM ``interpFlat #[M, fuel, ls, vs, ← mkAppM ``BlkSpec.body #[spec], m],
        ← mkAppM ``InterpResult.ok #[res, m']]
      withLocalDeclD `htbl htblTy fun htbl => withLocalDeclD `hEnv hEnvTy fun hEnv =>
      withLocalDeclD `hChain hChainTy fun hChain => withLocalDeclD `hMem hMemTy fun hMem =>
      withLocalDeclD `hsz hszTy fun hsz => withLocalDeclD `hInterp hInterpTy fun hInterp =>
        k (#[fu, hfu, blk] ++ xs ++
          #[mem, fuel, spec, vs, ls, m, htbl, hEnv, hChain, hMem, hsz, hInterp])
private def blockedWordOps : Std.HashSet Name := Std.HashSet.ofList [
  ``mulHi64, ``umulHiWord, ``smulHiWord, ``addcWord, ``subbWord, ``cmpWord, ``sextWord,
  ``shlWord, ``lshrWord, ``ashrWord, ``rotlWord, ``rotrWord, ``bswapWord, ``clzAux,
  ``ctzAux, ``popcntAux, ``sdivWord, ``sremWord, ``sdivWordOk, ``mask64, ``t3Ld1, ``t3Ld2,
  ``t3Ld4, ``t3Ld8, ``t3St1, ``t3St2, ``t3St4, ``t3St8, ``UInt64.add, ``UInt64.sub,
  ``UInt64.mul, ``UInt64.div, ``UInt64.mod, ``UInt64.land, ``UInt64.lor, ``UInt64.xor,
  ``UInt64.shiftLeft, ``UInt64.shiftRight, ``UInt64.complement ]
private def withNoWordUnfold {α : Type} (x : MetaM α) : MetaM α := do
  let old? := (← read).customCanUnfoldPredicate?
  Lean.Meta.withCanUnfoldPred (fun cfg cinfo => do
    if blockedWordOps.contains cinfo.name then return false
    match old? with
    | some p => p cfg cinfo | none => Lean.Meta.canUnfoldDefault cfg cinfo) x

private def buildBlkBranch (cmd : String) (pe : ProofEnv) (eq1Nm : Name) (eq1Type : Lean.Expr)
    (fu blk mem fuel spec vs ls m htbl hEnv hChain hMem hsz hInterp hfuel : Lean.Expr)
    (xs : Array Lean.Expr) (goalOfOut : Lean.Expr → MetaM Lean.Expr) (treeK : FlatNode)
    (k : Nat) : MetaM Lean.Expr := do
  let blkSpecTy := mkApp (mkConst ``BlkSpec) pe.rsExpr
  let natTy := mkConst ``Nat; let u32 := mkConst ``UInt32; let regsE := mkU64ListExpr xs.toList
  let loopOutTy := mkApp2 (mkConst ``T3LoopOut) pe.sz (mkApp (mkConst ``T3YieldState) pe.sz)
  let hblkEqTy ← mkAppM ``Eq #[← mkAppM ``UInt32.toNat #[blk], mkRawNatLit k]
  withLocalDeclD `hk hblkEqTy fun hk => do
    let hblkU32 ← mkAppM ``u32_eq_ofNat_of_toNat #[mkDecideLt k (2 ^ 32), hk]
    let b := pe.blocks[k]!
    let tblLam ← mkLam1 `i natTy fun i => do
      mkAppM ``Eq #[← mkAppM ``getElem? #[pe.tableExpr, i], mkOptSome blkSpecTy spec]
    let heqSpec ← mkAppM ``Option.some.inj #[← mkNdrec tblLam htbl hk]
    let heqSpecSymm ← mkEqSymm heqSpec
    let d := b.savedDepth + b.argTys.length
    let specArgsK := #[pe.sz, fu, mkU32LitExpr k] ++ xs ++ #[mem]
    let (rhsDiteK, blkBodiesK) ← extractBlkBodiesFromEq1 cmd eq1Type pe.blocks.size specArgsK
    let blkBodyK := blkBodiesK[k]!
    let goBLam := mkLambda `b .default u32
      (mkAppN (mkConst pe.goConst) (#[pe.sz, fu, mkBVar 0] ++ xs ++ #[mem]))
    let hgo1 ← mkAppM ``congrArg #[goBLam, hblkU32]
    let hgo2 ← mkAppM ``Eq.trans #[mkAppN (mkConst eq1Nm) specArgsK,
      ← mkAppOptM ``dite_eq_right #[some (rhsDiteK.getArg! 1), some (rhsDiteK.getArg! 2),
        some hfuel, some (rhsDiteK.getArg! 0),
        some (rhsDiteK.getArg! 3), some (rhsDiteK.getArg! 4)]]
    let heqGo ← mkAppM ``Eq.trans #[hgo1, hgo2]
    let envLam ← mkLam1 `sp blkSpecTy fun sp => do
      let dep ← mkAppM ``HAdd.hAdd #[← mkAppM ``BlkSpec.savedDepth #[sp],
        ← mkAppM ``List.length #[← mkAppM ``BlkSpec.argTys #[sp]]]
      mkAppM ``EnvRefines #[vs, ← mkAppM ``usOfRegs #[regsE, dep]]
    let chainLam ← mkLam1 `sp blkSpecTy fun sp => do
      mkAppM ``FrameChainOk #[pe.tableExpr, ← mkAppM ``BlkSpec.visIds #[sp], vs, ls]
    let interpLam ← mkLam1 `sp blkSpecTy fun sp => do
      mkAppM ``Eq #[
        ← mkAppM ``interpFlat #[pe.M, fuel, ls, vs, ← mkAppM ``BlkSpec.body #[sp], m],
        ← mkAppM ``InterpResult.ok #[pe.res, pe.m']]
    let ps : PathState := {
      vars := xs[:d].toArray, visIds := b.visIds, fuel, ls, vs, m, mem,
      hEnv := ← mkNdrec envLam hEnv heqSpecSymm,
      hChain := ← mkNdrec chainLam hChain heqSpecSymm,
      hMem, hsz, hInterp := ← mkNdrec interpLam hInterp heqSpecSymm, target := blkBodyK }
    let postK ← withNoWordUnfold (proveNode cmd pe ps treeK)
    let lmK ← mkAppOptM ``t3LoopMatch_of_post #[some pe.rsExpr, some pe.sz, some pe.res,
      some pe.m', some pe.sz0, some pe.invExpr, some fuel, some fu, some hfuel, some blkBodyK,
      some postK]
    let outLam ← mkLam1 `o loopOutTy goalOfOut
    mkLambdaFVars #[hk] (← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[outLam, heqGo], lmK])

private def buildGoSound (cmd : String) (isPub : Bool) (baseNm goNm : Name)
    (rsExpr tblExpr : Lean.Expr) (blocks : Array BlkEntry) (trees : Array FlatNode)
    (numSlots : Nat) : MetaM Name := do
  let natTy := mkConst ``Nat
  let some eqns ← Lean.Meta.getEqnsFor? goNm
    | throwError "{cmd}: failed to generate equation theorem for {goNm}"
  let eq1Nm := eqns[0]!; let eq1Type := (← getConstInfo eq1Nm).type
  let goSoundProof ←
    withLocalDecl `M .implicit (mkConst ``Module) fun M =>
    withLocalDecl `sz .implicit (mkConst ``UInt64) fun sz => do
    let resTy ← mkAppM ``Tup #[mkConst ``Val, rsExpr]
    withLocalDecl `res .implicit resTy fun res =>
    withLocalDecl `m' .implicit (mkApp (mkConst ``Mem) (mkRawNatLit 64)) fun m' =>
    withLocalDecl `sz0 .implicit natTy fun sz0 => do
      let invExpr ← mkAppM ``T3Inv #[tblExpr, M, sz, res, m', sz0]
      let loopOutTy := mkApp2 (mkConst ``T3LoopOut) sz (mkApp (mkConst ``T3YieldState) sz)
      let motive ← withLocalDeclD `fu_n natTy fun fuN => do
        let mb ← withGoBinders tblExpr M sz res m' sz0 fuN rsExpr numSlots fun bvs => do
          let fu := bvs[0]!; let blk := bvs[2]!; let xs := bvs.extract 3 (3 + numSlots)
          let mem := bvs[3 + numSlots]!; let fuel := bvs[4 + numSlots]!
          let goCall := mkAppN (mkConst goNm) (#[sz, fu, blk] ++ xs ++ #[mem])
          mkForallFVars bvs (← mkAppM ``T3LoopMatch #[res, m', sz0, invExpr, fuel, fu, goCall])
        mkLambdaFVars #[fuN] mb
      let indStep ← withLocalDeclD `fu_n natTy fun fuN => do
        let ihTy ← withLocalDeclD `m natTy fun mFVar =>
          withLocalDeclD `hlt (mkNatLtExpr mFVar fuN) fun hlt =>
            mkForallFVars #[mFVar, hlt] (motive.beta #[mFVar])
        withLocalDeclD `ih ihTy fun ih => do
          let inner ← withGoBinders tblExpr M sz res m' sz0 fuN rsExpr numSlots fun bvs => do
            let fu := bvs[0]!; let hfu := bvs[1]!; let blk := bvs[2]!
            let xs := bvs.extract 3 (3 + numSlots)
            let mem := bvs[3 + numSlots]!; let fuel := bvs[4 + numSlots]!
            let spec := bvs[5 + numSlots]!; let vs := bvs[6 + numSlots]!
            let ls := bvs[7 + numSlots]!; let m := bvs[8 + numSlots]!
            let htbl := bvs[9 + numSlots]!; let hEnv := bvs[10 + numSlots]!
            let hChain := bvs[11 + numSlots]!; let hMem := bvs[12 + numSlots]!
            let hsz := bvs[13 + numSlots]!; let hInterp := bvs[14 + numSlots]!
            let goArgs := #[sz, fu, blk] ++ xs ++ #[mem]
            let goCall := mkAppN (mkConst goNm) goArgs
            let (rhsDite, _) ← extractBlkBodiesFromEq1 cmd eq1Type blocks.size goArgs
            let beqLhs ← mkAppM ``BEq.beq #[fu, mkU64LitExpr 0]
            let beqCond ← mkAppM ``Eq #[beqLhs, mkConst ``Bool.true]
            let instDecBeq ← mkAppM ``instDecidableEqBool #[beqLhs, mkConst ``Bool.true]
            let goalOfOut outE := mkAppM ``T3LoopMatch #[res, m', sz0, invExpr, fuel, fu, outE]
            let posBranch ← withLocalDeclD `hfuel beqCond fun hfuel => do
              let yieldSt ← mkAppM ``T3YieldState.mk #[blk, mkU64ListExpr xs.toList, mem]
              let heqGo ← mkAppM ``Eq.trans #[mkAppN (mkConst eq1Nm) goArgs,
                ← mkAppOptM ``dite_eq_left #[some (rhsDite.getArg! 1), some (rhsDite.getArg! 2),
                  some hfuel, some (rhsDite.getArg! 0), some (rhsDite.getArg! 3),
                  some (rhsDite.getArg! 4)]]
              let hDepthLe ← mkAppOptM ``blkTable_depth_le #[some rsExpr, some tblExpr,
                some (mkRawNatLit numSlots), some mkEqBoolTrueRefl, none, some spec, some htbl]
              let p1 ← mkAndChain [htbl, hDepthLe, hEnv, hChain, hMem, hsz, hInterp]
              let wSpec ← mkExistsChain [spec, vs, ls, m] (invExpr.beta #[fuel, yieldSt]) p1
              let yieldProof ← mkAppOptM ``t3LoopMatch_yield_beq #[some rsExpr, some sz,
                some res, some m', some sz0, some invExpr, some fuel, some fu, some yieldSt,
                some hfuel, some wSpec]
              let outLam ← mkLam1 `o loopOutTy goalOfOut
              mkLambdaFVars #[hfuel]
                (← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[outLam, heqGo], yieldProof])
            let negBranch ← withLocalDeclD `hfuel (mkNot beqCond) fun hfuel => do
              let fu1 ← mkAppM ``HSub.hSub #[fu, mkU64LitExpr 1]
              let fu1Nat ← mkAppM ``UInt64.toNat #[fu1]
              let hdec ← mkNdrec (← mkLam1 `n natTy fun n => mkAppM ``LT.lt #[fu1Nat, n])
                (← mkAppM ``fuel_dec_lt #[hfuel]) hfu
              let pe : ProofEnv := {
                M, rsExpr, tableExpr := tblExpr, sz, res, m', sz0, invExpr,
                goConst := goNm, ih, fu, fu1, hdec, blocks, numSlots }
              let blkToNat ← mkAppM ``UInt32.toNat #[blk]
              let pred ← withLocalDeclD `n natTy fun nFVar => do
                let g ← goalOfOut goCall; let hEqTy ← mkAppM ``Eq #[blkToNat, nFVar]
                withLocalDeclD `hn hEqTy fun hnFVar => do
                  mkLambdaFVars #[nFVar] (← mkForallFVars #[hnFVar] g)
              let rec buildNatDispatch (k : Nat) (curPred : Lean.Expr) : MetaM Lean.Expr := do
                if k < blocks.size then
                  let h0 ← buildBlkBranch cmd pe eq1Nm eq1Type fu blk mem fuel spec vs ls m
                    htbl hEnv hChain hMem hsz hInterp hfuel xs goalOfOut trees[k]! k
                  let nextPred := mkLambda `j .default natTy
                    (curPred.beta #[mkApp (mkConst ``Nat.succ) (mkBVar 0)])
                  let rest ← buildNatDispatch (k + 1) nextPred
                  let rem := mkRawNatLit (blocks.size - 1 - k)
                  let hs ← withLocalDeclD `j natTy fun jFVar =>
                    withLocalDeclD `hj (mkNatLtExpr jFVar rem) fun hj =>
                      mkLambdaFVars #[jFVar, hj] (mkApp2 rest jFVar hj)
                  pure (mkApp4 (mkConst ``nat_forall_lt_succ) rem curPred h0 hs)
                else pure (mkApp (mkConst ``nat_forall_lt_zero) curPred)
              let dispatchAll ← buildNatDispatch 0 pred
              let hltBlks ← mkAppM ``getElem?_some_lt #[htbl]
              mkLambdaFVars #[hfuel] (mkApp3 dispatchAll blkToNat hltBlks (mkEqRefl natTy blkToNat))
            let body ← mkAppOptM ``Decidable.byCases #[some beqCond, some (← goalOfOut goCall),
              some instDecBeq, some posBranch, some negBranch]
            mkLambdaFVars bvs body
          mkLambdaFVars #[fuN, ih] inner
      withLocalDeclD `fu_n natTy fun fuN =>
        mkLambdaFVars #[M, sz, res, m', sz0, fuN]
          (mkApp3 (mkConst ``Nat.strongRecOn [.zero]) motive fuN indStep)
  let goSoundNm := baseNm.appendAfter "_go_sound"
  addProofThm isPub goSoundNm goSoundProof
  let env ← getEnv
  return if isPub then goSoundNm else mkPrivateName env goSoundNm

private def unpackExistsN : Nat → Lean.Expr →
    (Array Lean.Expr → Lean.Expr → MetaM Lean.Expr) → MetaM Lean.Expr
  | 0, h, k => k #[] h
  | n + 1, h, k => do
    let hTy ← whnf (← inferType h)
    unless hTy.isAppOfArity ``Exists 2 do
      throwError "tier3_fn!: expected Exists, got{indentExpr hTy}"
    let inner ← withLocalDeclD `x (hTy.getArg! 0) fun x =>
      withLocalDeclD `hx ((hTy.getArg! 1).beta #[x]) fun hx => do
        mkLambdaFVars #[x, hx] (← unpackExistsN n hx fun xs hlast => k (#[x] ++ xs) hlast)
    mkAppM ``Exists.elim #[h, inner]

private def buildRefinesThm (isPub : Bool) (baseNm stepNm _entryNm goSoundNm : Name)
    (fnExpr rsExpr tblExpr : Lean.Expr) (fnAs : List TyKind)
    (blocks : Array BlkEntry) (numSlots : Nat) : MetaM Unit := do
  let tyTy := mkConst ``Ty; let natTy := mkConst ``Nat; let u64 := mkConst ``UInt64
  let mem64Ty := mkApp (mkConst ``Mem) (mkRawNatLit 64)
  let valSigmaTy := mkApp2 (mkConst ``Sigma [.zero, .zero]) tyTy (mkConst ``Val)
  let asProj ← mkAppM ``Fn.as #[fnExpr]
  let argsTy ← mkAppM ``Tup #[mkConst ``Val, asProj]
  let resTy ← mkAppM ``Tup #[mkConst ``Val, rsExpr]
  let blkSpecTy := mkApp (mkConst ``BlkSpec) rsExpr
  let optBlkSpecTy := mkApp (mkConst ``Option [.zero]) blkSpecTy
  let refinesProof ←
    withLocalDecl `M .implicit (mkConst ``Module) fun M =>
    withLocalDecl `fuel .implicit natTy fun fuel =>
    withLocalDeclD `args argsTy fun args =>
    withLocalDecl `m .implicit mem64Ty fun m =>
    withLocalDecl `sz .implicit u64 fun sz =>
    withLocalDeclD `mem (mkApp (mkConst ``T3Mem) sz) fun mem => do
    let hMemTy ← mkAppM ``MemRefines #[← mkAppM ``T3Mem.mem #[mem], m]
    withLocalDeclD `hMem hMemTy fun hMem =>
    withLocalDecl `res .implicit resTy fun res =>
    withLocalDecl `m' .implicit mem64Ty fun m' => do
    let hITy ← mkAppM ``Eq #[← mkAppM ``interpFn #[M, fuel, fnExpr, args, m],
      ← mkAppM ``InterpResult.ok #[res, m']]
    withLocalDeclD `hInterp hITy fun hInterp => do
      let sz0 ← mkAppM ``ByteArray.size #[← mkAppM ``T3Mem.mem #[mem]]
      let invExpr ← mkAppM ``T3Inv #[tblExpr, M, sz, res, m', sz0]
      let stepSz ← mkAppM stepNm #[sz]
      let argEncs ← mkTupProjEncs args fnAs
      let regs0 := mkU64ListExpr (argEncs ++ (List.range (numSlots - fnAs.length)).map
        fun _ => mkU64LitExpr 0)
      let s0 ← mkAppM ``T3YieldState.mk #[mkU32LitExpr 0, regs0, mem]
      let maxFuel := mkU64LitExpr 0xFFFFFFFFFFFFFFFF
      let maxFuelNat ← mkAppM ``UInt64.toNat #[maxFuel]
      let hstep ← withLocalDeclD `f1 natTy fun f1 =>
        withLocalDeclD `s (mkApp (mkConst ``T3YieldState) sz) fun s =>
        withLocalDeclD `hInv (invExpr.beta #[f1, s]) fun hInv => do
          let hStepCall := mkApp2 stepSz maxFuel s
          let body ← unpackExistsN 4 hInv fun wits hc => do
            let spec := wits[0]!; let vs := wits[1]!; let ls := wits[2]!; let mS := wits[3]!
            let cs ← unpackAnds 7 hc
            let hd ← mkAppOptM ``blkTable_depth_le #[some rsExpr, some tblExpr,
              some (mkRawNatLit numSlots), some mkEqBoolTrueRefl, none, some spec, some cs[0]!]
            let hUsEq ← mkAppM ``usOfRegs_map_range_getD #[hd, cs[1]!]
            let envLam ← mkLam1 `us (mkApp (mkConst ``List [.zero]) u64) fun us =>
              mkAppM ``EnvRefines #[vs, us]
            let hEnvS ← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[envLam, hUsEq], cs[2]!]
            let regsS ← mkAppM ``T3YieldState.regs #[s]
            let regGetDs := (Array.range numSlots).map fun i =>
              mkAppN (mkConst ``List.getD [.zero]) #[u64, regsS, mkRawNatLit i, mkU64LitExpr 0]
            let gsArgs := #[M, sz, res, m', sz0, maxFuelNat, maxFuel, mkEqRefl natTy maxFuelNat,
              ← mkAppM ``T3YieldState.blk #[s]] ++ regGetDs ++ #[← mkAppM ``T3YieldState.mem #[s],
              f1, spec, vs, ls, mS, cs[0]!, hEnvS, cs[3]!, cs[4]!, cs[5]!, cs[6]!]
            let eTy ← mkAppM ``Eq #[← mkAppM ``BEq.beq #[maxFuel, mkU64LitExpr 0],
              mkConst ``Bool.true]
            let hnz ← withLocalDeclD `e eTy fun e => mkLambdaFVars #[e]
              (mkApp4 (mkConst ``Bool.noConfusion [.zero])
                (mkConst ``False) (mkConst ``Bool.false) (mkConst ``Bool.true) e)
            mkAppOptM ``t3Post_of_loopMatch_nz #[some rsExpr, some sz, some res, some m',
              some sz0, some invExpr, some f1, some maxFuel, some hnz, some hStepCall,
              some (mkAppN (mkConst goSoundNm) gsArgs)]
          mkLambdaFVars #[f1, s, hInv] body
      let spec0 := mkBlkSpecExpr rsExpr blocks[0]!
      let vs0 ← mkAppM ``pushTup #[args, mkApp (mkConst ``List.nil [.zero]) valSigmaTy]
      let ls0 := mkApp (mkConst ``List.nil [.zero]) (mkApp (mkConst ``GroupFrame) rsExpr)
      let htbl0 := mkEqRefl optBlkSpecTy (mkOptSome blkSpecTy spec0)
      let hChain0 ← mkAppOptM ``FrameChainOk.nil #[some rsExpr, some tblExpr, some vs0]
      let tflatRs := mkApp (mkConst ``TFlat) rsExpr
      let reifE := mkApp3 (mkConst ``reifyFunc) asProj rsExpr (← mkAppM ``Fn.body #[fnExpr])
      let hNorm := mkApp2 (mkConst ``id [.zero])
        (mkApp3 (mkConst ``Eq [.succ .zero]) tflatRs reifE blocks[0]!.bodyExpr)
        (mkEqRefl tflatRs blocks[0]!.bodyExpr)
      let interpMotive ← mkLam1 `b tflatRs fun b => do
        mkAppM ``Eq #[← mkAppM ``interpFlat #[M, fuel, ls0, vs0, b, m],
          ← mkAppM ``InterpResult.ok #[res, m']]
      let p1 ← mkAndChain [htbl0, mkDecideLe fnAs.length numSlots,
        ← mkAppM ``envRefines_of_encTup #[args], hChain0, hMem, mkEqRefl natTy sz0,
        ← mkNdrec interpMotive hInterp hNorm]
      let hs0 ← mkExistsChain [spec0, vs0, ls0, m] (invExpr.beta #[fuel, s0]) p1
      let fe ← mkAppOptM ``fastEntry_of_rel #[some rsExpr, some sz, some res, some m', some sz0,
        some stepSz, some invExpr, some hstep, some fuel, some s0, some hs0]
      mkLambdaFVars #[M, fuel, args, m, sz, mem, hMem, res, m', hInterp] fe
  addProofThm isPub (baseNm.appendAfter "_refines") refinesProof

/-! ## 5. `tier3_fn!` Command Elaborator -/

/-- Elaborate a closed, call-free `LeanQbe.T.Fn` term into an unboxed Tier-3 block-dispatch
implementation (`<name>`, `<name>Step`, `<name>Go`) plus a kernel-checked equivalence theorem
`<name>_refines` (`<= std3`). -/
scoped syntax "tier3_fn! " ident " := " term : command

scoped elab_rules : command
  | `(tier3_fn! $id:ident := $fnTerm:term) => do
  let cmd := "tier3_fn!"
  let curNs ← getCurrNamespace
  let baseNm := curNs ++ id.getId
  let (fnExpr, rsExpr, fnAs, blocks, trees, numSlots) ← liftTermElabM do
    let fnE ← instantiateMVars (← Term.elabTermEnsuringType fnTerm (mkConst ``Fn) <*
      Term.synthesizeSyntheticMVarsNoPostponing)
    if fnE.hasExprMVar || fnE.hasFVar then throwError "{cmd}: expected closed Fn term"
    let fnW ← kwhnf cmd fnE
    unless fnW.isAppOfArity ``Fn.mk 4 do
      throwError "{cmd}: Fn term did not reduce to Fn.mk:{indentExpr fnW}"
    let asE := fnW.getArg! 1; let rsE := fnW.getArg! 2; let bodyFnE := fnW.getArg! 3
    let fnAs ← decodeTyList cmd asE; let fnRs ← decodeTyList cmd rsE
    let reified ← kwhnf cmd (mkApp3 (mkConst ``reifyFunc) asE rsE bodyFnE)
    let entry0 : BlkEntry := {
      id := 0, savedDepth := 0, argTys := fnAs, argTysExpr := asE,
      bodyExpr := reified, visIds := [] }
    let (tree0, norm0, st1) ←
      parseCfgNode cmd rsE fnRs fnAs.length [] reified { blocks := #[entry0], trees := #[.hlt] }
    let stFinal : CfgState :=
      { blocks := st1.blocks.set! 0 { st1.blocks[0]! with bodyExpr := norm0 }
        trees := st1.trees.set! 0 tree0 }
    let numSlots := stFinal.blocks.foldl (fun a b => Nat.max a (b.savedDepth + b.argTys.length)) 0
    return (fnE, rsE, fnAs, stFinal.blocks, stFinal.trees, numSlots)
  let isPub := (← getScope).isPublic
  let (goNm, stepNm, entryNm) ← emitRuntimeDecls id.getId fnAs.length numSlots blocks trees
  liftTermElabM do
    let blkSpecTy := mkApp (mkConst ``BlkSpec) rsExpr
    let tblListE := (blocks.toList.map (mkBlkSpecExpr rsExpr)).foldr
      (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) blkSpecTy x acc)
      (mkApp (mkConst ``List.nil [.zero]) blkSpecTy)
    let tblNm ← addTblDef isPub (baseNm.appendAfter "_table")
      (mkApp (mkConst ``List [.zero]) blkSpecTy) tblListE
    let goSoundNm ← buildGoSound cmd isPub baseNm goNm rsExpr (mkConst tblNm) blocks trees numSlots
    buildRefinesThm isPub baseNm stepNm entryNm goSoundNm fnExpr rsExpr (mkConst tblNm)
      fnAs blocks numSlots
end
end LeanQbe.T.FastInterp.Tier3
