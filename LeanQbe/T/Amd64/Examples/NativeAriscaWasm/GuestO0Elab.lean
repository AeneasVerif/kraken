/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public meta import Lean
public meta import LeanQbe.T.MainFlat
public meta import LeanQbe.T.OracleDecoder
public meta import LeanQbe.T.MainCertMeta
public meta import LeanQbe.T.MainCertFlatDecode
public meta import LeanQbe.T.MainCertInlineMeta
public meta import LeanQbe.T.Amd64.Isa
public meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
public meta import LeanQbe.T.MainHints

/-!
# Fast `-O0` / `simplifyGroup` Guest Certificate Elaborator (`NativeAriscaWasm.GuestO0Elab`)

Declarative command elaborators for `NativeAriscaWasm.GuestO0Core.GuestFnCert` with **zero**
`evalExpr` and **zero** `BlockLayout` reduction:
* `guest_o0_cert! certId flatFnExpr (hints := hExpr|live) (ext := extExpr)`:
  verifies a single `TFlatFn` under `OptConfig.o0` + `x64RawIsa` (`legalFlat` + `Rega.lowerFlatFn`).
* `guest_sg_cert! certId flatFnExpr (hints := hExpr|live) (ext := extExpr)`:
  verifies a single `TFlatFn` under `guestCfgSg` + `x64RawIsa`
  (`simplifyGroup` + `Rega.lowerFlatFn`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab

meta section

open Lean Elab Command Meta
open LeanQbe.T LeanQbe.T.OracleDecoder LeanQbe.T.Amd64 LeanQbe.T.Rega InlineMeta
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

private def cfgSgMeta : OptConfig :=
  { enableEarly := false, enableLate := true, dceP := false, dcePRounds := 0,
    ifOpt := false, simplifyGroup := true, peel := false, zeroPeel := false,
    divConst := false, memLoad := false, loadGather := false, assumeBits := false,
    assumeElim := false, deadLoadElim := false, copyWiden := false, addrRange := false,
    gvn := false, licm := false, loopRotate := false, pathCond := false,
    condThread := false, tailDup := false, mergeRets := false }

private def addPrivDef (declNm : Name) (ty val : Lean.Expr) : CoreM Name :=
  withCurrHeartbeats do
    let pnm := Lean.mkPrivateName (← getEnv) declNm
    let decl := Declaration.defnDecl {
      name := pnm, levelParams := [], type := ty, value := val,
      hints := .abbrev, safety := .safe }
    addDecl decl
    modifyEnv (Lean.addNoncomputable · pnm)
    return pnm

private def addPrivEq (declNm : Name) (eqTy lhs rhs : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addKernelEqThm pnm eqTy lhs rhs .zero
  return pnm

private def addPrivThm (declNm : Name) (ty val : Lean.Expr) : CoreM Name := do
  let pnm := Lean.mkPrivateName (← getEnv) declNm
  addCertThm pnm ty val
  return pnm

private def sigEntryToExpr (s : SigEntry) : Lean.Expr :=
  let symTy := Lean.mkConst ``LeanQbe.T.Sym
  let listTy := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty)
  let pairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listTy listTy
  let p := mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listTy listTy
    (listTyToExpr s.2.1) (listTyToExpr s.2.2)
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) symTy pairTy (Lean.toExpr s.1) p

private def extListToExpr (xs : List (SigEntry × Nat)) : Lean.Expr :=
  let tys := mkCertTypes
  let elems := xs.map fun (s, b) =>
    mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
      (sigEntryToExpr s) (mkNatLit b)
  mkExprList .zero tys.sigEntryNatTy elems

private def kitNs : Name := `LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

/-! ## Pure Safe Structural Decoders for Precomputed Oracle Constants -/

private partial def unfoldConstOnce (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.consumeMData
  if let .const nm [] := e then
    if let some ci := (← getEnv).find? nm then
      if let some v := ci.value? then
        return v.consumeMData
  return e

private partial def decNatPure (e : Lean.Expr) : MetaM Nat := do
  let e := e.consumeMData
  if let .lit (.natVal n) := e then return n
  if e.isAppOfArity ``OfNat.ofNat 3 then return ← decNatPure (e.getArg! 1)
  if e.isConstOf ``Nat.zero then return 0
  if e.isAppOfArity ``Nat.succ 1 then return (← decNatPure (e.getArg! 0)) + 1
  throwError "guest_o0_cert!: expected Nat literal, got {e}"

private partial def decStrPure (e : Lean.Expr) : MetaM String := do
  let e := e.consumeMData
  if let .lit (.strVal s) := e then return s
  throwError "guest_o0_cert!: expected String literal, got {e}"

private partial def decListAux {α : Type} (decElem : Lean.Expr → MetaM α)
    (env : Array (List α)) (e : Lean.Expr) : MetaM (List α) := do
  let e ← unfoldConstOnce e
  match e with
  | .bvar k =>
    if h : k < env.size then return env[env.size - 1 - k]
    else throwError "guest_o0_cert!: unbound bvar {k} in List literal"
  | .letE _ _ val body _ =>
    let v ← decListAux decElem env val
    decListAux decElem (env.push v) body
  | .app (.lam _ _ body _) val =>
    let v ← decListAux decElem env val
    decListAux decElem (env.push v) body
  | _ =>
    if e.isAppOfArity ``List.nil 1 then return []
    if e.isAppOfArity ``List.append 3 then
      return (← decListAux decElem env (e.getArg! 1)) ++
        (← decListAux decElem env (e.getArg! 2))
    if e.isAppOfArity ``HAppend.hAppend 6 then
      return (← decListAux decElem env (e.getArg! 4)) ++
        (← decListAux decElem env (e.getArg! 5))
    let mut cur := e
    let mut acc : Array α := #[]
    while true do
      let c ← unfoldConstOnce cur
      if c.isAppOfArity ``List.nil 1 then
        return acc.toList
      else if c.isAppOfArity ``List.cons 3 then
        acc := acc.push (← decElem (c.getArg! 1))
        cur := c.getArg! 2
      else if c.isAppOfArity ``List.append 3 || c.isAppOfArity ``HAppend.hAppend 6 ||
          c.isLet || c.isBVar || (c.isApp && c.appFn!.consumeMData.isLambda) then
        return acc.toList ++ (← decListAux decElem env c)
      else
        throwError "guest_o0_cert!: expected List literal, got {c}"
    return acc.toList

private def decListPure {α : Type} (decElem : Lean.Expr → MetaM α)
    (e : Lean.Expr) : MetaM (List α) :=
  decListAux decElem #[] e

private partial def decArrAux {α : Type} (decElem : Lean.Expr → MetaM α)
    (env : Array (Array α)) (e : Lean.Expr) : MetaM (Array α) := do
  let e ← unfoldConstOnce e
  match e with
  | .bvar k =>
    if h : k < env.size then return env[env.size - 1 - k]
    else throwError "guest_o0_cert!: unbound bvar {k} in Array literal"
  | .letE _ _ val body _ =>
    let v ← decArrAux decElem env val
    decArrAux decElem (env.push v) body
  | .app (.lam _ _ body _) val =>
    let v ← decArrAux decElem env val
    decArrAux decElem (env.push v) body
  | _ =>
    if e.isAppOfArity ``List.toArray 2 || e.isAppOfArity ``Array.mk 2 then
      return (← decListPure decElem (e.getArg! 1)).toArray
    if e.isAppOfArity ``Array.empty 1 || e.isAppOfArity ``Array.mkEmpty 2 ||
        e.isAppOfArity ``Array.emptyWithCapacity 2 then
      return #[]
    if e.isAppOfArity ``Array.push 3 then
      return (← decArrAux decElem env (e.getArg! 1)).push (← decElem (e.getArg! 2))
    if e.isAppOfArity ``Array.append 3 then
      return (← decArrAux decElem env (e.getArg! 1)) ++
        (← decArrAux decElem env (e.getArg! 2))
    if e.isAppOfArity ``HAppend.hAppend 6 then
      return (← decArrAux decElem env (e.getArg! 4)) ++
        (← decArrAux decElem env (e.getArg! 5))
    throwError "guest_o0_cert!: expected Array literal, got {e}"

private def decArrPure {α : Type} (decElem : Lean.Expr → MetaM α)
    (e : Lean.Expr) : MetaM (Array α) :=
  decArrAux decElem #[] e

private def decReg64 (e : Lean.Expr) : MetaM Reg64 := do
  match e.consumeMData with
  | .const ``Reg64.rax _ => return .rax | .const ``Reg64.rbx _ => return .rbx
  | .const ``Reg64.rcx _ => return .rcx | .const ``Reg64.rdx _ => return .rdx
  | .const ``Reg64.rsi _ => return .rsi | .const ``Reg64.rdi _ => return .rdi
  | .const ``Reg64.rsp _ => return .rsp | .const ``Reg64.rbp _ => return .rbp
  | .const ``Reg64.r8 _ => return .r8   | .const ``Reg64.r9 _ => return .r9
  | .const ``Reg64.r10 _ => return .r10 | .const ``Reg64.r11 _ => return .r11
  | .const ``Reg64.r12 _ => return .r12 | .const ``Reg64.r13 _ => return .r13
  | .const ``Reg64.r14 _ => return .r14 | .const ``Reg64.r15 _ => return .r15
  | other => throwError "guest_o0_cert!: expected Reg64 literal, got {other}"

private def decRegMm (e : Lean.Expr) : MetaM RegMm := do
  match e.consumeMData with
  | .const ``RegMm.mm0 _ => return .mm0   | .const ``RegMm.mm1 _ => return .mm1
  | .const ``RegMm.mm2 _ => return .mm2   | .const ``RegMm.mm3 _ => return .mm3
  | .const ``RegMm.mm4 _ => return .mm4   | .const ``RegMm.mm5 _ => return .mm5
  | .const ``RegMm.mm6 _ => return .mm6   | .const ``RegMm.mm7 _ => return .mm7
  | .const ``RegMm.mm8 _ => return .mm8   | .const ``RegMm.mm9 _ => return .mm9
  | .const ``RegMm.mm10 _ => return .mm10 | .const ``RegMm.mm11 _ => return .mm11
  | .const ``RegMm.mm12 _ => return .mm12 | .const ``RegMm.mm13 _ => return .mm13
  | .const ``RegMm.mm14 _ => return .mm14 | .const ``RegMm.mm15 _ => return .mm15
  | .const ``RegMm.mm16 _ => return .mm16 | .const ``RegMm.mm17 _ => return .mm17
  | .const ``RegMm.mm18 _ => return .mm18 | .const ``RegMm.mm19 _ => return .mm19
  | .const ``RegMm.mm20 _ => return .mm20 | .const ``RegMm.mm21 _ => return .mm21
  | .const ``RegMm.mm22 _ => return .mm22 | .const ``RegMm.mm23 _ => return .mm23
  | .const ``RegMm.mm24 _ => return .mm24 | .const ``RegMm.mm25 _ => return .mm25
  | .const ``RegMm.mm26 _ => return .mm26 | .const ``RegMm.mm27 _ => return .mm27
  | .const ``RegMm.mm28 _ => return .mm28 | .const ``RegMm.mm29 _ => return .mm29
  | .const ``RegMm.mm30 _ => return .mm30 | .const ``RegMm.mm31 _ => return .mm31
  | other => throwError "guest_o0_cert!: expected RegMm literal, got {other}"

private def decCondCode (e : Lean.Expr) : MetaM CondCode := do
  match e.consumeMData with
  | .const ``CondCode.o _ => return .o   | .const ``CondCode.no _ => return .no
  | .const ``CondCode.c _ => return .c   | .const ``CondCode.nc _ => return .nc
  | .const ``CondCode.z _ => return .z   | .const ``CondCode.nz _ => return .nz
  | .const ``CondCode.be _ => return .be | .const ``CondCode.a _ => return .a
  | .const ``CondCode.s _ => return .s   | .const ``CondCode.ns _ => return .ns
  | .const ``CondCode.p _ => return .p   | .const ``CondCode.np _ => return .np
  | .const ``CondCode.l _ => return .l   | .const ``CondCode.ge _ => return .ge
  | .const ``CondCode.le _ => return .le | .const ``CondCode.g _ => return .g
  | other => throwError "guest_o0_cert!: expected CondCode literal, got {other}"

private def decSlotWidth (e : Lean.Expr) : MetaM SlotWidth := do
  match e.consumeMData with
  | .const ``LeanQbe.T.SlotWidth.w64 _ => return .w64
  | .const ``LeanQbe.T.SlotWidth.w128 _ => return .w128
  | .const ``LeanQbe.T.SlotWidth.w256 _ => return .w256
  | .const ``LeanQbe.T.SlotWidth.w512 _ => return .w512
  | other => throwError "guest_o0_cert!: expected SlotWidth literal, got {other}"

private def decLoc (e : Lean.Expr) : MetaM (Loc Reg64 RegMm CondCode) := do
  let e := e.consumeMData
  if e.isAppOfArity ``LeanQbe.T.Loc.gpr 4 then
    return .gpr (← decReg64 (e.getArg! 3))
  if e.isAppOfArity ``LeanQbe.T.Loc.vec 4 then
    return .vec (← decRegMm (e.getArg! 3))
  if e.isAppOfArity ``LeanQbe.T.Loc.flag 4 then
    return .flag (← decCondCode (e.getArg! 3))
  if e.isAppOfArity ``LeanQbe.T.Loc.slot 5 then
    return .slot (← decNatPure (e.getArg! 3)) (← decSlotWidth (e.getArg! 4))
  throwError "guest_o0_cert!: expected Loc literal, got {e}"

private partial def decTyPure (e : Lean.Expr) : MetaM Ty := do
  let e ← unfoldConstOnce e
  if e.isConstOf ``LeanQbe.T.Ty.bool then return .bool
  if e.isAppOfArity ``LeanQbe.T.Ty.bits 1 then return .bits (← decNatPure (e.getArg! 0))
  if e.isAppOfArity ``LeanQbe.T.Ty.float 1 then
    match (e.getArg! 0).consumeMData with
    | .const ``LeanQbe.T.Fmt.h _ => return .float .h
    | .const ``LeanQbe.T.Fmt.s _ => return .float .s
    | .const ``LeanQbe.T.Fmt.d _ => return .float .d
    | .const ``LeanQbe.T.Fmt.q _ => return .float .q
    | f => throwError "guest_o0_cert!: expected Fmt, got {f}"
  if e.isAppOfArity ``LeanQbe.T.Ty.pair 2 then
    return .pair (← decTyPure (e.getArg! 0)) (← decTyPure (e.getArg! 1))
  throwError "guest_o0_cert!: expected Ty literal, got {e}"

private def decExtEntry (e : Lean.Expr) : MetaM (SigEntry × Nat) := do
  let e := e.consumeMData
  if !e.isAppOfArity ``Prod.mk 4 then
    throwError "guest_o0_cert!: expected (SigEntry × Nat), got {e}"
  let sigE := (e.getArg! 2).consumeMData
  let bnd ← decNatPure (e.getArg! 3)
  if !sigE.isAppOfArity ``Prod.mk 4 then
    throwError "guest_o0_cert!: expected SigEntry, got {sigE}"
  let nm ← decStrPure (sigE.getArg! 2)
  let arE := (sigE.getArg! 3).consumeMData
  if !arE.isAppOfArity ``Prod.mk 4 then
    throwError "guest_o0_cert!: expected (List Ty × List Ty), got {arE}"
  let as ← decListPure decTyPure (arE.getArg! 2)
  let rs ← decListPure decTyPure (arE.getArg! 3)
  return ((nm, as, rs), bnd)

private def decOracleHintsPure (hE : Lean.Expr) : MetaM x64Isa.Hints := do
  let body ← unfoldConstOnce hE
  let (fnE, args) := (body.getAppFn.consumeMData, body.getAppArgs)
  let callE ←
    if fnE.isConstOf ``LeanQbe.T.OracleDecoder.decHints then
      pure body
    else if let .const decNm [] := fnE then
      let some ci := (← getEnv).find? decNm
        | throwError "guest_o0_cert!: unknown decoder {decNm}"
      let some v := ci.value?
        | throwError "guest_o0_cert!: opaque decoder {decNm}"
      pure (v.beta args).consumeMData
    else
      throwError "guest_o0_cert!: expected `_decH #[...]` hint expression, got {body}"
  if !callE.isAppOfArity ``LeanQbe.T.OracleDecoder.decHints 8 then
    throwError "guest_o0_cert!: expected `decHints` app, got {callE}"
  let regs ← decArrPure decReg64 (callE.getArg! 3)
  let vregs ← decArrPure decRegMm (callE.getArg! 4)
  let conds ← decArrPure decCondCode (callE.getArg! 5)
  let locs ← decArrPure decLoc (callE.getArg! 6)
  let chunks ← decArrPure decStrPure (callE.getArg! 7)
  return decHints regs vregs conds locs chunks

/-! ## Pure `ToExpr` Encoders for Staged `Rega.lowerFlatFn` State (`<= 220`-node Chunks) -/

private def pTy (a b : Lean.Expr) : Lean.Expr :=
  mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) a b

private def pMk (a b x y : Lean.Expr) : Lean.Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) a b x y

private def optToE {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) : Option α → Lean.Expr
  | none => mkApp (Lean.mkConst ``Option.none [.zero]) ty
  | some x => mkApp2 (Lean.mkConst ``Option.some [.zero]) ty (f x)

private def listToE {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) (xs : List α) : Lean.Expr :=
  mkExprList .zero ty (xs.map f)

private def trieToE {α : Type} (ty : Lean.Expr) (f : α → Lean.Expr) : Trie α → Lean.Expr
  | .empty => mkApp (Lean.mkConst ``LeanQbe.T.Trie.empty) ty
  | .node v e o =>
    mkApp4 (Lean.mkConst ``LeanQbe.T.Trie.node) ty (optToE ty f v)
      (trieToE ty f e) (trieToE ty f o)

private def regLocToE : RegLoc Reg64 RegMm CondCode → Lean.Expr
  | .gpr r => mkApp4 (Lean.mkConst ``RegLoc.gpr)
      (Lean.mkConst ``Reg64) (Lean.mkConst ``RegMm) (Lean.mkConst ``CondCode) (Lean.toExpr r)
  | .gprZ r => mkApp4 (Lean.mkConst ``RegLoc.gprZ)
      (Lean.mkConst ``Reg64) (Lean.mkConst ``RegMm) (Lean.mkConst ``CondCode) (Lean.toExpr r)
  | .vec v => mkApp4 (Lean.mkConst ``RegLoc.vec)
      (Lean.mkConst ``Reg64) (Lean.mkConst ``RegMm) (Lean.mkConst ``CondCode) (Lean.toExpr v)
  | .flag cc => mkApp4 (Lean.mkConst ``RegLoc.flag)
      (Lean.mkConst ``Reg64) (Lean.mkConst ``RegMm) (Lean.mkConst ``CondCode) (Lean.toExpr cc)

private def slotEntryToE : SlotEntry → Lean.Expr
  | .gpr sas =>
    mkApp (Lean.mkConst ``SlotEntry.gpr)
      (listToE (Lean.mkConst ``SymArg) Lean.toExpr sas)
  | .gprZ sas =>
    let elemTy := pTy (Lean.mkConst ``SymArg) (Lean.mkConst ``Bool)
    mkApp (Lean.mkConst ``SlotEntry.gprZ)
      (listToE elemTy (fun p => pMk (Lean.mkConst ``SymArg) (Lean.mkConst ``Bool)
        (Lean.toExpr p.1) (Lean.toExpr p.2)) sas)
  | .vec w sas =>
    mkApp2 (Lean.mkConst ``SlotEntry.vec) (Lean.toExpr w)
      (listToE (Lean.mkConst ``SymArg) Lean.toExpr sas)

private def rmwOpToE : RmwOp → Lean.Expr
  | .add => Lean.mkConst ``RmwOp.add | .sub => Lean.mkConst ``RmwOp.sub
  | .and => Lean.mkConst ``RmwOp.and | .or => Lean.mkConst ``RmwOp.or
  | .xor => Lean.mkConst ``RmwOp.xor

private def aluShiftToE : AluShift → Lean.Expr
  | .lsl => Lean.mkConst ``AluShift.lsl
  | .lsr => Lean.mkConst ``AluShift.lsr
  | .asr => Lean.mkConst ``AluShift.asr

private def defFactToE : DefFact → Lean.Expr
  | .addImm64 b d => mkApp2 (Lean.mkConst ``DefFact.addImm64) (mkNatLit b) (Lean.toExpr d)
  | .scaleOff i s d =>
    mkApp3 (Lean.mkConst ``DefFact.scaleOff) (mkNatLit i) (mkNatLit s) (Lean.toExpr d)
  | .addrSum b i s d =>
    mkApp4 (Lean.mkConst ``DefFact.addrSum) (mkNatLit b) (mkNatLit i) (mkNatLit s) (Lean.toExpr d)
  | .imm64 c => mkApp (Lean.mkConst ``DefFact.imm64) (Lean.toExpr c)
  | .andVarVar w x y =>
    mkApp3 (Lean.mkConst ``DefFact.andVarVar) (mkNatLit w) (mkNatLit x) (mkNatLit y)
  | .andVarImm w x c =>
    mkApp3 (Lean.mkConst ``DefFact.andVarImm) (mkNatLit w) (mkNatLit x) (Lean.toExpr c)
  | .binVarVar w op x y =>
    mkApp4 (Lean.mkConst ``DefFact.binVarVar) (mkNatLit w) (rmwOpToE op) (mkNatLit x) (mkNatLit y)
  | .binVarImm w op x c =>
    mkApp4 (Lean.mkConst ``DefFact.binVarImm) (mkNatLit w) (rmwOpToE op) (mkNatLit x)
      (Lean.toExpr c)
  | .sextVar m n x =>
    mkApp3 (Lean.mkConst ``DefFact.sextVar) (mkNatLit m) (mkNatLit n) (mkNatLit x)
  | .zextVar m n x =>
    mkApp3 (Lean.mkConst ``DefFact.zextVar) (mkNatLit m) (mkNatLit n) (mkNatLit x)
  | .truncVar m n x =>
    mkApp3 (Lean.mkConst ``DefFact.truncVar) (mkNatLit m) (mkNatLit n) (mkNatLit x)
  | .cmpZeroVar co w x =>
    mkApp3 (Lean.mkConst ``DefFact.cmpZeroVar) (cmpOpToExpr co) (mkNatLit w) (mkNatLit x)
  | .testBitVar neg w x c =>
    mkApp4 (Lean.mkConst ``DefFact.testBitVar) (Lean.toExpr neg) (mkNatLit w) (mkNatLit x)
      (Lean.toExpr c)
  | .shlVarImm w x sh =>
    mkApp3 (Lean.mkConst ``DefFact.shlVarImm) (mkNatLit w) (mkNatLit x) (mkNatLit sh)
  | .shiftVarImm w sk x k =>
    mkApp4 (Lean.mkConst ``DefFact.shiftVarImm) (mkNatLit w) (aluShiftToE sk) (mkNatLit x)
      (mkNatLit k)
  | .negVar w x => mkApp2 (Lean.mkConst ``DefFact.negVar) (mkNatLit w) (mkNatLit x)
  | .mulVarVar w x y =>
    mkApp3 (Lean.mkConst ``DefFact.mulVarVar) (mkNatLit w) (mkNatLit x) (mkNatLit y)
  | .mulVarImm w x c =>
    mkApp3 (Lean.mkConst ``DefFact.mulVarImm) (mkNatLit w) (mkNatLit x) (Lean.toExpr c)
  | .ofBoolVar w b => mkApp2 (Lean.mkConst ``DefFact.ofBoolVar) (mkNatLit w) (mkNatLit b)
  | .vecConst w c =>
    mkApp2 (Lean.mkConst ``DefFact.vecConst) (Lean.toExpr w) (Lean.toExpr c)
  | .fcmpF64 o av? ai bv? bi =>
    let natTy := Lean.mkConst ``Nat
    mkApp5 (Lean.mkConst ``DefFact.fcmpF64) (fcmpOpToExpr o)
      (optToE natTy mkNatLit av?) (Lean.toExpr ai)
      (optToE natTy mkNatLit bv?) (Lean.toExpr bi)

private def flagFactToE : FlagFact → Lean.Expr
  | .cmp w l r eqNe =>
    mkApp4 (Lean.mkConst ``FlagFact.cmp) (mkNatLit w) (Lean.toExpr l) (Lean.toExpr r)
      (Lean.toExpr eqNe)

private def scrAddrToE : ScrAddr Reg64 → Lean.Expr
  | .idxShift z b i sc =>
    mkApp5 (Lean.mkConst ``ScrAddr.idxShift) (Lean.mkConst ``Reg64) (Lean.toExpr z)
      (Lean.toExpr b) (Lean.toExpr i) (Lean.toExpr sc)
  | .baseDisp b d =>
    mkApp3 (Lean.mkConst ``ScrAddr.baseDisp) (Lean.mkConst ``Reg64) (Lean.toExpr b) (Lean.toExpr d)

private def symStateToE (st : SymState x64RawIsa) : Lean.Expr :=
  let rawIsaC := Lean.mkConst (kitNs ++ `x64RawIsa)
  let reg64Ty := Lean.mkConst ``Reg64
  let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
  let natTy := Lean.mkConst ``Nat
  let regLocTy := mkApp3 (Lean.mkConst ``RegLoc) reg64Ty (Lean.mkConst ``RegMm)
    (Lean.mkConst ``CondCode)
  let regEntryTy := pTy (Lean.mkConst ``SymArg) regLocTy
  let regsE := listToE regEntryTy
    (fun p => pMk (Lean.mkConst ``SymArg) regLocTy (Lean.toExpr p.1) (regLocToE p.2)) st.regs
  let slotsE := trieToE (Lean.mkConst ``SlotEntry) slotEntryToE st.slots
  let defsE := trieToE (Lean.mkConst ``DefFact) defFactToE st.defs
  let vwE := trieToE (Lean.mkConst ``SlotWidth) Lean.toExpr st.vecWidths
  let argI64Ty := mkApp2 (Lean.mkConst ``Arg) (Lean.mkConst ``VNat) (tyToExpr i64)
  let memDefTy := pTy (Lean.mkConst ``Ty) argI64Ty
  let memDefsE := trieToE memDefTy
    (fun p => pMk (Lean.mkConst ``Ty) argI64Ty (tyToExpr p.1) (argKToExpr i64 p.2)) st.memDefs
  let z32E := listToE reg64Ty Lean.toExpr st.zeroExt32
  let flagsE := optToE (Lean.mkConst ``FlagFact) flagFactToE st.flags
  let scrConstTy := pTy reg64Ty bv64Ty
  let scrConstsE := listToE scrConstTy
    (fun p => pMk reg64Ty bv64Ty (Lean.toExpr p.1) (Lean.toExpr p.2)) st.scrConsts
  let scrAddrTy := mkApp (Lean.mkConst ``ScrAddr) reg64Ty
  let scrAddrE := optToE scrAddrTy scrAddrToE st.scrAddr
  let subZTy := pTy natTy bv64Ty
  let subZE := trieToE subZTy
    (fun p => pMk natTy bv64Ty (mkNatLit p.1) (Lean.toExpr p.2)) st.subZext
  mkAppN (Lean.mkConst ``SymState.mk)
    #[rawIsaC, regsE, slotsE, defsE, vwE, memDefsE, z32E, flagsE, scrConstsE, scrAddrE, subZE]

/-! ## Chunked `TFlat` Sharing + `lowerFlatFn` Proof Builder (`<= 220` nodes / kernel `addDecl`) -/

private def chunkThresh : Nat := 220
private def prefixCap : Nat := 150

private def countSeqPrefix {rs : List Ty} : Nat → TFlat rs → Nat
  | 0, _ => 0
  | n + 1, .let_ _ k => 1 + countSeqPrefix n k
  | n + 1, .load _ _ k => 1 + countSeqPrefix n k
  | n + 1, .store _ _ k => 1 + countSeqPrefix n k
  | n + 1, .call _ _ _ k => 1 + countSeqPrefix n k
  | _ + 1, _ => 0

private def dropSeqPrefix {rs : List Ty} : Nat → TFlat rs → TFlat rs
  | 0, tf => tf
  | n + 1, .let_ _ k => dropSeqPrefix n k
  | n + 1, .load _ _ k => dropSeqPrefix n k
  | n + 1, .store _ _ k => dropSeqPrefix n k
  | n + 1, .call _ _ _ k _ => dropSeqPrefix n k
  | _ + 1, tf => tf

private def tflatPrefixToExpr (rs : List Ty) (restE : Lean.Expr) : Nat → TFlat rs → Lean.Expr
  | 0, _ => restE
  | n + 1, .let_ (ts := ts) op k =>
    mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.let_) (listTyToExpr rs) (listTyToExpr ts)
      (opKToExpr op) (tflatPrefixToExpr rs restE n k)
  | n + 1, .load t a k =>
    mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.load) (listTyToExpr rs) (tyToExpr t)
      (argKToExpr i64 a) (tflatPrefixToExpr rs restE n k)
  | n + 1, .store (t := t) v a k =>
    mkApp5 (Lean.mkConst ``LeanQbe.T.TFlat.store) (listTyToExpr rs) (tyToExpr t)
      (argKToExpr t v) (argKToExpr i64 a) (tflatPrefixToExpr rs restE n k)
  | n + 1, .call f (as := as) bs (hint := hint) args k =>
    mkAppN (Lean.mkConst ``LeanQbe.T.TFlat.call)
      #[listTyToExpr rs, Lean.toExpr f, listTyToExpr as, listTyToExpr bs,
        tupArgKToExpr as args, tflatPrefixToExpr rs restE n k, inlineHintToExpr hint]
  | _ + 1, tf => tflatToExpr rs tf

private def tblocksSizeLocal {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, .nil => 0
  | _, .cons b bs => tflatSize b + tblocksSizeLocal bs

mutual
private inductive ExprPlan (rs : List Ty) where
  | leaf (tf : TFlat rs) (tfC : Lean.Expr)
  | prefix (tf : TFlat rs) (tfC : Lean.Expr) (n : Nat) (rest : ExprPlan rs)
  | group (tf : TFlat rs) (tfC : Lean.Expr) (sig : List (List Ty))
      (bodies : TBlocks rs sig) (bsPlan : BlocksPlan rs sig) (k : TFlat rs) (kPlan : ExprPlan rs)
  | jnzVar (tf : TFlat rs) (tfC : Lean.Expr) (cx : Nat)
      (t : TFlat rs) (tPlan : ExprPlan rs) (e : TFlat rs) (ePlan : ExprPlan rs)
  | jnzImm (tf : TFlat rs) (tfC : Lean.Expr) (b : Bool)
      (t : TFlat rs) (tPlan : ExprPlan rs) (e : TFlat rs) (ePlan : ExprPlan rs)

private inductive BlocksPlan (rs : List Ty) : List (List Ty) → Type where
  | leaf {sig : List (List Ty)} (bs : TBlocks rs sig) (bsC : Lean.Expr) : BlocksPlan rs sig
  | cons {ts : List Ty} {sig : List (List Ty)} (bs : TBlocks rs (ts :: sig)) (bsC : Lean.Expr)
      (b : TFlat rs) (bPlan : ExprPlan rs) (rest : TBlocks rs sig) (restPlan : BlocksPlan rs sig) :
      BlocksPlan rs (ts :: sig)
end

private def ExprPlan.exprC {rs : List Ty} : ExprPlan rs → Lean.Expr
  | .leaf _ c | .prefix _ c _ _ | .group _ c _ _ _ _ _
  | .jnzVar _ c _ _ _ _ _ | .jnzImm _ c _ _ _ _ _ => c

private def BlocksPlan.exprC {rs : List Ty} {sig : List (List Ty)} :
    BlocksPlan rs sig → Lean.Expr
  | .leaf _ c | .cons _ c _ _ _ _ => c

private abbrev ChunkM := StateT Nat CoreM

private def nextTag (pfx : Name) (tag : String) : ChunkM Name := do
  let idx ← get
  set (idx + 1)
  return pfx ++ Name.mkSimple s!"{tag}_{idx}"

mutual
private partial def buildExprPlan (pfx : Name) (rs : List Ty) (tMidTy : Lean.Expr)
    (tf : TFlat rs) : ChunkM (ExprPlan rs) := do
  if tflatSize tf <= chunkThresh then
    let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tf") tMidTy (tflatToExpr rs tf))
    return .leaf tf c
  match tf with
  | .let_ _ _ | .load _ _ _ | .store _ _ _ | .call _ _ _ _ =>
    let n := countSeqPrefix prefixCap tf
    let rest := dropSeqPrefix n tf
    let rPlan ← buildExprPlan pfx rs tMidTy rest
    let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tf") tMidTy
      (tflatPrefixToExpr rs rPlan.exprC n tf))
    return .prefix tf c n rPlan
  | .group (sig := sig) bodies k =>
    let kPlan ← buildExprPlan pfx rs tMidTy k
    let bsPlan ← buildBlocksPlan pfx rs tMidTy bodies
    let e := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.group) (listTyToExpr rs)
      (listListTyToExpr sig) bsPlan.exprC kPlan.exprC
    let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tf") tMidTy e)
    return .group tf c sig bodies bsPlan k kPlan
  | .jnz (.var cx) t e =>
    let ePlan ← buildExprPlan pfx rs tMidTy e
    let tPlan ← buildExprPlan pfx rs tMidTy t
    let expr := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.jnz) (listTyToExpr rs)
      (argKToExpr .bool (.var cx)) tPlan.exprC ePlan.exprC
    let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tf") tMidTy expr)
    return .jnzVar tf c cx t tPlan e ePlan
  | .jnz (.imm b) t e =>
    let tPlan ← buildExprPlan pfx rs tMidTy t
    let ePlan ← buildExprPlan pfx rs tMidTy e
    let expr := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlat.jnz) (listTyToExpr rs)
      (argKToExpr .bool (.imm b)) tPlan.exprC ePlan.exprC
    let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tf") tMidTy expr)
    return .jnzImm tf c b t tPlan e ePlan
  | _ =>
    let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tf") tMidTy (tflatToExpr rs tf))
    return .leaf tf c

private partial def buildBlocksPlan (pfx : Name) (rs : List Ty) (tMidTy : Lean.Expr) :
    {sig : List (List Ty)} → TBlocks rs sig → ChunkM (BlocksPlan rs sig)
  | [], .nil => do
    let bsTy := mkApp2 (Lean.mkConst ``LeanQbe.T.TBlocks) (listTyToExpr rs) (listListTyToExpr [])
    let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tb") bsTy (tblocksToExpr rs .nil))
    return .leaf .nil c
  | ts :: sig', .cons b rest => do
    let bs : TBlocks rs (ts :: sig') := .cons b rest
    let bsTy := mkApp2 (Lean.mkConst ``LeanQbe.T.TBlocks) (listTyToExpr rs)
      (listListTyToExpr (ts :: sig'))
    if tblocksSizeLocal bs <= chunkThresh then
      let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tb") bsTy (tblocksToExpr rs bs))
      return .leaf bs c
    let bPlan ← buildExprPlan pfx rs tMidTy b
    let rPlan ← buildBlocksPlan pfx rs tMidTy rest
    let e := mkApp5 (Lean.mkConst ``LeanQbe.T.TBlocks.cons) (listTyToExpr rs)
      (listTyToExpr ts) (listListTyToExpr sig') bPlan.exprC rPlan.exprC
    let c := Lean.mkConst (← addPrivDef (← nextTag pfx "tb") bsTy e)
    return .cons bs c b bPlan rest rPlan
end

private structure LowerEnv where
  pfx : Name
  rs : List Ty
  rsE : Lean.Expr
  fn : Sym
  fnE : Lean.Expr
  h : x64RawIsa.Hints
  hC : Lean.Expr
  ext : Rega.Ext
  extC : Lean.Expr
  rawIsaC : Lean.Expr
  listDirTy : Lean.Expr
  resTy : Lean.Expr
  symStTy : Lean.Expr

private def mkResOk (env : LowerEnv) (cE : Lean.Expr) (nv nl ip : Nat) : Lean.Expr :=
  let natTy := Lean.mkConst ``Nat
  let p3Ty := pTy natTy natTy
  let p2Ty := pTy natTy p3Ty
  let tupTy := pTy env.listDirTy p2Ty
  let p3 := pMk natTy natTy (mkNatLit nl) (mkNatLit ip)
  let p2 := pMk natTy p3Ty (mkNatLit nv) p3
  let tup := pMk env.listDirTy p2Ty cE p2
  mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) tupTy tup

private def mkAppendDir (c1 c2 : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.append [.zero]) (Lean.mkConst ``_root_.Directive) c1 c2

private def mkConsDir (d cs : Lean.Expr) : Lean.Expr :=
  mkApp3 (Lean.mkConst ``List.cons [.zero]) (Lean.mkConst ``_root_.Directive) d cs

private structure LowerOut where
  code : List _root_.Directive
  codeE : Lean.Expr
  nv : Nat
  nl : Nat
  ip : Nat
  pfNm : Name

mutual
private partial def proveExpr (env : LowerEnv) (plan : ExprPlan env.rs)
    (vd : Nat) (ve : Trie Nat) (veE : Lean.Expr) (le : List Nat) (leE : Lean.Expr)
    (nv nl ip : Nat) (st : SymState x64RawIsa) (stE : Lean.Expr)
    (ft : Option Nat) (ftE : Lean.Expr)
    (fwd : Trie Nat) (fwdE : Lean.Expr) (fwdTgts : Trie Bool) (fwdTgtsE : Lean.Expr) :
    ChunkM LowerOut := do
  let natTy := Lean.mkConst ``Nat
  let boolTy := Lean.mkConst ``Bool
  let optNatTy := mkApp (Lean.mkConst ``Option [.zero]) natTy
  let trieNatTy := mkApp (Lean.mkConst ``LeanQbe.T.Trie) natTy
  let trieBoolTy := mkApp (Lean.mkConst ``LeanQbe.T.Trie) boolTy
  let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
  let nilTblE := mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.CallTable)
  let mkAppExpr (tfC vdE veE' leE' nvE nlE ipE stE' ftE' fwdE' tgtsE' : Lean.Expr) :=
    mkAppN (Lean.mkConst ``lowerFlatExpr)
      #[env.rawIsaC, env.hC, env.extC, env.fnE, env.rsE, tfC,
        vdE, veE', leE', nvE, nlE, ipE, stE', ftE', fwdE', tgtsE',
        nilTblE, Lean.mkConst ``Bool.false, mkNatLit 0]
  match plan with
  | .leaf tf tfC =>
    let .ok (c, nv1, nl1, ip1) :=
        lowerFlatExpr x64RawIsa env.h env.ext env.fn tf vd ve le nv nl ip st ft fwd fwdTgts
      | throwError "guest_o0_cert!: chunk leaf lowerFlatExpr failed"
    let cC := Lean.mkConst (← addPrivDef (← nextTag env.pfx "c") env.listDirTy (Lean.toExpr c))
    let lhs := mkAppExpr tfC (mkNatLit vd) veE leE (mkNatLit nv) (mkNatLit nl) (mkNatLit ip)
      stE ftE fwdE fwdTgtsE
    let rhs := mkResOk env cC nv1 nl1 ip1
    let pf ← withCurrHeartbeats <| addPrivEq (← nextTag env.pfx "hl") env.resTy lhs rhs
    return { code := c, codeE := cC, nv := nv1, nl := nl1, ip := ip1, pfNm := pf }
  | .prefix tf tfC n restPlan =>
    let .ok (cp, _, vd1, ve1, nv1, ip1, st1) :=
        lowerFlatPrefix x64RawIsa env.h env.ext env.fn n tf vd ve le nv nl ip st
      | throwError "guest_o0_cert!: chunk lowerFlatPrefix failed"
    let cpC := Lean.mkConst (← addPrivDef (← nextTag env.pfx "cp") env.listDirTy (Lean.toExpr cp))
    let ve1C := Lean.mkConst
      (← addPrivDef (← nextTag env.pfx "ve") trieNatTy (trieToE natTy mkNatLit ve1))
    let st1C := Lean.mkConst
      (← addPrivDef (← nextTag env.pfx "st") env.symStTy (symStateToE st1))
    let tMidTy := mkApp (Lean.mkConst ``LeanQbe.T.TFlat) env.rsE
    let p6Ty := pTy natTy env.symStTy
    let p5Ty := pTy natTy p6Ty
    let p4Ty := pTy trieNatTy p5Ty
    let p3Ty := pTy natTy p4Ty
    let p2Ty := pTy tMidTy p3Ty
    let p1Ty := pTy env.listDirTy p2Ty
    let prefExcTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) p1Ty
    let prefRhs := mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) p1Ty
      (pMk env.listDirTy p2Ty cpC
        (pMk tMidTy p3Ty restPlan.exprC
          (pMk natTy p4Ty (mkNatLit vd1)
            (pMk trieNatTy p5Ty ve1C
              (pMk natTy p6Ty (mkNatLit nv1)
                (pMk natTy env.symStTy (mkNatLit ip1) st1C))))))
    let prefLhs := mkAppN (Lean.mkConst (kitNs ++ `lowerFlatPrefix))
      #[env.rawIsaC, env.hC, env.extC, env.fnE, env.rsE, mkNatLit n, tfC,
        mkNatLit vd, veE, leE, mkNatLit nv, mkNatLit nl, mkNatLit ip, stE]
    let hPref ← withCurrHeartbeats <| addPrivEq (← nextTag env.pfx "hp") prefExcTy prefLhs prefRhs
    let rOut ← proveExpr env restPlan vd1 ve1 ve1C le leE nv1 nl ip1 st1 st1C ft ftE
      fwd fwdE fwdTgts fwdTgtsE
    let codeE := mkAppendDir cpC rOut.codeE
    let pfVal := mkAppN (Lean.mkConst (kitNs ++ `lowerFlatExpr_of_prefix))
      #[env.rawIsaC, env.hC, env.extC, env.fnE, env.rsE, mkNatLit n, tfC, restPlan.exprC,
        mkNatLit vd, mkNatLit vd1, veE, ve1C, leE, mkNatLit nv, mkNatLit nv1, mkNatLit nl,
        mkNatLit ip, mkNatLit ip1, stE, st1C, ftE, fwdE, fwdTgtsE,
        cpC, rOut.codeE, mkNatLit rOut.nv, mkNatLit rOut.nl, mkNatLit rOut.ip,
        Lean.mkConst hPref, Lean.mkConst rOut.pfNm]
    let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) env.resTy
      (mkAppExpr tfC (mkNatLit vd) veE leE (mkNatLit nv) (mkNatLit nl) (mkNatLit ip)
        stE ftE fwdE fwdTgtsE)
      (mkResOk env codeE rOut.nv rOut.nl rOut.ip)
    let pf ← addPrivThm (← nextTag env.pfx "hpr") fullTy pfVal
    return ⟨cp ++ rOut.code, codeE, rOut.nv, rOut.nl, rOut.ip, pf⟩
  | .group _ tfC sig bodies bsPlan k kPlan =>
    let le' := pushLLevels sig nl le
    let le'C := Lean.mkConst (← addPrivDef (← nextTag env.pfx "le") listNatTy
      (listToE natTy mkNatLit le'))
    let (fwd', tgts') :=
      findGroupFwdsFlat x64RawIsa env.h st vd ve le' bodies k nv nl ip fwd fwdTgts
    let fwd'C := Lean.mkConst
      (← addPrivDef (← nextTag env.pfx "fw") trieNatTy (trieToE natTy mkNatLit fwd'))
    let tgts'C := Lean.mkConst
      (← addPrivDef (← nextTag env.pfx "ft") trieBoolTy (trieToE boolTy Lean.toExpr tgts'))
    let fwPairTy := pTy trieNatTy trieBoolTy
    let sigE := listListTyToExpr sig
    let lePushE := mkApp3 (Lean.mkConst ``pushLLevels) sigE (mkNatLit nl) leE
    let hFw ← addPrivEq (← nextTag env.pfx "hfw") fwPairTy
      (mkAppN (Lean.mkConst ``findGroupFwdsFlat)
        #[env.rsE, env.rawIsaC, env.hC, stE, mkNatLit vd, veE, lePushE, sigE,
          bsPlan.exprC, kPlan.exprC, mkNatLit nv, mkNatLit nl, mkNatLit ip, fwdE, fwdTgtsE])
      (pMk trieNatTy trieBoolTy fwd'C tgts'C)
    let ftK := firstNonFwdFlat fwd' bodies nl ft
    let ftKE := optToE natTy mkNatLit ftK
    let kOut ← proveExpr env kPlan vd ve veE le' le'C nv (nl + sig.length) ip st stE
      ftK ftKE fwd' fwd'C tgts' tgts'C
    let defsC := Lean.mkConst (← addPrivDef (← nextTag env.pfx "df")
      (mkApp (Lean.mkConst ``LeanQbe.T.Trie) (Lean.mkConst ``DefFact))
      (trieToE (Lean.mkConst ``DefFact) defFactToE st.defs))
    let vwC := Lean.mkConst (← addPrivDef (← nextTag env.pfx "vw")
      (mkApp (Lean.mkConst ``LeanQbe.T.Trie) (Lean.mkConst ``SlotWidth))
      (trieToE (Lean.mkConst ``SlotWidth) Lean.toExpr st.vecWidths))
    let bsOut ← proveBlocks env bsPlan nl vd ve veE le' le'C kOut.nv kOut.nl kOut.ip
      st.defs defsC st.vecWidths vwC ft ftE fwd' fwd'C tgts' tgts'C
    let codeE := mkAppendDir kOut.codeE bsOut.codeE
    let pfVal := mkAppN (Lean.mkConst (kitNs ++ `lowerFlatExpr_of_group))
      #[env.rawIsaC, env.hC, env.extC, env.fnE, env.rsE, sigE, bsPlan.exprC, kPlan.exprC,
        mkNatLit vd, veE, leE, mkNatLit nv, mkNatLit nl, mkNatLit ip, stE, ftE,
        fwdE, fwd'C, fwdTgtsE, tgts'C, kOut.codeE, bsOut.codeE,
        mkNatLit kOut.nv, mkNatLit kOut.nl, mkNatLit kOut.ip,
        mkNatLit bsOut.nv, mkNatLit bsOut.nl, mkNatLit bsOut.ip,
        Lean.mkConst hFw, Lean.mkConst kOut.pfNm, Lean.mkConst bsOut.pfNm]
    let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) env.resTy
      (mkAppExpr tfC (mkNatLit vd) veE leE (mkNatLit nv) (mkNatLit nl) (mkNatLit ip)
        stE ftE fwdE fwdTgtsE)
      (mkResOk env codeE bsOut.nv bsOut.nl bsOut.ip)
    let pf ← addPrivThm (← nextTag env.pfx "hgr") fullTy pfVal
    return ⟨kOut.code ++ bsOut.code, codeE, bsOut.nv, bsOut.nl, bsOut.ip, pf⟩
  | .jnzVar _ tfC cx t tPlan e ePlan =>
    let some (mc, inv, tgt?, br, stBr) :=
        jnzVarHeader env.h env.fn vd ve le nv nl ip st cx t e ft fwd
      | throwError "guest_o0_cert!: chunk jnzVarHeader failed"
    let mcC := Lean.mkConst (← addPrivDef (← nextTag env.pfx "mc") env.listDirTy (Lean.toExpr mc))
    let brC := Lean.mkConst (← addPrivDef (← nextTag env.pfx "br") env.listDirTy (Lean.toExpr br))
    let stBrC := Lean.mkConst
      (← addPrivDef (← nextTag env.pfx "sb") env.symStTy (symStateToE stBr))
    let tgtE := optToE natTy mkNatLit tgt?
    let p4Ty := pTy env.listDirTy env.symStTy
    let p3Ty := pTy optNatTy p4Ty
    let p2Ty := pTy boolTy p3Ty
    let p1Ty := pTy env.listDirTy p2Ty
    let hdrTy := mkApp (Lean.mkConst ``Option [.zero]) p1Ty
    let hdrRhs := mkApp2 (Lean.mkConst ``Option.some [.zero]) p1Ty
      (pMk env.listDirTy p2Ty mcC
        (pMk boolTy p3Ty (Lean.toExpr inv)
          (pMk optNatTy p4Ty tgtE (pMk env.listDirTy env.symStTy brC stBrC))))
    let hHdr ← addPrivEq (← nextTag env.pfx "hhdr") hdrTy
      (mkAppN (Lean.mkConst (kitNs ++ `jnzVarHeader))
        #[env.rsE, env.hC, env.fnE, mkNatLit vd, veE, leE, mkNatLit nv, mkNatLit nl,
          mkNatLit ip, stE, mkNatLit cx, tPlan.exprC, ePlan.exprC, ftE, fwdE])
      hdrRhs
    let ftT := match tgt? with | some j => some (tgtLab fwd j) | none => ft
    let ftF := match tgt? with | some _ => ft | none => none
    let ftEArm := if inv then ftT else ftF
    let ftTArm := if inv then ftF else ftT
    let eOut ← proveExpr env ePlan vd ve veE le leE nv (nl + 1) (ip + 1) stBr stBrC
      ftEArm (optToE natTy mkNatLit ftEArm) fwd fwdE fwdTgts fwdTgtsE
    let tOut ← proveExpr env tPlan vd ve veE le leE eOut.nv eOut.nl eOut.ip stBr stBrC
      ftTArm (optToE natTy mkNatLit ftTArm) fwd fwdE fwdTgts fwdTgtsE
    let .ok (cfin, _, _, _) :=
        (if inv then
          finishJnzBranchFlat x64RawIsa env.fn le nl tgt? e br tOut.code eOut.code
            tOut.nv tOut.nl tOut.ip
        else
          finishJnzBranchFlat x64RawIsa env.fn le nl tgt? t br eOut.code tOut.code
            tOut.nv tOut.nl tOut.ip)
      | throwError "guest_o0_cert!: chunk finishJnzBranchFlat failed"
    let cfinC := Lean.mkConst
      (← addPrivDef (← nextTag env.pfx "jf") env.listDirTy (Lean.toExpr cfin))
    let finLhs := if inv then
        mkAppN (Lean.mkConst ``finishJnzBranchFlat)
          #[env.rsE, env.rawIsaC, env.fnE, leE, mkNatLit nl, tgtE, ePlan.exprC, brC,
            tOut.codeE, eOut.codeE, mkNatLit tOut.nv, mkNatLit tOut.nl, mkNatLit tOut.ip]
      else
        mkAppN (Lean.mkConst ``finishJnzBranchFlat)
          #[env.rsE, env.rawIsaC, env.fnE, leE, mkNatLit nl, tgtE, tPlan.exprC, brC,
            eOut.codeE, tOut.codeE, mkNatLit tOut.nv, mkNatLit tOut.nl, mkNatLit tOut.ip]
    let hFin ← addPrivEq (← nextTag env.pfx "hjf") env.resTy finLhs
      (mkResOk env cfinC tOut.nv tOut.nl tOut.ip)
    let codeE := mkAppendDir mcC cfinC
    let pfVal := mkAppN (Lean.mkConst (kitNs ++ `lowerFlatExpr_of_jnz_var))
      #[env.rsE, env.hC, env.extC, env.fnE, mkNatLit cx, tPlan.exprC, ePlan.exprC,
        mkNatLit vd, veE, leE, mkNatLit nv, mkNatLit nl, mkNatLit ip, stE, stBrC, ftE,
        fwdE, fwdTgtsE, mcC, brC, eOut.codeE, tOut.codeE, cfinC, Lean.toExpr inv, tgtE,
        mkNatLit eOut.nv, mkNatLit eOut.nl, mkNatLit eOut.ip,
        mkNatLit tOut.nv, mkNatLit tOut.nl, mkNatLit tOut.ip,
        Lean.mkConst hHdr, Lean.mkConst eOut.pfNm, Lean.mkConst tOut.pfNm, Lean.mkConst hFin]
    let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) env.resTy
      (mkAppExpr tfC (mkNatLit vd) veE leE (mkNatLit nv) (mkNatLit nl) (mkNatLit ip)
        stE ftE fwdE fwdTgtsE)
      (mkResOk env codeE tOut.nv tOut.nl tOut.ip)
    let pf ← addPrivThm (← nextTag env.pfx "hjv") fullTy pfVal
    return ⟨mc ++ cfin, codeE, tOut.nv, tOut.nl, tOut.ip, pf⟩
  | .jnzImm _ tfC b _ tPlan _ ePlan =>
    let some (mc, st1) := stepPre x64RawIsa env.h ip st
      | throwError "guest_o0_cert!: chunk jnzImm stepPre failed"
    let mcC := Lean.mkConst (← addPrivDef (← nextTag env.pfx "mc") env.listDirTy (Lean.toExpr mc))
    let st1C := Lean.mkConst
      (← addPrivDef (← nextTag env.pfx "s1") env.symStTy (symStateToE st1))
    let prePairTy := pTy env.listDirTy env.symStTy
    let preOptTy := mkApp (Lean.mkConst ``Option [.zero]) prePairTy
    let hPre ← addPrivEq (← nextTag env.pfx "hpre") preOptTy
      (mkApp4 (Lean.mkConst ``stepPre) env.rawIsaC env.hC (mkNatLit ip) stE)
      (mkApp2 (Lean.mkConst ``Option.some [.zero]) prePairTy
        (pMk env.listDirTy env.symStTy mcC st1C))
    let chosenPlan := if b then tPlan else ePlan
    let bOut ← proveExpr env chosenPlan vd ve veE le leE nv nl (ip + 1) st1 st1C ft ftE
      fwd fwdE fwdTgts fwdTgtsE
    let codeE := mkAppendDir mcC bOut.codeE
    let pfVal := mkAppN (Lean.mkConst (kitNs ++ `lowerFlatExpr_of_jnz_imm))
      #[env.rawIsaC, env.hC, env.extC, env.fnE, env.rsE, Lean.toExpr b,
        tPlan.exprC, ePlan.exprC, mkNatLit vd, veE, leE, mkNatLit nv, mkNatLit nl, mkNatLit ip,
        stE, st1C, ftE, fwdE, fwdTgtsE, mcC, bOut.codeE,
        mkNatLit bOut.nv, mkNatLit bOut.nl, mkNatLit bOut.ip,
        Lean.mkConst hPre, Lean.mkConst bOut.pfNm]
    let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) env.resTy
      (mkAppExpr tfC (mkNatLit vd) veE leE (mkNatLit nv) (mkNatLit nl) (mkNatLit ip)
        stE ftE fwdE fwdTgtsE)
      (mkResOk env codeE bOut.nv bOut.nl bOut.ip)
    let pf ← addPrivThm (← nextTag env.pfx "hji") fullTy pfVal
    return ⟨mc ++ bOut.code, codeE, bOut.nv, bOut.nl, bOut.ip, pf⟩

private partial def proveBlocks (env : LowerEnv) {sig : List (List Ty)}
    (plan : BlocksPlan env.rs sig) (lid vd : Nat) (ve : Trie Nat) (veE : Lean.Expr)
    (le : List Nat) (leE : Lean.Expr) (nv nl ip : Nat)
    (defs : Trie DefFact) (defsE : Lean.Expr) (vw : Trie SlotWidth) (vwE : Lean.Expr)
    (ft : Option Nat) (ftE : Lean.Expr)
    (fwd : Trie Nat) (fwdE : Lean.Expr) (fwdTgts : Trie Bool) (fwdTgtsE : Lean.Expr) :
    ChunkM LowerOut := do
  let natTy := Lean.mkConst ``Nat
  let boolTy := Lean.mkConst ``Bool
  let trieNatTy := mkApp (Lean.mkConst ``LeanQbe.T.Trie) natTy
  let sigE := listListTyToExpr sig
  let nilTblE := mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.CallTable)
  let mkAppBlks (bsC : Lean.Expr) :=
    mkAppN (Lean.mkConst ``lowerFlatBlocks)
      #[env.rawIsaC, env.hC, env.extC, env.fnE, env.rsE, sigE, bsC,
        mkNatLit lid, mkNatLit vd, veE, leE, mkNatLit nv, mkNatLit nl, mkNatLit ip,
        defsE, vwE, ftE, fwdE, fwdTgtsE, nilTblE, Lean.mkConst ``Bool.false, mkNatLit 0]
  match sig, plan with
  | _, .leaf bs bsC =>
    let .ok (c, nv1, nl1, ip1) :=
        lowerFlatBlocks x64RawIsa env.h env.ext env.fn bs lid vd ve le nv nl ip
          defs vw ft fwd fwdTgts
      | throwError "guest_o0_cert!: chunk leaf lowerFlatBlocks failed"
    let cC := Lean.mkConst (← addPrivDef (← nextTag env.pfx "cb") env.listDirTy (Lean.toExpr c))
    let pf ← withCurrHeartbeats <| addPrivEq (← nextTag env.pfx "hbl") env.resTy
      (mkAppBlks bsC) (mkResOk env cC nv1 nl1 ip1)
    return { code := c, codeE := cC, nv := nv1, nl := nl1, ip := ip1, pfNm := pf }
  | ts :: sig', .cons _ bsC _ bPlan rest restPlan =>
    let tsE := listTyToExpr ts
    let sig'E := listListTyToExpr sig'
    match fwd.find? lid with
    | some _ =>
      let hFwd ← addPrivEq (← nextTag env.pfx "hbf") boolTy
        (mkAppN (Lean.mkConst (kitNs ++ `blockFwdOk))
          #[env.rsE, env.rawIsaC, env.hC, defsE, vwE, fwdE, mkNatLit lid, mkNatLit vd,
            veE, leE, mkNatLit nv, mkNatLit ip, tsE, bPlan.exprC])
        (Lean.mkConst ``Bool.true)
      let rOut ← proveBlocks env restPlan (lid + 1) vd ve veE le leE (nv + ts.length) nl (ip + 1)
        defs defsE vw vwE ft ftE fwd fwdE fwdTgts fwdTgtsE
      let pfVal := mkAppN (Lean.mkConst (kitNs ++ `lowerFlatBlocks_of_cons_fwd))
        #[env.rawIsaC, env.hC, env.extC, env.fnE, env.rsE, tsE, sig'E,
          bPlan.exprC, restPlan.exprC, mkNatLit lid, mkNatLit vd, veE, leE,
          mkNatLit nv, mkNatLit nl, mkNatLit ip, defsE, vwE, ftE, fwdE, fwdTgtsE,
          rOut.codeE, mkNatLit rOut.nv, mkNatLit rOut.nl, mkNatLit rOut.ip,
          Lean.mkConst hFwd, Lean.mkConst rOut.pfNm]
      let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) env.resTy (mkAppBlks bsC)
        (mkResOk env rOut.codeE rOut.nv rOut.nl rOut.ip)
      let pf ← addPrivThm (← nextTag env.pfx "hbcf") fullTy pfVal
      return { rOut with pfNm := pf }
    | none =>
      let some initSt := blockInitState x64RawIsa env.h defs vw fwd lid nv ts
        | throwError "guest_o0_cert!: chunk blockInitState failed"
      let initStC := Lean.mkConst
        (← addPrivDef (← nextTag env.pfx "bs") env.symStTy (symStateToE initSt))
      let optStTy := mkApp (Lean.mkConst ``Option [.zero]) env.symStTy
      let hInit ← addPrivEq (← nextTag env.pfx "hbi") optStTy
        (mkAppN (Lean.mkConst (kitNs ++ `blockInitState))
          #[env.rawIsaC, env.hC, defsE, vwE, fwdE, mkNatLit lid, mkNatLit nv, tsE])
        (mkApp2 (Lean.mkConst ``Option.some [.zero]) env.symStTy initStC)
      let ve' := insertVLevels ts.length vd nv ve
      let ve'C := Lean.mkConst
        (← addPrivDef (← nextTag env.pfx "ve") trieNatTy (trieToE natTy mkNatLit ve'))
      let ftB := firstNonFwdFlat fwd rest (lid + 1) ft
      let bOut ← proveExpr env bPlan (vd + ts.length) ve' ve'C le leE (nv + ts.length) nl ip
        initSt initStC ftB (optToE natTy mkNatLit ftB) fwd fwdE fwdTgts fwdTgtsE
      let rOut ← proveBlocks env restPlan (lid + 1) vd ve veE le leE bOut.nv bOut.nl bOut.ip
        defs defsE vw vwE ft ftE fwd fwdE fwdTgts fwdTgtsE
      let lblDir := x64RawIsa.frame.label (lname env.fn lid)
      let lblDirE := mkApp4 (Lean.mkConst ``FrameIsa.label)
        (Lean.mkConst ``Reg64) (Lean.mkConst ``_root_.Directive)
        (mkApp (Lean.mkConst ``Isa.frame) env.rawIsaC)
        (mkApp2 (Lean.mkConst ``lname) env.fnE (mkNatLit lid))
      let codeE := mkAppendDir (mkConsDir lblDirE bOut.codeE) rOut.codeE
      let pfVal := mkAppN (Lean.mkConst (kitNs ++ `lowerFlatBlocks_of_cons_body))
        #[env.rawIsaC, env.hC, env.extC, env.fnE, env.rsE, tsE, sig'E,
          bPlan.exprC, restPlan.exprC, mkNatLit lid, mkNatLit vd, veE, leE,
          mkNatLit nv, mkNatLit nl, mkNatLit ip, defsE, vwE, ftE, fwdE, fwdTgtsE,
          initStC, bOut.codeE, rOut.codeE,
          mkNatLit bOut.nv, mkNatLit bOut.nl, mkNatLit bOut.ip,
          mkNatLit rOut.nv, mkNatLit rOut.nl, mkNatLit rOut.ip,
          Lean.mkConst hInit, Lean.mkConst bOut.pfNm, Lean.mkConst rOut.pfNm]
      let fullTy := mkApp3 (Lean.mkConst ``Eq [.one]) env.resTy (mkAppBlks bsC)
        (mkResOk env codeE rOut.nv rOut.nl rOut.ip)
      let pf ← addPrivThm (← nextTag env.pfx "hbcb") fullTy pfVal
      return ⟨(lblDir :: bOut.code) ++ rOut.code, codeE, rOut.nv, rOut.nl, rOut.ip, pf⟩
end

private def proveLowerFlatFnChunked (auxNs : Name) (mf : TFlatFn)
    (h : x64RawIsa.Hints) (ext : Rega.Ext)
    (rawIsaC hC extC mfC codeC : Lean.Expr) (plan : ExprPlan mf.rs) : CoreM Name := do
  let natTy := Lean.mkConst ``Nat
  let boolTy := Lean.mkConst ``Bool
  let dirTy := Lean.mkConst ``_root_.Directive
  let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
  let p3Ty := pTy natTy natTy
  let p2Ty := pTy natTy p3Ty
  let tupTy := pTy listDirTy p2Ty
  let resTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) tupTy
  let symStTy := mkApp (Lean.mkConst ``SymState) rawIsaC
  let excCodeTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) listDirTy
  let some st0 := fnInitState x64RawIsa h mf
    | throwError "{mf.name}: chunk fnInitState failed"
  let st0C := Lean.mkConst (← addPrivDef (auxNs ++ `s_st0) symStTy (symStateToE st0))
  let optStTy := mkApp (Lean.mkConst ``Option [.zero]) symStTy
  let hInit ← addPrivEq (auxNs ++ `h_finit) optStTy
    (mkApp3 (Lean.mkConst (kitNs ++ `fnInitState)) rawIsaC hC mfC)
    (mkApp2 (Lean.mkConst ``Option.some [.zero]) symStTy st0C)
  let trieNatTy := mkApp (Lean.mkConst ``LeanQbe.T.Trie) natTy
  let ve0 := insertVLevels mf.as.length 0 0 .empty
  let ve0C := Lean.mkConst (← addPrivDef (auxNs ++ `s_ve0) trieNatTy (trieToE natTy mkNatLit ve0))
  let le0E := mkApp (Lean.mkConst ``List.nil [.zero]) natTy
  let ft0E := mkApp (Lean.mkConst ``Option.none [.zero]) natTy
  let fwd0E := mkApp (Lean.mkConst ``LeanQbe.T.Trie.empty) natTy
  let tgts0E := mkApp (Lean.mkConst ``LeanQbe.T.Trie.empty) boolTy
  let env : LowerEnv := {
    pfx := auxNs, rs := mf.rs, rsE := listTyToExpr mf.rs,
    fn := mf.name, fnE := Lean.toExpr mf.name,
    h, hC, ext, extC, rawIsaC, listDirTy, resTy, symStTy
  }
  let (bOut, _) ← (proveExpr env plan mf.as.length ve0 ve0C [] le0E mf.as.length 0 0
    st0 st0C none ft0E .empty fwd0E .empty tgts0E).run 0
  let lblDirE := mkApp4 (Lean.mkConst ``FrameIsa.label)
    (Lean.mkConst ``Reg64) (Lean.mkConst ``_root_.Directive)
    (mkApp (Lean.mkConst ``Isa.frame) rawIsaC) (Lean.toExpr mf.name)
  let nilTblE := mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``LeanQbe.T.CallTable)
  let proE := mkApp4 (Lean.mkConst ``fnPrologueSave) rawIsaC hC extC nilTblE
  let hYmm ← addPrivEq (auxNs ++ `h_ymm) boolTy
    (mkApp5 (Lean.mkConst ``flatFnUsesYmm) (Lean.mkConst ``Reg64) (Lean.mkConst ``RegMm)
      (Lean.mkConst ``CondCode) hC mfC)
    (Lean.mkConst ``Bool.false)
  let hCodeEq ← withCurrHeartbeats <| addPrivEq (auxNs ++ `h_ceq) listDirTy
    (mkConsDir lblDirE (mkAppendDir proE bOut.codeE)) codeC
  let pfVal := mkAppN (Lean.mkConst (kitNs ++ `lowerFlatFn_of_body))
    #[rawIsaC, hC, extC, mfC, st0C, bOut.codeE, codeC,
      mkNatLit bOut.nv, mkNatLit bOut.nl, mkNatLit bOut.ip,
      Lean.mkConst hInit, Lean.mkConst hYmm, Lean.mkConst bOut.pfNm, Lean.mkConst hCodeEq]
  let okCodeE :=
    mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) listDirTy codeC
  let lowTy := mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy
    (mkApp4 (Lean.mkConst ``LeanQbe.T.Rega.lowerFlatFn) rawIsaC hC extC mfC) okCodeE
  addPrivThm (auxNs ++ `h_low) lowTy pfVal

private def isLiveHintsTerm (t : Term) : Bool :=
  t.raw.isIdent && t.raw.getId.eraseMacroScopes == `live

private def elabGuestFnCert (useSg : Bool) (certId : Ident) (flatTerm hintsTerm extTerm : Term) :
    CommandElabM Unit :=
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
  let ns ← getCurrNamespace
  let certNm := ns ++ certId.getId
  let auxNs := certNm
  let liveHints := isLiveHintsTerm hintsTerm
  let (flatFnE, f, hOpt, extIn) ← liftTermElabM do
    let flatFnE ← Term.elabTerm flatTerm (some (Lean.mkConst ``LeanQbe.T.TFlatFn))
    Term.synthesizeSyntheticMVarsNoPostponing
    let flatFnE ← instantiateMVars flatFnE
    let fnTy := Lean.mkConst ``LeanQbe.T.Fn
    let oneFnList := mkApp3 (Lean.mkConst ``List.cons [.one]) fnTy
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.toFn) flatFnE)
      (mkApp (Lean.mkConst ``List.nil [.one]) fnTy)
    let some ([f], _, _) ← decodeFlatSliceExpr oneFnList
      | throwError "guest_o0_cert!: failed to decode TFlatFn {flatFnE}"
    let hOpt ←
      if liveHints then
        pure none
      else
        let hTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) (Lean.mkConst ``x64Isa)
        let hE ← Term.elabTerm hintsTerm (some hTy)
        Term.synthesizeSyntheticMVarsNoPostponing
        pure (some (← decOracleHintsPure (← instantiateMVars hE)))
    let tys := mkCertTypes
    let extE ← Term.elabTerm extTerm (some tys.listExtTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let extIn ← decListPure decExtEntry (← instantiateMVars extE)
    return (flatFnE, f, hOpt, extIn)
  if !f.wfCheck then throwError "{f.name}: flat wfCheck failed"
  if !f.supportsSource x64LegalTarget then throwError "{f.name}: supportsSource failed"
  let as' := x64LegalTarget.legalSig f.as
  let rs' := x64LegalTarget.legalSig f.rs
  let m0 := legalFlat x64LegalTarget (as := f.as) f.body
  let (sgMids?, mFinal) :=
    if useSg then
      let m1a := OptFlatValue.canonFlat as' (OptFlatValue.foldFlat as' m0)
      let m1 := OptFlatValue.copyFlat as' m1a
      let m2 := OptFlatValue.foldFlat as' m1
      let m3 := simplifyGroupFastFlat as' m2
      let m4 := OptFlatValue.foldFlat as' m3
      let m5 := OptFlatValue.foldFlat as' m4
      let m6 := lateTailCleanFlatWithCfg cfgSgMeta none as' m5
      (some (m1a, m1, m2, m3, m4, m5, m6), m6)
    else
      (none, m0)
  let mf : TFlatFn := ⟨f.name, as', rs', mFinal⟩
  let ext := TFlat.ext mf.body
  let rawIsa : Isa := { x64Isa with postPair? := none }
  let (hRaw, code) : Hints Reg64 RegMm CondCode × List _root_.Directive ←
    match hOpt with
    | some h =>
      let hRaw : Hints Reg64 RegMm CondCode := h
      match Rega.lowerFlatFn rawIsa hRaw ext mf with
      | .ok c => pure (hRaw, c)
      | .error e => throwError "{f.name}: lowerFlatFn failed: {e}"
    | none =>
      let h0 : Hints Reg64 RegMm CondCode := spillHintsFn rawIsa mf.toFn
      match Rega.lowerFlatFn rawIsa h0 ext mf with
      | .ok c => pure (h0, c)
      | .error e0 =>
        let h1 : Hints Reg64 RegMm CondCode :=
          Spill.hints rawIsa mf.toFn (cfg := Spill.Cfg.legacy)
        match Rega.lowerFlatFn rawIsa h1 ext mf with
        | .ok c => pure (h1, c)
        | .error e1 => throwError "{f.name}: lowerFlatFn failed (live: {e0}; legacy: {e1})"
  let some bnd := checkAndBoundExt rawIsa 8 [] 0 extIn hRaw ext
    | throwError "{f.name}: checkAndBoundExt failed"
  if bnd > 30720 then throwError "{f.name}: bound {bnd} > 30720"
  let sig : SigEntry := (f.name, as', rs')
  let hX64 : x64Isa.Hints := hRaw
  let hListE := Lean.toExpr [hX64]
  if !hListE.isAppOfArity ``List.cons 3 then
    throwError "guest_o0_cert!: expected singleton hints list"
  let hLit := hListE.getArg! 1
  let codeLit := Lean.toExpr code
  liftCoreM do
    let tys := mkCertTypes
    let boolTy := Lean.mkConst ``Bool
    let natTy := tys.natTy
    let flatTy := Lean.mkConst ``LeanQbe.T.TFlatFn
    let extTy := Lean.mkConst ``LeanQbe.T.Rega.Ext
    let dirTy := Lean.mkConst ``_root_.Directive
    let listDirTy := mkApp (Lean.mkConst ``List [.zero]) dirTy
    let excCodeTy := mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) listDirTy
    let rawIsaC := Lean.mkConst (kitNs ++ `x64RawIsa)
    let ltC := Lean.mkConst ``x64LegalTarget
    let cfgC := if useSg then Lean.mkConst (kitNs ++ `guestCfgSg)
      else Lean.mkConst ``LeanQbe.T.OptConfig.o0
    let hintTy := mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) rawIsaC
    let tMidTy := mkApp (Lean.mkConst ``LeanQbe.T.TFlat) (listTyToExpr rs')
    let f0C := flatFnE
    let asE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.as) f0C
    let rsE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) f0C
    let bodyE := mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) f0C
    let lAsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltC asE
    let lRsE := mkApp2 (Lean.mkConst ``LeanQbe.T.LegalTarget.legalSig) ltC rsE
    let hC := Lean.mkConst (← addPrivDef (auxNs ++ `s_h) hintTy hLit)
    let extInNm := auxNs ++ `extIn
    addCertDef extInNm tys.listExtTy (extListToExpr extIn) false
    let extInC := Lean.mkConst extInNm
    let codeNm := auxNs ++ `code
    addCertDef codeNm listDirTy codeLit false
    let codeC := Lean.mkConst codeNm
    let sigC := sigEntryToExpr sig
    let hWf ← addPrivEq (auxNs ++ `h_wf) boolTy
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.wfCheck) f0C) (Lean.mkConst ``Bool.true)
    let hSupp ← addPrivEq (auxNs ++ `h_supp) boolTy
      (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlatFn.supportsSource) ltC
        (mkApp2 (Lean.mkConst ``LeanQbe.T.earlyOptFlatWith) cfgC f0C))
      (Lean.mkConst ``Bool.true)
    let hSig ← addPrivEq (auxNs ++ `h_sig) tys.sigTy sigC
      (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.symTy
        (mkApp2 (Lean.mkConst ``Prod [.zero, .zero])
          (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty))
          (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty)))
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C)
        (mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty))
          (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty)) lAsE lRsE))
    let extMapE := mkApp4 (Lean.mkConst ``List.map [.zero, .zero]) tys.sigEntryNatTy tys.symTy
      (Lean.mkLambda `p .default tys.sigEntryNatTy
        (mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) tys.symTy
          (mkApp2 (Lean.mkConst ``Prod [.zero, .zero])
            (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty))
            (mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``LeanQbe.T.Ty)))
          (mkApp3 (Lean.mkConst ``Prod.fst [.zero, .zero]) tys.sigTy natTy (Lean.mkBVar 0))))
      extInC
    let hExtNd ← addPrivEq (auxNs ++ `h_extNd) boolTy
      (mkApp (Lean.mkConst ``LeanQbe.T.stringsNodup) extMapE) (Lean.mkConst ``Bool.true)
    let extLit := mkApp4 (Lean.mkConst ``LeanQbe.T.Rega.Ext.mk)
      (listSigToExpr ext.callees) (listSymToExpr ext.exits)
      (Lean.toExpr ext.hasStackAlloc) (Lean.toExpr ext.hasCallInd)
    let extC := Lean.mkConst (← addPrivDef (auxNs ++ `s_ext) extTy extLit)
    let okCodeE :=
      mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) listDirTy codeC
    let (hPairPf, mFinalC, hExtNm) ← match sgMids? with
      | none =>
        let (m0C, plan?) ←
          if tflatSize m0 > 260 then
            let (pl, _) ← (buildExprPlan (auxNs ++ `pl) rs' tMidTy m0).run 0
            pure (pl.exprC, some pl)
          else
            let c := Lean.mkConst (← addPrivDef (auxNs ++ `s_m0) tMidTy (tflatToExpr rs' m0))
            pure (c, none)
        let hM0 ← addPrivEq (auxNs ++ `h_m0) tMidTy
          (mkApp4 (Lean.mkConst ``LeanQbe.T.legalFlat) ltC asE rsE bodyE) m0C
        let hExt ← addPrivEq (auxNs ++ `h_ext) extTy
          (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext) lRsE m0C) extC
        let mfE := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
          (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C) lAsE lRsE m0C
        let mfC := Lean.mkConst (← addPrivDef (auxNs ++ `s_mf) flatTy mfE)
        let hLow ← match plan? with
          | some pl =>
            proveLowerFlatFnChunked auxNs mf hRaw ext rawIsaC hC extC mfC codeC pl
          | none =>
            withCurrHeartbeats <| addPrivEq (auxNs ++ `h_low) excCodeTy
              (mkApp4 (Lean.mkConst ``LeanQbe.T.Rega.lowerFlatFn) rawIsaC hC extC mfC) okCodeE
        let pf := mkAppN (Lean.mkConst (kitNs ++ `guest_compile_o0_eq))
          #[hC, f0C, m0C, extC, codeC,
            Lean.mkConst hWf, Lean.mkConst hM0, Lean.mkConst hExt, Lean.mkConst hLow]
        pure (pf, m0C, hExt)
      | some (m1a, m1, m2, m3, m4, m5, m6) =>
        let m0C := Lean.mkConst (← addPrivDef (auxNs ++ `s_m0) tMidTy (tflatToExpr rs' m0))
        let hM0 ← addPrivEq (auxNs ++ `h_m0) tMidTy
          (mkApp4 (Lean.mkConst ``LeanQbe.T.legalFlat) ltC asE rsE bodyE) m0C
        let listNatTy := mkApp (Lean.mkConst ``List [.zero]) natTy
        let hCd ← addPrivEq (auxNs ++ `h_cd) listNatTy
          (mkApp4 (Lean.mkConst ``LeanQbe.T.Hints.crossData)
            (Lean.mkConst ``Reg64) (Lean.mkConst ``RegMm) (Lean.mkConst ``CondCode) hC)
          (mkApp (Lean.mkConst ``List.nil [.zero]) natTy)
        let m1aC := Lean.mkConst (← addPrivDef (auxNs ++ `s_m1a) tMidTy (tflatToExpr rs' m1a))
        let hM1a ← withCurrHeartbeats <| addPrivEq (auxNs ++ `h_m1a) tMidTy
          (mkApp3 (Lean.mkConst ``LeanQbe.T.OptFlatValue.canonFlat) lAsE lRsE
            (mkApp3 (Lean.mkConst ``LeanQbe.T.OptFlatValue.foldFlat) lAsE lRsE m0C)) m1aC
        let m1C := Lean.mkConst (← addPrivDef (auxNs ++ `s_m1) tMidTy (tflatToExpr rs' m1))
        let hM1 ← withCurrHeartbeats <| addPrivEq (auxNs ++ `h_m1) tMidTy
          (mkApp3 (Lean.mkConst ``LeanQbe.T.OptFlatValue.copyFlat) lAsE lRsE m1aC) m1C
        let m2C := Lean.mkConst (← addPrivDef (auxNs ++ `s_m2) tMidTy (tflatToExpr rs' m2))
        let hM2 ← withCurrHeartbeats <| addPrivEq (auxNs ++ `h_m2) tMidTy
          (mkApp3 (Lean.mkConst ``LeanQbe.T.OptFlatValue.foldFlat) lAsE lRsE m1C) m2C
        let m3C := Lean.mkConst (← addPrivDef (auxNs ++ `s_m3) tMidTy (tflatToExpr rs' m3))
        let hM3 ← withCurrHeartbeats <| addPrivEq (auxNs ++ `h_m3) tMidTy
          (mkApp3 (Lean.mkConst ``LeanQbe.T.simplifyGroupFastFlat) lAsE lRsE m2C) m3C
        let m4C := Lean.mkConst (← addPrivDef (auxNs ++ `s_m4) tMidTy (tflatToExpr rs' m4))
        let hM4 ← withCurrHeartbeats <| addPrivEq (auxNs ++ `h_m4) tMidTy
          (mkApp3 (Lean.mkConst ``LeanQbe.T.OptFlatValue.foldFlat) lAsE lRsE m3C) m4C
        let m5C := Lean.mkConst (← addPrivDef (auxNs ++ `s_m5) tMidTy (tflatToExpr rs' m5))
        let hM5 ← withCurrHeartbeats <| addPrivEq (auxNs ++ `h_m5) tMidTy
          (mkApp3 (Lean.mkConst ``LeanQbe.T.OptFlatValue.foldFlat) lAsE lRsE m4C) m5C
        let (m6C, plan?) ←
          if tflatSize m6 > 260 then
            let (pl, _) ← (buildExprPlan (auxNs ++ `pl) rs' tMidTy m6).run 0
            pure (pl.exprC, some pl)
          else
            let c := Lean.mkConst (← addPrivDef (auxNs ++ `s_m6) tMidTy (tflatToExpr rs' m6))
            pure (c, none)
        let cpPairTy := mkApp2 (Lean.mkConst ``Prod [.zero, .zero])
          (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan)
          (Lean.mkConst ``LeanQbe.T.CondThreadOpt.CrossPlan)
        let noneP34 := mkApp (Lean.mkConst ``Option.none [.zero]) cpPairTy
        let hM6 ← withCurrHeartbeats <| addPrivEq (auxNs ++ `h_m6) tMidTy
          (mkApp5 (Lean.mkConst ``LeanQbe.T.lateTailCleanFlatWithCfg) cfgC noneP34 lAsE lRsE m5C)
          m6C
        let hExt ← addPrivEq (auxNs ++ `h_ext) extTy
          (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext) lRsE m6C) extC
        let mfE := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
          (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C) lAsE lRsE m6C
        let mfC := Lean.mkConst (← addPrivDef (auxNs ++ `s_mf) flatTy mfE)
        let hLow ← match plan? with
          | some pl =>
            proveLowerFlatFnChunked auxNs mf hRaw ext rawIsaC hC extC mfC codeC pl
          | none =>
            withCurrHeartbeats <| addPrivEq (auxNs ++ `h_low) excCodeTy
              (mkApp4 (Lean.mkConst ``LeanQbe.T.Rega.lowerFlatFn) rawIsaC hC extC mfC) okCodeE
        let pf := mkAppN (Lean.mkConst (kitNs ++ `guest_compile_sg_eq))
          #[hC, f0C, m0C, m1aC, m1C, m2C, m3C, m4C, m5C, m6C, extC, codeC,
            Lean.mkConst hCd, Lean.mkConst hWf, Lean.mkConst hM0, Lean.mkConst hM1a,
            Lean.mkConst hM1, Lean.mkConst hM2, Lean.mkConst hM3, Lean.mkConst hM4,
            Lean.mkConst hM5, Lean.mkConst hM6, Lean.mkConst hExt, Lean.mkConst hLow]
        pure (pf, m6C, hExt)
    let cmProp := mkApp3 (Lean.mkConst ``Eq [.one]) excCodeTy
      (mkApp5 (Lean.mkConst ``LeanQbe.T.compileFlatFnWithCfg) cfgC rawIsaC ltC hC f0C) okCodeE
    let mfLitE := mkApp4 (Lean.mkConst ``LeanQbe.T.TFlatFn.mk)
      (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.name) f0C) lAsE lRsE mFinalC
    let midAppE := mkApp4 (Lean.mkConst ``LeanQbe.T.midStageFlatWithCfg) cfgC ltC
      (mkApp4 (Lean.mkConst ``LeanQbe.T.Hints.crossData)
        (Lean.mkConst ``Reg64) (Lean.mkConst ``RegMm) (Lean.mkConst ``CondCode) hC)
      (mkApp2 (Lean.mkConst ``LeanQbe.T.earlyOptFlatWith) cfgC f0C)
    let midProp := mkApp3 (Lean.mkConst ``Eq [.one]) flatTy midAppE mfLitE
    let hCm ← addPrivThm (auxNs ++ `h_cm) cmProp
      (mkApp3 (Lean.mkConst ``And.left) cmProp midProp hPairPf)
    let hMid ← addPrivThm (auxNs ++ `h_mid) midProp
      (mkApp3 (Lean.mkConst ``And.right) cmProp midProp hPairPf)
    let optNatTy := mkApp (Lean.mkConst ``Option [.zero]) natTy
    let nilSym := mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
    let someBnd := mkApp2 (Lean.mkConst ``Option.some [.zero]) natTy (mkNatLit bnd)
    let hBnd0 ← addPrivEq (auxNs ++ `h_bnd0) optNatTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.checkAndBoundExt)
        #[rawIsaC, mkNatLit 8, nilSym, mkNatLit 0, extInC, hC, extC])
      someBnd
    let extOfMidFn := Lean.mkLambda `x .default flatTy
      (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext)
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) (Lean.mkBVar 0))
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) (Lean.mkBVar 0)))
    let hExtMid := mkApp6 (Lean.mkConst ``congrArg [.one, .one]) flatTy extTy
      midAppE mfLitE extOfMidFn (Lean.mkConst hMid)
    let hExtReal := mkApp6 (Lean.mkConst ``Eq.trans [.one]) extTy
      (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext)
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) midAppE)
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) midAppE))
      (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext) lRsE mFinalC) extC
      hExtMid (Lean.mkConst hExtNm)
    let chkFn := Lean.mkLambda `e .default extTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.checkAndBoundExt)
        #[rawIsaC, mkNatLit 8, nilSym, mkNatLit 0, extInC, hC, Lean.mkBVar 0])
    let hBndPf := mkApp6 (Lean.mkConst ``Eq.trans [.one]) optNatTy
      (mkApp chkFn (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext)
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) midAppE)
        (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) midAppE)))
      (mkApp chkFn extC) someBnd
      (mkApp6 (Lean.mkConst ``congrArg [.one, .one]) extTy optNatTy
        (mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext)
          (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) midAppE)
          (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) midAppE))
        extC chkFn hExtReal)
      (Lean.mkConst hBnd0)
    let bndProp := mkApp3 (Lean.mkConst ``Eq [.one]) optNatTy
      (mkAppN (Lean.mkConst ``LeanQbe.T.checkAndBoundExt)
        #[rawIsaC, mkNatLit 8, nilSym, mkNatLit 0, extInC, hC,
          mkApp2 (Lean.mkConst ``LeanQbe.T.TFlat.ext)
            (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.rs) midAppE)
            (mkApp (Lean.mkConst ``LeanQbe.T.TFlatFn.body) midAppE)])
      someBnd
    let hBnd ← addPrivThm (auxNs ++ `h_bnd) bndProp hBndPf
    let hBndLe ← addPrivThm (auxNs ++ `h_bnd_le)
      (mkApp4 (Lean.mkConst ``LE.le [.zero]) natTy (Lean.mkConst ``instLENat)
        (mkNatLit bnd) (mkNatLit 30720))
      (mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (mkNatLit bnd) (mkNatLit 30720)
        (mkApp2 (Lean.mkConst ``Eq.refl [.one]) boolTy (Lean.mkConst ``Bool.true)))
    let hOkNm := auxNs ++ `h_ok
    let hOkProp := mkApp5 (Lean.mkConst (kitNs ++ `GuestFnCertOk))
      f0C extInC codeC sigC (mkNatLit bnd)
    let hOkVal := mkAppN (Lean.mkConst (kitNs ++ `guestFnCert_ok_intro))
      #[f0C, extInC, codeC, sigC, mkNatLit bnd, cfgC, hC,
        Lean.mkConst hWf, Lean.mkConst hSupp, Lean.mkConst hSig, Lean.mkConst hExtNd,
        Lean.mkConst hCm, Lean.mkConst hBnd, Lean.mkConst hBndLe]
    addCertThm hOkNm hOkProp hOkVal
    let certTy := Lean.mkConst (kitNs ++ `GuestFnCert)
    let certVal := mkAppN (Lean.mkConst (kitNs ++ `GuestFnCert.mk))
      #[f0C, extInC, codeC, sigC, mkNatLit bnd, Lean.mkConst hOkNm]
    addCertDef certNm certTy certVal false

end

syntax (name := guestO0CertCmd)
  "guest_o0_cert! " ident term:max "(" "hints" ":=" term ")" "(" "ext" ":=" term ")" : command

syntax (name := guestSgCertCmd)
  "guest_sg_cert! " ident term:max "(" "hints" ":=" term ")" "(" "ext" ":=" term ")" : command

@[command_elab guestO0CertCmd]
meta def elabGuestO0Cert : Lean.Elab.Command.CommandElab
  | `(guest_o0_cert! $id:ident $f:term (hints := $h:term) (ext := $e:term)) =>
    elabGuestFnCert false id f h e
  | _ => Lean.Elab.throwUnsupportedSyntax

@[command_elab guestSgCertCmd]
meta def elabGuestSgCert : Lean.Elab.Command.CommandElab
  | `(guest_sg_cert! $id:ident $f:term (hints := $h:term) (ext := $e:term)) =>
    elabGuestFnCert true id f h e
  | _ => Lean.Elab.throwUnsupportedSyntax

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Elab
