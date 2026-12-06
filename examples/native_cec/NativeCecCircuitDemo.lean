/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.CecCircuit
public import LeanQbeAttest
public import FastBvMiter
import CecHost
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.Native.CecCircuit
meta import FastBvMiter
meta import CecHost

/-!
# Native x86-64 In-Lean Circuit Equivalence Demo (`NativeCecCircuitDemo`)

Wires `LeanQbe.T.Examples.Native.CecCircuit` directly into `LeanQbe.Attest.runExec` over
`cecProc` (`cecRealX64` via `CecHost`), proving multi-bit `BvExpr` and `ElabNetlist`
combinational circuit equivalences at native verified x86-64 speed (`mechanism = .native .x86_64`,
`loadedImages = 1`):
- `native_bv_equiv`: proves `∀ ρ, c0.evalBv ρ = c1.evalBv ρ` via `cecProveBvEquivOfFast`
- `native_bv_nonequiv`: proves `∃ ρ, c0.evalBv ρ ≠ c1.evalBv ρ` via `cecProveBvNonEquivOfFast`
- `native_elab_equiv`: proves `ElabCombEquiv nl0 nl1` or `evalNetlistOut nl0 = evalNetlistOut nl1`
  via `cecProveElabEquivOfSized`
-/

set_option autoImplicit false

namespace NativeCecCircuitDemo

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist (ElabNetlist evalNetlistOut)
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Native.CecCircuit
open FastBvMiter

/-! ## 1. Helper Theorem & Kernel-Checked `runExec` Bridge -/

public section

theorem evalNetlistOut_eq_of_elabCombEquiv {nl0 nl1 : ElabNetlist}
    (hpi : nl0.piIds.size = nl1.piIds.size) (hpo : nl0.poSigs.size = nl1.poSigs.size)
    (hfl : nl0.flops.size = nl1.flops.size) (heq : ElabCombEquiv nl0 nl1) :
    (fun inp st => Bits.cast hpo (evalNetlistOut nl0 inp st)) =
      (fun inp st => evalNetlistOut nl1 (Bits.cast hpi inp) (Bits.cast hfl st)) := by
  rcases heq with ⟨_, _, h⟩
  funext inp st
  exact h inp st (Bits.cast hfl st)

end

meta section

private def cecWorkCapCircuit : Nat := 4 * cecWorkCapKitten

private def evalByteArrayK (e : Lean.Expr) : MetaM ByteArray := do
  let nExpr := mkApp (mkConst ``SizedBytes.n) (mkApp (mkConst ``SizedBytes.ofList) e)
  match Kernel.whnf (← getEnv) {} nExpr with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "native_elab_equiv: expected Nat literal, got{indentExpr w}"
    return decodeByteArray n
  | .error _ => throwError "native_elab_equiv: kernel reduction failed on{indentExpr e}"

private def natToUInt32Words (n : Nat) : Array UInt32 := Id.run do
  if n == 0 then return #[0]
  let mut cur := n
  let mut out : Array UInt32 := #[]
  while cur > 0 do
    out := out.push (UInt32.ofNat (cur % (2 ^ 32)))
    cur := cur / (2 ^ 32)
  return out

private def parseWorkCap? (stx? : Option Syntax) (defaultCap : Nat) : TacticM Nat := do
  match stx? with
  | some stx =>
    let e ← Elab.Term.elabTerm stx (some (mkConst ``Nat))
    let some n ← (Meta.evalNat e).run
      | throwError "native_cec_circuit: workCap must be a concrete Nat"
    return n
  | none => return defaultCap

private def mkBoolReflEq (checkE : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) checkE (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))

private def mkSbEq (lhs rhs : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``SizedBytes) lhs rhs)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``SizedBytes) lhs)

private def runExecOnBytes (workCap : Nat) (probBA hintsBA : ByteArray) :
    MetaM (ExecResult × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let procE := mkApp (mkConst ``cecProc) (mkNatLit workCap)
  let (res, hPost) ← LeanQbe.Attest.runExec procE #[probBA, hintsBA]
  recordedExecs.modify (·.push (res.mechanism, res.rc))
  let hPostTy := (← inferType hPost).consumeMData
  let_expr NativeProc.post _ insE obsE := hPostTy
    | throwError "native_cec_circuit: unexpected post type{indentExpr hPostTy}"
  let_expr sizedInputs arrE := insE.consumeMData
    | throwError "native_cec_circuit: expected sizedInputs{indentExpr insE}"
  let_expr List.toArray _ listE := arrE.consumeMData
    | throwError "native_cec_circuit: expected array literal{indentExpr arrE}"
  let sb0 := listE.getArg! 1
  let sb1 := (listE.getArg! 2).getArg! 1
  let resOutsE := obsE.consumeMData.getArg! 1
  return (res, sb0, sb1, resOutsE, hPost)

private def evalNatK (e : Lean.Expr) : MetaM Nat := do
  if let some n := e.consumeMData.rawNatLit? then
    return n
  match Kernel.whnf (← getEnv) {} e with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "native_bv: expected Nat literal, got{indentExpr w}"
    return n
  | .error _ => throwError "native_bv: kernel reduction failed on{indentExpr e}"

private inductive BvWorkItem where
  | visit (e : Lean.Expr)
  | cache (key : Lean.Expr)
  | mkNot (key : Lean.Expr)
  | mkBin (key : Lean.Expr) (op : {w : Nat} → BvExpr w → BvExpr w → BvExpr w)
  | mkExtract (key : Lean.Expr) (lo w' : Nat)
  | mkConcat (key : Lean.Expr)

private structure BvDecodeState where
  stack : Array BvWorkItem := #[]
  vals : Array CombCircuit := #[]
  memo : Std.HashMap Lean.Expr CombCircuit := {}

private abbrev BvDecodeM := StateT BvDecodeState MetaM

private def pushVal (key : Lean.Expr) (c : CombCircuit) : BvDecodeM Unit :=
  modify fun st => { st with vals := st.vals.push c, memo := st.memo.insert key c }

private def popVal : BvDecodeM CombCircuit := do
  let st ← get
  let some c := st.vals.back? | throwError "native_bv: empty decode value stack"
  set { st with vals := st.vals.pop }
  return c

private def binOpOfConst? (n : Name) : Option ({w : Nat} → BvExpr w → BvExpr w → BvExpr w) :=
  if n == ``bvAnd then some (@bvAnd)
  else if n == ``bvOr then some (@bvOr)
  else if n == ``bvXor then some (@bvXor)
  else if n == ``bvAddRipple then some (@bvAddRipple)
  else if n == ``bvAdd then some (@bvAdd)
  else if n == ``bvAddCla then some (@bvAddCla)
  else if n == ``bvSub then some (@bvSub)
  else if n == ``bvMul then some (@bvMul)
  else if n == ``bvMulArray then some (@bvMulArray)
  else if n == ``bvShl then some (@bvShl)
  else if n == ``bvShr then some (@bvShr)
  else none

private def decodeBvCombCircuitM (wE cE : Lean.Expr) : MetaM CombCircuit := do
  let init : BvDecodeState := { stack := #[.visit cE] }
  let ((), st) ← StateT.run (go wE) init
  let some c := st.vals.back? | throwError "native_bv: missing decoded CombCircuit"
  return c
where
  go (_wE : Lean.Expr) : BvDecodeM Unit := do
    while !(← get).stack.isEmpty do
      let st ← get
      let some item := st.stack.back? | break
      set { st with stack := st.stack.pop }
      match item with
      | .cache key =>
        let c ← popVal
        pushVal key c
      | .mkNot key =>
        let cx ← popVal
        pushVal key (bvNot (⟨cx, rfl⟩ : BvExpr cx.outs.length)).circuit
      | .mkBin key op =>
        let cy ← popVal
        let cx ← popVal
        if h : cy.outs.length = cx.outs.length then
          pushVal key (op (⟨cx, rfl⟩ : BvExpr cx.outs.length) ⟨cy, h⟩).circuit
        else
          throwError "native_bv: width mismatch in binary op ({cx.outs.length} vs {cy.outs.length})"
      | .mkExtract key lo w' =>
        let cx ← popVal
        pushVal key (bvExtract lo w' (⟨cx, rfl⟩ : BvExpr cx.outs.length)).circuit
      | .mkConcat key =>
        let clo ← popVal
        let chi ← popVal
        pushVal key (bvConcat (⟨chi, rfl⟩ : BvExpr chi.outs.length)
          (⟨clo, rfl⟩ : BvExpr clo.outs.length)).circuit
      | .visit e =>
        let e' := e.consumeMData
        if let some c := (← get).memo[e']? then
          modify fun s => { s with vals := s.vals.push c }
          continue
        match e'.getAppFn.constName?, e'.getAppArgs with
        | some ``bvInput, #[offE, widE] =>
          let off ← liftM (evalNatK offE)
          let wid ← liftM (evalNatK widE)
          pushVal e' (bvInput off wid).circuit
        | some ``bvConst, #[widE, valE] =>
          let wid ← liftM (evalNatK widE)
          let val ← liftM (evalNatK (mkApp2 (mkConst ``BitVec.toNat) widE valE))
          pushVal e' (bvConst (BitVec.ofNat wid val)).circuit
        | some ``bvNot, #[_, x] =>
          modify fun s => { s with stack := s.stack.push (.mkNot e') |>.push (.visit x) }
        | some ``bvExtract, #[_, loE, w'E, x] =>
          let lo ← liftM (evalNatK loE)
          let w' ← liftM (evalNatK w'E)
          modify fun s =>
            { s with stack := s.stack.push (.mkExtract e' lo w') |>.push (.visit x) }
        | some ``bvConcat, #[_, _, hi, lo] =>
          modify fun s =>
            { s with stack := s.stack.push (.mkConcat e') |>.push (.visit lo) |>.push (.visit hi) }
        | some fn, #[_, x, y] =>
          if let some op := binOpOfConst? fn then
            modify fun s =>
              { s with stack := s.stack.push (.mkBin e' op) |>.push (.visit y) |>.push (.visit x) }
          else if let some u ← liftM (Meta.unfoldDefinition? e') then
            modify fun s => { s with stack := s.stack.push (.cache e') |>.push (.visit u) }
          else
            let wArg ← liftM (Meta.inferType e')
            let wArg := (wArg.consumeMData.getAppArgs.getD 0 _wE)
            let c ← liftM (decodeCombCircuitM (mkApp2 (mkConst ``BvExpr.circuit) wArg e'))
            pushVal e' c
        | _, _ =>
          if let some u ← liftM (Meta.unfoldDefinition? e') then
            modify fun s => { s with stack := s.stack.push (.cache e') |>.push (.visit u) }
          else
            let wArg ← liftM (Meta.inferType e')
            let wArg := (wArg.consumeMData.getAppArgs.getD 0 _wE)
            let c ← liftM (decodeCombCircuitM (mkApp2 (mkConst ``BvExpr.circuit) wArg e'))
            pushVal e' c

private def runExecBv (workCap : Nat) (wE c0E c1E : Lean.Expr) (hintsBA : ByteArray) :
    MetaM (ExecResult × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let c0 ← decodeBvCombCircuitM wE c0E
  let c1 ← decodeBvCombCircuitM wE c1E
  unless checkCombCircuitPairWf c0 c1 && c0.nodes.length < 4096 && c1.nodes.length < 4096 do
    throwError "native_bv: checkBvPairFastWf failed"
  let probBA := (fastCombMiterSized c0 c1).toByteArray
  let (res, sb0, sb1, resOutsE, hPost) ← runExecOnBytes workCap probBA hintsBA
  let checkE := mkApp3 (mkConst ``checkBvPairFastWf) wE c0E c1E
  let heq := mkSbEq sb0 (mkApp3 (mkConst ``fastBvMiterSized) wE c0E c1E)
  return (res, mkBoolReflEq checkE, sb0, sb1, resOutsE, heq, hPost)

private def runExecElab (workCap : Nat) (nl0E nl1E : Lean.Expr) :
    MetaM (ExecResult × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let probBytesE := mkApp2 (mkConst ``elabCombMiterBytes) nl0E nl1E
  let checkE := mkApp2 (mkConst ``checkElabCombPairWf) nl0E nl1E
  let probBA ← evalByteArrayK probBytesE
  let (res, sb0, sb1, resOutsE, hPost) ← runExecOnBytes workCap probBA ByteArray.empty
  let sbTy := mkConst ``SizedBytes
  let listU8 := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
  let sb0OfList := mkApp (mkConst ``SizedBytes.ofList) probBytesE
  let hCongr := mkApp6 (mkConst ``congrArg [.succ .zero, .succ .zero])
    sbTy listU8 sb0 sb0OfList (mkConst ``SizedBytes.toList) (mkSbEq sb0 sb0OfList)
  let hsb0 := mkApp6 (mkConst ``Eq.trans [.succ .zero]) listU8
    (mkApp (mkConst ``SizedBytes.toList) sb0) (mkApp (mkConst ``SizedBytes.toList) sb0OfList)
    probBytesE hCongr (mkApp (mkConst ``SizedBytes.toList_ofList) probBytesE)
  return (res, mkBoolReflEq checkE, sb0, sb1, resOutsE, hsb0, hPost)

private def parseBvEqGoal (body : Lean.Expr) (fvarId : FVarId) (isEq : Bool) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let eqE ← if isEq then
      pure body
    else
      match body.consumeMData.getAppFnArgs with
      | (``Ne, #[ty, l, r]) => pure (mkApp3 (mkConst ``Eq [.succ .zero]) ty l r)
      | (``Not, #[p]) => pure p
      | _ => throwError "native_bv_nonequiv: expected inequality, got {body}"
  let_expr Eq _ lhs rhs := eqE.consumeMData
    | throwError "native_bv: expected equality/inequality, got {eqE}"
  let_expr BvExpr.evalBv wE c0E rho0 := lhs.consumeMData
    | throwError "native_bv: expected `BvExpr.evalBv c0 ρ` on LHS, got {lhs}"
  let_expr BvExpr.evalBv _ c1E rho1 := rhs.consumeMData
    | throwError "native_bv: expected `BvExpr.evalBv c1 ρ` on RHS, got {rhs}"
  unless rho0.consumeMData == mkFVar fvarId && rho1.consumeMData == mkFVar fvarId do
    throwError "native_bv: both sides must apply the quantified valuation `ρ`"
  if wE.containsFVar fvarId || c0E.containsFVar fvarId || c1E.containsFVar fvarId then
    throwError "native_bv: circuits must be independent of the quantified valuation `ρ`"
  return (wE, c0E, c1E)

private def matchBvEquivTarget (target : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  forallBoundedTelescope target (some 1) fun fvars body => do
    unless fvars.size == 1 do
      throwError "native_bv_equiv: expected `∀ ρ, c0.evalBv ρ = c1.evalBv ρ`, got {target}"
    parseBvEqGoal body fvars[0]!.fvarId! true

private def matchBvNonEquivTarget (target : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let_expr Exists _ lam := target.consumeMData
    | throwError "native_bv_nonequiv: expected `∃ ρ, c0.evalBv ρ ≠ c1.evalBv ρ`, got {target}"
  lambdaBoundedTelescope lam 1 fun fvars body => do
    unless fvars.size == 1 do
      throwError "native_bv_nonequiv: expected `∃ ρ, c0.evalBv ρ ≠ c1.evalBv ρ`, got {target}"
    parseBvEqGoal body fvars[0]!.fvarId! false

private def matchElabEquivTarget (target : Lean.Expr) : MetaM (Bool × Lean.Expr × Lean.Expr) := do
  let t := target.consumeMData
  match t.getAppFnArgs with
  | (``ElabCombEquiv, #[nl0E, nl1E]) => return (true, nl0E, nl1E)
  | _ =>
    let tWhnf ← whnfR t
    match tWhnf.consumeMData.getAppFnArgs with
    | (``Eq, #[_, lhs, rhs]) =>
      match lhs.consumeMData.getAppFnArgs, rhs.consumeMData.getAppFnArgs with
      | (``evalNetlistOut, #[nl0E]), (``evalNetlistOut, #[nl1E]) => return (false, nl0E, nl1E)
      | _, _ => pure ()
    | _ => pure ()
    throwError "native_elab_equiv: expected `ElabCombEquiv nl0 nl1` or \
      `evalNetlistOut nl0 = evalNetlistOut nl1`, got {target}"

end

public section

/-- Prove `∀ ρ : Nat → Bool, c0.evalBv ρ = c1.evalBv ρ` via `runExec (cecProc workCap)`. -/
syntax "native_bv_equiv" (ppSpace term:max)? : tactic

/-- Prove `∃ ρ : Nat → Bool, c0.evalBv ρ ≠ c1.evalBv ρ` via `runExec (cecProc workCap)` using a
`CEX_PI` primary-input witness mask. -/
syntax "native_bv_nonequiv" ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `ElabCombEquiv nl0 nl1` or `evalNetlistOut nl0 = evalNetlistOut nl1` via
`runExec (cecProc workCap)`. -/
syntax "native_elab_equiv" (ppSpace term:max)? : tactic

end

elab_rules : tactic
  | `(tactic| native_bv_equiv $[$workStx?]?) => withMainContext do
    let workCap ← parseWorkCap? workStx? cecWorkCapCircuit
    let (wE, c0E, c1E) ← matchBvEquivTarget (← instantiateMVars (← getMainTarget))
    let (res, hcheck, sb0, sb1, resOutsE, heq, hPost) ←
      runExecBv workCap wE c0E c1E ByteArray.empty
    unless res.rc == 20 do
      throwError "native_bv_equiv: CEC returned rc = {res.rc} (expected 20)"
    (← getMainGoal).assign <| mkAppN (mkConst ``cecProveBvEquivOfFast)
      #[wE, c0E, c1E, hcheck, sb0, sb1, resOutsE, heq, hPost]
  | `(tactic| native_bv_nonequiv $cexStx $[$workStx?]?) => withMainContext do
    let cexE ← Elab.Term.elabTerm cexStx (some (mkConst ``Nat))
    let some piMask ← (Meta.evalNat cexE).run
      | throwError "native_bv_nonequiv: piMask must be a concrete Nat"
    let workCap ← parseWorkCap? workStx? cecWorkCapDefault
    let (wE, c0E, c1E) ← matchBvNonEquivTarget (← instantiateMVars (← getMainTarget))
    let hintsBA := ByteArray.mk (encodeCecHints [.cexPi (natToUInt32Words piMask)]).toArray
    let (res, hcheck, sb0, sb1, resOutsE, heq, hPost) ← runExecBv workCap wE c0E c1E hintsBA
    unless res.rc == 10 do
      throwError "native_bv_nonequiv: CEC returned rc = {res.rc} (expected 10)"
    (← getMainGoal).assign <| mkAppN (mkConst ``cecProveBvNonEquivOfFast)
      #[wE, c0E, c1E, hcheck, sb0, sb1, resOutsE, heq, hPost]
  | `(tactic| native_elab_equiv $[$workStx?]?) => withMainContext do
    let workCap ← parseWorkCap? workStx? cecWorkCapCircuit
    let (isCombEquiv, nl0E, nl1E) ← matchElabEquivTarget (← instantiateMVars (← getMainTarget))
    let (res, hcheck, sb0, sb1, resOutsE, hsb0, hPost) ← runExecElab workCap nl0E nl1E
    unless res.rc == 20 do
      throwError "native_elab_equiv: CEC returned rc = {res.rc} (expected 20)"
    let equivPrf := mkAppN (mkConst ``cecProveElabEquivOfSized)
      #[nl0E, nl1E, hcheck, sb0, sb1, resOutsE, hsb0, hPost]
    if isCombEquiv then
      (← getMainGoal).assign equivPrf
    else
      let mkSizeRefl (proj : Name) : MetaM Lean.Expr := do
        let sz ← Meta.mkAppM ``Array.size #[mkApp (mkConst proj) nl0E]
        return mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) sz
      (← getMainGoal).assign <| mkAppN (mkConst ``evalNetlistOut_eq_of_elabCombEquiv)
        #[nl0E, nl1E, ← mkSizeRefl ``ElabNetlist.piIds, ← mkSizeRefl ``ElabNetlist.poSigs,
          ← mkSizeRefl ``ElabNetlist.flops, equivPrf]

/-! ## 2. In-Lean `BvExpr` & `ElabNetlist` Combinational Circuits -/

public section

@[expose] def in16A : BvExpr 16 := bvInput 0 16
@[expose] def in16B : BvExpr 16 := bvInput 16 16

/-- 16-bit Ripple-Carry Adder (`32` PIs, `16` outputs). -/
@[expose] def ripple16 : BvExpr 16 := bvAddRipple in16A in16B

/-- 16-bit Kogge-Stone Carry-Lookahead Adder (`32` PIs, `16` outputs). -/
@[expose] def cla16 : BvExpr 16 := bvAddCla in16A in16B

@[expose] def in8A : BvExpr 8 := bvInput 0 8
@[expose] def in8B : BvExpr 8 := bvInput 8 8

/-- 8-bit borrow-chain subtractor `a - b`. -/
@[expose] def sub8 : BvExpr 8 := bvSub in8A in8B

/-- 8-bit two's-complement adder identity `a + (~b + 1)`. -/
@[expose] def twos8 : BvExpr 8 := bvAdd in8A (bvAdd (bvNot in8B) (bvConst 1#8))

@[expose] def in4A : BvExpr 4 := bvInput 0 4
@[expose] def in4B : BvExpr 4 := bvInput 4 4

/-- 4×4 Shift-and-Add multiplier (`8` PIs, `4` outputs). -/
@[expose] def mul4ShiftAdd : BvExpr 4 := bvMul in4A in4B

/-- 4×4 3:2 Carry-Save Array (CSA + CLA) multiplier (`8` PIs, `4` outputs). -/
@[expose] def mul4Array : BvExpr 4 := bvMulArray in4A in4B

/-- Reference 8-bit adder (`bvAddCla`). -/
@[expose] def good8 : BvExpr 8 := bvAddCla in8A in8B

/-- Buggy 8-bit adder: two independent 4-bit adders missing carry between nibbles. -/
@[expose] def buggy8 : BvExpr 8 :=
  bvConcat
    (bvAddRipple (bvExtract 4 4 in8A) (bvExtract 4 4 in8B))
    (bvAddRipple (bvExtract 0 4 in8A) (bvExtract 0 4 in8B))

/-- 2-bit gate-level adder `ElabNetlist` (standard XOR-AND full-adder chain). -/
@[expose] def nlGoldAdd2 : ElabNetlist where
  numNets := 8
  piIds := #[0, 1, 2, 3]
  poSigs := #[.net 4, .net 7]
  flops := #[]
  drivers :=
    [ { outId := 4, expr := .xor (.net 0) (.net 2) }
    , { outId := 5, expr := .and (.net 0) (.net 2) }
    , { outId := 6, expr := .xor (.net 1) (.net 3) }
    , { outId := 7, expr := .xor (.net 6) (.net 5) } ]

/-- 2-bit gate-level adder `ElabNetlist` (DeMorgan-NAND sum + ITE carry-select output). -/
@[expose] def nlImplAdd2 : ElabNetlist where
  numNets := 8
  piIds := #[0, 1, 2, 3]
  poSigs := #[.net 6, .net 7]
  flops := #[]
  drivers :=
    [ { outId := 4, expr := .not (.and (.net 0) (.net 2)) }
    , { outId := 5, expr := .or (.net 0) (.net 2) }
    , { outId := 6, expr := .and (.net 5) (.net 4) }
    , { outId := 7, expr := (.ite (.net 4) (.xor (.net 1) (.net 3))
        (.not (.xor (.net 1) (.net 3)))) } ]

end

/-! ## 3. Native x86-64 Circuit Equivalence & Counterexample Proofs -/

public section

/-- 16-bit Ripple-Carry Adder equals 16-bit Kogge-Stone Carry-Lookahead Adder (`2^32` inputs). -/
theorem ripple16_eq_cla16 : ∀ ρ : Nat → Bool, ripple16.evalBv ρ = cla16.evalBv ρ := by
  native_bv_equiv

/-- 8-bit Subtraction equals Two's-Complement Adder `a + (~b + 1)` (`2^16` inputs). -/
theorem sub8_eq_twos8 : ∀ ρ : Nat → Bool, sub8.evalBv ρ = twos8.evalBv ρ := by
  native_bv_equiv

/-- 4×4 Shift-and-Add Multiplier equals 3:2 CSA Array Multiplier (`2^8` inputs). -/
theorem mul4_shiftAdd_eq_array :
    ∀ ρ : Nat → Bool, mul4ShiftAdd.evalBv ρ = mul4Array.evalBv ρ := by
  native_bv_equiv

/-- Combinational `ElabNetlist` equivalence (`evalNetlistOut nl0 = evalNetlistOut nl1`). -/
theorem elab_add2_eq : evalNetlistOut nlGoldAdd2 = evalNetlistOut nlImplAdd2 := by
  native_elab_equiv

/-- Negative equivalence check: buggy 8-bit adder is rejected cleanly (`0` axioms minted). -/
theorem buggy8_rejected : True := by
  fail_if_success (
    have : ∀ ρ : Nat → Bool, good8.evalBv ρ = buggy8.evalBv ρ := by
      native_bv_equiv
  )
  trivial

/-- Certified counterexample (`rc = 10#64` SAT): `a = 0x08, b = 0x08` (`piMask = 0x0808`) exposes
the missing carry from bit 3 to bit 4 in `buggy8`. -/
theorem good8_ne_buggy8 :
    ∃ ρ : Nat → Bool, good8.evalBv ρ ≠ buggy8.evalBv ρ := by
  native_bv_nonequiv 0x0808

end

/-! ## 4. Mechanism, Image Count & Axiom Audit -/

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let env ← getEnv
  let execs ← recordedExecs.get
  let imgs ← LeanQbe.Attest.loadedImages
  unless execs.size == 6 do
    throwError "expected 6 recorded runExec calls, got {execs.size}"
  for (mech, _) in execs do
    unless mech matches .native _ do
      throwError "expected native execution mechanism, got {repr mech}"
    if System.Platform.target.startsWith "x86_64" then
      unless mech == .native .x86_64 do
        throwError "expected .native .x86_64, got {repr mech}"
  unless imgs == 1 do
    throwError "expected loadedImages=1, got {imgs}"
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  for thm in [``ripple16_eq_cla16, ``sub8_eq_twos8, ``mul4_shiftAdd_eq_array,
      ``elab_add2_eq, ``good8_ne_buggy8] do
    let some ci := env.find? thm | throwError "missing theorem {thm}"
    if ci.isUnsafe then throwError "{thm}: unexpectedly marked unsafe"
    let axs ← collectAxioms thm
    unless (axs.filter isNatObs).size == 1 && !axs.any isIntObs do
      throwError "{thm}: expected single _native_obs axiom, got {axs}"
    for ax in axs do
      unless isNatObs ax || allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  for ax in (← collectAxioms ``buggy8_rejected) do
    unless allowedStd3Axioms.contains ax do
      throwError "buggy8_rejected: unexpected axiom {ax}"
  let mech := execs[0]!.1
  IO.println s!"NativeCecCircuitDemo OK: mechanism={repr mech}, loadedImages={imgs}, \
    execs={execs.size}"

end NativeCecCircuitDemo
