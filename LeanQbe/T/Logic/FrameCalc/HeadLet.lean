module

public import LeanQbe.T.Logic.FrameCalc.HeadOpRules
public import LeanQbe.T.Logic.C0StepRules
public meta import Lean.Elab.Tactic
meta import Lean.Elab.Tactic.Omega
meta import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepRules
public meta import LeanQbe.T.Logic.FrameCalc.HeadExpr

/-!
# `FrameCalc.HeadLet`: Direct `O(1)` Proof-Term Stepper for `Expr.let_`

Discharges `wp Γ Q X (.let_ op k) m` by constructing direct proof terms using `FC.Head.head_wp_*`
with zero `MVarId.change`, zero legacy head-step imports, and zero `Kraken.SeparationTactics`.
-/

set_option autoImplicit false

public meta section

namespace FC.Head

open Lean Meta Elab Tactic

private inductive OpForm where | mk | op1 | op2 | op3 deriving BEq

private partial def unpackProdTup (t : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  let t := t.consumeMData.headBeta
  if t.isAppOfArity ``Prod.mk 4 then unpackProdTup (t.getArg! 3) (acc.push (t.getArg! 2)) else acc

private def unpackOp? (op : Lean.Expr) : Option (OpForm × Lean.Expr × Array Lean.Expr) :=
  let op := op.consumeMData.headBeta
  if op.isAppOfArity ``LeanQbe.T.Op.mk 5 then
    some (.mk, (op.getArg! 3).consumeMData.headBeta, unpackProdTup (op.getArg! 4) #[])
  else if op.isAppOfArity ``LeanQbe.T.op1 5 then
    some (.op1, (op.getArg! 3).consumeMData.headBeta, #[op.getArg! 4])
  else if op.isAppOfArity ``LeanQbe.T.op2 7 then
    some (.op2, (op.getArg! 4).consumeMData.headBeta, #[op.getArg! 5, op.getArg! 6])
  else if op.isAppOfArity ``LeanQbe.T.op3 9 then
    some (.op3, (op.getArg! 5).consumeMData.headBeta, #[op.getArg! 6, op.getArg! 7, op.getArg! 8])
  else none

private def unpackCmpCode? (code : Lean.Expr) : Option (Name × Lean.Expr) :=
  match code.getAppFn.constName?, code.getAppNumArgs with
  | some ``LeanQbe.T.OpCode.cmp, 4 =>
    let argTy := (code.getArg! 1).consumeMData.headBeta
    (code.getArg! 0).consumeMData.getAppFn.constName?.map (·, argTy)
  | some ``LeanQbe.T.OpCode.eq,  1 => some (``LeanQbe.T.CmpOp.eq,  code.getArg! 0)
  | some ``LeanQbe.T.OpCode.ne,  1 => some (``LeanQbe.T.CmpOp.ne,  code.getArg! 0)
  | some ``LeanQbe.T.OpCode.ult, 1 => some (``LeanQbe.T.CmpOp.ult, code.getArg! 0)
  | some ``LeanQbe.T.OpCode.ule, 1 => some (``LeanQbe.T.CmpOp.ule, code.getArg! 0)
  | some ``LeanQbe.T.OpCode.ugt, 1 => some (``LeanQbe.T.CmpOp.ugt, code.getArg! 0)
  | some ``LeanQbe.T.OpCode.uge, 1 => some (``LeanQbe.T.CmpOp.uge, code.getArg! 0)
  | some ``LeanQbe.T.OpCode.slt, 1 => some (``LeanQbe.T.CmpOp.slt, code.getArg! 0)
  | some ``LeanQbe.T.OpCode.sle, 1 => some (``LeanQbe.T.CmpOp.sle, code.getArg! 0)
  | some ``LeanQbe.T.OpCode.sgt, 1 => some (``LeanQbe.T.CmpOp.sgt, code.getArg! 0)
  | some ``LeanQbe.T.OpCode.sge, 1 => some (``LeanQbe.T.CmpOp.sge, code.getArg! 0)
  | _, _ => none

private def cmpLemmas (cmpNm : Name) : Name × Name :=
  match cmpNm with
  | ``LeanQbe.T.CmpOp.eq  => (``head_wp_cmp_eq,  ``head_wp_op2_cmp_eq)
  | ``LeanQbe.T.CmpOp.ne  => (``head_wp_cmp_ne,  ``head_wp_op2_cmp_ne)
  | ``LeanQbe.T.CmpOp.ult => (``head_wp_cmp_ult, ``head_wp_op2_cmp_ult)
  | ``LeanQbe.T.CmpOp.ule => (``head_wp_cmp_ule, ``head_wp_op2_cmp_ule)
  | ``LeanQbe.T.CmpOp.ugt => (``head_wp_cmp_ugt, ``head_wp_op2_cmp_ugt)
  | ``LeanQbe.T.CmpOp.uge => (``head_wp_cmp_uge, ``head_wp_op2_cmp_uge)
  | ``LeanQbe.T.CmpOp.slt => (``head_wp_cmp_slt, ``head_wp_op2_cmp_slt)
  | ``LeanQbe.T.CmpOp.sle => (``head_wp_cmp_sle, ``head_wp_op2_cmp_sle)
  | ``LeanQbe.T.CmpOp.sgt => (``head_wp_cmp_sgt, ``head_wp_op2_cmp_sgt)
  | ``LeanQbe.T.CmpOp.sge => (``head_wp_cmp_sge, ``head_wp_op2_cmp_sge)
  | _                     => (``head_wp_cmp_bits, ``head_wp_op2_cmp_bits)

private partial def stripSyntaxInfo : Syntax → Syntax
  | .node _ k args => .node .none k (args.map stripSyntaxInfo)
  | .ident _ raw val pre => .ident .none raw val pre
  | .atom _ val => .atom .none val
  | .missing => .missing

/-- Parse and evaluate a static tactic string with zero syntax quotation (safe in `meta`-only
modules without `fcRecipeExt` import visibility). -/
def evalTacticStr (src : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic ("(\n" ++ src ++ "\n)") "<fc>" with
  | .error err => throwError "evalTacticStr: {err}"
  | .ok stx => withoutRecover (evalTactic (stripSyntaxInfo stx))

private def tryCloseFast : TacticM Bool := do
  let g ← getMainGoal; let s ← saveState
  try g.assumption; replaceMainGoal []; return true catch _ => s.restore
  try withAssignableSyntheticOpaque g.applyRfl; replaceMainGoal []; return true
  catch _ => s.restore
  try
    if let some pf ← g.withContext (proveClosedDecide? (← g.getType)) then
      g.assign pf; replaceMainGoal []; return true
    s.restore
  catch _ => s.restore
  try Elab.Tactic.Omega.omegaDefault; if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  s.restore; return false

private def headBoundSlowStr : String :=
  "first | bv_omega | \
   (simp only [bv_c0, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, BitVec.reduceToNat] at *; \
    omega) | \
   (simp only [bv_c0, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, BitVec.reduceToNat] at *; done)"

private def divBoundSlowStr : String :=
  "first | (refine LeanQbe.T.sdivDefined_of_pos ?_ ?_ <;> (first \
    | assumption | rfl | decide | omega | bv_omega \
    | (simp only [bv_c0, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, \
        BitVec.reduceToNat] at *; omega) \
    | (simp only [BitVec.slt, BitVec.sle, BitVec.reduceToInt, BitVec.toInt_zero, \
        decide_eq_true_eq, decide_eq_false_iff_not] at *; (first | omega | bv_omega)) \
    | (intro h0; have := congrArg BitVec.toInt h0; simp only [BitVec.slt, BitVec.sle, \
        BitVec.reduceToInt, BitVec.toInt_zero, decide_eq_true_eq, \
        decide_eq_false_iff_not] at *; omega))) \
  | (rw [LeanQbe.T.sdivDefined_iff]; refine ⟨?_, ?_⟩ <;> (first \
    | assumption | rfl | decide | omega | bv_omega \
    | (simp only [bv_c0, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, \
        BitVec.reduceToNat] at *; omega) \
    | (intro h0; have := congrArg BitVec.toInt h0; simp only [BitVec.slt, BitVec.sle, \
        BitVec.reduceToInt, BitVec.toInt_zero, decide_eq_true_eq, \
        decide_eq_false_iff_not] at *; omega) \
    | (rintro ⟨_, _⟩; simp only [BitVec.slt, BitVec.sle, BitVec.reduceToInt, \
        BitVec.toInt_zero, decide_eq_true_eq, decide_eq_false_iff_not] at *; bv_omega)))"

/-- Pure `c0_bound` tactic sequence (without importing `C0StepTactics`). -/
def runHeadBound : TacticM Unit := do
  if ← tryCloseFast then return
  evalTacticStr headBoundSlowStr

private def tryDivBound (hSide : MVarId) : TacticM Bool := do
  let s ← saveState
  try
    setGoals [hSide]
    try runHeadBound catch _ => evalTacticStr divBoundSlowStr
    if (← getUnsolvedGoals).isEmpty then return true
  catch _ => pure ()
  s.restore; return false

partial def tyVecF64Depth? (e : Lean.Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData.headBeta
  if e.isConstOf ``LeanQbe.T.f64 ||
      (e.isAppOfArity ``LeanQbe.T.Ty.float 1 &&
        (e.getArg! 0).consumeMData.isConstOf ``LeanQbe.T.Fmt.d) then
    return some 0
  if e.isAppOfArity ``LeanQbe.T.Ty.vec 2 then
    if let (some k, some d) := (pureNat? (e.getArg! 0), ← tyVecF64Depth? (e.getArg! 1)) then
      return some (k + d)
    return none
  if e.isAppOfArity ``LeanQbe.T.Ty.pair 2 then
    if let (some d1, some d2) :=
        (← tyVecF64Depth? (e.getArg! 0), ← tyVecF64Depth? (e.getArg! 1)) then
      if d1 == d2 then return some (d1 + 1)
    return none
  let e' ← whnfR e
  if e' != e then tyVecF64Depth? e' else return none

def vecF64BoundProof (d : Nat) : MetaM Lean.Expr := do
  let dLit := mkNatLit d
  let lhs ← mkAppM ``HMul.hMul #[mkNatLit 8, ← mkAppM ``HPow.hPow #[mkNatLit 2, dLit]]
  let rhs ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
  mkDecideProof (← mkAppM ``LE.le #[lhs, rhs])

private partial def listElems? (e : Lean.Expr) : Option (Array Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some #[]
  else if e.isAppOfArity ``List.cons 3 then
    (listElems? (e.getArg! 2)).map fun rest => #[e.getArg! 1] ++ rest
  else none

def evalVecF64OfList (d : Nat) (ys : Lean.Expr) : Lean.Expr :=
  match listElems? ys with
  | some elems =>
    if elems.size == 2 ^ d then
      let rec build : Nat → Nat → Lean.Expr
        | 0, off => elems[off]!
        | k + 1, off =>
          let half := 2 ^ k
          let lo := build k off
          let hi := build k (off + half)
          let subTy := mkValTy (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec)
            (mkNatLit k) (Lean.mkConst ``LeanQbe.T.f64))
          Lean.mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) subTy subTy lo hi
      build d 0
    else Lean.mkApp2 (Lean.mkConst ``FC.Head.vecF64OfList) (mkNatLit d) ys
  | none => Lean.mkApp2 (Lean.mkConst ``FC.Head.vecF64OfList) (mkNatLit d) ys

/-- Step a single `Expr.let_` directly in `O(1)` without calling `MVarId.change`. -/
def stepLetHead (g : MVarId) (wpArgs : Array Lean.Expr) (op k : Lean.Expr) :
    TacticM (Option (List MVarId)) := do
  let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
  let X := wpArgs[3]!; let m := wpArgs[5]!
  let some (form, code, opArgs) := unpackOp? op | return none
  let isMk := form == .mk
  let boolTy := Lean.mkConst ``Bool
  let tyBool := Lean.mkConst ``LeanQbe.T.Ty.bool
  let bv64Ty := mkBvTy (mkOfNatLit 64)
  let tyF64 := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.d)
  let isTyF64 (e : Lean.Expr) : Bool :=
    let e := e.consumeMData.headBeta
    e.isConstOf ``LeanQbe.T.f64 ||
      (e.isAppOfArity ``LeanQbe.T.Ty.float 1 &&
        (e.getArg! 0).consumeMData.isConstOf ``LeanQbe.T.Fmt.d)
  let isTyI64 (e : Lean.Expr) : Bool :=
    match tyBitsWidthExpr? e with | some (_, some 64) => true | _ => false
  let doBinF64Rel (lemMk lemOp2 : Name) (a b : Lean.Expr) : TacticM (Option (List MVarId)) := do
    let va := reduceArgVal tyF64 a; let vb := reduceArgVal tyF64 b
    let hk ← assignHead1 g (if isMk then lemMk else lemOp2)
      #[Γ, rs, Q, X, m, a, b, va, vb, k, mkRefl0 bv64Ty va, mkRefl0 bv64Ty vb]
    let (_, hk') ← hk.introNP 2
    return some [hk']
  let doBinVecF64Rel (lemMk lemOp2 : Name) (d : Nat) (a b : Lean.Expr) :
      TacticM (Option (List MVarId)) := do
    let dLit := mkOfNatLit d
    let vecTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec) dLit tyF64
    let vecValTy := mkValTy vecTy
    let va := reduceArgVal vecTy a; let vb := reduceArgVal vecTy b
    let hk ← assignHead1 g (if isMk then lemMk else lemOp2)
      #[Γ, rs, Q, X, m, dLit, a, b, va, vb, k, mkRefl0 vecValTy va, mkRefl0 vecValTy vb]
    let (_, hk') ← hk.introNP 2
    return some [hk']
  let codeNm := code.getAppFn.constName?
  let doUnaryBits (lemMk lemOp1 : Name) (nExpr a : Lean.Expr) : TacticM (Option (List MVarId)) := do
    let va := reduceArgVal (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) nExpr) a
    let hk ← assignHead1 g (if isMk then lemMk else lemOp1)
      #[Γ, rs, Q, X, m, nExpr, a, va, k, mkRefl0 (mkBvTy nExpr) va]
    return some [hk]
  let doBinBits (lemMk lemOp2 : Name) (nExpr a b : Lean.Expr) :
      TacticM (Option (List MVarId)) := do
    let bvTy := mkBvTy nExpr; let tBits := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) nExpr
    let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
    let hk ← assignHead1 g (if isMk then lemMk else lemOp2)
      #[Γ, rs, Q, X, m, nExpr, a, b, va, vb, k, mkRefl0 bvTy va, mkRefl0 bvTy vb]
    return some [hk]
  let doBinBool (lemMk lemOp2 : Name) (a b : Lean.Expr) : TacticM (Option (List MVarId)) := do
    let va := reduceArgVal tyBool a; let vb := reduceArgVal tyBool b
    let hk ← assignHead1 g (if isMk then lemMk else lemOp2)
      #[Γ, rs, Q, X, m, a, b, va, vb, k, mkRefl0 boolTy va, mkRefl0 boolTy vb]
    return some [hk]
  let doShift (lemImmMk lemImmOp2 lemMk lemOp2 : Name) (nExpr a b : Lean.Expr) :
      TacticM (Option (List MVarId)) := do
    let bvTy := mkBvTy nExpr; let tBits := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) nExpr
    let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
    if let some (w, v) := bvLitVal? vb then
      let cLit := mkOfNatLit (v % w)
      let bVal := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Arg.val) tBits b
      let natTy := Lean.mkConst ``Nat
      let modLhs := Lean.mkApp6 (Lean.mkConst ``HMod.hMod [Level.zero, Level.zero, Level.zero])
        natTy natTy natTy
        (Lean.mkApp2 (Lean.mkConst ``instHMod [Level.zero]) natTy (Lean.mkConst ``Nat.instMod))
        (Lean.mkApp2 (Lean.mkConst ``BitVec.toNat) nExpr bVal) nExpr
      let eqProp := Lean.mkApp3 (Lean.mkConst ``Eq [Level.succ Level.zero]) natTy modLhs cLit
      if let some hcPf ← proveClosedDecide? eqProp then
        let hk ← assignHead1 g (if isMk then lemImmMk else lemImmOp2)
          #[Γ, rs, Q, X, m, nExpr, a, b, va, cLit, k, mkRefl0 bvTy va, hcPf]
        return some [hk]
    doBinBits lemMk lemOp2 nExpr a b
  let doCast (lemMk lemOp1 lemLitMk lemLitOp1 : Name) (isTrunc isSext : Bool)
      (nExpr wExpr a : Lean.Expr) : TacticM (Option (List MVarId)) := do
    let tIn := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) nExpr
    let va := reduceArgVal tIn a
    let leProp := Lean.mkApp4 (Lean.mkConst ``LE.le [Level.zero]) (Lean.mkConst ``Nat)
      (Lean.mkConst ``instLENat)
      (if isTrunc then wExpr else nExpr) (if isTrunc then nExpr else wExpr)
    let some hlePf ← proveClosedDecide? leProp | return none
    if let (some wNat, some (w0, v0)) := (pureNat? wExpr, bvLitVal? va) then
      let resNat := if isSext then ((BitVec.ofNat w0 v0).signExtend wNat).toNat else v0 % (2 ^ wNat)
      let vLit := mkBvLit wNat resNat
      let aVal := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Arg.val) tIn a
      let castApp := Lean.mkApp3
        (Lean.mkConst (if isSext then ``BitVec.signExtend else ``BitVec.setWidth)) nExpr wExpr aVal
      let eqProp := Lean.mkApp3 (Lean.mkConst ``Eq [Level.succ Level.zero])
        (mkBvTy wExpr) castApp vLit
      if let some hvPf ← proveClosedDecide? eqProp then
        let hk ← assignHead1 g (if isMk then lemLitMk else lemLitOp1)
          #[Γ, rs, Q, X, m, nExpr, wExpr, a, vLit, k, hlePf, hvPf]
        return some [hk]
    let hk ← assignHead1 g (if isMk then lemMk else lemOp1)
      #[Γ, rs, Q, X, m, nExpr, wExpr, a, va, k, mkRefl0 (mkBvTy nExpr) va, hlePf]
    return some [hk]
  let doDiv (lemMk lemOp2 : Name) (nExpr a b : Lean.Expr) : TacticM (Option (List MVarId)) := do
    let bvTy := mkBvTy nExpr; let tBits := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) nExpr
    let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
    let (hSide, hk) ← assignHead2 g (if isMk then lemMk else lemOp2)
      #[Γ, rs, Q, X, m, nExpr, a, b, va, vb, k, mkRefl0 bvTy va, mkRefl0 bvTy vb]
    let sideClosed ← tryDivBound hSide
    return some ((if sideClosed then [] else [hSide]) ++ [hk])
  -- Unary ops
  if (form == .op1 || isMk) && opArgs.size == 1 then
    let a := opArgs[0]!
    match codeNm, code.getAppNumArgs with
    | some ``LeanQbe.T.OpCode.copy, 1 =>
      let t := code.getArg! 0; let va := reduceArgVal t a
      let hk ← assignHead1 g (if isMk then ``head_wp_copy else ``head_wp_op1_copy)
        #[Γ, rs, Q, X, m, t, a, va, k, mkRefl0 (mkValTy t) va]
      return some [hk]
    | some ``LeanQbe.T.OpCode.declassify, 1 =>
      let t := code.getArg! 0; let va := reduceArgVal t a
      let hk ← assignHead1 g (if isMk then ``head_wp_declassify else ``head_wp_op1_declassify)
        #[Γ, rs, Q, X, m, t, a, va, k, mkRefl0 (mkValTy t) va]
      return some [hk]
    | some ``LeanQbe.T.OpCode.neg, 1 =>
      if let some (nE, _) := tyBitsWidthExpr? (code.getArg! 0) then
        return ← doUnaryBits ``head_wp_neg ``head_wp_op1_neg nE a
    | some ``LeanQbe.T.OpCode.not, 1 =>
      let t := (code.getArg! 0).consumeMData.headBeta
      if t.isConstOf ``LeanQbe.T.Ty.bool then
        let va := reduceArgVal tyBool a
        let hk ← assignHead1 g (if isMk then ``head_wp_not_bool else ``head_wp_op1_not_bool)
          #[Γ, rs, Q, X, m, a, va, k, mkRefl0 boolTy va]
        return some [hk]
      else if let some (nE, _) := tyBitsWidthExpr? t then
        return ← doUnaryBits ``head_wp_not_bits ``head_wp_op1_not_bits nE a
    | some ``LeanQbe.T.OpCode.clz, 1 =>
      return ← doUnaryBits ``head_wp_clz ``head_wp_op1_clz (code.getArg! 0) a
    | some ``LeanQbe.T.OpCode.ctz, 1 =>
      return ← doUnaryBits ``head_wp_ctz ``head_wp_op1_ctz (code.getArg! 0) a
    | some ``LeanQbe.T.OpCode.popcnt, 1 =>
      return ← doUnaryBits ``head_wp_popcnt ``head_wp_op1_popcnt (code.getArg! 0) a
    | some ``LeanQbe.T.OpCode.rbit, 1 =>
      return ← doUnaryBits ``head_wp_rbit ``head_wp_op1_rbit (code.getArg! 0) a
    | some ``LeanQbe.T.OpCode.bswap, 1 =>
      if let some (nE, _) := tyBitsWidthExpr? (code.getArg! 0) then
        return ← doUnaryBits ``head_wp_bswap ``head_wp_op1_bswap nE a
    | some ``LeanQbe.T.OpCode.zext, 2 =>
      return ← doCast ``head_wp_zext ``head_wp_op1_zext ``head_wp_zext_lit ``head_wp_op1_zext_lit
        false false (code.getArg! 0) (code.getArg! 1) a
    | some ``LeanQbe.T.OpCode.sext, 2 =>
      return ← doCast ``head_wp_sext ``head_wp_op1_sext ``head_wp_sext_lit ``head_wp_op1_sext_lit
        false true (code.getArg! 0) (code.getArg! 1) a
    | some ``LeanQbe.T.OpCode.trunc, 2 =>
      return ← doCast ``head_wp_trunc ``head_wp_op1_trunc ``head_wp_trunc_lit
        ``head_wp_op1_trunc_lit true false (code.getArg! 0) (code.getArg! 1) a
    | some ``LeanQbe.T.OpCode.ofBool, 1 =>
      let va := reduceArgVal tyBool a
      let hk ← assignHead1 g (if isMk then ``head_wp_ofBool else ``head_wp_op1_ofBool)
        #[Γ, rs, Q, X, m, code.getArg! 0, a, va, k, mkRefl0 boolTy va]
      return some [hk]
    | some ``LeanQbe.T.OpCode.prefetch, 1 =>
      if isMk then
        let hk ← assignHead1 g ``head_wp_prefetch #[Γ, rs, Q, X, m, code.getArg! 0, a, k]
        return some [hk]
    | some ``LeanQbe.T.OpCode.bitcast, 3 =>
      let tSrc := code.getArg! 0; let tDst := code.getArg! 1
      if isTyF64 tSrc && isTyI64 tDst then
        let va := reduceArgVal tyF64 a
        let lem := if isMk then ``head_wp_bitcast_f64_i64 else ``head_wp_op1_bitcast_f64_i64
        let hk ← assignHead1 g lem #[Γ, rs, Q, X, m, a, va, k, mkRefl0 bv64Ty va]
        return some [hk]
      else if isTyI64 tSrc && isTyF64 tDst then
        let va := reduceArgVal tSrc a
        let lem := if isMk then ``head_wp_bitcast_i64_f64 else ``head_wp_op1_bitcast_i64_f64
        let hk ← assignHead1 g lem #[Γ, rs, Q, X, m, a, va, k, mkRefl0 bv64Ty va]
        return some [hk]
    | some ``LeanQbe.T.OpCode.unpair, 2 =>
      let tyA := code.getArg! 0; let tyB := code.getArg! 1
      let pairTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.pair) tyA tyB
      let vp := reduceArgVal pairTy a
      let v1 := reduceSmall (Lean.Expr.proj ``Prod 0 vp)
      let v2 := reduceSmall (Lean.Expr.proj ``Prod 1 vp)
      let hk ← assignHead1 g (if isMk then ``head_wp_unpair else ``head_wp_op1_unpair)
        #[Γ, rs, Q, X, m, tyA, tyB, a, v1, v2, k,
          mkRefl0 (mkValTy tyA) v1, mkRefl0 (mkValTy tyB) v2]
      return some [hk]
    | some ``LeanQbe.T.OpCode.fneg, 1 =>
      let argTy := code.getArg! 0
      if isTyF64 argTy then
        let va := reduceArgVal tyF64 a
        let hk ← assignHead1 g (if isMk then ``head_wp_fneg_d else ``head_wp_op1_fneg_d)
          #[Γ, rs, Q, X, m, a, va, k, mkRefl0 bv64Ty va]
        return some [hk]
      else if let some d ← tyVecF64Depth? argTy then
        let dLit := mkOfNatLit d
        let vecTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec) dLit tyF64
        let va := reduceArgVal vecTy a
        let hk ← assignHead1 g (if isMk then ``head_wp_fneg_vec else ``head_wp_op1_fneg_vec)
          #[Γ, rs, Q, X, m, dLit, a, va, k, mkRefl0 (mkValTy vecTy) va]
        return some [hk]
    | some ``LeanQbe.T.OpCode.fabs, 1 =>
      let argTy := code.getArg! 0
      if isTyF64 argTy then
        let va := reduceArgVal tyF64 a
        let hk ← assignHead1 g (if isMk then ``head_wp_fabs_d else ``head_wp_op1_fabs_d)
          #[Γ, rs, Q, X, m, a, va, k, mkRefl0 bv64Ty va]
        return some [hk]
      else if let some d ← tyVecF64Depth? argTy then
        let dLit := mkOfNatLit d
        let vecTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec) dLit tyF64
        let va := reduceArgVal vecTy a
        let hk ← assignHead1 g (if isMk then ``head_wp_fabs_vec else ``head_wp_op1_fabs_vec)
          #[Γ, rs, Q, X, m, dLit, a, va, k, mkRefl0 (mkValTy vecTy) va]
        return some [hk]
    | some ``LeanQbe.T.OpCode.fsqrt, 1 =>
      let argTy := code.getArg! 0
      if isTyF64 argTy then
        let va := reduceArgVal tyF64 a
        let hk ← assignHead1 g (if isMk then ``head_wp_fsqrt_d else ``head_wp_op1_fsqrt_d)
          #[Γ, rs, Q, X, m, a, va, k, mkRefl0 bv64Ty va]
        let (_, hk') ← hk.introNP 2
        return some [hk']
      else if let some d ← tyVecF64Depth? argTy then
        let dLit := mkOfNatLit d
        let vecTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec) dLit tyF64
        let va := reduceArgVal vecTy a
        let hk ← assignHead1 g (if isMk then ``head_wp_fsqrt_vec else ``head_wp_op1_fsqrt_vec)
          #[Γ, rs, Q, X, m, dLit, a, va, k, mkRefl0 (mkValTy vecTy) va]
        let (_, hk') ← hk.introNP 2
        return some [hk']
    | some ``LeanQbe.T.OpCode.uitofp, 2 =>
      let nE := code.getArg! 0
      if (code.getArg! 1).consumeMData.isConstOf ``LeanQbe.T.Fmt.d then
        let tBits := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) nE
        let va := reduceArgVal tBits a
        let hk ← assignHead1 g (if isMk then ``head_wp_uitofp_d else ``head_wp_op1_uitofp_d)
          #[Γ, rs, Q, X, m, nE, a, va, k, mkRefl0 (mkBvTy nE) va]
        return some [hk]
    | some ``LeanQbe.T.OpCode.sitofp, 2 =>
      let nE := code.getArg! 0
      if (code.getArg! 1).consumeMData.isConstOf ``LeanQbe.T.Fmt.d then
        let tBits := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) nE
        let va := reduceArgVal tBits a
        let hk ← assignHead1 g (if isMk then ``head_wp_sitofp_d else ``head_wp_op1_sitofp_d)
          #[Γ, rs, Q, X, m, nE, a, va, k, mkRefl0 (mkBvTy nE) va]
        return some [hk]
    | _, _ => pure ()
  -- Binary ops
  if (form == .op2 || isMk) && opArgs.size == 2 then
    let a := opArgs[0]!; let b := opArgs[1]!
    if let some (cmpNm, argTy) := unpackCmpCode? code then
      if argTy.isConstOf ``LeanQbe.T.Ty.bool then
        let va := reduceArgVal tyBool a; let vb := reduceArgVal tyBool b
        let hk ← assignHead1 g (if isMk then ``head_wp_cmp_bool else ``head_wp_op2_cmp_bool)
          #[Γ, rs, Q, X, m, Lean.mkConst cmpNm, a, b, va, vb, k,
            mkRefl0 boolTy va, mkRefl0 boolTy vb]
        return some [hk]
      else if let some (nE, _) := tyBitsWidthExpr? argTy then
        let (lemMk, lemOp2) := cmpLemmas cmpNm
        if lemMk == ``head_wp_cmp_bits then
          let bvTy := mkBvTy nE; let tBits := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) nE
          let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
          let hk ← assignHead1 g (if isMk then lemMk else lemOp2)
            #[Γ, rs, Q, X, m, Lean.mkConst cmpNm, nE, a, b, va, vb, k,
              mkRefl0 bvTy va, mkRefl0 bvTy vb]
          return some [hk]
        else return ← doBinBits lemMk lemOp2 nE a b
    if codeNm == some ``LeanQbe.T.OpCode.fcmp && code.getAppNumArgs == 4 then
      let fcmpOp := code.getArg! 0
      let argTy := (code.getArg! 1).consumeMData.headBeta
      let maskTy := (code.getArg! 2).consumeMData.headBeta
      if isTyF64 argTy && maskTy.isConstOf ``LeanQbe.T.Ty.bool then
        let va := reduceArgVal tyF64 a; let vb := reduceArgVal tyF64 b
        let hk ← assignHead1 g (if isMk then ``head_wp_fcmp_d else ``head_wp_op2_fcmp_d)
          #[Γ, rs, Q, X, m, fcmpOp, a, b, va, vb, k, mkRefl0 bv64Ty va, mkRefl0 bv64Ty vb]
        return some [hk]
    if codeNm == some ``LeanQbe.T.OpCode.mkpair && code.getAppNumArgs == 2 then
      let tyA := code.getArg! 0; let tyB := code.getArg! 1
      let vx := reduceArgVal tyA a; let vy := reduceArgVal tyB b
      let hk ← assignHead1 g (if isMk then ``head_wp_mkpair else ``head_wp_op2_mkpair)
        #[Γ, rs, Q, X, m, tyA, tyB, a, b, vx, vy, k,
          mkRefl0 (mkValTy tyA) vx, mkRefl0 (mkValTy tyB) vy]
      return some [hk]
    if code.getAppNumArgs == 1 then
      let arg0 := (code.getArg! 0).consumeMData.headBeta
      match codeNm with
      | some ``LeanQbe.T.OpCode.add =>
        if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doBinBits ``head_wp_add ``head_wp_op2_add nE a b
      | some ``LeanQbe.T.OpCode.sub =>
        if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doBinBits ``head_wp_sub ``head_wp_op2_sub nE a b
      | some ``LeanQbe.T.OpCode.mul =>
        if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doBinBits ``head_wp_mul ``head_wp_op2_mul nE a b
      | some ``LeanQbe.T.OpCode.and =>
        if arg0.isConstOf ``LeanQbe.T.Ty.bool then
          return ← doBinBool ``head_wp_and_bool ``head_wp_op2_and_bool a b
        else if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doBinBits ``head_wp_and ``head_wp_op2_and nE a b
      | some ``LeanQbe.T.OpCode.or =>
        if arg0.isConstOf ``LeanQbe.T.Ty.bool then
          return ← doBinBool ``head_wp_or_bool ``head_wp_op2_or_bool a b
        else if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doBinBits ``head_wp_or ``head_wp_op2_or nE a b
      | some ``LeanQbe.T.OpCode.xor =>
        if arg0.isConstOf ``LeanQbe.T.Ty.bool then
          return ← doBinBool ``head_wp_xor_bool ``head_wp_op2_xor_bool a b
        else if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doBinBits ``head_wp_xor ``head_wp_op2_xor nE a b
      | some ``LeanQbe.T.OpCode.shl =>
        if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doShift ``head_wp_shl_imm ``head_wp_op2_shl_imm
            ``head_wp_shl ``head_wp_op2_shl nE a b
      | some ``LeanQbe.T.OpCode.lshr =>
        if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doShift ``head_wp_lshr_imm ``head_wp_op2_lshr_imm
            ``head_wp_lshr ``head_wp_op2_lshr nE a b
      | some ``LeanQbe.T.OpCode.ashr =>
        if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doShift ``head_wp_ashr_imm ``head_wp_op2_ashr_imm
            ``head_wp_ashr ``head_wp_op2_ashr nE a b
      | some ``LeanQbe.T.OpCode.rotl =>
        if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doShift ``head_wp_rotl_imm ``head_wp_op2_rotl_imm
            ``head_wp_rotl ``head_wp_op2_rotl nE a b
      | some ``LeanQbe.T.OpCode.rotr =>
        if let some (nE, _) := tyBitsWidthExpr? arg0 then
          return ← doShift ``head_wp_rotr_imm ``head_wp_op2_rotr_imm
            ``head_wp_rotr ``head_wp_op2_rotr nE a b
      | some ``LeanQbe.T.OpCode.udiv => return ← doDiv ``head_wp_udiv ``head_wp_op2_udiv arg0 a b
      | some ``LeanQbe.T.OpCode.urem => return ← doDiv ``head_wp_urem ``head_wp_op2_urem arg0 a b
      | some ``LeanQbe.T.OpCode.sdiv => return ← doDiv ``head_wp_sdiv ``head_wp_op2_sdiv arg0 a b
      | some ``LeanQbe.T.OpCode.srem => return ← doDiv ``head_wp_srem ``head_wp_op2_srem arg0 a b
      | some ``LeanQbe.T.OpCode.udiv0 =>
        return ← doBinBits ``head_wp_udiv0 ``head_wp_op2_udiv0 arg0 a b
      | some ``LeanQbe.T.OpCode.sdiv0 =>
        return ← doBinBits ``head_wp_sdiv0 ``head_wp_op2_sdiv0 arg0 a b
      | some ``LeanQbe.T.OpCode.urem0 =>
        return ← doBinBits ``head_wp_urem0 ``head_wp_op2_urem0 arg0 a b
      | some ``LeanQbe.T.OpCode.srem0 =>
        return ← doBinBits ``head_wp_srem0 ``head_wp_op2_srem0 arg0 a b
      | some ``LeanQbe.T.OpCode.umulw =>
        return ← doBinBits ``head_wp_umulw ``head_wp_op2_umulw arg0 a b
      | some ``LeanQbe.T.OpCode.fadd =>
        if isTyF64 arg0 then return ← doBinF64Rel ``head_wp_fadd_d ``head_wp_op2_fadd_d a b
        else if let some d ← tyVecF64Depth? arg0 then
          return ← doBinVecF64Rel ``head_wp_fadd_vec ``head_wp_op2_fadd_vec d a b
      | some ``LeanQbe.T.OpCode.fsub =>
        if isTyF64 arg0 then return ← doBinF64Rel ``head_wp_fsub_d ``head_wp_op2_fsub_d a b
        else if let some d ← tyVecF64Depth? arg0 then
          return ← doBinVecF64Rel ``head_wp_fsub_vec ``head_wp_op2_fsub_vec d a b
      | some ``LeanQbe.T.OpCode.fmul =>
        if isTyF64 arg0 then return ← doBinF64Rel ``head_wp_fmul_d ``head_wp_op2_fmul_d a b
        else if let some d ← tyVecF64Depth? arg0 then
          return ← doBinVecF64Rel ``head_wp_fmul_vec ``head_wp_op2_fmul_vec d a b
      | some ``LeanQbe.T.OpCode.fdiv =>
        if isTyF64 arg0 then return ← doBinF64Rel ``head_wp_fdiv_d ``head_wp_op2_fdiv_d a b
        else if let some d ← tyVecF64Depth? arg0 then
          return ← doBinVecF64Rel ``head_wp_fdiv_vec ``head_wp_op2_fdiv_vec d a b
      | _ => pure ()
  -- Ternary ops
  if (form == .op3 || isMk) && opArgs.size == 3 && code.getAppNumArgs == 1 then
    let a := opArgs[0]!; let b := opArgs[1]!; let c := opArgs[2]!; let arg0 := code.getArg! 0
    match codeNm with
    | some ``LeanQbe.T.OpCode.fshl | some ``LeanQbe.T.OpCode.fshr =>
      let bvTy := mkBvTy arg0; let tBits := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) arg0
      let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b; let vc := reduceArgVal tBits c
      let lem := match codeNm with
        | some ``LeanQbe.T.OpCode.fshl => if isMk then ``head_wp_fshl else ``head_wp_op3_fshl
        | _ => if isMk then ``head_wp_fshr else ``head_wp_op3_fshr
      let hk ← assignHead1 g lem
        #[Γ, rs, Q, X, m, arg0, a, b, c, va, vb, vc, k,
          mkRefl0 bvTy va, mkRefl0 bvTy vb, mkRefl0 bvTy vc]
      return some [hk]
    | some ``LeanQbe.T.OpCode.select =>
      let valTy := mkValTy arg0
      let vc := reduceArgVal tyBool a; let va := reduceArgVal arg0 b; let vb := reduceArgVal arg0 c
      let hk ← assignHead1 g (if isMk then ``head_wp_select else ``head_wp_op3_select)
        #[Γ, rs, Q, X, m, arg0, a, b, c, vc, va, vb, k,
          mkRefl0 boolTy vc, mkRefl0 valTy va, mkRefl0 valTy vb]
      return some [hk]
    | some ``LeanQbe.T.OpCode.addc | some ``LeanQbe.T.OpCode.subb =>
      let bvTy := mkBvTy arg0; let tBits := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) arg0
      let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
      let vc := reduceArgVal tyBool c
      let lem := match codeNm with
        | some ``LeanQbe.T.OpCode.addc => if isMk then ``head_wp_addc else ``head_wp_op3_addc
        | _ => if isMk then ``head_wp_subb else ``head_wp_op3_subb
      let hk ← assignHead1 g lem
        #[Γ, rs, Q, X, m, arg0, a, b, c, va, vb, vc, k,
          mkRefl0 bvTy va, mkRefl0 bvTy vb, mkRefl0 boolTy vc]
      return some [hk]
    | some ``LeanQbe.T.OpCode.ffma =>
      if isTyF64 arg0 then
        let va := reduceArgVal tyF64 a; let vb := reduceArgVal tyF64 b
        let vc := reduceArgVal tyF64 c
        let hk ← assignHead1 g (if isMk then ``head_wp_ffma_d else ``head_wp_op3_ffma_d)
          #[Γ, rs, Q, X, m, a, b, c, va, vb, vc, k,
            mkRefl0 bv64Ty va, mkRefl0 bv64Ty vb, mkRefl0 bv64Ty vc]
        let (_, hk') ← hk.introNP 2
        return some [hk']
      else if let some d ← tyVecF64Depth? arg0 then
        let dLit := mkOfNatLit d
        let vecTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec) dLit tyF64
        let vecValTy := mkValTy vecTy
        let va := reduceArgVal vecTy a; let vb := reduceArgVal vecTy b
        let vc := reduceArgVal vecTy c
        let hk ← assignHead1 g (if isMk then ``head_wp_ffma_vec else ``head_wp_op3_ffma_vec)
          #[Γ, rs, Q, X, m, dLit, a, b, c, va, vb, vc, k,
            mkRefl0 vecValTy va, mkRefl0 vecValTy vb, mkRefl0 vecValTy vc]
        let (_, hk') ← hk.introNP 2
        return some [hk']
    | _ => pure ()
  return none

end FC.Head
