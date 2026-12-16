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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace FC.Head

open Lean Meta Elab Tactic

meta section

private inductive OpForm where | mk | op1 | op2 | op3

private def headLem (isMk : Bool) (opTag suffix : String) : Name :=
  .str (.str (.str .anonymous "FC") "Head")
    (if isMk then "head_wp_" ++ suffix else "head_wp_" ++ opTag ++ "_" ++ suffix)

private def opCodeStr? : Name → Option String
  | .str (.str (.str (.str .anonymous "LeanQbe") "T") "OpCode") s => some s
  | _ => none

private def cmpOpStr? : Name → Option String
  | .str (.str (.str (.str .anonymous "LeanQbe") "T") "CmpOp") s => some s
  | _ => none

private def isStdCmpOp (s : String) : Bool :=
  s == "eq" || s == "ne" || s == "ult" || s == "ule" || s == "ugt" ||
    s == "uge" || s == "slt" || s == "sle" || s == "sgt" || s == "sge"

private def unpackProdTupGo : Nat → Lean.Expr → Array Lean.Expr → Array Lean.Expr
  | 0, _, acc => acc
  | fuel + 1, t, acc =>
    let t := t.consumeMData.headBeta
    if t.isAppOfArity ``Prod.mk 4 then
      unpackProdTupGo fuel (t.getArg! 3) (acc.push (t.getArg! 2))
    else acc

private def unpackOp? (op : Lean.Expr) : Option (OpForm × Lean.Expr × Array Lean.Expr) :=
  let op := op.consumeMData.headBeta
  let n := op.getAppNumArgs
  match op.getAppFn.constName? with
  | some ``LeanQbe.T.Op.mk =>
    if n == 5 then
      some (.mk, (op.getArg! 3).consumeMData.headBeta, unpackProdTupGo 65536 (op.getArg! 4) #[])
    else none
  | some ``LeanQbe.T.op1 =>
    if n == 5 then some (.op1, (op.getArg! 3).consumeMData.headBeta, #[op.getArg! 4]) else none
  | some ``LeanQbe.T.op2 =>
    if n == 7 then some (.op2, (op.getArg! 4).consumeMData.headBeta, #[op.getArg! 5, op.getArg! 6])
    else none
  | some ``LeanQbe.T.op3 =>
    if n == 9 then
      some (.op3, (op.getArg! 5).consumeMData.headBeta, #[op.getArg! 6, op.getArg! 7, op.getArg! 8])
    else none
  | _ => none

private def unpackCmpCode? (code : Lean.Expr) : Option (Name × Lean.Expr) :=
  match code.getAppFn.constName? with
  | none => none
  | some nm =>
    match opCodeStr? nm with
    | none => none
    | some s =>
      let n := code.getAppNumArgs
      if s == "cmp" && n == 4 then
        let argTy := (code.getArg! 1).consumeMData.headBeta
        match (code.getArg! 0).consumeMData.getAppFn.constName? with
        | some cnm => some (cnm, argTy)
        | none => none
      else if n == 1 && isStdCmpOp s then
        some (.str (.str (.str (.str .anonymous "LeanQbe") "T") "CmpOp") s, code.getArg! 0)
      else none

private def mapSyntaxArrGo (f : Syntax → Syntax) (arr : Array Syntax) :
    Nat → Nat → Array Syntax → Array Syntax
  | 0, _, acc => acc
  | rem + 1, i, acc => mapSyntaxArrGo f arr rem (i + 1) (acc.push (f arr[i]!))

private def stripSyntaxInfoGo : Nat → Syntax → Syntax
  | 0, s => s
  | fuel + 1, .node _ k args =>
    let args' := mapSyntaxArrGo (stripSyntaxInfoGo fuel) args args.size 0 (Array.mkEmpty args.size)
    .node .none k args'
  | _ + 1, .ident _ raw val pre => .ident .none raw val pre
  | _ + 1, .atom _ val => .atom .none val
  | _ + 1, .missing => .missing

@[noinline] private def failTac {α : Type} (msg : String) : TacticM α := do
  throw (.error (← getRef) (MessageData.ofFormat msg))

@[noinline] private def assignMV (g : MVarId) (v : Lean.Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx g v }

@[noinline, nospecialize] private def withMVarCtxMeta {α : Type} (g : MVarId) (k : MetaM α) :
    MetaM α := g.withContext k

@[noinline, nospecialize] private def tryRestore (k : TacticM Bool) : TacticM Bool := do
  let s ← saveState
  try
    if ← k then return true
    s.restore; return false
  catch _ => s.restore; return false

private def tryCloseFast : TacticM Bool := do
  let g ← getMainGoal
  if ← tryRestore (do g.assumption; replaceMainGoal []; return true) then return true
  if ← tryRestore (do withAssignableSyntheticOpaque g.applyRfl; replaceMainGoal []; return true)
  then return true
  if ← tryRestore (do
    let some pf ← withMVarCtxMeta g (proveClosedDecide? (← g.getType)) | return false
    assignMV g pf; replaceMainGoal []; return true) then return true
  tryRestore (do Elab.Tactic.Omega.omegaDefault; return (← getUnsolvedGoals).isEmpty)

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

end

public meta section

/-- Parse and evaluate a static tactic string with zero syntax quotation (safe in `meta`-only
modules without `fcRecipeExt` import visibility). -/
def evalTacticStr (src : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic ("(\n" ++ src ++ "\n)") "<fc>" with
  | .error err => failTac ("evalTacticStr: " ++ err)
  | .ok stx => withoutRecover (evalTactic (stripSyntaxInfoGo 65536 stx))

/-- Pure `c0_bound` tactic sequence (without importing `C0StepTactics`). -/
def runHeadBound : TacticM Unit := do
  if ← tryCloseFast then return
  evalTacticStr headBoundSlowStr

end

meta section

private def tryDivBound (hSide : MVarId) : TacticM Bool :=
  tryRestore do
    setGoals [hSide]
    try runHeadBound catch _ => evalTacticStr divBoundSlowStr
    return (← getUnsolvedGoals).isEmpty

private def tyVecF64DepthGo : Nat → Lean.Expr → MetaM (Option Nat)
  | 0, _ => pure none
  | fuel + 1, e => do
    let e := e.consumeMData.headBeta
    if e.isConstOf ``LeanQbe.T.f64 ||
        (e.isAppOfArity ``LeanQbe.T.Ty.float 1 &&
          (e.getArg! 0).consumeMData.isConstOf ``LeanQbe.T.Fmt.d) then
      return some 0
    if e.isAppOfArity ``LeanQbe.T.Ty.vec 2 then
      match pureNat? (e.getArg! 0), ← tyVecF64DepthGo fuel (e.getArg! 1) with
      | some k, some d => return some (k + d)
      | _, _ => return none
    if e.isAppOfArity ``LeanQbe.T.Ty.pair 2 then
      match ← tyVecF64DepthGo fuel (e.getArg! 0), ← tyVecF64DepthGo fuel (e.getArg! 1) with
      | some d1, some d2 => if d1 == d2 then return some (d1 + 1) else return none
      | _, _ => return none
    let e' ← whnfR e
    if e' != e then tyVecF64DepthGo fuel e' else return none

private def listElemsGo : Nat → Lean.Expr → Array Lean.Expr → Option (Array Lean.Expr)
  | 0, _, _ => none
  | fuel + 1, e, acc =>
    let e := e.consumeMData
    if e.isAppOfArity ``List.nil 1 then some acc
    else if e.isAppOfArity ``List.cons 3 then
      listElemsGo fuel (e.getArg! 2) (acc.push (e.getArg! 1))
    else none

private def buildVecF64Tree (elems : Array Lean.Expr) : Nat → Nat → Lean.Expr
  | 0, off => elems[off]!
  | k + 1, off =>
    let half := 2 ^ k
    let lo := buildVecF64Tree elems k off
    let hi := buildVecF64Tree elems k (off + half)
    let subTy := mkValTy (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec)
      (mkNatLit k) (Lean.mkConst ``LeanQbe.T.f64))
    Lean.mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) subTy subTy lo hi

private structure StepCtx where
  g    : MVarId
  pfx  : Array Lean.Expr
  k    : Lean.Expr
  isMk : Bool

private def mkTyBits (n : Lean.Expr) : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.bits) n

private def mkTyF64 : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``LeanQbe.T.Ty.float) (Lean.mkConst ``LeanQbe.T.Fmt.d)

private def isTyF64 (e : Lean.Expr) : Bool :=
  let e := e.consumeMData.headBeta
  e.isConstOf ``LeanQbe.T.f64 ||
    (e.isAppOfArity ``LeanQbe.T.Ty.float 1 &&
      (e.getArg! 0).consumeMData.isConstOf ``LeanQbe.T.Fmt.d)

private def isTyI64 (e : Lean.Expr) : Bool :=
  match tyBitsWidthExpr? e with | some (_, some 64) => true | _ => false

@[noinline] private def stepAssign1 (c : StepCtx) (lem : Name) (rest : Array Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let hk ← assignHead1 c.g lem (c.pfx ++ rest)
  return some [hk]

@[noinline] private def stepAssign1Intro2 (c : StepCtx) (lem : Name) (rest : Array Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let hk ← assignHead1 c.g lem (c.pfx ++ rest)
  let (_, hk') ← hk.introNP 2
  return some [hk']

@[noinline] private def stepUnaryBits (c : StepCtx) (suf : String) (nExpr a : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let va := reduceArgVal (mkTyBits nExpr) a
  stepAssign1 c (headLem c.isMk "op1" suf) #[nExpr, a, va, c.k, mkRefl0 (mkBvTy nExpr) va]

@[noinline] private def stepBinBits (c : StepCtx) (suf : String) (nExpr a b : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let bvTy := mkBvTy nExpr; let tBits := mkTyBits nExpr
  let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
  stepAssign1 c (headLem c.isMk "op2" suf)
    #[nExpr, a, b, va, vb, c.k, mkRefl0 bvTy va, mkRefl0 bvTy vb]

@[noinline] private def stepBinBool (c : StepCtx) (suf : String) (a b : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let boolTy := Lean.mkConst ``Bool; let tyBool := Lean.mkConst ``LeanQbe.T.Ty.bool
  let va := reduceArgVal tyBool a; let vb := reduceArgVal tyBool b
  stepAssign1 c (headLem c.isMk "op2" suf)
    #[a, b, va, vb, c.k, mkRefl0 boolTy va, mkRefl0 boolTy vb]

@[noinline] private def stepBinF64 (c : StepCtx) (suf : String) (a b : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let bv64Ty := mkBvTy (mkNatLit 64)
  let va := reduceArgVal mkTyF64 a; let vb := reduceArgVal mkTyF64 b
  stepAssign1Intro2 c (headLem c.isMk "op2" (suf ++ "_d"))
    #[a, b, va, vb, c.k, mkRefl0 bv64Ty va, mkRefl0 bv64Ty vb]

@[noinline] private def stepBinVecF64 (c : StepCtx) (suf : String) (d : Nat) (a b : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let dLit := mkNatLit d
  let vecTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec) dLit mkTyF64
  let vecValTy := mkValTy vecTy
  let va := reduceArgVal vecTy a; let vb := reduceArgVal vecTy b
  stepAssign1Intro2 c (headLem c.isMk "op2" (suf ++ "_vec"))
    #[dLit, a, b, va, vb, c.k, mkRefl0 vecValTy va, mkRefl0 vecValTy vb]

@[noinline] private def stepShift (c : StepCtx) (suf : String) (nExpr a b : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let bvTy := mkBvTy nExpr; let tBits := mkTyBits nExpr
  let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
  if let some (w, v) := bvLitVal? vb then
    let cLit := mkNatLit (v % w)
    let bVal := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Arg.val) tBits b
    let natTy := Lean.mkConst ``Nat
    let modLhs := Lean.mkApp6 (Lean.mkConst ``HMod.hMod [Level.zero, Level.zero, Level.zero])
      natTy natTy natTy
      (Lean.mkApp2 (Lean.mkConst ``instHMod [Level.zero]) natTy (Lean.mkConst ``Nat.instMod))
      (Lean.mkApp2 (Lean.mkConst ``BitVec.toNat) nExpr bVal) nExpr
    let eqProp := Lean.mkApp3 (Lean.mkConst ``Eq [Level.succ Level.zero]) natTy modLhs cLit
    if let some hcPf ← proveClosedDecide? eqProp then
      return ← stepAssign1 c (headLem c.isMk "op2" (suf ++ "_imm"))
        #[nExpr, a, b, va, cLit, c.k, mkRefl0 bvTy va, hcPf]
  stepBinBits c suf nExpr a b

@[noinline] private def stepCast (c : StepCtx) (suf : String) (isTrunc isSext : Bool)
    (nExpr wExpr a : Lean.Expr) : MetaM (Option (List MVarId)) := do
  let tIn := mkTyBits nExpr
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
      return ← stepAssign1 c (headLem c.isMk "op1" (suf ++ "_lit"))
        #[nExpr, wExpr, a, vLit, c.k, hlePf, hvPf]
  stepAssign1 c (headLem c.isMk "op1" suf)
    #[nExpr, wExpr, a, va, c.k, mkRefl0 (mkBvTy nExpr) va, hlePf]

@[noinline] private def stepUnaryFloat (c : StepCtx) (suf : String) (intro2 : Bool)
    (argTy a : Lean.Expr) : MetaM (Option (List MVarId)) := do
  if isTyF64 argTy then
    let va := reduceArgVal mkTyF64 a
    let lem := headLem c.isMk "op1" (suf ++ "_d")
    let rest := #[a, va, c.k, mkRefl0 (mkBvTy (mkNatLit 64)) va]
    if intro2 then stepAssign1Intro2 c lem rest else stepAssign1 c lem rest
  else if let some d ← tyVecF64DepthGo 65536 argTy then
    let dLit := mkNatLit d
    let vecTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec) dLit mkTyF64
    let va := reduceArgVal vecTy a
    let lem := headLem c.isMk "op1" (suf ++ "_vec")
    let rest := #[dLit, a, va, c.k, mkRefl0 (mkValTy vecTy) va]
    if intro2 then stepAssign1Intro2 c lem rest else stepAssign1 c lem rest
  else return none

@[noinline] private def stepUnaryMeta (c : StepCtx) (code a : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  let some nm := code.getAppFn.constName? | return none
  let some s := opCodeStr? nm | return none
  let boolTy := Lean.mkConst ``Bool; let tyBool := Lean.mkConst ``LeanQbe.T.Ty.bool
  match s, code.getAppNumArgs with
  | "copy", 1 | "declassify", 1 =>
    let t := code.getArg! 0; let va := reduceArgVal t a
    stepAssign1 c (headLem c.isMk "op1" s) #[t, a, va, c.k, mkRefl0 (mkValTy t) va]
  | "neg", 1 =>
    if let some (nE, _) := tyBitsWidthExpr? (code.getArg! 0) then stepUnaryBits c "neg" nE a
    else return none
  | "not", 1 =>
    let t := (code.getArg! 0).consumeMData.headBeta
    if t.isConstOf ``LeanQbe.T.Ty.bool then
      let va := reduceArgVal tyBool a
      stepAssign1 c (headLem c.isMk "op1" "not_bool") #[a, va, c.k, mkRefl0 boolTy va]
    else if let some (nE, _) := tyBitsWidthExpr? t then stepUnaryBits c "not_bits" nE a
    else return none
  | "clz", 1 | "ctz", 1 | "popcnt", 1 | "rbit", 1 =>
    stepUnaryBits c s (code.getArg! 0) a
  | "bswap", 1 =>
    if let some (nE, _) := tyBitsWidthExpr? (code.getArg! 0) then stepUnaryBits c "bswap" nE a
    else return none
  | "zext", 2 => stepCast c "zext" false false (code.getArg! 0) (code.getArg! 1) a
  | "sext", 2 => stepCast c "sext" false true (code.getArg! 0) (code.getArg! 1) a
  | "trunc", 2 => stepCast c "trunc" true false (code.getArg! 0) (code.getArg! 1) a
  | "ofBool", 1 =>
    let va := reduceArgVal tyBool a
    stepAssign1 c (headLem c.isMk "op1" "ofBool")
      #[code.getArg! 0, a, va, c.k, mkRefl0 boolTy va]
  | "prefetch", 1 =>
    if c.isMk then stepAssign1 c ``head_wp_prefetch #[code.getArg! 0, a, c.k] else return none
  | "bitcast", 3 =>
    let tSrc := code.getArg! 0; let tDst := code.getArg! 1
    let bv64Ty := mkBvTy (mkNatLit 64)
    if isTyF64 tSrc && isTyI64 tDst then
      let va := reduceArgVal mkTyF64 a
      stepAssign1 c (headLem c.isMk "op1" "bitcast_f64_i64") #[a, va, c.k, mkRefl0 bv64Ty va]
    else if isTyI64 tSrc && isTyF64 tDst then
      let va := reduceArgVal tSrc a
      stepAssign1 c (headLem c.isMk "op1" "bitcast_i64_f64") #[a, va, c.k, mkRefl0 bv64Ty va]
    else return none
  | "unpair", 2 =>
    let tyA := code.getArg! 0; let tyB := code.getArg! 1
    let vp := reduceArgVal (Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.pair) tyA tyB) a
    let v1 := reduceSmall (Lean.Expr.proj ``Prod 0 vp)
    let v2 := reduceSmall (Lean.Expr.proj ``Prod 1 vp)
    stepAssign1 c (headLem c.isMk "op1" "unpair")
      #[tyA, tyB, a, v1, v2, c.k, mkRefl0 (mkValTy tyA) v1, mkRefl0 (mkValTy tyB) v2]
  | "fneg", 1 | "fabs", 1 => stepUnaryFloat c s false (code.getArg! 0) a
  | "fsqrt", 1 => stepUnaryFloat c "fsqrt" true (code.getArg! 0) a
  | "uitofp", 2 | "sitofp", 2 =>
    if (code.getArg! 1).consumeMData.isConstOf ``LeanQbe.T.Fmt.d then
      let nE := code.getArg! 0
      let va := reduceArgVal (mkTyBits nE) a
      stepAssign1 c (headLem c.isMk "op1" (s ++ "_d")) #[nE, a, va, c.k, mkRefl0 (mkBvTy nE) va]
    else return none
  | _, _ => return none

@[noinline] private def stepBinaryMeta (c : StepCtx) (code a b : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  if let some (cmpNm, argTy) := unpackCmpCode? code then
    if argTy.isConstOf ``LeanQbe.T.Ty.bool then
      let boolTy := Lean.mkConst ``Bool; let tyBool := Lean.mkConst ``LeanQbe.T.Ty.bool
      let va := reduceArgVal tyBool a; let vb := reduceArgVal tyBool b
      return ← stepAssign1 c (headLem c.isMk "op2" "cmp_bool")
        #[Lean.mkConst cmpNm, a, b, va, vb, c.k, mkRefl0 boolTy va, mkRefl0 boolTy vb]
    else if let some (nE, _) := tyBitsWidthExpr? argTy then
      if let some cs := cmpOpStr? cmpNm then
        if isStdCmpOp cs then return ← stepBinBits c ("cmp_" ++ cs) nE a b
      let bvTy := mkBvTy nE; let tBits := mkTyBits nE
      let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
      return ← stepAssign1 c (headLem c.isMk "op2" "cmp_bits")
        #[Lean.mkConst cmpNm, nE, a, b, va, vb, c.k, mkRefl0 bvTy va, mkRefl0 bvTy vb]
  let some nm := code.getAppFn.constName? | return none
  let some s := opCodeStr? nm | return none
  let nArgs := code.getAppNumArgs
  if s == "fcmp" && nArgs == 4 then
    let argTy := (code.getArg! 1).consumeMData.headBeta
    let maskTy := (code.getArg! 2).consumeMData.headBeta
    if isTyF64 argTy && maskTy.isConstOf ``LeanQbe.T.Ty.bool then
      let bv64Ty := mkBvTy (mkNatLit 64)
      let va := reduceArgVal mkTyF64 a; let vb := reduceArgVal mkTyF64 b
      return ← stepAssign1 c (headLem c.isMk "op2" "fcmp_d")
        #[code.getArg! 0, a, b, va, vb, c.k, mkRefl0 bv64Ty va, mkRefl0 bv64Ty vb]
    return none
  if s == "mkpair" && nArgs == 2 then
    let tyA := code.getArg! 0; let tyB := code.getArg! 1
    let vx := reduceArgVal tyA a; let vy := reduceArgVal tyB b
    return ← stepAssign1 c (headLem c.isMk "op2" "mkpair")
      #[tyA, tyB, a, b, vx, vy, c.k, mkRefl0 (mkValTy tyA) vx, mkRefl0 (mkValTy tyB) vy]
  if nArgs != 1 then return none
  let arg0 := (code.getArg! 0).consumeMData.headBeta
  match s with
  | "add" | "sub" | "mul" =>
    if let some (nE, _) := tyBitsWidthExpr? arg0 then stepBinBits c s nE a b else return none
  | "and" | "or" | "xor" =>
    if arg0.isConstOf ``LeanQbe.T.Ty.bool then stepBinBool c (s ++ "_bool") a b
    else if let some (nE, _) := tyBitsWidthExpr? arg0 then stepBinBits c s nE a b
    else return none
  | "shl" | "lshr" | "ashr" | "rotl" | "rotr" =>
    if let some (nE, _) := tyBitsWidthExpr? arg0 then stepShift c s nE a b else return none
  | "udiv0" | "sdiv0" | "urem0" | "srem0" | "umulw" => stepBinBits c s arg0 a b
  | "fadd" | "fsub" | "fmul" | "fdiv" =>
    if isTyF64 arg0 then stepBinF64 c s a b
    else if let some d ← tyVecF64DepthGo 65536 arg0 then stepBinVecF64 c s d a b
    else return none
  | _ => return none

@[noinline] private def stepDivTac (c : StepCtx) (suf : String) (nExpr a b : Lean.Expr) :
    TacticM (Option (List MVarId)) := do
  let bvTy := mkBvTy nExpr; let tBits := mkTyBits nExpr
  let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
  let (hSide, hk) ← assignHead2 c.g (headLem c.isMk "op2" suf)
    (c.pfx ++ #[nExpr, a, b, va, vb, c.k, mkRefl0 bvTy va, mkRefl0 bvTy vb])
  let sideClosed ← tryDivBound hSide
  return some (if sideClosed then [hk] else [hSide, hk])

@[noinline] private def stepTernaryMeta (c : StepCtx) (code a b cArg : Lean.Expr) :
    MetaM (Option (List MVarId)) := do
  if code.getAppNumArgs != 1 then return none
  let some nm := code.getAppFn.constName? | return none
  let some s := opCodeStr? nm | return none
  let arg0 := code.getArg! 0
  let boolTy := Lean.mkConst ``Bool; let tyBool := Lean.mkConst ``LeanQbe.T.Ty.bool
  match s with
  | "fshl" | "fshr" =>
    let bvTy := mkBvTy arg0; let tBits := mkTyBits arg0
    let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
    let vc := reduceArgVal tBits cArg
    stepAssign1 c (headLem c.isMk "op3" s)
      #[arg0, a, b, cArg, va, vb, vc, c.k, mkRefl0 bvTy va, mkRefl0 bvTy vb, mkRefl0 bvTy vc]
  | "select" =>
    let valTy := mkValTy arg0
    let vc := reduceArgVal tyBool a; let va := reduceArgVal arg0 b; let vb := reduceArgVal arg0 cArg
    stepAssign1 c (headLem c.isMk "op3" "select")
      #[arg0, a, b, cArg, vc, va, vb, c.k, mkRefl0 boolTy vc, mkRefl0 valTy va, mkRefl0 valTy vb]
  | "addc" | "subb" =>
    let bvTy := mkBvTy arg0; let tBits := mkTyBits arg0
    let va := reduceArgVal tBits a; let vb := reduceArgVal tBits b
    let vc := reduceArgVal tyBool cArg
    stepAssign1 c (headLem c.isMk "op3" s)
      #[arg0, a, b, cArg, va, vb, vc, c.k, mkRefl0 bvTy va, mkRefl0 bvTy vb, mkRefl0 boolTy vc]
  | "ffma" =>
    if isTyF64 arg0 then
      let bv64Ty := mkBvTy (mkNatLit 64)
      let va := reduceArgVal mkTyF64 a; let vb := reduceArgVal mkTyF64 b
      let vc := reduceArgVal mkTyF64 cArg
      stepAssign1Intro2 c (headLem c.isMk "op3" "ffma_d")
        #[a, b, cArg, va, vb, vc, c.k, mkRefl0 bv64Ty va, mkRefl0 bv64Ty vb, mkRefl0 bv64Ty vc]
    else if let some d ← tyVecF64DepthGo 65536 arg0 then
      let dLit := mkNatLit d
      let vecTy := Lean.mkApp2 (Lean.mkConst ``LeanQbe.T.Ty.vec) dLit mkTyF64
      let vecValTy := mkValTy vecTy
      let va := reduceArgVal vecTy a; let vb := reduceArgVal vecTy b
      let vc := reduceArgVal vecTy cArg
      stepAssign1Intro2 c (headLem c.isMk "op3" "ffma_vec")
        #[dLit, a, b, cArg, va, vb, vc, c.k,
          mkRefl0 vecValTy va, mkRefl0 vecValTy vb, mkRefl0 vecValTy vc]
    else return none
  | _ => return none

end

public meta section

def tyVecF64Depth? (e : Lean.Expr) : MetaM (Option Nat) := tyVecF64DepthGo 65536 e

def vecF64BoundProof (d : Nat) : MetaM Lean.Expr := do
  let lhs ← mkAppM ``HMul.hMul #[mkNatLit 8, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit d]]
  let rhs ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
  mkDecideProof (← mkAppM ``LE.le #[lhs, rhs])

def evalVecF64OfList (d : Nat) (ys : Lean.Expr) : Lean.Expr :=
  match listElemsGo 65536 ys #[] with
  | some elems =>
    if elems.size == 2 ^ d then buildVecF64Tree elems d 0
    else Lean.mkApp2 (Lean.mkConst ``FC.Head.vecF64OfList) (mkNatLit d) ys
  | none => Lean.mkApp2 (Lean.mkConst ``FC.Head.vecF64OfList) (mkNatLit d) ys

/-- Step a single `Expr.let_` directly in `O(1)` without calling `MVarId.change`. -/
def stepLetHead (g : MVarId) (wpArgs : Array Lean.Expr) (op k : Lean.Expr) :
    TacticM (Option (List MVarId)) := do
  let some (form, code, opArgs) := unpackOp? op | return none
  let isMk := match form with | .mk => true | _ => false
  let c : StepCtx := {
    g
    pfx := #[wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!]
    k
    isMk
  }
  match form, opArgs.size with
  | .op1, 1 | .mk, 1 => stepUnaryMeta c code opArgs[0]!
  | .op2, 2 | .mk, 2 =>
    if code.getAppNumArgs == 1 then
      if let some s := code.getAppFn.constName?.bind opCodeStr? then
        if s == "udiv" || s == "urem" || s == "sdiv" || s == "srem" then
          return ← stepDivTac c s (code.getArg! 0).consumeMData.headBeta opArgs[0]! opArgs[1]!
    stepBinaryMeta c code opArgs[0]! opArgs[1]!
  | .op3, 3 | .mk, 3 => stepTernaryMeta c code opArgs[0]! opArgs[1]! opArgs[2]!
  | _, _ => return none

end

end FC.Head
