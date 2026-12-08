/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Stage1.HashCons
public import LeanQbe.T.Examples.Cpc.Stage1.Holes
public import Std.Data.HashMap

/-!
# CPC Stage-1 Bottom-Up `EVAL1` Constant-Folding Splitter (`Cpc.Stage1.Eval1Split`)

Implements Ruling 2 (#20) and PR 1.12 decomposition of CPC `:rule evaluate` steps:
- The verified C0 kernel and `Cpc.Ref` only provide single-operator constant folding
  (`StepOpc.eval1`, opcode `0x0070`) — zero recursion and zero memo table inside C0.
- `Eval1Split` walks the Stage-1 DAG term bottom-up with a `TermId`-keyed memo table
  (preserving `O(|DAG|)` sharing without exponential AST unfolding), emitting:
  - cached `refl` steps (`= c c`) only for unchanged operands of congruence nodes,
  - `cong` / `nary_cong` steps lifting child evaluations into a shallow single-op term,
  - single-operator `eval1` steps (`= op(v_0, ..., v_{k-1}) resVal`), and
  - `trans` chains combining congruence and `eval1` into `(= origTerm finalVal)`.
- Depth-1 terms already having canonical literal operands (and `(@bvsize t)` over symbolic
  terms) lower directly into 1 single `eval1` step with zero `cong`/`trans` overhead.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- Canonical runtime value folded by single-operator `eval1`. -/
public inductive EvalVal where
  | bool (b : Bool)
  | int (z : Int)
  | rat (isNeg : Bool) (numMag denMag : Nat)
  | bv (width : Nat) (val : Nat)
  | char (cp : UInt32)
  | str (chars : Array UInt32)
  deriving BEq, Repr, Inhabited

/-- Summary returned by `splitEvaluate`: updated arena, emitted steps, final fact & value. -/
public structure EvalSplitResult where
  arena : DagArena
  steps : Array LoweredStep
  finalFactId : UInt32
  finalValTid : UInt32
  eval1Count : Nat := 0
  congCount : Nat := 0
  naryCongCount : Nat := 0
  transCount : Nat := 0
  reflCount : Nat := 0
  deriving Inhabited

private def maxEvalBvWidth : Nat := 4096

private def normRatVal (isNeg : Bool) (numMag denMag : Nat) : Option EvalVal :=
  if denMag == 0 then
    none
  else if numMag == 0 then
    some (.rat false 0 1)
  else
    let g := Nat.gcd numMag denMag
    some (.rat isNeg (numMag / g) (denMag / g))

private def decodeRatLimbs? (op : NodeOp) (limbs : Array UInt64) : Option EvalVal := do
  if limbs.isEmpty then
    some (.rat false 0 1)
  else
    let pLen := limbs[0]!.toNat
    if pLen == 0 || 1 + pLen >= limbs.size then
      none
    else
      let pMag := limbsLEToNat (limbs.extract 1 (1 + pLen))
      let qMag := limbsLEToNat (limbs.extract (1 + pLen) limbs.size)
      normRatVal (op == .ratNeg) pMag qMag

/-- Decode `tid` when it is already a canonical constant literal node (`bool`, `int`,
`rat`, `bv`, `char`, `str`, `seq.empty` of `Char`). -/
public def decodeLitVal? (arena : DagArena) (tid : UInt32) : Option EvalVal := do
  let node ← arena.nodes[tid.toNat]?
  match node.op, node.payload with
  | .boolTrue, .inline0 => some (.bool true)
  | .boolFalse, .inline0 => some (.bool false)
  | .intPos, .literal limbs => some (.int (limbsLEToNat limbs : Int))
  | .intNeg, .literal limbs => some (.int (-(limbsLEToNat limbs : Int)))
  | .ratPos, .literal limbs | .ratNeg, .literal limbs => decodeRatLimbs? node.op limbs
  | .bvLit, .literal limbs =>
    let sd ← arena.sortDesc? node.sortId
    match sd with
    | .bv w =>
      let wNat := w.toNat
      if wNat == 0 || wNat > maxEvalBvWidth then
        none
      else
        some (.bv wNat ((limbsLEToNat limbs) % (1 <<< wNat)))
    | _ => none
  | .charLit, .literal #[cp] => some (.char cp.toUInt32)
  | .strLit, .literal limbs => some (.str (limbs.map UInt64.toUInt32))
  | .seqEmpty, .inline0 =>
    let sd ← arena.sortDesc? node.sortId
    match sd with
    | .seq elemSid =>
      let esd ← arena.sortDesc? elemSid
      if esd == .char then some (.str #[]) else none
    | _ => none
  | _, _ => none

/-- Intern an `EvalVal` as its canonical literal node in `arena`. -/
public def internEvalVal (arena : DagArena) : EvalVal → Except String (DagArena × UInt32)
  | .bool b => pure (arena.internBoolLit b)
  | .int z => pure (arena.internIntLit z)
  | .rat isNeg p q => arena.internRatLit isNeg p q
  | .bv w v =>
    if w == 0 || w > maxEvalBvWidth then
      throw s!"EVAL1 BitVec width out of supported range: {w}"
    else
      arena.internBvLit w (v % (1 <<< w))
  | .char cp => arena.internCharLit cp
  | .str chars => pure (arena.internStrLit chars)

private def ratToSigned (isNeg : Bool) (p q : Nat) : Int × Int :=
  (if isNeg then -(p : Int) else (p : Int), (q : Int))

private def evalRatBin (op : Int → Int → Int → Int → Int × Int)
    (neg1 : Bool) (p1 q1 : Nat) (neg2 : Bool) (p2 q2 : Nat) : Option EvalVal :=
  let (n1, d1) := ratToSigned neg1 p1 q1
  let (n2, d2) := ratToSigned neg2 p2 q2
  let (nr, dr) := op n1 d1 n2 d2
  if dr == 0 then
    none
  else if dr < 0 then
    let numNeg := nr > 0
    normRatVal numNeg nr.natAbs dr.natAbs
  else
    normRatVal (nr < 0) nr.natAbs dr.natAbs

private def findSubarrayFrom (hay needle : Array UInt32) (start : Nat) : Option Nat := Id.run do
  if needle.isEmpty || start + needle.size > hay.size then
    return none
  let limit := hay.size + 1 - needle.size
  for i in [start:limit] do
    let mut matched := true
    for j in [0:needle.size] do
      if hay[i + j]! != needle[j]! then
        matched := false
        break
    if matched then
      return some i
  return none

private def seqExtractSlice (xs : Array UInt32) (i j : Int) : Array UInt32 :=
  if i < 0 || j ≤ 0 then
    #[]
  else
    let start := i.toNat
    if start >= xs.size then
      #[]
    else
      let stop := min xs.size (start + j.toNat)
      xs.extract start stop

private def seqReplaceFirst (hay pat repl : Array UInt32) : Array UInt32 :=
  if pat.isEmpty then
    repl ++ hay
  else
    match findSubarrayFrom hay pat 0 with
    | some idx =>
      hay.extract 0 idx ++ repl ++ hay.extract (idx + pat.size) hay.size
    | none => hay

private def seqReplaceAllAcc (hay pat repl : Array UInt32) : Array UInt32 := Id.run do
  if pat.isEmpty then
    return hay
  let mut out : Array UInt32 := #[]
  let mut pos : Nat := 0
  let limit := hay.size
  while pos <= limit do
    match findSubarrayFrom hay pat pos with
    | some idx =>
      out := out ++ hay.extract pos idx ++ repl
      pos := idx + pat.size
    | none =>
      out := out ++ hay.extract pos hay.size
      break
  return out

private def lexLtChars (xs ys : Array UInt32) : Bool := Id.run do
  let n := min xs.size ys.size
  for i in [0:n] do
    if xs[i]! != ys[i]! then
      return xs[i]! < ys[i]!
  return xs.size < ys.size

private def lexLeChars (xs ys : Array UInt32) : Bool :=
  xs == ys || lexLtChars xs ys

private def evalEqAll (vals : List EvalVal) : Option EvalVal :=
  match vals with
  | [] | [_] => none
  | [x, y] => some (.bool (x == y))
  | x :: rest => some (.bool (rest.all (· == x)))

private def evalDistinctAll (vals : List EvalVal) : Option EvalVal :=
  let rec go : List EvalVal → Bool
    | [] => true
    | v :: vs => vs.all (· != v) && go vs
  if vals.length < 2 then none else some (.bool (go vals))

private def intVals? (cvals : Array (Option EvalVal)) : Option (Array Int) := do
  let mut out : Array Int := Array.emptyWithCapacity cvals.size
  for cv in cvals do
    let some (.int z) := cv | none
    out := out.push z
  return out

private def boolVals? (cvals : Array (Option EvalVal)) : Option (Array Bool) := do
  let mut out : Array Bool := Array.emptyWithCapacity cvals.size
  for cv in cvals do
    let some (.bool b) := cv | none
    out := out.push b
  return out

private def ratVals? (cvals : Array (Option EvalVal)) :
    Option (Array (Bool × Nat × Nat)) := do
  let mut out : Array (Bool × Nat × Nat) := Array.emptyWithCapacity cvals.size
  for cv in cvals do
    let some (.rat neg p q) := cv | none
    out := out.push (neg, p, q)
  return out

private def bvSameWidthVals? (cvals : Array (Option EvalVal)) :
    Option (Nat × Array Nat) := do
  if cvals.isEmpty then none
  let some (.bv w0 x0) := cvals[0]! | none
  if w0 == 0 || w0 > maxEvalBvWidth then none
  let mut out : Array Nat := Array.emptyWithCapacity cvals.size
  out := out.push x0
  for i in [1:cvals.size] do
    let some (.bv wi xi) := cvals[i]! | none
    if wi != w0 then none
    out := out.push xi
  return (w0, out)

private def evalCoreIntOp (op : NodeOp) (cvals : Array (Option EvalVal)) : Option EvalVal :=
  match op with
  | .not =>
    match cvals with
    | #[some (.bool b)] => some (.bool (!b))
    | _ => none
  | .and => do
    let bs ← boolVals? cvals
    if bs.size < 2 then none
    some (.bool (bs.foldl (· && ·) true))
  | .or => do
    let bs ← boolVals? cvals
    if bs.size < 2 then none
    some (.bool (bs.foldl (· || ·) false))
  | .xor => do
    let bs ← boolVals? cvals
    if bs.size < 2 then none
    some (.bool (bs.foldl (· != ·) false))
  | .implies =>
    match cvals with
    | #[some (.bool a), some (.bool b)] => some (.bool (!a || b))
    | _ => none
  | .eq => do
    let vs ← cvals.toList.mapM id
    evalEqAll vs
  | .distinct => do
    let vs ← cvals.toList.mapM id
    evalDistinctAll vs
  | .neg =>
    match cvals with
    | #[some (.int z)] => some (.int (-z))
    | #[some (.rat neg p q)] => normRatVal (!neg) p q
    | _ => none
  | .abs =>
    match cvals with
    | #[some (.int z)] => some (.int (if z < 0 then -z else z))
    | #[some (.rat _ p q)] => normRatVal false p q
    | _ => none
  | .add =>
    match intVals? cvals with
    | some zs =>
      if zs.size < 2 then none else some (.int (zs.foldl (· + ·) 0))
    | none => do
      let rs ← ratVals? cvals
      if rs.size < 2 then none
      let mut acc := rs[0]!
      for i in [1:rs.size] do
        let (neg1, p1, q1) := acc
        let (neg2, p2, q2) := rs[i]!
        let some (.rat nr pr qr) := evalRatBin
          (fun n1 d1 n2 d2 => (n1 * d2 + n2 * d1, d1 * d2)) neg1 p1 q1 neg2 p2 q2 | none
        acc := (nr, pr, qr)
      some (.rat acc.1 acc.2.1 acc.2.2)
  | .mul =>
    match intVals? cvals with
    | some zs =>
      if zs.size < 2 then none else some (.int (zs.foldl (· * ·) 1))
    | none => do
      let rs ← ratVals? cvals
      if rs.size < 2 then none
      let mut acc := rs[0]!
      for i in [1:rs.size] do
        let (neg1, p1, q1) := acc
        let (neg2, p2, q2) := rs[i]!
        let some (.rat nr pr qr) := evalRatBin
          (fun n1 d1 n2 d2 => (n1 * n2, d1 * d2)) neg1 p1 q1 neg2 p2 q2 | none
        acc := (nr, pr, qr)
      some (.rat acc.1 acc.2.1 acc.2.2)
  | .sub =>
    match cvals with
    | #[some (.int a), some (.int b)] => some (.int (a - b))
    | #[some (.rat n1 p1 q1), some (.rat n2 p2 q2)] =>
      evalRatBin (fun a da b db => (a * db - b * da, da * db)) n1 p1 q1 n2 p2 q2
    | _ => none
  | .intDiv =>
    match cvals with
    | #[some (.int a), some (.int b)] => if b == 0 then none else some (.int (a.ediv b))
    | _ => none
  | .intMod =>
    match cvals with
    | #[some (.int a), some (.int b)] => if b == 0 then none else some (.int (a.emod b))
    | _ => none
  | .intDivTotal =>
    match cvals with
    | #[some (.int a), some (.int b)] =>
      some (.int (if b == 0 then 0 else a.ediv b))
    | _ => none
  | .intModTotal =>
    match cvals with
    | #[some (.int a), some (.int b)] =>
      some (.int (if b == 0 then a else a.emod b))
    | _ => none
  | .realDiv =>
    match cvals with
    | #[some (.rat _ _ _), some (.rat _ 0 _)] => none
    | #[some (.rat n1 p1 q1), some (.rat n2 p2 q2)] =>
      evalRatBin (fun a da b db => (a * db, da * b)) n1 p1 q1 n2 p2 q2
    | _ => none
  | .realDivTotal =>
    match cvals with
    | #[some (.rat _ _ _), some (.rat _ 0 _)] => some (.rat false 0 1)
    | #[some (.rat n1 p1 q1), some (.rat n2 p2 q2)] =>
      evalRatBin (fun a da b db => (a * db, da * b)) n1 p1 q1 n2 p2 q2
    | _ => none
  | .lt | .le | .gt | .ge =>
    match cvals with
    | #[some (.int a), some (.int b)] =>
      let res := match op with
        | .lt => decide (a < b)
        | .le => decide (a ≤ b)
        | .gt => decide (a > b)
        | _ => decide (a ≥ b)
      some (.bool res)
    | #[some (.rat n1 p1 q1), some (.rat n2 p2 q2)] =>
      let (a, da) := ratToSigned n1 p1 q1
      let (b, db) := ratToSigned n2 p2 q2
      let lhs := a * db
      let rhs := b * da
      let res := match op with
        | .lt => decide (lhs < rhs)
        | .le => decide (lhs ≤ rhs)
        | .gt => decide (lhs > rhs)
        | _ => decide (lhs ≥ rhs)
      some (.bool res)
    | _ => none
  | .intPow2 =>
    match cvals with
    | #[some (.int z)] =>
      if z < 0 then some (.int 0)
      else if z > 4096 then none
      else some (.int ((1 <<< z.toNat : Nat) : Int))
    | _ => none
  | .intLog2 =>
    match cvals with
    | #[some (.int z)] =>
      if z ≤ 0 then some (.int 0)
      else some (.int (Nat.log2 z.toNat : Int))
    | _ => none
  | .intIsPow2 =>
    match cvals with
    | #[some (.int z)] =>
      if z ≤ 0 then some (.bool false)
      else
        let n := z.toNat
        some (.bool ((n &&& (n - 1)) == 0))
    | _ => none
  | .intDivisible =>
    match cvals with
    | #[some (.int d), some (.int a)] =>
      if d == 0 then some (.bool (a == 0))
      else some (.bool (a.emod d.natAbs == 0))
    | _ => none
  | .toReal =>
    match cvals with
    | #[some (.int z)] => normRatVal (z < 0) z.natAbs 1
    | _ => none
  | .toInt =>
    match cvals with
    | #[some (.rat neg p q)] =>
      let (n, d) := ratToSigned neg p q
      some (.int (n.ediv d))
    | _ => none
  | .isInt =>
    match cvals with
    | #[some (.rat _ _ q)] => some (.bool (q == 1))
    | _ => none
  | _ => none

private def evalBvOp (arena : DagArena) (op : NodeOp)
    (childTids : Array UInt32) (cvals : Array (Option EvalVal)) : Option EvalVal := do
  match op with
  | .bvSize =>
    if childTids.size != 1 then none
    let sid ← arena.nodeSort? childTids[0]!
    let sd ← arena.sortDesc? sid
    match sd with
    | .bv w => some (.int (w.toNat : Int))
    | _ => none
  | .bvNot =>
    match cvals with
    | #[some (.bv w x)] => some (.bv w (~~~(BitVec.ofNat w x)).toNat)
    | _ => none
  | .bvNeg =>
    match cvals with
    | #[some (.bv w x)] => some (.bv w (-(BitVec.ofNat w x)).toNat)
    | _ => none
  | .bvNego =>
    match cvals with
    | #[some (.bv w x)] => some (.bool (BitVec.ofNat w x).negOverflow)
    | _ => none
  | .ubvToInt =>
    match cvals with
    | #[some (.bv _ x)] => some (.int (x : Int))
    | _ => none
  | .sbvToInt =>
    match cvals with
    | #[some (.bv w x)] => some (.int (BitVec.ofNat w x).toInt)
    | _ => none
  | .atBv =>
    match childTids, cvals with
    | #[_, wTid], #[some (.int z), _] =>
      let w ← arena.nonNegIntLit? wTid
      if w == 0 || w > maxEvalBvWidth then none
      some (.bv w (BitVec.ofInt w z).toNat)
    | _, _ => none
  | .intToBv =>
    match childTids, cvals with
    | #[wTid, _], #[_, some (.int z)] =>
      let w ← arena.nonNegIntLit? wTid
      if w == 0 || w > maxEvalBvWidth then none
      some (.bv w (BitVec.ofInt w z).toNat)
    | _, _ => none
  | .bvAnd | .bvOr | .bvXor | .bvAdd | .bvMul =>
    let (w, xs) ← bvSameWidthVals? cvals
    if xs.size < 2 then none
    let mut acc := BitVec.ofNat w xs[0]!
    for i in [1:xs.size] do
      let cur := BitVec.ofNat w xs[i]!
      acc := match op with
        | .bvAnd => acc &&& cur
        | .bvOr => acc ||| cur
        | .bvXor => acc ^^^ cur
        | .bvAdd => acc + cur
        | _ => acc * cur
    some (.bv w acc.toNat)
  | .bvNand | .bvNor | .bvXnor | .bvSub
  | .bvUdiv | .bvUrem | .bvSdiv | .bvSrem | .bvSmod
  | .bvShl | .bvLshr | .bvAshr =>
    match cvals with
    | #[some (.bv w1 x), some (.bv w2 y)] =>
      if w1 != w2 || w1 == 0 || w1 > maxEvalBvWidth then none
      let a := BitVec.ofNat w1 x
      let b := BitVec.ofNat w1 y
      let r : BitVec w1 := match op with
        | .bvNand => ~~~(a &&& b)
        | .bvNor => ~~~(a ||| b)
        | .bvXnor => ~~~(a ^^^ b)
        | .bvSub => a - b
        | .bvUdiv => BitVec.smtUDiv a b
        | .bvUrem => BitVec.umod a b
        | .bvSdiv => BitVec.smtSDiv a b
        | .bvSrem => BitVec.srem a b
        | .bvSmod => BitVec.smod a b
        | .bvShl => a <<< b.toNat
        | .bvLshr => a >>> b.toNat
        | _ => a.sshiftRight b.toNat
      some (.bv w1 r.toNat)
    | _ => none
  | .bvComp =>
    match cvals with
    | #[some (.bv w1 x), some (.bv w2 y)] =>
      if w1 != w2 || w1 == 0 || w1 > maxEvalBvWidth then none
      some (.bv 1 (if x == y then 1 else 0))
    | _ => none
  | .bvConcat =>
    if cvals.size < 2 then none
    let mut totalW : Nat := 0
    let mut acc : Nat := 0
    for cv in cvals do
      let some (.bv w x) := cv | none
      if w == 0 || totalW + w > maxEvalBvWidth then none
      totalW := totalW + w
      acc := (acc <<< w) ||| x
    some (.bv totalW acc)
  | .bvExtract =>
    match childTids, cvals with
    | #[hiTid, loTid, _], #[_, _, some (.bv w x)] =>
      let hi ← arena.nonNegIntLit? hiTid
      let lo ← arena.nonNegIntLit? loTid
      if !(lo ≤ hi && hi < w) || w > maxEvalBvWidth then none
      let outW := hi - lo + 1
      let v := ((BitVec.ofNat w x).extractLsb hi lo).toNat
      some (.bv outW v)
    | _, _ => none
  | .bvZeroExt | .bvSignExt =>
    match childTids, cvals with
    | #[kTid, _], #[_, some (.bv w x)] =>
      let k ← arena.nonNegIntLit? kTid
      if w == 0 || w + k > maxEvalBvWidth then none
      let a := BitVec.ofNat w x
      let r := if op == .bvZeroExt then a.zeroExtend (w + k) else a.signExtend (w + k)
      some (.bv (w + k) r.toNat)
    | _, _ => none
  | .bvRepeat =>
    match childTids, cvals with
    | #[kTid, _], #[_, some (.bv w x)] =>
      let k ← arena.nonNegIntLit? kTid
      if k == 0 || w == 0 || k * w > maxEvalBvWidth then none
      let r := (BitVec.ofNat w x).replicate k
      some (.bv (k * w) r.toNat)
    | _, _ => none
  | .bvRotateLeft | .bvRotateRight =>
    match childTids, cvals with
    | #[kTid, _], #[_, some (.bv w x)] =>
      let k ← arena.nonNegIntLit? kTid
      if w == 0 || w > maxEvalBvWidth then none
      let a := BitVec.ofNat w x
      let r := if op == .bvRotateLeft then a.rotateLeft k else a.rotateRight k
      some (.bv w r.toNat)
    | _, _ => none
  | .bvUlt | .bvUle | .bvUgt | .bvUge | .bvSlt | .bvSle | .bvSgt | .bvSge
  | .bvUaddo | .bvSaddo | .bvUmulo | .bvSmulo | .bvUsubo | .bvSsubo | .bvSdivo =>
    match cvals with
    | #[some (.bv w1 x), some (.bv w2 y)] =>
      if w1 != w2 || w1 == 0 || w1 > maxEvalBvWidth then none
      let a := BitVec.ofNat w1 x
      let b := BitVec.ofNat w1 y
      let res := match op with
        | .bvUlt => a.ult b
        | .bvUle => a.ule b
        | .bvUgt => b.ult a
        | .bvUge => b.ule a
        | .bvSlt => a.slt b
        | .bvSle => a.sle b
        | .bvSgt => b.slt a
        | .bvSge => b.sle a
        | .bvUaddo => a.uaddOverflow b
        | .bvSaddo => a.saddOverflow b
        | .bvUsubo => a.usubOverflow b
        | .bvSsubo => a.ssubOverflow b
        | .bvUmulo => a.umulOverflow b
        | .bvSmulo => a.smulOverflow b
        | _ => a.sdivOverflow b
      some (.bool res)
    | _ => none
  | _ => none

private def evalStrOp (op : NodeOp) (cvals : Array (Option EvalVal)) : Option EvalVal :=
  match op with
  | .seqUnit =>
    match cvals with
    | #[some (.char cp)] => some (.str #[cp])
    | _ => none
  | .seqLen =>
    match cvals with
    | #[some (.str s)] => some (.int (s.size : Int))
    | _ => none
  | .seqRev =>
    match cvals with
    | #[some (.str s)] => some (.str s.reverse)
    | _ => none
  | .strToCode =>
    match cvals with
    | #[some (.str s)] =>
      some (.int (if s.size == 1 then (s[0]!.toNat : Int) else -1))
    | _ => none
  | .strToUpper =>
    match cvals with
    | #[some (.str s)] =>
      some (.str (s.map fun cp =>
        if cp.toNat < 128 then (Char.toUpper (Char.ofNat cp.toNat)).toNat.toUInt32 else cp))
    | _ => none
  | .strToLower =>
    match cvals with
    | #[some (.str s)] =>
      some (.str (s.map fun cp =>
        if cp.toNat < 128 then (Char.toLower (Char.ofNat cp.toNat)).toNat.toUInt32 else cp))
    | _ => none
  | .strIsDigit =>
    match cvals with
    | #[some (.str s)] =>
      some (.bool (s.size == 1 && 0x30 ≤ s[0]!.toNat && s[0]!.toNat ≤ 0x39))
    | _ => none
  | .seqConcat => Id.run do
    if cvals.size < 2 then return none
    let mut acc : Array UInt32 := #[]
    for cv in cvals do
      let some (.str s) := cv | return none
      acc := acc ++ s
    return some (.str acc)
  | .seqContains =>
    match cvals with
    | #[some (.str x), some (.str y)] =>
      some (.bool (y.isEmpty || (findSubarrayFrom x y 0).isSome))
    | _ => none
  | .seqPrefixOf =>
    match cvals with
    | #[some (.str p), some (.str s)] =>
      some (.bool (p.size ≤ s.size && s.extract 0 p.size == p))
    | _ => none
  | .seqSuffixOf =>
    match cvals with
    | #[some (.str p), some (.str s)] =>
      some (.bool (p.size ≤ s.size && s.extract (s.size - p.size) s.size == p))
    | _ => none
  | .seqExtract =>
    match cvals with
    | #[some (.str s), some (.int i), some (.int j)] =>
      some (.str (seqExtractSlice s i j))
    | _ => none
  | .seqAt =>
    match cvals with
    | #[some (.str s), some (.int i)] =>
      some (.str (seqExtractSlice s i 1))
    | _ => none
  | .seqReplace =>
    match cvals with
    | #[some (.str s), some (.str p), some (.str r)] =>
      some (.str (seqReplaceFirst s p r))
    | _ => none
  | .seqReplaceAll =>
    match cvals with
    | #[some (.str s), some (.str p), some (.str r)] =>
      some (.str (seqReplaceAllAcc s p r))
    | _ => none
  | .strLt =>
    match cvals with
    | #[some (.str x), some (.str y)] => some (.bool (lexLtChars x y))
    | _ => none
  | .strLe =>
    match cvals with
    | #[some (.str x), some (.str y)] => some (.bool (lexLeChars x y))
    | _ => none
  | _ => none

/-- Evaluate a single depth-1 operator application given decoded child constant values. -/
public def evalSingleOp (arena : DagArena) (op : NodeOp)
    (childTids : Array UInt32) (childVals : Array (Option EvalVal)) : Option EvalVal :=
  match evalCoreIntOp op childVals with
  | some v => some v
  | none =>
    match evalBvOp arena op childTids childVals with
    | some v => some v
    | none => evalStrOp op childVals

private def indexWindow : NodeOp → Nat × Nat
  | .atBv => (0, 1)
  | .bvExtract => (2, 0)
  | .bvZeroExt | .bvSignExt | .bvRepeat | .bvRotateLeft | .bvRotateRight
  | .intToBv | .intDivisible => (1, 0)
  | _ => (0, 0)

private def isVariadicCongOp (op : NodeOp) (nChildren : Nat) : Bool :=
  match op with
  | .and | .or | .xor | .add | .mul | .bvAnd | .bvOr | .bvXor
  | .bvAdd | .bvMul | .bvConcat | .seqConcat => true
  | .distinct => nChildren ≥ 3
  | _ => false

private structure SplitState where
  arena : DagArena
  baseFactId : UInt32
  steps : Array LoweredStep := #[]
  memo : Std.HashMap UInt32 (UInt32 × Option UInt32) := {}
  reflMemo : Std.HashMap UInt32 UInt32 := {}
  eval1Count : Nat := 0
  congCount : Nat := 0
  naryCongCount : Nat := 0
  transCount : Nat := 0
  reflCount : Nat := 0

private def pushSplitStep (st : SplitState) (s : LoweredStep) : SplitState × UInt32 :=
  let fid := st.baseFactId + st.steps.size.toUInt32
  ({ st with steps := st.steps.push s }, fid)

private def ensureRefl (st : SplitState) (tid : UInt32) : Except String (SplitState × UInt32) := do
  if let some fid := st.reflMemo[tid]? then
    return (st, fid)
  let (arena', eqTid) ← st.arena.internOp .eq #[tid, tid]
  let fid := st.baseFactId + st.steps.size.toUInt32
  let step : LoweredStep :=
    { opc := .refl, concl := eqTid, premises := #[], args := #[.termId tid] }
  return ({ st with
    arena := arena'
    steps := st.steps.push step
    reflMemo := st.reflMemo.insert tid fid
    reflCount := st.reflCount + 1 }, fid)

private def internSameOp (arena : DagArena) (node : NodeKey) (cs : Array UInt32) :
    Except String (DagArena × UInt32) :=
  match node.payload with
  | .symApp symId _ => arena.internSymApp symId cs
  | _ => arena.internOp node.op cs (some node.sortId)

private def splitEvalRec (st0 : SplitState) (tid : UInt32) (fuel : Nat) :
    Except String (SplitState × UInt32 × Option UInt32) := do
  match fuel with
  | 0 =>
    throw s!"EVAL1 splitter recursion budget exceeded at TermId {tid}"
  | fuel' + 1 =>
    if let some res := st0.memo[tid]? then
      return (st0, res.1, res.2)
    if (decodeLitVal? st0.arena tid).isSome then
      let st1 := { st0 with memo := st0.memo.insert tid (tid, none) }
      return (st1, tid, none)
    let some node := st0.arena.nodes[tid.toNat]?
      | throw s!"EVAL1 splitter: unknown TermId {tid}"
    let children := node.payload.children

    if node.op == .bvSize then
      let some resVal := evalBvOp st0.arena .bvSize children #[]
        | throw s!"EVAL1 splitter: cannot fold @bvsize on TermId {tid}"
      let (arena', resTid) ← internEvalVal st0.arena resVal
      let (arena', eqTid) ← arena'.internOp .eq #[tid, resTid]
      let (st1, fid) := pushSplitStep { st0 with arena := arena' }
        { opc := .eval1, concl := eqTid, premises := #[], args := #[.termId tid] }
      let st1 :=
        { st1 with
          eval1Count := st1.eval1Count + 1
          memo := st1.memo.insert tid (resTid, some fid) }
      return (st1, resTid, some fid)

    if (node.op == .ite || node.op == .bvIte) && children.size == 3 then
      let cTid := children[0]!
      let tTid := children[1]!
      let eTid := children[2]!
      let (st1, cValTid, cFact?) ← splitEvalRec st0 cTid fuel'
      let condIsTrue? : Option Bool :=
        if node.op == .ite then
          st1.arena.boolLit? cValTid
        else
          match decodeLitVal? st1.arena cValTid with
          | some (.bv 1 v) => some (v == 1)
          | _ => none
      let some condB := condIsTrue?
        | throw s!"EVAL1 splitter: non-constant condition in '{repr node.op}'"
      let chosenTid := if condB then tTid else eTid
      let (st2, brValTid, brFact?) ← splitEvalRec st1 chosenTid fuel'
      if cFact?.isNone && brFact?.isNone then
        let (arena', eqTid) ← st2.arena.internOp .eq #[tid, brValTid]
        let (st3, fid) := pushSplitStep { st2 with arena := arena' }
          { opc := .eval1, concl := eqTid, premises := #[], args := #[.termId tid] }
        let st3 :=
          { st3 with
            eval1Count := st3.eval1Count + 1
            memo := st3.memo.insert tid (brValTid, some fid) }
        return (st3, brValTid, some fid)
      else
        let newCs : Array UInt32 :=
          if condB then #[cValTid, brValTid, eTid] else #[cValTid, tTid, brValTid]
        let (st3, pf0) ← match cFact? with | some f => pure (st2, f) | none => ensureRefl st2 cTid
        let (st4, pf1) ← if condB then
            match brFact? with | some f => pure (st3, f) | none => ensureRefl st3 tTid
          else ensureRefl st3 tTid
        let (st5, pf2) ← if !condB then
            match brFact? with | some f => pure (st4, f) | none => ensureRefl st4 eTid
          else ensureRefl st4 eTid
        let (arena', midTid) ← internSameOp st5.arena node newCs
        let (arena', eqMidTid) ← arena'.internOp .eq #[tid, midTid]
        let (st6, fidMid) := pushSplitStep { st5 with arena := arena' }
          { opc := .cong, concl := eqMidTid, premises := #[pf0, pf1, pf2], args := #[.termId tid] }
        let (arena', eqEvalTid) ← st6.arena.internOp .eq #[midTid, brValTid]
        let (st7, fidEval) :=
          pushSplitStep { st6 with arena := arena', congCount := st6.congCount + 1 }
            { opc := .eval1, concl := eqEvalTid, premises := #[], args := #[.termId midTid] }
        let (arena', eqFinTid) ← st7.arena.internOp .eq #[tid, brValTid]
        let (st8, fidFin) :=
          pushSplitStep { st7 with arena := arena', eval1Count := st7.eval1Count + 1 }
            { opc := .trans, concl := eqFinTid, premises := #[fidMid, fidEval], args := #[] }
        let st8 :=
          { st8 with
            transCount := st8.transCount + 1
            memo := st8.memo.insert tid (brValTid, some fidFin) }
        return (st8, brValTid, some fidFin)

    let (leadIdx, trailIdx) := indexWindow node.op
    if children.isEmpty || leadIdx + trailIdx > children.size then
      throw s!"EVAL1 splitter: cannot evaluate non-constant node '{repr node.op}' (TermId {tid})"
    let mut st := st0
    let mut childOutTids : Array UInt32 := Array.emptyWithCapacity children.size
    let mut childFacts : Array (Option UInt32) := Array.emptyWithCapacity children.size
    let mut anyChildChanged := false
    let dataEnd := children.size - trailIdx
    for i in [0:children.size] do
      let cTid := children[i]!
      if i < leadIdx || i >= dataEnd then
        childOutTids := childOutTids.push cTid
        childFacts := childFacts.push none
      else
        let (st', vTid, f?) ← splitEvalRec st cTid fuel'
        st := st'
        childOutTids := childOutTids.push vTid
        childFacts := childFacts.push f?
        if f?.isSome then
          anyChildChanged := true

    let childVals := childOutTids.map (decodeLitVal? st.arena)
    let some resVal := evalSingleOp st.arena node.op childOutTids childVals
      | throw s!"EVAL1 splitter: unsupported or non-ground op '{repr node.op}' at TermId {tid}"
    let (arena', resTid) ← internEvalVal st.arena resVal
    st := { st with arena := arena' }

    if !anyChildChanged then
      let (arena', eqTid) ← st.arena.internOp .eq #[tid, resTid]
      let (st1, fid) := pushSplitStep { st with arena := arena' }
        { opc := .eval1, concl := eqTid, premises := #[], args := #[.termId tid] }
      let st1 :=
        { st1 with
          eval1Count := st1.eval1Count + 1
          memo := st1.memo.insert tid (resTid, some fid) }
      return (st1, resTid, some fid)
    else
      let mut prems : Array UInt32 := Array.emptyWithCapacity children.size
      for i in [0:children.size] do
        match childFacts[i]! with
        | some f => prems := prems.push f
        | none =>
          let (st', rf) ← ensureRefl st children[i]!
          st := st'
          prems := prems.push rf
      let (arena', midTid) ← internSameOp st.arena node childOutTids
      let (arena', eqMidTid) ← arena'.internOp .eq #[tid, midTid]
      let isNary := isVariadicCongOp node.op children.size
      let congOpc := if isNary then StepOpc.naryCong else StepOpc.cong
      let (st1, fidMid) := pushSplitStep { st with arena := arena' }
        { opc := congOpc, concl := eqMidTid, premises := prems, args := #[.termId tid] }
      let st1 :=
        if isNary then { st1 with naryCongCount := st1.naryCongCount + 1 }
        else { st1 with congCount := st1.congCount + 1 }
      if midTid == resTid then
        let st1 := { st1 with memo := st1.memo.insert tid (resTid, some fidMid) }
        return (st1, resTid, some fidMid)
      let (arena', eqEvalTid) ← st1.arena.internOp .eq #[midTid, resTid]
      let (st2, fidEval) := pushSplitStep { st1 with arena := arena' }
        { opc := .eval1, concl := eqEvalTid, premises := #[], args := #[.termId midTid] }
      let (arena', eqFinTid) ← st2.arena.internOp .eq #[tid, resTid]
      let (st3, fidFin) :=
        pushSplitStep { st2 with arena := arena', eval1Count := st2.eval1Count + 1 }
          { opc := .trans, concl := eqFinTid, premises := #[fidMid, fidEval], args := #[] }
      let st3 :=
        { st3 with
          transCount := st3.transCount + 1
          memo := st3.memo.insert tid (resTid, some fidFin) }
      return (st3, resTid, some fidFin)
termination_by fuel

/-- Split `:rule evaluate :args (argTid)` bottom-up into single-operator `eval1` steps plus
`cong`/`nary_cong`/`trans`/`refl` proof plumbing, returning `(= argTid resTid)` at `finalFactId`.
Fails closed if `declaredConcl?` disagrees with `(= argTid resTid)`. -/
public def splitEvaluate (arena : DagArena) (argTid : UInt32) (declaredConcl? : Option UInt32)
    (baseFactId : UInt32) (stepLabel : String) : Except String EvalSplitResult := do
  let st0 : SplitState := { arena, baseFactId }
  let fuel := argTid.toNat + 2
  let (st, resValTid, factId?) ← splitEvalRec st0 argTid fuel
  let (st, finalFactId) ←
    match factId? with
    | some fid => pure (st, fid)
    | none => ensureRefl st argTid
  let finalStep := st.steps[st.steps.size - 1]!
  if let some declTid := declaredConcl? then
    if declTid != finalStep.concl then
      throw s!"step '{stepLabel}': 'evaluate' conclusion mismatch against folded value"
  return {
    arena := st.arena
    steps := st.steps
    finalFactId
    finalValTid := resValTid
    eval1Count := st.eval1Count
    congCount := st.congCount
    naryCongCount := st.naryCongCount
    transCount := st.transCount
    reflCount := st.reflCount
  }

/-- True iff `step` is either not `.eval1` or applies `.eval1` to a single depth-1 operator
application whose non-index operands are canonical literal values (or any node under `@bvsize`). -/
public def isSingleOpEval1 (arena : DagArena) (step : LoweredStep) : Bool :=
  if step.opc != .eval1 then true
  else
    match step.args with
    | #[.termId t] =>
      match arena.nodes[t.toNat]? with
      | none => false
      | some n =>
        if n.op == .bvSize then true
        else if (n.op == .ite || n.op == .bvIte) && n.payload.children.size == 3 then
          let cs := n.payload.children
          let condBool? : Option Bool :=
            if n.op == .ite then
              match decodeLitVal? arena cs[0]! with | some (.bool b) => some b | _ => none
            else
              match decodeLitVal? arena cs[0]! with | some (.bv 1 v) => some (v == 1) | _ => none
          match condBool? with
          | some true => (decodeLitVal? arena cs[1]!).isSome
          | some false => (decodeLitVal? arena cs[2]!).isSome
          | none => false
        else
          let cs := n.payload.children
          let (lead, trail) := indexWindow n.op
          if cs.isEmpty || lead + trail > cs.size then false
          else Id.run do
            let mut ok := true
            for i in [lead:cs.size - trail] do
              if (decodeLitVal? arena cs[i]!).isNone then
                ok := false
            return ok
    | _ => false

end LeanQbe.T.Examples.Cpc.Stage1
