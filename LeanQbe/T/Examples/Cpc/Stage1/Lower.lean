/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Stage1.HashCons
public import LeanQbe.T.Examples.Cpc.Stage1.CpcParse
public import LeanQbe.T.Examples.Cpc.Stage1.Holes
public import LeanQbe.T.Examples.Cpc.Stage1.Eval1Split
public import Std.Data.HashMap

/-!
# CPC Stage-1 Control, Scope & Holes Lowering (`Cpc.Stage1.Lower`)

Linear-time (`O(n)`) control and step lowering from `ParsedScript` to `LoweredProof`:
1. Hoists all `ASSUME` (`assert` / `assume`) steps to depth `0` at the beginning of
   `CERT.STEP` (`FactId` `0 .. n_asserts - 1`), matching Ruling 2 (row 26) and `Cpc.hoist`
   while still enforcing lexical visibility so forward premise references fail closed.
2. Tracks lexical hypothesis scoping (`assume-push` / `step-pop`) via an `O(1)` amortized
   undo trail (`hypMap` + `undoTrail` + `scopeStack`), synthesizing `F => G` conclusions on
   `step-pop :rule scope` and rejecting out-of-scope premise citations fail-closed.
3. Lowers uncovered rules in holes mode to `StepOpc.lemma` (`PROB.LEMMA[k]`), tracking exact
   covered-rule and hole counts in `HolesStats`.
-/

set_option autoImplicit false
set_option genSizeOf false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- Complete lowered proof ready for `PROB` / `CERT` partitioning and binary emission. -/
public structure LoweredProof where
  arena : DagArena
  asserts : Array UInt32
  lemmas : Array UInt32
  steps : Array LoweredStep
  maxDepth : Nat
  endsInFalse : Bool
  rareRules : Array String := #[]
  stats : HolesStats := {}
  eval1SplitSourceCount : Nat := 0
  eval1EmittedStepCount : Nat := 0
  hoistedAssumeCount : Nat := 0
  deriving Inhabited

private structure ScopeFrame where
  pushFactId : UInt32
  asmTid : UInt32
  trailMark : Nat
  deriving Inhabited

private structure LowerState where
  arena : DagArena
  asserts : Array UInt32 := #[]
  lemmas : Array UInt32 := #[]
  steps : Array LoweredStep := #[]
  hypMap : Std.HashMap String (UInt32 × UInt32) := {}
  globalAssumes : Std.HashMap String (UInt32 × UInt32) := {}
  undoTrail : Array (String × Option (UInt32 × UInt32)) := #[]
  scopeStack : Array ScopeFrame := #[]
  maxDepth : Nat := 0
  rareRuleMap : Std.HashMap String UInt32 := {}
  rareRules : Array String := #[]
  stats : HolesStats := {}
  reflMemo : Std.HashMap UInt32 UInt32 := {}
  eval1SplitSourceCount : Nat := 0
  eval1EmittedStepCount : Nat := 0
  hoistedAssumeCount : Nat := 0
  deriving Inhabited

private def bindHyp (st : LowerState) (name : String) (factId conclTid : UInt32) : LowerState :=
  let prev := st.hypMap[name]?
  { st with
    hypMap := st.hypMap.insert name (factId, conclTid)
    undoTrail := st.undoTrail.push (name, prev) }

private def bindGlobalAssume (st : LowerState) (name : String) (factId conclTid : UInt32) :
    Except String LowerState := do
  if st.globalAssumes.contains name then
    throw s!"duplicate global 'assume' hypothesis name '{name}'"
  if st.hypMap.contains name then
    throw s!"'assume' hypothesis '{name}' collides with an earlier hypothesis"
  return { st with
    hypMap := st.hypMap.insert name (factId, conclTid)
    globalAssumes := st.globalAssumes.insert name (factId, conclTid) }

private def unwindTo (st : LowerState) (mark : Nat) : LowerState := Id.run do
  let mut hmap := st.hypMap
  let mut trail := st.undoTrail
  while trail.size > mark do
    let (nm, prev?) := trail[trail.size - 1]!
    trail := trail.pop
    if let some gval := st.globalAssumes[nm]? then
      hmap := hmap.insert nm gval
    else
      match prev? with
      | some val => hmap := hmap.insert nm val
      | none => hmap := hmap.erase nm
  return { st with hypMap := hmap, undoTrail := trail }

private def resolvePremises (st : LowerState) (stepLabel : String)
    (pnames : Array String) : Except String (Array (UInt32 × UInt32)) := do
  let mut out : Array (UInt32 × UInt32) := Array.emptyWithCapacity pnames.size
  for pn in pnames do
    let some entry := st.hypMap[pn]?
      | throw s!"step '{stepLabel}' cites unknown or out-of-scope premise '{pn}'"
    out := out.push entry
  return out

private def expectTermArg (a : ArgItem) (ruleLabel : String) : Except String UInt32 :=
  match a with
  | .term tid => pure tid
  | .termList _ => throw s!"'{ruleLabel}' expected single term argument, got (@list ...)"
  | .emptyBv => throw s!"'{ruleLabel}' expected single term argument, got @bv_empty"

private def expectListArg (a : ArgItem) (ruleLabel : String) : Except String (Array UInt32) :=
  match a with
  | .termList tids => pure tids
  | _ => throw s!"'{ruleLabel}' expected (@list ...) argument"

private def expectU32LitArg (arena : DagArena) (a : ArgItem) (ruleLabel : String) :
    Except String UInt32 := do
  let tid ← expectTermArg a ruleLabel
  let some n := arena.nonNegIntLit? tid
    | throw s!"'{ruleLabel}' expected non-negative integer literal index"
  if n ≥ (1 <<< 32) then
    throw s!"'{ruleLabel}' integer index overflows u32: {n}"
  return n.toUInt32

private def expectBoolPolBit (arena : DagArena) (tid : UInt32) (ruleLabel : String) :
    Except String UInt32 := do
  let some b := arena.boolLit? tid
    | throw s!"'{ruleLabel}' polarity argument must be 'true' or 'false'"
  return if b then 1 else 0

private def binaryOpChildren? (arena : DagArena) (op : NodeOp) (tid : UInt32) :
    Option (UInt32 × UInt32) :=
  match arena.nodes[tid.toNat]? with
  | some n =>
    if n.op == op then
      match n.payload with
      | .inline2 a b => some (a, b)
      | _ => none
    else none
  | none => none

private def eqChildren? (arena : DagArena) (tid : UInt32) : Option (UInt32 × UInt32) :=
  binaryOpChildren? arena .eq tid

private def unaryOpChild? (arena : DagArena) (op : NodeOp) (tid : UInt32) : Option UInt32 :=
  match arena.nodes[tid.toNat]? with
  | some n =>
    if n.op == op then
      match n.payload with
      | .inline1 a => some a
      | _ => none
    else none
  | none => none

private def ternaryOpChildren? (arena : DagArena) (op : NodeOp) (tid : UInt32) :
    Option (UInt32 × UInt32 × UInt32) :=
  match arena.nodes[tid.toNat]? with
  | some n =>
    if n.op == op then
      let cs := n.payload.children
      if cs.size == 3 then some (cs[0]!, cs[1]!, cs[2]!) else none
    else none
  | none => none

private def notChild? (arena : DagArena) (tid : UInt32) : Option UInt32 :=
  unaryOpChild? arena .not tid

private def collectFlatChildren (arena : DagArena) (op : NodeOp) (tid : UInt32) :
    Array UInt32 := Id.run do
  let mut out : Array UInt32 := #[]
  let mut stack : Array UInt32 := #[tid]
  let mut fuel := arena.nodes.size + 1
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let cur := stack[stack.size - 1]!
    stack := stack.pop
    match arena.nodes[cur.toNat]? with
    | some n =>
      if n.op == op then
        let cs := n.payload.children
        let mut i := cs.size
        while i > 0 do
          i := i - 1
          stack := stack.push cs[i]!
      else
        out := out.push cur
    | none => out := out.push cur
  return out

private def internNot (arena : DagArena) (tid : UInt32) : Except String (DagArena × UInt32) :=
  arena.internOp .not #[tid]

private def internEq (arena : DagArena) (a b : UInt32) : Except String (DagArena × UInt32) :=
  arena.internOp .eq #[a, b]

private def internOrClause (arena : DagArena) (lits : Array UInt32) :
    Except String (DagArena × UInt32) := do
  let mut flat : Array UInt32 := #[]
  for l in lits do
    flat := flat ++ collectFlatChildren arena .or l
  if flat.isEmpty then
    return arena.internBoolLit false
  else if flat.size == 1 then
    return (arena, flat[0]!)
  else
    arena.internOp .or flat

private def internAndConj (arena : DagArena) (xs : Array UInt32) :
    Except String (DagArena × UInt32) := do
  let mut flat : Array UInt32 := #[]
  for x in xs do
    flat := flat ++ collectFlatChildren arena .and x
  if flat.isEmpty then
    return arena.internBoolLit true
  else if flat.size == 1 then
    return (arena, flat[0]!)
  else
    arena.internOp .and flat

private def clauseFlat (arena : DagArena) (tid : UInt32) : Array UInt32 :=
  if arena.boolLit? tid == some false then #[]
  else collectFlatChildren arena .or tid

private def sameClauseOrDirect (arena : DagArena) (expectedLits : Array UInt32)
    (conclTid : UInt32) : Bool :=
  if expectedLits.isEmpty then
    arena.boolLit? conclTid == some false
  else if expectedLits.size == 1 then
    conclTid == expectedLits[0]! || collectFlatChildren arena .or conclTid == expectedLits
  else
    let flat := expectedLits.foldl (init := #[]) fun acc l => acc ++ collectFlatChildren arena .or l
    collectFlatChildren arena .or conclTid == flat ||
      collectFlatChildren arena .or conclTid == expectedLits

private def checkAndElimMatch (arena : DagArena) (premTid : UInt32) (idx : Nat)
    (conclTid? : Option UInt32) : Except String UInt32 := do
  let some node := arena.nodes[premTid.toNat]?
    | throw "invalid premise node for 'and_elim'"
  if node.op != .and then
    throw "'and_elim' premise is not 'and'"
  let shallow := node.payload.children
  let flat := collectFlatChildren arena .and premTid
  match conclTid? with
  | none =>
    if h : idx < shallow.size then return shallow[idx]
    else if h : idx < flat.size then return flat[idx]
    else throw s!"'and_elim' index {idx} out of bounds"
  | some c =>
    if shallow[idx]? == some c || flat[idx]? == some c then
      return c
    else
      let cs := collectFlatChildren arena .and c
      let block := (flat.extract idx (idx + cs.size))
      if !cs.isEmpty && block == cs then
        return c
      throw s!"'and_elim' conclusion does not match conjunct at index {idx}"

private def extractScopeAntes (arena : DagArena) (impTid targetTid : UInt32) :
    Option (Array UInt32) := Id.run do
  let mut cur := impTid
  let mut antes : Array UInt32 := #[]
  let mut fuel := arena.nodes.size + 1
  while cur != targetTid && fuel > 0 do
    fuel := fuel - 1
    match binaryOpChildren? arena .implies cur with
    | some (g, rest) =>
      antes := antes.push g
      cur := rest
    | none => return none
  if cur == targetTid then some antes else none

private inductive AciKey where
  | leaf (tid : UInt32)
  | opNode (op : NodeOp) (cs : Array AciKey)
  deriving BEq, Inhabited

private partial def aciKeyCmp (a b : AciKey) : Ordering :=
  let rec go : AciKey → AciKey → Ordering
    | .leaf x, .leaf y => compare x y
    | .leaf _, .opNode _ _ => .lt
    | .opNode _ _, .leaf _ => .gt
    | .opNode o1 c1, .opNode o2 c2 =>
      if o1.toCode != o2.toCode then compare o1.toCode o2.toCode
      else
        let n := min c1.size c2.size
        let rec loop (i : Nat) : Ordering :=
          if i < n then
            match go c1[i]! c2[i]! with
            | .eq => loop (i + 1)
            | ord => ord
          else compare c1.size c2.size
        loop 0
  go a b

private partial def aciSortDedup (xs : Array AciKey) (dedup : Bool) : Array AciKey :=
  let sorted := xs.qsort (fun a b => aciKeyCmp a b == .lt)
  if !dedup then sorted
  else Id.run do
    let mut out : Array AciKey := Array.emptyWithCapacity sorted.size
    for x in sorted do
      if out.isEmpty || out[out.size - 1]! != x then
        out := out.push x
    return out

private partial def toAciNormKey (arena : DagArena) (tid : UInt32) : AciKey :=
  let rec collectSame (op : NodeOp) (cur : UInt32) : Array AciKey :=
    match arena.nodes[cur.toNat]? with
    | some n =>
      if n.op == op then
        n.payload.children.foldl (init := #[]) fun acc c => acc ++ collectSame op c
      else #[toAciNormKey arena cur]
    | none => #[.leaf cur]
  match arena.nodes[tid.toNat]? with
  | none => .leaf tid
  | some n =>
    let op := n.op
    if op == .and then
      let cs := (collectSame .and tid).filter fun k =>
        match k with | .leaf t => arena.boolLit? t != some true | _ => true
      let cs' := aciSortDedup cs true
      if cs'.isEmpty then .opNode .and #[]
      else if cs'.size == 1 then cs'[0]! else .opNode .and cs'
    else if op == .or then
      let cs := (collectSame .or tid).filter fun k =>
        match k with | .leaf t => arena.boolLit? t != some false | _ => true
      let cs' := aciSortDedup cs true
      if cs'.isEmpty then .opNode .or #[]
      else if cs'.size == 1 then cs'[0]! else .opNode .or cs'
    else if op == .bvAnd then
      let wOpt := match arena.nodeSort? tid >>= arena.sortDesc? with
        | some (.bv w) => some w.toNat
        | _ => none
      let cs := (collectSame .bvAnd tid).filter fun k =>
        match k, wOpt with
        | .leaf t, some w =>
          match decodeLitVal? arena t with
          | some (.bv bw v) => !(bw == w && BitVec.ofNat bw v == BitVec.allOnes bw)
          | _ => true
        | _, _ => true
      let cs' := aciSortDedup cs true
      if cs'.isEmpty then .opNode .bvAnd #[]
      else if cs'.size == 1 then cs'[0]! else .opNode .bvAnd cs'
    else if op == .bvOr then
      let cs := (collectSame .bvOr tid).filter fun k =>
        match k with
        | .leaf t => match decodeLitVal? arena t with | some (.bv _ 0) => false | _ => true
        | _ => true
      let cs' := aciSortDedup cs true
      if cs'.isEmpty then .opNode .bvOr #[]
      else if cs'.size == 1 then cs'[0]! else .opNode .bvOr cs'
    else if op == .bvXor then
      let cs := (collectSame .bvXor tid).filter fun k =>
        match k with
        | .leaf t => match decodeLitVal? arena t with | some (.bv _ 0) => false | _ => true
        | _ => true
      let cs' := aciSortDedup cs false
      if cs'.isEmpty then .opNode .bvXor #[]
      else if cs'.size == 1 then cs'[0]! else .opNode .bvXor cs'
    else if op == .bvConcat || op == .seqConcat then
      .opNode op (collectSame op tid)
    else .leaf tid

private def checkIsAbsorb (arena : DagArena) (lhsTid zeroTid : UInt32) : Bool :=
  match arena.nodes[lhsTid.toNat]? with
  | none => false
  | some node =>
    let op := node.op
    if op == .and then
      arena.boolLit? zeroTid == some false &&
        (collectFlatChildren arena .and lhsTid).contains zeroTid
    else if op == .or then
      arena.boolLit? zeroTid == some true &&
        (collectFlatChildren arena .or lhsTid).contains zeroTid
    else if op == .bvAnd then
      match decodeLitVal? arena zeroTid with
      | some (.bv _ 0) => (collectFlatChildren arena .bvAnd lhsTid).contains zeroTid
      | _ => false
    else if op == .bvOr then
      match decodeLitVal? arena zeroTid with
      | some (.bv w v) =>
        let allOnes := if w ≤ 64 then v == ((1 <<< w) - 1) else
          match arena.nodes[zeroTid.toNat]? with
          | some z =>
            match z.payload with
            | .literal _ => BitVec.ofNat w v == BitVec.allOnes w
            | _ => false
          | none => false
        allOnes && (collectFlatChildren arena .bvOr lhsTid).contains zeroTid
      | _ => false
    else false

private def checkSubMultiset (need avail : Array UInt32) : Bool :=
  need.all fun x =>
    (avail.foldl (init := 0) fun c y => if x == y then c + 1 else c) ≥
    (need.foldl (init := 0) fun c y => if x == y then c + 1 else c)

private def evalResolveLits (arena : DagArena) (c1 c2 : Array UInt32) (polTrue : Bool)
    (piv : UInt32) : Except String (DagArena × UInt32) := do
  let (arena', notPiv) ← internNot arena piv
  let lp := if polTrue then piv else notPiv
  let ln := if polTrue then notPiv else piv
  let kept1 := c1.filter (· != lp)
  let kept2 := c2.filter (· != ln)
  internOrClause arena' (kept1 ++ kept2)

private def synthesizeConclEqCore (arena : DagArena) (canonRule stepLabel : String)
    (premPairs : Array (UInt32 × UInt32)) (args : Array ArgItem) :
    Except String (Option (DagArena × UInt32)) := do
  if canonRule == "refl" then
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'refl' expects 0 premises and 1 term arg"
    let t ← expectTermArg args[0]! "refl"
    return some (← internEq arena t t)
  else if canonRule == "eq_refl" then
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'eq_refl' expects 0 premises and 1 term arg"
    let t ← expectTermArg args[0]! "eq_refl"
    let (arena, eqTT) ← internEq arena t t
    let (arena, tLit) := arena.internBoolLit true
    return some (← internEq arena eqTT tLit)
  else if canonRule == "symm" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'symm' expects 1 premise and 0 args"
    let pTid := premPairs[0]!.2
    if let some (lhs, rhs) := eqChildren? arena pTid then
      return some (← internEq arena rhs lhs)
    else if let some inner := notChild? arena pTid then
      if let some (lhs, rhs) := eqChildren? arena inner then
        let (arena, eqRev) ← internEq arena rhs lhs
        return some (← internNot arena eqRev)
    throw s!"step '{stepLabel}': 'symm' premise is neither equality nor negated equality"
  else if canonRule == "trans" then
    if premPairs.isEmpty || !args.isEmpty then
      throw s!"step '{stepLabel}': 'trans' expects >= 1 premise and 0 args"
    let some (firstL, firstR) := eqChildren? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'trans' premise 0 is not an equality"
    let mut curR := firstR
    for i in [1:premPairs.size] do
      let some (l, r) := eqChildren? arena premPairs[i]!.2
        | throw s!"step '{stepLabel}': 'trans' premise {i} is not an equality"
      if l == curR then curR := r
      else if r == curR then curR := l
      else throw s!"step '{stepLabel}': 'trans' chain mismatch at premise {i}"
    return some (← internEq arena firstL curR)
  else if canonRule == "eq_resolve" then
    if premPairs.size != 2 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'eq_resolve' expects 2 premises and 0 args"
    let p0 := premPairs[0]!.2
    let p1 := premPairs[1]!.2
    if let some (lhs, rhs) := eqChildren? arena p1 then
      if lhs == p0 then return some (arena, rhs)
    if let some (lhs, rhs) := eqChildren? arena p0 then
      if lhs == p1 then return some (arena, rhs)
    throw s!"step '{stepLabel}': 'eq_resolve' premise mismatch"
  else if canonRule == "true_intro" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'true_intro' expects 1 premise and 0 args"
    let (arena, tLit) := arena.internBoolLit true
    return some (← internEq arena premPairs[0]!.2 tLit)
  else if canonRule == "true_elim" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'true_elim' expects 1 premise and 0 args"
    let some (f, rhs) := eqChildren? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'true_elim' premise is not an equality"
    if arena.boolLit? rhs != some true then
      throw s!"step '{stepLabel}': 'true_elim' equality RHS must be 'true'"
    return some (arena, f)
  else if canonRule == "false_intro" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'false_intro' expects 1 premise and 0 args"
    let some f := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'false_intro' premise must be (not F)"
    let (arena, fLit) := arena.internBoolLit false
    return some (← internEq arena f fLit)
  else if canonRule == "false_elim" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'false_elim' expects 1 premise and 0 args"
    let some (f, rhs) := eqChildren? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'false_elim' premise is not an equality"
    if arena.boolLit? rhs != some false then
      throw s!"step '{stepLabel}': 'false_elim' equality RHS must be 'false'"
    return some (← internNot arena f)
  else if canonRule == "cong" || canonRule == "nary_cong" then
    if premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': '{canonRule}' expects >= 1 premise and 1 arg"
    let lhs ← expectTermArg args[0]! canonRule
    let some node := arena.nodes[lhs.toNat]?
      | throw "invalid cong target node"
    let origCs := node.payload.children
    if origCs.size != premPairs.size then
      throw s!"step '{stepLabel}': '{canonRule}' premise count != child count"
    let mut rhsCs : Array UInt32 := Array.emptyWithCapacity origCs.size
    for i in [0:premPairs.size] do
      let some (_, r) := eqChildren? arena premPairs[i]!.2
        | throw s!"step '{stepLabel}': '{canonRule}' premise {i} is not an equality"
      rhsCs := rhsCs.push r
    let (arena, rhsTid) ←
      match node.payload with
      | .symApp symId _ => arena.internSymApp symId rhsCs
      | _ => arena.internOp node.op rhsCs (some node.sortId)
    return some (← internEq arena lhs rhsTid)
  return none

private def synthesizeConclBool (arena : DagArena) (canonRule stepLabel : String)
    (premPairs : Array (UInt32 × UInt32)) (args : Array ArgItem) :
    Except String (Option (DagArena × UInt32)) := do
  if canonRule == "and_intro" then
    if premPairs.isEmpty || !args.isEmpty then
      throw s!"step '{stepLabel}': 'and_intro' expects >= 1 premise and 0 args"
    return some (← internAndConj arena (premPairs.map (·.2)))
  else if canonRule == "and_elim" then
    if premPairs.size != 1 || args.size != 1 then
      throw s!"step '{stepLabel}': 'and_elim' expects 1 premise and 1 index arg"
    let idx ← expectU32LitArg arena args[0]! "and_elim"
    let res ← checkAndElimMatch arena premPairs[0]!.2 idx.toNat none
    return some (arena, res)
  else if canonRule == "implies_elim" then
    if !args.isEmpty then
      throw s!"step '{stepLabel}': 'implies_elim' expects 0 args"
    if premPairs.size == 1 then
      let some (f, g) := binaryOpChildren? arena .implies premPairs[0]!.2
        | throw s!"step '{stepLabel}': 'implies_elim' premise is not (=> F G)"
      let (arena, notF) ← internNot arena f
      return some (← internOrClause arena #[notF, g])
    else if premPairs.size == 2 then
      if let some (f, g) := binaryOpChildren? arena .implies premPairs[0]!.2 then
        if f == premPairs[1]!.2 then return some (arena, g)
      if let some (f, g) := binaryOpChildren? arena .implies premPairs[1]!.2 then
        if f == premPairs[0]!.2 then return some (arena, g)
      throw s!"step '{stepLabel}': 'implies_elim' 2-premise mismatch"
    else
      throw s!"step '{stepLabel}': 'implies_elim' expects 1 or 2 premises"
  else if canonRule == "modus_ponens" then
    if premPairs.size != 2 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'modus_ponens' expects 2 premises and 0 args"
    let p0 := premPairs[0]!.2
    let p1 := premPairs[1]!.2
    if let some (f, g) := binaryOpChildren? arena .implies p1 then
      if f == p0 then return some (arena, g)
    if let some (f, g) := binaryOpChildren? arena .implies p0 then
      if f == p1 then return some (arena, g)
    throw s!"step '{stepLabel}': 'modus_ponens' premise mismatch"
  else if canonRule == "contra" then
    if premPairs.size != 2 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'contra' expects 2 premises and 0 args"
    let p0 := premPairs[0]!.2
    let p1 := premPairs[1]!.2
    if notChild? arena p1 == some p0 || notChild? arena p0 == some p1 then
      return some (arena.internBoolLit false)
    throw s!"step '{stepLabel}': 'contra' premises are not complementary"
  else if canonRule == "split" then
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'split' expects 0 premises and 1 arg"
    let f ← expectTermArg args[0]! "split"
    let (arena, notF) ← internNot arena f
    return some (← internOrClause arena #[f, notF])
  else if canonRule == "not_not_elim" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'not_not_elim' expects 1 premise and 0 args"
    let some mid := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'not_not_elim' premise is not (not ...)"
    let some inner := notChild? arena mid
      | throw s!"step '{stepLabel}': 'not_not_elim' premise is not double negation"
    return some (arena, inner)
  else if canonRule == "not_and" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'not_and' expects 1 premise and 0 args"
    let some inner := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'not_and' premise is not (not ...)"
    if arena.boolLit? inner == some true then
      return some (arena.internBoolLit false)
    let some n := arena.nodes[inner.toNat]?
      | throw "invalid inner node"
    if n.op != .and then
      throw s!"step '{stepLabel}': 'not_and' inner term is not 'and'"
    let cs := collectFlatChildren arena .and inner
    let mut a := arena
    let mut negs : Array UInt32 := Array.emptyWithCapacity cs.size
    for c in cs do
      let (a', nc) ← internNot a c
      a := a'
      negs := negs.push nc
    return some (← internOrClause a negs)
  else if canonRule == "not_or_elim" then
    if premPairs.size != 1 || args.size != 1 then
      throw s!"step '{stepLabel}': 'not_or_elim' expects 1 premise and 1 index arg"
    let idx ← expectU32LitArg arena args[0]! "not_or_elim"
    let some inner := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'not_or_elim' premise is not (not ...)"
    let cs := collectFlatChildren arena .or inner
    if idx.toNat ≥ cs.size then
      throw s!"step '{stepLabel}': 'not_or_elim' index {idx} out of bounds"
    return some (← internNot arena cs[idx.toNat]!)
  else if canonRule == "not_implies_elim1" || canonRule == "not_implies_elim2" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': '{canonRule}' expects 1 premise and 0 args"
    let some inner := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': '{canonRule}' premise is not negated"
    let some (f, g) := binaryOpChildren? arena .implies inner
      | throw s!"step '{stepLabel}': '{canonRule}' premise is not (not (=> F G))"
    if canonRule == "not_implies_elim1" then return some (arena, f)
    else return some (← internNot arena g)
  else if canonRule == "equiv_elim1" || canonRule == "equiv_elim2" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': '{canonRule}' expects 1 premise and 0 args"
    let some (f1, f2) := eqChildren? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': '{canonRule}' premise is not an equality"
    if canonRule == "equiv_elim1" then
      let (arena, nf1) ← internNot arena f1
      return some (← internOrClause arena #[nf1, f2])
    else
      let (arena, nf2) ← internNot arena f2
      return some (← internOrClause arena #[f1, nf2])
  else if canonRule == "not_equiv_elim1" || canonRule == "not_equiv_elim2" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': '{canonRule}' expects 1 premise and 0 args"
    let some inner := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': '{canonRule}' premise is not negated"
    let some (f1, f2) := eqChildren? arena inner
      | throw s!"step '{stepLabel}': '{canonRule}' inner is not an equality"
    if canonRule == "not_equiv_elim1" then
      return some (← internOrClause arena #[f1, f2])
    else
      let (arena, nf1) ← internNot arena f1
      let (arena, nf2) ← internNot arena f2
      return some (← internOrClause arena #[nf1, nf2])
  else if canonRule == "xor_elim1" || canonRule == "xor_elim2" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': '{canonRule}' expects 1 premise and 0 args"
    let some (f1, f2) := binaryOpChildren? arena .xor premPairs[0]!.2
      | throw s!"step '{stepLabel}': '{canonRule}' premise is not (xor F G)"
    if canonRule == "xor_elim1" then
      return some (← internOrClause arena #[f1, f2])
    else
      let (arena, nf1) ← internNot arena f1
      let (arena, nf2) ← internNot arena f2
      return some (← internOrClause arena #[nf1, nf2])
  else if canonRule == "not_xor_elim1" || canonRule == "not_xor_elim2" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': '{canonRule}' expects 1 premise and 0 args"
    let some inner := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': '{canonRule}' premise is not negated"
    let some (f1, f2) := binaryOpChildren? arena .xor inner
      | throw s!"step '{stepLabel}': '{canonRule}' inner is not (xor F G)"
    if canonRule == "not_xor_elim1" then
      let (arena, nf2) ← internNot arena f2
      return some (← internOrClause arena #[f1, nf2])
    else
      let (arena, nf1) ← internNot arena f1
      return some (← internOrClause arena #[nf1, f2])
  else if canonRule == "ite_elim1" || canonRule == "ite_elim2" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': '{canonRule}' expects 1 premise and 0 args"
    let some (c, f, g) := ternaryOpChildren? arena .ite premPairs[0]!.2
      | throw s!"step '{stepLabel}': '{canonRule}' premise is not (ite C F G)"
    if canonRule == "ite_elim1" then
      let (arena, nc) ← internNot arena c
      return some (← internOrClause arena #[nc, f])
    else
      return some (← internOrClause arena #[c, g])
  else if canonRule == "not_ite_elim1" || canonRule == "not_ite_elim2" then
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': '{canonRule}' expects 1 premise and 0 args"
    let some inner := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': '{canonRule}' premise is not negated"
    let some (c, f, g) := ternaryOpChildren? arena .ite inner
      | throw s!"step '{stepLabel}': '{canonRule}' inner is not (ite C F G)"
    if canonRule == "not_ite_elim1" then
      let (arena, nc) ← internNot arena c
      let (arena, nf) ← internNot arena f
      return some (← internOrClause arena #[nc, nf])
    else
      let (arena, ng) ← internNot arena g
      return some (← internOrClause arena #[c, ng])
  else if canonRule == "process_scope" then
    if premPairs.size != 1 || args.size != 1 then
      throw s!"step '{stepLabel}': 'process_scope' expects 1 premise and 1 target arg"
    let cTid ← expectTermArg args[0]! "process_scope"
    let some antes := extractScopeAntes arena premPairs[0]!.2 cTid
      | throw s!"step '{stepLabel}': 'process_scope' premise is not an implication chain to arg"
    let (arena, antConj) ← internAndConj arena antes
    if arena.boolLit? cTid == some false then
      return some (← internNot arena antConj)
    else
      return some (← arena.internOp .implies #[antConj, cTid])
  else if canonRule == "ite_eq" then
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'ite_eq' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "ite_eq"
    let some (c, a, b) := ternaryOpChildren? arena .ite t
      | throw s!"step '{stepLabel}': 'ite_eq' arg is not (ite C A B)"
    let (arena, eqA) ← internEq arena t a
    let (arena, eqB) ← internEq arena t b
    return some (← arena.internOp .ite #[c, eqA, eqB])
  else if canonRule == "bool_double_not_elim" then
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'bool_double_not_elim' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "bool_double_not_elim"
    let (arena, nt) ← internNot arena t
    let (arena, nnt) ← internNot arena nt
    return some (← internEq arena nnt t)
  else if canonRule == "bool_impl_false1" then
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'bool_impl_false1' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "bool_impl_false1"
    let (arena, fLit) := arena.internBoolLit false
    let (arena, imp) ← arena.internOp .implies #[t, fLit]
    let (arena, nt) ← internNot arena t
    return some (← internEq arena imp nt)
  else if canonRule == "bool_impl_true2" then
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'bool_impl_true2' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "bool_impl_true2"
    let (arena, tLit) := arena.internBoolLit true
    let (arena, imp) ← arena.internOp .implies #[tLit, t]
    return some (← internEq arena imp t)
  else if canonRule == "ite_else_false" then
    if !premPairs.isEmpty || args.size != 2 then
      throw s!"step '{stepLabel}': 'ite_else_false' expects 0 premises and 2 args"
    let cond ← expectTermArg args[0]! "ite_else_false"
    let br ← expectTermArg args[1]! "ite_else_false"
    let (arena, fTid) := arena.internBoolLit false
    let (arena, lhs) ← arena.internOp .ite #[cond, br, fTid]
    let (arena, rhs) ← arena.internOp .and #[cond, br]
    return some (← internEq arena lhs rhs)
  return none

private def synthesizeConclCnf (arena : DagArena) (canonRule stepLabel : String)
    (premPairs : Array (UInt32 × UInt32)) (args : Array ArgItem) :
    Except String (Option (DagArena × UInt32)) := do
  if !canonRule.startsWith "cnf_" then return none
  if !premPairs.isEmpty then
    throw s!"step '{stepLabel}': '{canonRule}' expects 0 premises"
  if canonRule == "cnf_and_pos" || canonRule == "cnf_or_neg" then
    if args.size != 2 then
      throw s!"step '{stepLabel}': '{canonRule}' expects 2 args"
    let fs ← expectTermArg args[0]! canonRule
    let idx ← expectU32LitArg arena args[1]! canonRule
    let op := if canonRule == "cnf_and_pos" then NodeOp.and else NodeOp.or
    let some n := arena.nodes[fs.toNat]? | throw s!"invalid node in '{canonRule}'"
    let cs := if n.op == op then n.payload.children else #[]
    let cs' := if cs.size > idx.toNat then cs else collectFlatChildren arena op fs
    if idx.toNat ≥ cs'.size then
      throw s!"step '{stepLabel}': '{canonRule}' index {idx} out of bounds"
    let lit := cs'[idx.toNat]!
    if canonRule == "cnf_and_pos" then
      let (arena, nfs) ← internNot arena fs
      return some (← internOrClause arena #[nfs, lit])
    else
      let (arena, nlit) ← internNot arena lit
      let ors := collectFlatChildren arena .or fs
      return some (← internOrClause arena (ors ++ #[nlit]))
  if args.size != 1 then
    throw s!"step '{stepLabel}': '{canonRule}' expects 1 arg"
  let t ← expectTermArg args[0]! canonRule
  match canonRule with
  | "cnf_and_neg" =>
    if arena.boolLit? t == some true then
      return some (arena.internBoolLit false)
    let cs := collectFlatChildren arena .and t
    let some n := arena.nodes[t.toNat]? | throw "invalid node"
    if n.op != .and then throw s!"step '{stepLabel}': 'cnf_and_neg' arg is not 'and'"
    let mut a := arena
    let mut lits : Array UInt32 := #[t]
    for c in cs do
      let (a', nc) ← internNot a c
      a := a'
      lits := lits.push nc
    return some (← internOrClause a lits)
  | "cnf_or_pos" =>
    let cs := collectFlatChildren arena .or t
    let some n := arena.nodes[t.toNat]? | throw "invalid node"
    if n.op != .or then throw s!"step '{stepLabel}': 'cnf_or_pos' arg is not 'or'"
    let (arena, nt) ← internNot arena t
    return some (← internOrClause arena (#[nt] ++ cs))
  | "cnf_implies_pos" | "cnf_implies_neg1" | "cnf_implies_neg2" =>
    let some (f1, f2) := binaryOpChildren? arena .implies t
      | throw s!"step '{stepLabel}': '{canonRule}' arg is not (=> F1 F2)"
    if canonRule == "cnf_implies_pos" then
      let (arena, nt) ← internNot arena t
      let (arena, nf1) ← internNot arena f1
      return some (← internOrClause arena #[nt, nf1, f2])
    else if canonRule == "cnf_implies_neg1" then
      return some (← internOrClause arena #[t, f1])
    else
      let (arena, nf2) ← internNot arena f2
      return some (← internOrClause arena #[t, nf2])
  | "cnf_equiv_pos1" | "cnf_equiv_pos2" | "cnf_equiv_neg1" | "cnf_equiv_neg2" =>
    let some (f1, f2) := eqChildren? arena t
      | throw s!"step '{stepLabel}': '{canonRule}' arg is not (= F1 F2)"
    let (arena, nt) ← internNot arena t
    let (arena, nf1) ← internNot arena f1
    let (arena, nf2) ← internNot arena f2
    match canonRule with
    | "cnf_equiv_pos1" => return some (← internOrClause arena #[nt, nf1, f2])
    | "cnf_equiv_pos2" => return some (← internOrClause arena #[nt, f1, nf2])
    | "cnf_equiv_neg1" => return some (← internOrClause arena #[t, f1, f2])
    | _ => return some (← internOrClause arena #[t, nf1, nf2])
  | "cnf_xor_pos1" | "cnf_xor_pos2" | "cnf_xor_neg1" | "cnf_xor_neg2" =>
    let some (f1, f2) := binaryOpChildren? arena .xor t
      | throw s!"step '{stepLabel}': '{canonRule}' arg is not (xor F1 F2)"
    let (arena, nt) ← internNot arena t
    let (arena, nf1) ← internNot arena f1
    let (arena, nf2) ← internNot arena f2
    match canonRule with
    | "cnf_xor_pos1" => return some (← internOrClause arena #[nt, f1, f2])
    | "cnf_xor_pos2" => return some (← internOrClause arena #[nt, nf1, nf2])
    | "cnf_xor_neg1" => return some (← internOrClause arena #[t, nf1, f2])
    | _ => return some (← internOrClause arena #[t, f1, nf2])
  | "cnf_ite_pos1" | "cnf_ite_pos2" | "cnf_ite_pos3"
  | "cnf_ite_neg1" | "cnf_ite_neg2" | "cnf_ite_neg3" =>
    let some (c, f1, f2) := ternaryOpChildren? arena .ite t
      | throw s!"step '{stepLabel}': '{canonRule}' arg is not (ite C F1 F2)"
    let (arena, nt) ← internNot arena t
    let (arena, nc) ← internNot arena c
    let (arena, nf1) ← internNot arena f1
    let (arena, nf2) ← internNot arena f2
    match canonRule with
    | "cnf_ite_pos1" => return some (← internOrClause arena #[nt, nc, f1])
    | "cnf_ite_pos2" => return some (← internOrClause arena #[nt, c, f2])
    | "cnf_ite_pos3" => return some (← internOrClause arena #[nt, f1, f2])
    | "cnf_ite_neg1" => return some (← internOrClause arena #[t, nc, nf1])
    | "cnf_ite_neg2" => return some (← internOrClause arena #[t, c, nf2])
    | _ => return some (← internOrClause arena #[t, nf1, nf2])
  | _ => return none

private def synthesizeConclClauseMisc (arena : DagArena) (canonRule stepLabel : String)
    (premPairs : Array (UInt32 × UInt32)) (args : Array ArgItem) :
    Except String (Option (DagArena × UInt32)) := do
  match canonRule with
  | "resolution" =>
    if premPairs.size != 2 || args.size != 2 then
      throw s!"step '{stepLabel}': 'resolution' expects 2 premises and 2 args"
    let polTid ← expectTermArg args[0]! "resolution"
    let polBit ← expectBoolPolBit arena polTid "resolution"
    let pivTid ← expectTermArg args[1]! "resolution"
    let c1 := clauseFlat arena premPairs[0]!.2
    let c2 := clauseFlat arena premPairs[1]!.2
    return some (← evalResolveLits arena c1 c2 (polBit == 1) pivTid)
  | "chain_resolution" =>
    if premPairs.isEmpty || args.size != 2 then
      throw s!"step '{stepLabel}': 'chain_resolution' expects >= 1 premise and 2 list args"
    let polTids ← expectListArg args[0]! "chain_resolution"
    let pivTids ← expectListArg args[1]! "chain_resolution"
    if polTids.size != premPairs.size - 1 || pivTids.size != premPairs.size - 1 then
      throw s!"step '{stepLabel}': 'chain_resolution' list length mismatch"
    let mut curArena := arena
    let mut accClause := clauseFlat curArena premPairs[0]!.2
    for i in [0:polTids.size] do
      let polBit ← expectBoolPolBit curArena polTids[i]! "chain_resolution"
      let nextClause := clauseFlat curArena premPairs[i + 1]!.2
      let (a', resTid) ← evalResolveLits curArena accClause nextClause (polBit == 1) pivTids[i]!
      curArena := a'
      accClause := clauseFlat curArena resTid
    return some (← internOrClause curArena accClause)
  | "chain_m_resolution" =>
    if premPairs.isEmpty || args.size != 3 then
      throw s!"step '{stepLabel}': 'chain_m_resolution' expects >= 1 premise and 3 args"
    let c ← expectTermArg args[0]! "chain_m_resolution"
    return some (arena, c)
  | "factoring" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'factoring' expects 1 premise and 0 args"
    let ls := clauseFlat arena premPairs[0]!.2
    let mut dedup : Array UInt32 := Array.emptyWithCapacity ls.size
    for l in ls do
      if !dedup.contains l then dedup := dedup.push l
    return some (← internOrClause arena dedup)
  | "reordering" =>
    if premPairs.size != 1 || args.size != 1 then
      throw s!"step '{stepLabel}': 'reordering' expects 1 premise and 1 arg"
    let c ← expectTermArg args[0]! "reordering"
    return some (arena, c)
  | "distinct_values" =>
    if !premPairs.isEmpty || args.size != 2 then
      throw s!"step '{stepLabel}': 'distinct_values' expects 0 premises and 2 args"
    let x ← expectTermArg args[0]! "distinct_values"
    let y ← expectTermArg args[1]! "distinct_values"
    let some vx := decodeLitVal? arena x
      | throw s!"step '{stepLabel}': 'distinct_values' arg 0 is not a literal value"
    let some vy := decodeLitVal? arena y
      | throw s!"step '{stepLabel}': 'distinct_values' arg 1 is not a literal value"
    if arena.nodeSort? x != arena.nodeSort? y then
      throw s!"step '{stepLabel}': 'distinct_values' arg sorts differ"
    if vx == vy then
      throw s!"step '{stepLabel}': 'distinct_values' values are equal"
    let (arena, eqXY) ← internEq arena x y
    return some (← internNot arena eqXY)
  | "distinct_card_conflict" | "absorb" | "aci_norm" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': '{canonRule}' expects 0 premises and 1 arg"
    let c ← expectTermArg args[0]! canonRule
    return some (arena, c)
  | _ => return none

/-- Synthesize conclusion `TermId` when omitted on deterministic Family A/B rules
(e.g., proofs emitted without `--proof-print-conclusion`), or fail closed when explicit
conclusion is required. -/
private def synthesizeConcl (arena : DagArena) (canonRule stepLabel : String)
    (premPairs : Array (UInt32 × UInt32)) (args : Array ArgItem) :
    Except String (DagArena × UInt32) := do
  if let some res ← synthesizeConclEqCore arena canonRule stepLabel premPairs args then
    return res
  if let some res ← synthesizeConclBool arena canonRule stepLabel premPairs args then
    return res
  if let some res ← synthesizeConclCnf arena canonRule stepLabel premPairs args then
    return res
  if let some res ← synthesizeConclClauseMisc arena canonRule stepLabel premPairs args then
    return res
  throw (s!"step '{stepLabel}' omits conclusion for rule '{canonRule}' " ++
         "(pass --proof-print-conclusion)")

private def validateExplicitFamilyAB (arena : DagArena) (canonRule stepLabel : String)
    (premPairs : Array (UInt32 × UInt32)) (args : Array ArgItem) (conclTid : UInt32) :
    Except String Unit := do
  match canonRule with
  | "refl" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'refl' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "refl"
    if eqChildren? arena conclTid != some (t, t) then
      throw s!"step '{stepLabel}': 'refl' conclusion != (= t t)"
  | "eq_refl" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'eq_refl' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "eq_refl"
    let some (lhs, rhs) := eqChildren? arena conclTid
      | throw s!"step '{stepLabel}': 'eq_refl' conclusion is not an equality"
    if eqChildren? arena lhs != some (t, t) || arena.boolLit? rhs != some true then
      throw s!"step '{stepLabel}': 'eq_refl' conclusion mismatch"
  | "symm" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'symm' expects 1 premise and 0 args"
    let pTid := premPairs[0]!.2
    match eqChildren? arena pTid, eqChildren? arena conclTid with
    | some (a, b), some (c, d) =>
      if !(a == d && b == c) then
        throw s!"step '{stepLabel}': 'symm' conclusion mismatch"
    | none, none =>
      match notChild? arena pTid >>= eqChildren? arena,
            notChild? arena conclTid >>= eqChildren? arena with
      | some (a, b), some (c, d) =>
        if !(a == d && b == c) then
          throw s!"step '{stepLabel}': 'symm' negated conclusion mismatch"
      | _, _ => throw s!"step '{stepLabel}': invalid 'symm' premise/conclusion"
    | _, _ => throw s!"step '{stepLabel}': 'symm' polarity mismatch"
  | "trans" =>
    if premPairs.isEmpty || !args.isEmpty then
      throw s!"step '{stepLabel}': 'trans' expects >= 1 premise and 0 args"
    let some (firstL, firstR) := eqChildren? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'trans' premise 0 is not an equality"
    let some (cL, cR) := eqChildren? arena conclTid
      | throw s!"step '{stepLabel}': 'trans' conclusion is not an equality"
    -- Support chain starting at either end of premise 0 (for symmetric chains)
    let checkChain (startEnd curEnd : UInt32) : Bool := Id.run do
      let mut cur := curEnd
      for i in [1:premPairs.size] do
        match eqChildren? arena premPairs[i]!.2 with
        | some (l, r) =>
          if l == cur then cur := r
          else if r == cur then cur := l
          else return false
        | none => return false
      return (startEnd == cL && cur == cR) || (startEnd == cR && cur == cL)
    if !(checkChain firstL firstR || checkChain firstR firstL) then
      throw s!"step '{stepLabel}': 'trans' chain does not justify conclusion"
  | "eq_resolve" =>
    if premPairs.size != 2 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'eq_resolve' expects 2 premises and 0 args"
    let p0 := premPairs[0]!.2
    let p1 := premPairs[1]!.2
    let ok :=
      (match eqChildren? arena p1 with | some (l, r) => l == p0 && r == conclTid | none => false) ||
      (match eqChildren? arena p0 with | some (l, r) => l == p1 && r == conclTid | none => false)
    if !ok then
      throw s!"step '{stepLabel}': 'eq_resolve' premise/conclusion mismatch"
  | "true_intro" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'true_intro' expects 1 premise and 0 args"
    match eqChildren? arena conclTid with
    | some (f, r) =>
      if f != premPairs[0]!.2 || arena.boolLit? r != some true then
        throw s!"step '{stepLabel}': 'true_intro' conclusion mismatch"
    | none => throw s!"step '{stepLabel}': 'true_intro' conclusion is not an equality"
  | "true_elim" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'true_elim' expects 1 premise and 0 args"
    match eqChildren? arena premPairs[0]!.2 with
    | some (f, r) =>
      if f != conclTid || arena.boolLit? r != some true then
        throw s!"step '{stepLabel}': 'true_elim' conclusion mismatch"
    | none => throw s!"step '{stepLabel}': 'true_elim' premise is not an equality"
  | "false_intro" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'false_intro' expects 1 premise and 0 args"
    match notChild? arena premPairs[0]!.2, eqChildren? arena conclTid with
    | some f, some (l, r) =>
      if f != l || arena.boolLit? r != some false then
        throw s!"step '{stepLabel}': 'false_intro' conclusion mismatch"
    | _, _ => throw s!"step '{stepLabel}': 'false_intro' premise/conclusion mismatch"
  | "false_elim" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'false_elim' expects 1 premise and 0 args"
    match eqChildren? arena premPairs[0]!.2, notChild? arena conclTid with
    | some (f, r), some f' =>
      if f != f' || arena.boolLit? r != some false then
        throw s!"step '{stepLabel}': 'false_elim' premise/conclusion mismatch"
    | _, _ => throw s!"step '{stepLabel}': 'false_elim' premise/conclusion mismatch"
  | "and_intro" =>
    if premPairs.isEmpty || !args.isEmpty then
      throw s!"step '{stepLabel}': 'and_intro' expects >= 1 premise and 0 args"
    let ps := premPairs.map (·.2)
    let flatPs := ps.foldl (init := #[]) fun acc p => acc ++ collectFlatChildren arena .and p
    let conclFlat := collectFlatChildren arena .and conclTid
    if !(conclFlat == flatPs ||
        (arena.nodes[conclTid.toNat]?.map (·.payload.children) == some ps)) then
      throw s!"step '{stepLabel}': 'and_intro' conclusion mismatch"
  | "and_elim" =>
    if premPairs.size != 1 || args.size != 1 then
      throw s!"step '{stepLabel}': 'and_elim' expects 1 premise and 1 arg"
    let idx ← expectU32LitArg arena args[0]! "and_elim"
    let _ ← checkAndElimMatch arena premPairs[0]!.2 idx.toNat (some conclTid)
  | "implies_elim" =>
    if !args.isEmpty then throw s!"step '{stepLabel}': 'implies_elim' expects 0 args"
    if premPairs.size == 1 then
      let some (f, g) := binaryOpChildren? arena .implies premPairs[0]!.2
        | throw s!"step '{stepLabel}': 'implies_elim' premise is not (=> F G)"
      match conclTid with
      | _ =>
        let lits := collectFlatChildren arena .or conclTid
        let head0 := arena.nodes[conclTid.toNat]?.bind (fun n => n.payload.children[0]?)
        if lits.size < 2 || notChild? arena lits[0]! != some f then
          -- Allow flattened g as tail
          if !(notChild? arena (head0.getD 0) == some f) then
            throw s!"step '{stepLabel}': 'implies_elim' clause conclusion mismatch"
        let _ := g
    else if premPairs.size == 2 then
      let p0 := premPairs[0]!.2
      let p1 := premPairs[1]!.2
      let ok :=
        (binaryOpChildren? arena .implies p0 == some (p1, conclTid)) ||
        (binaryOpChildren? arena .implies p1 == some (p0, conclTid))
      if !ok then throw s!"step '{stepLabel}': 'implies_elim' 2-premise mismatch"
    else throw s!"step '{stepLabel}': 'implies_elim' expects 1 or 2 premises"
  | "modus_ponens" =>
    if premPairs.size != 2 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'modus_ponens' expects 2 premises and 0 args"
    let p0 := premPairs[0]!.2
    let p1 := premPairs[1]!.2
    let ok :=
      (binaryOpChildren? arena .implies p1 == some (p0, conclTid)) ||
      (binaryOpChildren? arena .implies p0 == some (p1, conclTid))
    if !ok then throw s!"step '{stepLabel}': 'modus_ponens' premise/conclusion mismatch"
  | "contra" =>
    if premPairs.size != 2 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'contra' expects 2 premises and 0 args"
    let p0 := premPairs[0]!.2
    let p1 := premPairs[1]!.2
    if !(notChild? arena p1 == some p0 || notChild? arena p0 == some p1) ||
       arena.boolLit? conclTid != some false then
      throw s!"step '{stepLabel}': 'contra' mismatch"
  | "split" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'split' expects 0 premises and 1 arg"
    let f ← expectTermArg args[0]! "split"
    match binaryOpChildren? arena .or conclTid with
    | some (a, b) =>
      if a != f || notChild? arena b != some f then
        throw s!"step '{stepLabel}': 'split' conclusion mismatch"
    | none => throw s!"step '{stepLabel}': 'split' conclusion must be (or F (not F))"
  | "not_not_elim" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'not_not_elim' expects 1 premise and 0 args"
    if (notChild? arena premPairs[0]!.2 >>= notChild? arena) != some conclTid then
      throw s!"step '{stepLabel}': 'not_not_elim' mismatch"
  | "not_and" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'not_and' expects 1 premise and 0 args"
    let some inner := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'not_and' premise must be negated"
    if arena.boolLit? inner == some true then
      if arena.boolLit? conclTid != some false then
        throw s!"step '{stepLabel}': 'not_and' of (not true) must conclude false"
    else
      let some n := arena.nodes[inner.toNat]? | throw "invalid node"
      if n.op != .and then throw s!"step '{stepLabel}': 'not_and' inner must be 'and'"
  | "not_or_elim" =>
    if premPairs.size != 1 || args.size != 1 then
      throw s!"step '{stepLabel}': 'not_or_elim' expects 1 premise and 1 index arg"
    let idx ← expectU32LitArg arena args[0]! "not_or_elim"
    let some inner := notChild? arena premPairs[0]!.2
      | throw s!"step '{stepLabel}': 'not_or_elim' premise must be (not (or ...))"
    let some n := arena.nodes[inner.toNat]? | throw "invalid node"
    if n.op != .or then throw s!"step '{stepLabel}': 'not_or_elim' inner is not 'or'"
    let cs := collectFlatChildren arena .or inner
    let shallow := n.payload.children
    let ok :=
      (shallow[idx.toNat]?.map (fun x => notChild? arena conclTid == some x) |>.getD false) ||
      (cs[idx.toNat]?.map (fun x => notChild? arena conclTid == some x) |>.getD false)
    if !ok then throw s!"step '{stepLabel}': 'not_or_elim' conclusion mismatch at index {idx}"
  | "not_implies_elim1" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'not_implies_elim1' expects 1 premise and 0 args"
    match notChild? arena premPairs[0]!.2 >>= binaryOpChildren? arena .implies with
    | some (f, _) =>
      if f != conclTid then throw s!"step '{stepLabel}': 'not_implies_elim1' mismatch"
    | none => throw s!"step '{stepLabel}': 'not_implies_elim1' premise mismatch"
  | "not_implies_elim2" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'not_implies_elim2' expects 1 premise and 0 args"
    match notChild? arena premPairs[0]!.2 >>= binaryOpChildren? arena .implies,
          notChild? arena conclTid with
    | some (_, g), some g' =>
      if g != g' then throw s!"step '{stepLabel}': 'not_implies_elim2' mismatch"
    | _, _ => throw s!"step '{stepLabel}': 'not_implies_elim2' premise/conclusion mismatch"
  | "process_scope" =>
    if premPairs.size != 1 || args.size != 1 then
      throw s!"step '{stepLabel}': 'process_scope' expects 1 premise and 1 arg"
    let cTid ← expectTermArg args[0]! "process_scope"
    let some antes := extractScopeAntes arena premPairs[0]!.2 cTid
      | throw s!"step '{stepLabel}': 'process_scope' antecedent chain mismatch"
    if antes.isEmpty then
      throw s!"step '{stepLabel}': 'process_scope' requires at least 1 antecedent"
    if arena.boolLit? cTid == some false then
      if (notChild? arena conclTid).isNone then
        throw s!"step '{stepLabel}': 'process_scope' false-target must conclude (not ...)"
    else
      if (binaryOpChildren? arena .implies conclTid |>.map (·.2)) != some cTid then
        throw s!"step '{stepLabel}': 'process_scope' conclusion target mismatch"
  | "ite_eq" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'ite_eq' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "ite_eq"
    match ternaryOpChildren? arena .ite t, ternaryOpChildren? arena .ite conclTid with
    | some (c, a, b), some (c', eqA, eqB) =>
      if c != c' || eqChildren? arena eqA != some (t, a) ||
         eqChildren? arena eqB != some (t, b) then
        throw s!"step '{stepLabel}': 'ite_eq' conclusion mismatch"
    | _, _ => throw s!"step '{stepLabel}': 'ite_eq' premise/conclusion mismatch"
  | "bool_double_not_elim" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'bool_double_not_elim' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "bool_double_not_elim"
    match eqChildren? arena conclTid with
    | some (lhs, rhs) =>
      if (notChild? arena lhs >>= notChild? arena) != some t || rhs != t then
        throw s!"step '{stepLabel}': 'bool_double_not_elim' conclusion mismatch"
    | none => throw s!"step '{stepLabel}': 'bool_double_not_elim' conclusion is not equality"
  | "bool_impl_false1" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'bool_impl_false1' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "bool_impl_false1"
    match eqChildren? arena conclTid with
    | some (lhs, rhs) =>
      match binaryOpChildren? arena .implies lhs, notChild? arena rhs with
      | some (l, fl), some r =>
        if l != t || arena.boolLit? fl != some false || r != t then
          throw s!"step '{stepLabel}': 'bool_impl_false1' conclusion mismatch"
      | _, _ => throw s!"step '{stepLabel}': 'bool_impl_false1' equality mismatch"
    | none => throw s!"step '{stepLabel}': 'bool_impl_false1' conclusion is not equality"
  | "bool_impl_true2" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'bool_impl_true2' expects 0 premises and 1 arg"
    let t ← expectTermArg args[0]! "bool_impl_true2"
    match eqChildren? arena conclTid with
    | some (lhs, rhs) =>
      match binaryOpChildren? arena .implies lhs with
      | some (tl, r) =>
        if arena.boolLit? tl != some true || r != t || rhs != t then
          throw s!"step '{stepLabel}': 'bool_impl_true2' conclusion mismatch"
      | none => throw s!"step '{stepLabel}': 'bool_impl_true2' equality LHS mismatch"
    | none => throw s!"step '{stepLabel}': 'bool_impl_true2' conclusion is not equality"
  | "ite_else_false" =>
    if !premPairs.isEmpty || args.size != 2 then
      throw s!"step '{stepLabel}': 'ite_else_false' expects 0 premises and 2 args"
    let c ← expectTermArg args[0]! "ite_else_false"
    let f ← expectTermArg args[1]! "ite_else_false"
    match eqChildren? arena conclTid with
    | some (lhs, rhs) =>
      match ternaryOpChildren? arena .ite lhs, binaryOpChildren? arena .and rhs with
      | some (c1, f1, fl), some (c2, f2) =>
        if c1 != c || f1 != f || arena.boolLit? fl != some false || c2 != c || f2 != f then
          throw s!"step '{stepLabel}': 'ite_else_false' conclusion mismatch"
      | _, _ => throw s!"step '{stepLabel}': 'ite_else_false' conclusion mismatch"
    | none => throw s!"step '{stepLabel}': 'ite_else_false' conclusion is not equality"
  | "distinct_values" =>
    if !premPairs.isEmpty || args.size != 2 then
      throw s!"step '{stepLabel}': 'distinct_values' expects 0 premises and 2 args"
    let x ← expectTermArg args[0]! "distinct_values"
    let y ← expectTermArg args[1]! "distinct_values"
    let some vx := decodeLitVal? arena x
      | throw s!"step '{stepLabel}': 'distinct_values' arg 0 is not a literal"
    let some vy := decodeLitVal? arena y
      | throw s!"step '{stepLabel}': 'distinct_values' arg 1 is not a literal"
    if arena.nodeSort? x != arena.nodeSort? y || vx == vy then
      throw s!"step '{stepLabel}': 'distinct_values' sort/value mismatch"
    if (notChild? arena conclTid >>= eqChildren? arena) != some (x, y) then
      throw s!"step '{stepLabel}': 'distinct_values' conclusion != (not (= x y))"
  | "distinct_card_conflict" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'distinct_card_conflict' expects 0 premises and 1 arg"
    let argTid ← expectTermArg args[0]! "distinct_card_conflict"
    if argTid != conclTid then
      throw s!"step '{stepLabel}': 'distinct_card_conflict' arg != conclusion"
    let some (dTid, fl) := eqChildren? arena argTid
      | throw s!"step '{stepLabel}': 'distinct_card_conflict' arg is not an equality"
    if arena.boolLit? fl != some false then
      throw s!"step '{stepLabel}': 'distinct_card_conflict' RHS must be false"
    let some dNode := arena.nodes[dTid.toNat]? | throw "invalid distinct node"
    if dNode.op != .distinct then
      throw s!"step '{stepLabel}': 'distinct_card_conflict' LHS is not 'distinct'"
    let ds := dNode.payload.children
    if ds.size < 2 then throw s!"step '{stepLabel}': distinct arity < 2"
    let some elemSid := arena.nodeSort? ds[0]! | throw "invalid distinct element sort"
    let cardOk := match arena.sortDesc? elemSid with
      | some .bool => ds.size > 2
      | some (.bv w) => if w.toNat < 32 then ds.size > (1 <<< w.toNat) else false
      | _ => false
    if !cardOk then
      throw s!"step '{stepLabel}': 'distinct_card_conflict' cardinality not exceeded"
  | "absorb" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'absorb' expects 0 premises and 1 arg"
    let argTid ← expectTermArg args[0]! "absorb"
    if argTid != conclTid then
      throw s!"step '{stepLabel}': 'absorb' arg != conclusion"
    let some (lhs, zeroTid) := eqChildren? arena argTid
      | throw s!"step '{stepLabel}': 'absorb' arg must be (= t zero)"
    if !checkIsAbsorb arena lhs zeroTid then
      throw s!"step '{stepLabel}': 'absorb' zero element does not absorb LHS"
  | "aci_norm" =>
    if !premPairs.isEmpty || args.size != 1 then
      throw s!"step '{stepLabel}': 'aci_norm' expects 0 premises and 1 arg"
    let argTid ← expectTermArg args[0]! "aci_norm"
    if argTid != conclTid then
      throw s!"step '{stepLabel}': 'aci_norm' arg != conclusion"
    let some (lhs, rhs) := eqChildren? arena argTid
      | throw s!"step '{stepLabel}': 'aci_norm' arg is not an equality"
    if toAciNormKey arena lhs != toAciNormKey arena rhs then
      throw s!"step '{stepLabel}': 'aci_norm' sides do not have identical ACI normal form"
  | "reordering" =>
    if premPairs.size != 1 || args.size != 1 then
      throw s!"step '{stepLabel}': 'reordering' expects 1 premise and 1 arg"
    let c ← expectTermArg args[0]! "reordering"
    if c != conclTid then
      throw s!"step '{stepLabel}': 'reordering' arg != conclusion"
    let l1 := clauseFlat arena premPairs[0]!.2
    let l2 := clauseFlat arena c
    if !checkSubMultiset l1 l2 then
      throw s!"step '{stepLabel}': 'reordering' conclusion does not cover premise literals"
  | "factoring" =>
    if premPairs.size != 1 || !args.isEmpty then
      throw s!"step '{stepLabel}': 'factoring' expects 1 premise and 0 args"
    let some (_, expTid) ← synthesizeConclClauseMisc arena "factoring" stepLabel premPairs args
      | throw s!"step '{stepLabel}': internal factoring check failed"
    let expLits := clauseFlat arena expTid
    if conclTid != expTid && !sameClauseOrDirect arena expLits conclTid then
      throw s!"step '{stepLabel}': 'factoring' conclusion mismatch"
  | "resolution" =>
    if premPairs.size != 2 || args.size != 2 then
      throw s!"step '{stepLabel}': 'resolution' expects 2 premises and 2 args"
    let polTid ← expectTermArg args[0]! "resolution"
    let polBit ← expectBoolPolBit arena polTid "resolution"
    let pivTid ← expectTermArg args[1]! "resolution"
    let polTrue := polBit == 1
    let p0 := premPairs[0]!.2
    let p1 := premPairs[1]!.2
    let (aFlat, tidFlat) ← evalResolveLits arena (clauseFlat arena p0) (clauseFlat arena p1)
      polTrue pivTid
    let (aAtom, tidAtom) ← evalResolveLits aFlat #[p0] #[p1] polTrue pivTid
    if !(conclTid == tidFlat || conclTid == tidAtom ||
         sameClauseOrDirect aFlat (clauseFlat aFlat tidFlat) conclTid ||
         sameClauseOrDirect aAtom (clauseFlat aAtom tidAtom) conclTid) then
      throw s!"step '{stepLabel}': 'resolution' conclusion mismatch"
  | "chain_resolution" =>
    let some (aExp, expTid) ←
        synthesizeConclClauseMisc arena "chain_resolution" stepLabel premPairs args
      | throw s!"step '{stepLabel}': internal chain_resolution check failed"
    if conclTid != expTid && !sameClauseOrDirect aExp (clauseFlat aExp expTid) conclTid then
      throw s!"step '{stepLabel}': 'chain_resolution' conclusion mismatch"
  | "chain_m_resolution" =>
    if premPairs.isEmpty || args.size != 3 then
      throw s!"step '{stepLabel}': 'chain_m_resolution' expects >= 1 premise and 3 args"
    let c ← expectTermArg args[0]! "chain_m_resolution"
    if c != conclTid then
      throw s!"step '{stepLabel}': 'chain_m_resolution' arg 0 != conclusion"
    let polTids ← expectListArg args[1]! "chain_m_resolution"
    let pivTids ← expectListArg args[2]! "chain_m_resolution"
    if polTids.size != premPairs.size - 1 || pivTids.size != premPairs.size - 1 ||
       polTids.isEmpty then
      throw s!"step '{stepLabel}': 'chain_m_resolution' pivot list length mismatch"
    for p in polTids do
      let _ ← expectBoolPolBit arena p "chain_m_resolution"
  | _ =>
    if let some (aExp, expTid) ← synthesizeConclBool arena canonRule stepLabel premPairs args then
      if conclTid != expTid && !sameClauseOrDirect aExp (clauseFlat aExp expTid) conclTid then
        throw s!"step '{stepLabel}': '{canonRule}' conclusion mismatch"
    else if let some (aExp, expTid) ←
        synthesizeConclCnf arena canonRule stepLabel premPairs args then
      if conclTid != expTid && !sameClauseOrDirect aExp (clauseFlat aExp expTid) conclTid then
        throw s!"step '{stepLabel}': '{canonRule}' CNF conclusion mismatch"

private def ensureReflInState (st : LowerState) (tid : UInt32) :
    Except String (LowerState × UInt32) := do
  if let some fid := st.reflMemo[tid]? then
    return (st, fid)
  let (arena', eqTid) ← internEq st.arena tid tid
  let fid := st.steps.size.toUInt32
  let step : LoweredStep :=
    { opc := .refl, concl := eqTid, premises := #[], args := #[.termId tid] }
  return ({ st with
    arena := arena'
    steps := st.steps.push step
    reflMemo := st.reflMemo.insert tid fid }, fid)

private def normalizeCongAndCheck (st : LowerState) (canonRule stepLabel : String)
    (premPairs : Array (UInt32 × UInt32)) (args : Array ArgItem) (conclTid : UInt32) :
    Except String (LowerState × Array UInt32) := do
  if premPairs.isEmpty || args.size != 1 then
    throw s!"step '{stepLabel}': '{canonRule}' expects >= 1 premise and 1 arg"
  let argTid ← expectTermArg args[0]! canonRule
  let some (lhs, rhs) := eqChildren? st.arena conclTid
    | throw s!"step '{stepLabel}': '{canonRule}' conclusion must be an equality"
  if lhs != argTid then
    throw s!"step '{stepLabel}': '{canonRule}' conclusion LHS != arg term"
  let some lNode := st.arena.nodes[lhs.toNat]?
    | throw s!"invalid node in '{canonRule}'"
  let some rNode := st.arena.nodes[rhs.toNat]?
    | throw s!"invalid RHS node in '{canonRule}'"
  if lNode.op != rNode.op then
    throw s!"step '{stepLabel}': '{canonRule}' operator mismatch between LHS and RHS"
  match lNode.payload, rNode.payload with
  | .symApp s1 _, .symApp s2 _ =>
    if s1 != s2 then
      throw s!"step '{stepLabel}': '{canonRule}' symbol mismatch"
  | _, _ => pure ()
  let lCs := lNode.payload.children
  let rCs := rNode.payload.children
  if lCs.size != rCs.size then
    throw s!"step '{stepLabel}': '{canonRule}' child arity mismatch"
  if premPairs.size == lCs.size then
    for i in [0:lCs.size] do
      let some (pl, pr) := eqChildren? st.arena premPairs[i]!.2
        | throw s!"step '{stepLabel}': '{canonRule}' premise {i} is not an equality"
      if !((pl == lCs[i]! && pr == rCs[i]!) || (pr == lCs[i]! && pl == rCs[i]!)) then
        throw s!"step '{stepLabel}': '{canonRule}' premise {i} does not match child"
    return (st, premPairs.map (·.1))
  else if canonRule == "nary_cong" then
    throw s!"step '{stepLabel}': 'nary_cong' premise count ({premPairs.size}) != arity ({lCs.size})"
  else
    -- Indexed operators (e.g., `extract`, `int_to_bv`) or omitted unchanged args:
    -- match differing child positions against premises and pad unchanged positions with `refl`.
    let mut eqPairs : Array (UInt32 × UInt32 × UInt32) := Array.emptyWithCapacity premPairs.size
    for (fid, ptid) in premPairs do
      let some (pl, pr) := eqChildren? st.arena ptid
        | throw s!"step '{stepLabel}': 'cong' premise is not an equality"
      eqPairs := eqPairs.push (fid, pl, pr)
    let mut curSt := st
    let mut outPrems : Array UInt32 := Array.emptyWithCapacity lCs.size
    for i in [0:lCs.size] do
      let lc := lCs[i]!
      let rc := rCs[i]!
      if let some (fid, _, _) := eqPairs.find? fun (_, pl, pr) =>
          (pl == lc && pr == rc) || (pr == lc && pl == rc) then
        outPrems := outPrems.push fid
      else if lc == rc then
        let (st', rfid) ← ensureReflInState curSt lc
        curSt := st'
        outPrems := outPrems.push rfid
      else
        throw s!"step '{stepLabel}': 'cong' missing premise for changed child {i}"
    return (curSt, outPrems)

/-- Lower a rule's `:args` list into typed `StepArg` words matching Ruling 2 / Phase 1–3
step layouts, validating exact arity and argument shape for Family A/B constructors. -/
private def lowerStepArgs (arena : DagArena) (opc : StepOpc) (nPrem : Nat)
    (args : Array ArgItem) : Except String (Array StepArg) := do
  if opc == .symm || opc == .trans || opc == .eqResolve || opc == .trueIntro ||
      opc == .trueElim || opc == .falseIntro || opc == .falseElim ||
      opc == .andIntro || opc == .impliesElim || opc == .modusPonens || opc == .contra ||
      opc == .notNotElim || opc == .notAnd || opc == .notImpliesElim1 || opc == .notImpliesElim2 ||
      opc == .equivElim1 || opc == .equivElim2 || opc == .notEquivElim1 || opc == .notEquivElim2 ||
      opc == .xorElim1 || opc == .xorElim2 || opc == .notXorElim1 || opc == .notXorElim2 ||
      opc == .iteElim1 || opc == .iteElim2 || opc == .notIteElim1 || opc == .notIteElim2 ||
      opc == .factoring then
    if !args.isEmpty then
      throw s!"'{repr opc}' expects 0 arguments, got {args.size}"
    return #[]
  else if opc == .refl || opc == .eqRefl || opc == .cong || opc == .naryCong ||
      opc == .split || opc == .processScope || opc == .iteEq ||
      opc == .boolDoubleNotElim || opc == .boolImplFalse1 || opc == .boolImplTrue2 ||
      opc == .cnfAndNeg || opc == .cnfOrPos || opc == .cnfImpliesPos ||
      opc == .cnfImpliesNeg1 || opc == .cnfImpliesNeg2 ||
      opc == .cnfEquivPos1 || opc == .cnfEquivPos2 ||
      opc == .cnfEquivNeg1 || opc == .cnfEquivNeg2 ||
      opc == .cnfXorPos1 || opc == .cnfXorPos2 || opc == .cnfXorNeg1 || opc == .cnfXorNeg2 ||
      opc == .cnfItePos1 || opc == .cnfItePos2 || opc == .cnfItePos3 ||
      opc == .cnfIteNeg1 || opc == .cnfIteNeg2 || opc == .cnfIteNeg3 ||
      opc == .reordering || opc == .eval1 || opc == .distinctCardConflict ||
      opc == .absorb || opc == .subAc then
    if args.size != 1 then
      throw s!"'{repr opc}' expects 1 term argument, got {args.size}"
    let t ← expectTermArg args[0]! (reprStr opc)
    return #[.termId t]
  else if opc == .iteElseFalse || opc == .distinctValues then
    if args.size != 2 then
      throw s!"'{repr opc}' expects 2 term arguments, got {args.size}"
    let a ← expectTermArg args[0]! (reprStr opc)
    let b ← expectTermArg args[1]! (reprStr opc)
    return #[.termId a, .termId b]
  else if opc == .andElim || opc == .notOrElim then
    if args.size != 1 then throw s!"'{repr opc}' expects 1 index argument, got {args.size}"
    let idx ← expectU32LitArg arena args[0]! "and_elim/not_or_elim"
    return #[.rawWord idx]
  else if opc == .cnfAndPos || opc == .cnfOrNeg then
    if args.size != 2 then throw s!"'{repr opc}' expects (term, index) arguments"
    let t ← expectTermArg args[0]! "cnf_and_pos/cnf_or_neg"
    let idx ← expectU32LitArg arena args[1]! "cnf_and_pos/cnf_or_neg"
    return #[.termId t, .rawWord idx]
  else if opc == .resolution then
    if args.size != 2 then throw "'resolution' expects (polarity, pivot) arguments"
    let polTid ← expectTermArg args[0]! "resolution"
    let polBit ← expectBoolPolBit arena polTid "resolution"
    let pivTid ← expectTermArg args[1]! "resolution"
    return #[.rawWord polBit, .termId pivTid]
  else if opc == .chainResolution then
    if args.size != 2 then
      throw "'chain_resolution' expects ((@list pol...), (@list piv...)) arguments"
    let polTids ← expectListArg args[0]! "chain_resolution"
    let pivTids ← expectListArg args[1]! "chain_resolution"
    if nPrem == 0 || polTids.size != nPrem - 1 || pivTids.size != nPrem - 1 then
      throw "'chain_resolution' polarity/pivot list length does not match (n_prem - 1)"
    let mut out : Array StepArg := Array.emptyWithCapacity (2 * polTids.size)
    for i in [0:polTids.size] do
      let polBit ← expectBoolPolBit arena polTids[i]! "chain_resolution"
      out := out.push (.rawWord polBit)
      out := out.push (.termId pivTids[i]!)
    return out
  else if opc == .chainMResolution then
    if args.size != 3 then
      throw "'chain_m_resolution' expects (concl, (@list pol...), (@list piv...)) arguments"
    let polTids ← expectListArg args[1]! "chain_m_resolution"
    let pivTids ← expectListArg args[2]! "chain_m_resolution"
    if nPrem == 0 || polTids.size != nPrem - 1 || pivTids.size != nPrem - 1 then
      throw "'chain_m_resolution' polarity/pivot list length does not match (n_prem - 1)"
    let mut out : Array StepArg := Array.emptyWithCapacity (2 * polTids.size)
    for i in [0:polTids.size] do
      let polBit ← expectBoolPolBit arena polTids[i]! "chain_m_resolution"
      out := out.push (.rawWord polBit)
      out := out.push (.termId pivTids[i]!)
    return out
  else
    let mut out : Array StepArg := Array.emptyWithCapacity args.size
    for a in args do
      match a with
      | .term tid => out := out.push (.termId tid)
      | .emptyBv => out := out.push (.rawWord wireNoneU32)
      | .termList tids =>
        for tid in tids do
          out := out.push (.termId tid)
    return out

private def normalizePremOrder (arena : DagArena) (opc : StepOpc)
    (premPairs : Array (UInt32 × UInt32)) : Array UInt32 :=
  if premPairs.size == 2 && opc == .eqResolve then
    let p0 := premPairs[0]!
    let p1 := premPairs[1]!
    match eqChildren? arena p1.2 with
    | some (l, _) => if l == p0.2 then #[p0.1, p1.1] else #[p1.1, p0.1]
    | none => #[p1.1, p0.1]
  else if premPairs.size == 2 && opc == .modusPonens then
    let p0 := premPairs[0]!
    let p1 := premPairs[1]!
    match binaryOpChildren? arena .implies p1.2 with
    | some (f, _) => if f == p0.2 then #[p0.1, p1.1] else #[p1.1, p0.1]
    | none => #[p1.1, p0.1]
  else
    premPairs.map (·.1)

private def internRareRuleId (st : LowerState) (canonName : String) : LowerState × UInt32 :=
  match st.rareRuleMap[canonName]? with
  | some rid => (st, rid)
  | none =>
    let rid := st.rareRules.size.toUInt32
    ({ st with
       rareRuleMap := st.rareRuleMap.insert canonName rid
       rareRules := st.rareRules.push canonName }, rid)

/-- Lower a `ParsedScript` under `mode` into a `LoweredProof`. -/
public def lowerScript (mode : HolesMode := .phase1Holes) (script : ParsedScript) :
    Except String LoweredProof := do
  -- Pass A: Hoist all `assume` / `assert` commands to depth 0 at the front of `steps`
  -- (`FactId` `0 .. n_asserts - 1`), recording each command's hoisted `FactId`.
  let mut asserts : Array UInt32 := #[]
  let mut steps : Array LoweredStep := #[]
  let mut assumeSlotByCmd : Array UInt32 := Array.emptyWithCapacity script.cmds.size
  let mut seenAssumeNames : Std.HashMap String Unit := {}
  let mut seenNonAssume := false
  let mut hoistedAssumeCount : Nat := 0
  for cmd in script.cmds do
    match cmd with
    | .assume hypName? fTid =>
      if let some hname := hypName? then
        if seenAssumeNames.contains hname then
          throw s!"duplicate 'assume' hypothesis name '{hname}'"
        seenAssumeNames := seenAssumeNames.insert hname ()
      let k := asserts.size.toUInt32
      asserts := asserts.push fTid
      steps := steps.push
        { opc := .assume, concl := fTid, premises := #[], args := #[.rawWord k] }
      assumeSlotByCmd := assumeSlotByCmd.push k
      if seenNonAssume then
        hoistedAssumeCount := hoistedAssumeCount + 1
    | _ =>
      seenNonAssume := true
      assumeSlotByCmd := assumeSlotByCmd.push wireNoneU32

  -- Pass B: Walk commands in lexical order, binding hoisted `assume`s globally as they come
  -- into lexical scope (persisting across `step-pop`) and lowering `assume-push`, `step-pop`,
  -- and `step` commands.
  let mut st : LowerState := { arena := script.arena, asserts, steps, hoistedAssumeCount }
  for cmdIdx in [0:script.cmds.size] do
    match script.cmds[cmdIdx]! with
    | .assume hypName? fTid =>
      let factId := assumeSlotByCmd[cmdIdx]!
      if let some hname := hypName? then
        st ← bindGlobalAssume st hname factId fTid
    | .assumePush hypName fTid =>
      let factId := st.steps.size.toUInt32
      let frame : ScopeFrame :=
        { pushFactId := factId, asmTid := fTid, trailMark := st.undoTrail.size }
      let newStack := st.scopeStack.push frame
      let newMax := max st.maxDepth newStack.size
      st :=
        { st with
          steps := st.steps.push { opc := .push, concl := fTid }
          scopeStack := newStack
          maxDepth := newMax }
      st := bindHyp st hypName factId fTid
    | .step true hypName concl? ruleName prems args =>
      -- `step-pop`
      if st.scopeStack.isEmpty then
        throw s!"'step-pop' '{hypName}' without an open 'assume-push' scope"
      let canon := canonRuleName ruleName
      if canon != "scope" then
        throw s!"'step-pop' '{hypName}' requires ':rule scope', got '{ruleName}'"
      if !args.isEmpty then
        throw s!"'step-pop' '{hypName}' with ':rule scope' cannot take ':args'"
      if prems.size != 1 then
        throw s!"'step-pop' '{hypName}' with ':rule scope' requires exactly 1 premise"
      let premPairs ← resolvePremises st hypName prems
      let bodyFactId := premPairs[0]!.1
      let bodyConclTid := premPairs[0]!.2
      let frame := st.scopeStack[st.scopeStack.size - 1]!
      let (arena', impTid) ← st.arena.internOp .implies #[frame.asmTid, bodyConclTid]
      if let some explicitConcl := concl? then
        if explicitConcl != impTid then
          throw s!"'step-pop' '{hypName}' declared conclusion does not match (=> F G)"
      st := { st with arena := arena', scopeStack := st.scopeStack.pop }
      st := unwindTo st frame.trailMark
      let popFactId := st.steps.size.toUInt32
      let popStep : LoweredStep :=
        { opc := .pop, concl := impTid, premises := #[bodyFactId], args := #[] }
      st :=
        { st with
          steps := st.steps.push popStep
          stats := st.stats.recordCovered "scope" }
      st := bindHyp st hypName popFactId impTid
    | .step false hypName concl? ruleName prems args =>
      -- ordinary `step`
      let canon := canonRuleName ruleName
      let premPairs ← resolvePremises st hypName prems
      let policy := resolveRulePolicy mode ruleName
      match policy with
      | .reject reason =>
        throw s!"step '{hypName}': {reason}"
      | .holeLemma =>
        let (arena', conclTid) ←
          match concl? with
          | some c => pure (st.arena, c)
          | none => synthesizeConcl st.arena canon hypName premPairs args
        st := { st with arena := arena' }
        let factId := st.steps.size.toUInt32
        let lemmaIdx := st.lemmas.size.toUInt32
        let holeStep : LoweredStep :=
          { opc := .lemma
            concl := conclTid
            premises := #[]
            args := #[.rawWord lemmaIdx] }
        st :=
          { st with
            lemmas := st.lemmas.push conclTid
            steps := st.steps.push holeStep
            stats := st.stats.recordHole canon }
        st := bindHyp st hypName factId conclTid
      | .native opc =>
        if canon == "evaluate" then
          if !premPairs.isEmpty || args.size != 1 then
            throw s!"step '{hypName}': 'evaluate' expects 0 premises and 1 arg"
          let argTid ← expectTermArg args[0]! "evaluate"
          let splitRes ←
            splitEvaluate st.arena argTid concl? st.steps.size.toUInt32 hypName
          let finStep := splitRes.steps[splitRes.steps.size - 1]!
          st :=
            { st with
              arena := splitRes.arena
              steps := st.steps ++ splitRes.steps
              stats := st.stats.recordCovered canon
              eval1SplitSourceCount := st.eval1SplitSourceCount + 1
              eval1EmittedStepCount := st.eval1EmittedStepCount + splitRes.steps.size }
          st := bindHyp st hypName splitRes.finalFactId finStep.concl
        else
          let (arena', conclTid) ←
            match concl? with
            | some c =>
              validateExplicitFamilyAB st.arena canon hypName premPairs args c
              pure (st.arena, c)
            | none => synthesizeConcl st.arena canon hypName premPairs args
          st := { st with arena := arena' }
          let (st', premFactIds) ←
            if canon == "cong" || canon == "nary_cong" then
              normalizeCongAndCheck st canon hypName premPairs args conclTid
            else
              pure (st, normalizePremOrder st.arena opc premPairs)
          st := st'
          let factId := st.steps.size.toUInt32
          let loweredArgs ← lowerStepArgs st.arena opc premFactIds.size args
          let stepRec : LoweredStep :=
            { opc, concl := conclTid, premises := premFactIds, args := loweredArgs }
          st :=
            { st with
              steps := st.steps.push stepRec
              stats := st.stats.recordCovered canon }
          st := bindHyp st hypName factId conclTid
      | .rareCall cname =>
        let (arena', conclTid) ←
          match concl? with
          | some c => pure (st.arena, c)
          | none => synthesizeConcl st.arena canon hypName premPairs args
        st := { st with arena := arena' }
        let factId := st.steps.size.toUInt32
        let (st', rid) := internRareRuleId st cname
        st := st'
        let tailArgs ← lowerStepArgs st.arena .rare premPairs.size args
        let stepRec : LoweredStep :=
          { opc := .rare
            concl := conclTid
            premises := premPairs.map (·.1)
            args := #[.rawWord rid] ++ tailArgs }
        st :=
          { st with
            steps := st.steps.push stepRec
            stats := st.stats.recordCovered canon }
        st := bindHyp st hypName factId conclTid

  if !st.scopeStack.isEmpty then
    throw s!"unclosed 'assume-push' scope at end of lowering (depth = {st.scopeStack.size})"
  if st.steps.isEmpty then
    throw "proof script contains zero proof/assumption steps"

  let lastConcl := st.steps[st.steps.size - 1]!.concl
  let endsInFalse := (st.arena.boolLit? lastConcl == some false)
  return {
    arena := st.arena
    asserts := st.asserts
    lemmas := st.lemmas
    steps := st.steps
    maxDepth := st.maxDepth
    endsInFalse
    rareRules := st.rareRules
    stats := st.stats
    eval1SplitSourceCount := st.eval1SplitSourceCount
    eval1EmittedStepCount := st.eval1EmittedStepCount
    hoistedAssumeCount := st.hoistedAssumeCount
  }

end LeanQbe.T.Examples.Cpc.Stage1
