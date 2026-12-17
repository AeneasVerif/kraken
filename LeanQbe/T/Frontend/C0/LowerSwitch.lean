module

public import LeanQbe.T.Frontend.C0.LowerBase
import Std.Data.HashSet.Basic

/-!
# C0 Switch, Balanced `.ult` Bisection (OPT-12), Else-If Chain, and Const-Table Lowering

Extracts `switch` hoisting, OPT-12 balanced `.ult` binary search dispatch, `else if` chain
collection, and inline `static const` table lowering (`buildConstTableTreeLExpr` /
`lowerConstTableLookupWith`) out of `Lower.lean` to keep every C0 lowering module well under
the P0-5 file-size cap (`<= 1,500` LOC).

Both `lowerSwitchWith` (for `K ≥ 8` cases when `ctx.balancedSwitch := true`) and
`buildConstTableTreeLExpr` share the same generic `buildBalancedUltTree` bisection builder.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

/-! ## Shared OPT-12 Balanced `.ult` Bisection Builder -/

/-- Minimum case count for automatic OPT-12 balanced `.ult` switch bisection.
Switches with fewer than `switchBisectMin` cases use a compact linear `.cmp .eq` ladder. -/
public def switchBisectMin : Nat := 8

private def buildBalancedUltTreeGo (n : Nat) (scrA : LArg)
    (keyAt : Nat → Nat) (mkLeaf : Nat → Nat → LExpr × Nat) (cmpName : String) :
    Nat → Nat → Nat → Nat → LExpr × Nat
  | 0, lo, _, nextVar => mkLeaf lo nextVar
  | fuel + 1, lo, hi, nextVar =>
    if lo + 1 ≥ hi then
      mkLeaf lo nextVar
    else
      let lt := Ty.bits n
      let mid := (lo + hi) / 2
      let vId := nextVar + 1
      let cVar : LVar := { id := vId, name := cmpName, ty := .bool }
      let (tBranch, nv1) := buildBalancedUltTreeGo n scrA keyAt mkLeaf cmpName fuel lo mid vId
      let (eBranch, nv2) := buildBalancedUltTreeGo n scrA keyAt mkLeaf cmpName fuel mid hi nv1
      let op : LOp := ⟨[.bool], [lt, lt], .cmp .ult lt,
        [scrA, .imm lt (BitVec.ofNat n (keyAt mid))]⟩
      (.let_ op [cVar] (.jnz (.var cVar.id .bool) tBranch eBranch), nv2)

/-- Build a balanced `.ult` binary decision tree over sorted indices `[lo, hi)`.
Splits at `mid = (lo + hi) / 2` comparing `scrA < keyAt mid` (unsigned `Ty.bits n`) and calls
`mkLeaf lo nextVar` when `lo + 1 ≥ hi`. -/
public def buildBalancedUltTree (n : Nat) (scrA : LArg)
    (keyAt : Nat → Nat) (mkLeaf : Nat → Nat → LExpr × Nat)
    (lo hi nextVar : Nat) (cmpName : String := "tcmp") : LExpr × Nat :=
  buildBalancedUltTreeGo n scrA keyAt mkLeaf cmpName (hi - lo) lo hi nextVar

/-! ## Inline `static const` Lookup Table Lowering (`ext5`) -/

private def evalConstIdxOptGo (ctx : LowerCtx) (env : LocalEnv) :
    Expr → Except String (Option Int)
  | .intLit v _ _ => pure (some v)
  | .boolLit b => pure (some (if b then 1 else 0))
  | .var nm =>
    if (lookupEnv? env nm).isSome then pure none
    else pure (ctx.enums.get? nm)
  | .unary op a =>
    match op with
    | .pos => evalConstIdxOptGo ctx env a
    | .neg => do pure ((← evalConstIdxOptGo ctx env a).map (-·))
    | .bitnot => do pure ((← evalConstIdxOptGo ctx env a).map fun v => -(v + 1))
    | .lognot => do pure ((← evalConstIdxOptGo ctx env a).map fun v => if v == 0 then 1 else 0)
    | _ => pure none
  | .binary op a b => do
    let some va ← evalConstIdxOptGo ctx env a | pure none
    let some vb ← evalConstIdxOptGo ctx env b | pure none
    let v ← evalConstBinOp op va vb
    pure (some v)
  | .ternary c t e => do
    let some vc ← evalConstIdxOptGo ctx env c | pure none
    if vc != 0 then evalConstIdxOptGo ctx env t else evalConstIdxOptGo ctx env e
  | _ => pure none

public def evalConstIdxOpt (ctx : LowerCtx) (env : LocalEnv) (e : Expr) :
    Except String (Option Int) :=
  evalConstIdxOptGo ctx env e

/-- Build the balanced `.ult` decision-tree `LExpr` for a constant table jumping to `jLbl`,
reusing `buildBalancedUltTree`. -/
public def buildConstTableTreeLExpr (jLbl : Nat) (idxArg : LArg)
    (vals : List Nat) (elemBits : Nat) (isBool : Bool) (startVar : Nat := 0) :
    LExpr × Nat :=
  let mkLeaf (lo nv : Nat) : LExpr × Nat :=
    let entry := vals[lo]!
    if isBool then
      (.jump jLbl [.bool] [.imm .bool (entry != 0)], nv)
    else
      (.jump jLbl [.bits elemBits] [.imm (.bits elemBits) (BitVec.ofNat elemBits entry)], nv)
  buildBalancedUltTree 64 idxArg (fun mid => mid) mkLeaf 0 vals.length startVar "tcmp"

/-- Lower an indexed read `tbl[idxE]` of an inline `static const` table:
* constant index -> immediate fold with OOB check,
* `total_bits ≤ 64` -> single bit-packed `u64` immediate + shift/trunc,
* `len ≤ 16` -> 1-block join `group` driven by `buildConstTableTreeLExpr`. -/
public def lowerConstTableLookupWith
    (lowerExprFn : LowerCtx → LocalEnv → Expr → (C0Type → LArg → LowerM LExpr) → LowerM LExpr)
    (ctx : LowerCtx) (env : LocalEnv) (tbl : ResolvedConstTable) (idxE : Expr)
    (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
  if let some cIdx ← MonadExcept.ofExcept (evalConstIdxOpt ctx env idxE) then
    if cIdx < 0 || cIdx.toNat ≥ tbl.vals.length then
      throw s!"constant index {cIdx} out of bounds for table '{tbl.name}[{tbl.vals.length}]'"
    let entry := tbl.vals[cIdx.toNat]!
    if tbl.isBool then
      return ← k .bool (.imm .bool (entry != 0))
    else
      let lt := Ty.bits tbl.elemBits
      return ← k tbl.elemTy (.imm lt (BitVec.ofNat tbl.elemBits entry))
  lowerExprFn ctx env idxE fun idxTy idxArg =>
    convertVal ctx.layout idxTy .u64 idxArg fun idx64 => do
      let totalBits := tbl.vals.length * tbl.elemBits
      if totalBits ≤ 64 then
        let packed := packBvListNat tbl.elemBits tbl.vals
        let afterBitOff := fun bitOff =>
          emitOp1 i64 [i64, i64] (.lshr i64) [.imm i64 packed, bitOff] "tbl_raw" fun shifted =>
            if tbl.isBool then
              emitOp1 i64 [i64, i64] (.and i64) [shifted, .imm i64 1#64] "tbl_m" fun msk =>
                emitOp1 .bool [i64, i64] (.cmp .ne i64) [msk, .imm i64 0#64] "tbl_b"
                  (k .bool)
            else if tbl.elemBits == 64 then
              k tbl.elemTy shifted
            else
              emitOp1 (.bits tbl.elemBits) [i64] (.trunc 64 tbl.elemBits) [shifted] "tbl_v"
                (k tbl.elemTy)
        if tbl.elemBits == 1 then
          afterBitOff idx64
        else
          let sh :=
            if tbl.elemBits == 8 then 3
            else if tbl.elemBits == 16 then 4
            else if tbl.elemBits == 32 then 5
            else if tbl.elemBits == 64 then 6
            else 0
          emitOp1 i64 [i64, i64] (.shl i64) [idx64, .imm i64 (BitVec.ofNat 64 sh)]
            "tbl_sh" afterBitOff
      else
        let lt ← MonadExcept.ofExcept (lowerScalarTy ctx.layout tbl.elemTy)
        let jLbl ← freshLblId
        let jVar ← freshLVar "tbl_v" lt
        recordGroup "tbl_join" s!"tbl_{tbl.name}_{jLbl}" [jVar]
        let joinBody ← k tbl.elemTy (.var jVar.id lt)
        let st ← get
        let (entry, nv) := buildConstTableTreeLExpr jLbl idx64
          tbl.vals tbl.elemBits tbl.isBool st.nextVar
        set { st with nextVar := nv + 1 }
        pure (.group [(jLbl, [jVar], joinBody)] entry)

/-- Lower an indexed read `tbl[idxE]` of a `.rodata`-backed `static const` byte/word/bool table:
emits `LExpr.roAddr tbl.name` + element-scaled byte offset + `loadMemScalar` (checking compile-time
constant indices for OOB). -/
public def lowerRodataTableLookupWith
    (lowerExprFn : LowerCtx → LocalEnv → Expr → (C0Type → LArg → LowerM LExpr) → LowerM LExpr)
    (ctx : LowerCtx) (env : LocalEnv) (tbl : ResolvedConstTable) (idxE : Expr)
    (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
  let elemSz := tbl.elemBytes
  if let some cIdx ← MonadExcept.ofExcept (evalConstIdxOpt ctx env idxE) then
    if cIdx < 0 || cIdx.toNat ≥ tbl.vals.length then
      throw s!"constant index {cIdx} out of bounds for table '{tbl.name}[{tbl.vals.length}]'"
    emitRoAddr tbl.name s!"ro_{tbl.name}" fun base =>
      addOffset base (cIdx.toNat * elemSz) fun addr =>
        loadMemScalar ctx.layout tbl.elemTy addr k
  else
    lowerExprFn ctx env idxE fun idxTy idxArg =>
      convertVal ctx.layout idxTy .i64 idxArg fun idx64 =>
        emitRoAddr tbl.name s!"ro_{tbl.name}" fun base =>
          let addAndLoad (off : LArg) : LowerM LExpr :=
            emitOp1 i64 [i64, i64] (.add i64) [base, off] "ro_elt" fun addr =>
              loadMemScalar ctx.layout tbl.elemTy addr k
          if elemSz == 1 then
            addAndLoad idx64
          else if elemSz == 2 || elemSz == 4 || elemSz == 8 then
            let sh := if elemSz == 2 then 1 else if elemSz == 4 then 2 else 3
            emitOp1 i64 [i64, i64] (.shl i64) [idx64, .imm i64 (BitVec.ofNat 64 sh)]
              "ro_off" addAndLoad
          else
            emitOp1 i64 [i64, i64] (.mul i64) [idx64, .imm i64 (BitVec.ofNat 64 elemSz)]
              "ro_off" addAndLoad

/-! ## `else if` Flattening & Structured `switch` Lowering (`ext2` + OPT-12) -/

private def collectIfChainGo : Nat → Stmt → List (Expr × Stmt) → List (Expr × Stmt) × Stmt
  | 0, s, accRev => (accRev.reverse, s)
  | fuel + 1, s, accRev =>
    match s with
    | .ifStmt c t (some e) =>
      match e with
      | .ifStmt _ _ _ => collectIfChainGo fuel e ((c, t) :: accRev)
      | _ => (((c, t) :: accRev).reverse, e)
    | .ifStmt c t none => (((c, t) :: accRev).reverse, .empty)
    | _ => (accRev.reverse, s)

public def collectIfChain (s : Stmt) : List (Expr × Stmt) × Stmt :=
  collectIfChainGo 100000 s []

private def isEmptyArmBody (ss : List Stmt) : Bool :=
  ss.all fun | .empty => true | _ => false

private def stmtHasTopDeclGo : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match s with
    | .decl _ _ _ => true
    | .labelStmt _ inner => stmtHasTopDeclGo fuel inner
    | _ => false

private def stmtHasTopDecl (s : Stmt) : Bool := stmtHasTopDeclGo 10000 s

private abbrev SwitchBlockInfo :=
  Nat × SwitchArm × List (Nat × String × C0Type × Ty) × Nat × List LVar

private def collectSwitchBlocks (env : LocalEnv) :
    List SwitchArm → Nat → Bool → Std.HashMap String Unit → List SwitchBlockInfo →
    LowerM (List SwitchBlockInfo)
  | [], _, _, _, accRev => pure accRev.reverse
  | arm :: rest, idx, prevFalls, chainMut, accRev => do
    if isEmptyArmBody arm.body then
      collectSwitchBlocks env rest (idx + 1) prevFalls chainMut accRev
    else
      let armFalls := stmtBlockFallThrough arm.body
      if armFalls && !rest.isEmpty && arm.body.any stmtHasTopDecl then
        throw "local declaration in fallthrough switch arm must be inside a '{ ... }' block"
      let armVars ← if prevFalls then
          MonadExcept.ofExcept (selectJoinVars env chainMut)
        else pure []
      let armLbl ← freshLblId
      let armLvs ← allocJoinVars armVars
      let blk : SwitchBlockInfo := (idx, arm, armVars, armLbl, armLvs)
      let (pf', cm') :=
        if armFalls then (true, setUnion chainMut (stmtMutatedLocals false false (.block arm.body)))
        else (false, {})
      collectSwitchBlocks env rest (idx + 1) pf' cm' (blk :: accRev)

private def checkArmCaseVals (n : Nat) :
    List Int → Std.HashSet Nat → LowerM (Std.HashSet Nat)
  | [], seen => pure seen
  | v :: vs, seen => do
    let key := (BitVec.ofInt n v).toNat
    if seen.contains key then
      throw s!"duplicate case value {v} in switch"
    checkArmCaseVals n vs (seen.insert key)

private def checkAllArmCases (n : Nat) :
    List SwitchArm → Std.HashSet Nat → LowerM Unit
  | [], _ => pure ()
  | arm :: rest, seen => do
    let seen' ← checkArmCaseVals n arm.vals seen
    checkAllArmCases n rest seen'

private def recordSwitchArmGroups : List SwitchBlockInfo → LowerM Unit
  | [] => pure ()
  | (_, _, _, lblId, lvs) :: rest => do
    recordGroup "switch_arm" s!"sw_arm_{lblId}" lvs
    recordSwitchArmGroups rest

private def compileSwitchBlocks
    (lowerStmtListFn :
      LowerCtx → LocalEnv → List Stmt → (LocalEnv → LowerM LExpr) → LowerM LExpr)
    (ctxSw : LowerCtx) (env : LocalEnv) (jumpBrk : LocalEnv → LowerM LExpr) :
    List SwitchBlockInfo → List (Nat × List LVar × LExpr) →
    LowerM (List (Nat × List LVar × LExpr))
  | [], accRev => pure accRev.reverse
  | (_, arm, vars, lblId, lvs) :: rest, accRev => do
    let armEnv := rebindJoinVars env vars lvs
    let bodyExpr ← lowerStmtListFn ctxSw armEnv arm.body fun envNext =>
      match rest with
      | (_, _, nxtVars, nxtLbl, nxtLvs) :: _ => do
        let args ← MonadExcept.ofExcept (snapshotArgs envNext nxtVars)
        pure (.jump nxtLbl (nxtLvs.map (·.ty)) args)
      | [] => jumpBrk envNext
    compileSwitchBlocks lowerStmtListFn ctxSw env jumpBrk rest ((lblId, lvs, bodyExpr) :: accRev)

private def pushCasePairs (n : Nat) (armJump : LExpr) :
    List Int → Array (Nat × LExpr) → Array (Nat × LExpr)
  | [], arr => arr
  | v :: vs, arr => pushCasePairs n armJump vs (arr.push ((BitVec.ofInt n v).toNat, armJump))

private def collectBalancedCasePairs (n : Nat) (blocks : List SwitchBlockInfo)
    (jumpToTarget : Option SwitchBlockInfo → LowerM LExpr) :
    List SwitchArm → Nat → Array (Nat × LExpr) → LowerM (Array (Nat × LExpr))
  | [], _, arr => pure arr
  | arm :: rest, armIdx, arr => do
    let arr' ← if arm.vals.isEmpty then pure arr
      else
        let tgt? := blocks.find? fun blk => armIdx ≤ blk.1
        let armJump ← jumpToTarget tgt?
        pure (pushCasePairs n armJump arm.vals arr)
    collectBalancedCasePairs n blocks jumpToTarget rest (armIdx + 1) arr'

/-- Emit OPT-12 balanced `.ult` dispatch over strictly sorted unsigned `(key, armJump)` pairs.
Dense contiguous ranges `[k_lo, k_lo + m)` use a single unsigned range guard plus direct
bisection (zero leaf `.eq` checks); sparse keys bisect to a single `.cmp .eq` leaf check. -/
private def buildSwitchBalancedDispatch (n : Nat) (scrA : LArg)
    (sortedCases : Array (Nat × LExpr)) (defExpr : LExpr) : LowerM LExpr := do
  let lt := Ty.bits n
  let m := sortedCases.size
  let kLo := (sortedCases.getD 0 (0, .hlt)).1
  let kHi := (sortedCases.getD (m - 1) (0, .hlt)).1
  let isDense := kHi - kLo + 1 == m
  if isDense then
    let emitDense (scr : LArg) : LowerM LExpr := do
      let st ← get
      let (tree, nv) := buildBalancedUltTree n scr (fun idx => idx)
        (fun idx v => ((sortedCases.getD idx (0, defExpr)).2, v)) 0 m st.nextVar "sw_ult"
      set { st with nextVar := nv + 1 }
      if m < 2 ^ n then
        emitOp1 .bool [lt, lt] (.cmp .ult lt) [scr, .imm lt (BitVec.ofNat n m)] "sw_rng"
          fun inRng => pure (.jnz inRng tree defExpr)
      else
        pure tree
    if kLo == 0 then
      emitDense scrA
    else
      emitOp1 lt [lt, lt] (.sub lt) [scrA, .imm lt (BitVec.ofNat n kLo)] "sw_sub" emitDense
  else
    let st ← get
    let mkSparseLeaf (idx nv : Nat) : LExpr × Nat :=
      let (kv, armJump) := sortedCases.getD idx (0, defExpr)
      let vId := nv + 1
      let eqVar : LVar := { id := vId, name := "sw_eq", ty := .bool }
      let op : LOp := ⟨[.bool], [lt, lt], .cmp .eq lt, [scrA, .imm lt (BitVec.ofNat n kv)]⟩
      (.let_ op [eqVar] (.jnz (.var eqVar.id .bool) armJump defExpr), vId)
    let (tree, nv) := buildBalancedUltTree n scrA
      (fun idx => (sortedCases.getD idx (0, defExpr)).1)
      mkSparseLeaf 0 m st.nextVar "sw_ult"
    set { st with nextVar := nv + 1 }
    pure tree

/-- Lower a C0 `switch` statement with hoisted arm blocks (zero fallthrough code duplication),
optional outer break-join group, and linear `.eq` (< 8 cases) or OPT-12 balanced `.ult`
dispatch (`≥ 8` cases when `ctx.balancedSwitch := true`). -/
public def lowerSwitchWith
    (lowerExprFn : LowerCtx → LocalEnv → Expr → (C0Type → LArg → LowerM LExpr) → LowerM LExpr)
    (lowerStmtListFn :
      LowerCtx → LocalEnv → List Stmt → (LocalEnv → LowerM LExpr) → LowerM LExpr)
    (ctx : LowerCtx) (env : LocalEnv) (scrut : Expr) (arms : List SwitchArm)
    (k : LocalEnv → LowerM LExpr) : LowerM LExpr := do
  if (arms.filter (·.hasDefault)).length > 1 then
    throw "duplicate 'default' label in switch"
  let fallsOut := stmtMayFallThrough (.switchStmt scrut arms)
  let blocks ← collectSwitchBlocks env arms 0 false {} []
  let checkScrutAndCases (scrTy : C0Type) : LowerM Nat := do
    let pty := intPromote scrTy
    let n := intBitWidth pty
    if n == 0 then
      throw "switch condition must have integer type"
    checkAllArmCases n arms {}
    pure n
  if blocks.isEmpty then
    lowerExprFn ctx env scrut fun sty _ => do
      let _ ← checkScrutAndCases sty
      if fallsOut then k env else pure .hlt
  else
    let (brkLbl, brkLvs, jVars, afterBody, ctxSw) ←
      if fallsOut then
        let mutSet :=
          arms.foldl (fun acc a => setUnion acc (stmtMutatedLocals false false (.block a.body))) {}
        let jv ← MonadExcept.ofExcept (selectJoinVars env mutSet)
        let bl ← freshLblId
        let blvs ← allocJoinVars jv
        recordGroup "switch_join" s!"sw_{bl}" blvs
        let brkTarget : JumpTarget := { lblId := bl, vars := jv }
        let envAfter := rebindJoinVars env jv blvs
        let ab ← k envAfter
        pure (bl, blvs, jv, ab, { ctx with breakTarget := some brkTarget })
      else
        pure (0, [], [], .hlt, { ctx with breakTarget := none })
    let jumpBrk : LocalEnv → LowerM LExpr := fun envCur =>
      if fallsOut then do
        let args ← MonadExcept.ofExcept (snapshotArgs envCur jVars)
        pure (.jump brkLbl (brkLvs.map (·.ty)) args)
      else pure .hlt
    recordSwitchArmGroups blocks
    let compiledBlocks ← compileSwitchBlocks lowerStmtListFn ctxSw env jumpBrk blocks []
    let entry ← lowerExprFn ctx env scrut fun sty sa => do
      let n ← checkScrutAndCases sty
      let pty := intPromote sty
      convertVal ctx.layout sty pty sa fun scrA => do
        let lt := Ty.bits n
        let targetForArmIdx (armIdx : Nat) : Option SwitchBlockInfo :=
          blocks.find? fun blk => armIdx ≤ blk.1
        let jumpToTarget (tgt? : Option SwitchBlockInfo) : LowerM LExpr :=
          match tgt? with
          | some (_, _, vars, lblId, lvs) => do
            let args ← MonadExcept.ofExcept (snapshotArgs env vars)
            pure (.jump lblId (lvs.map (·.ty)) args)
          | none => jumpBrk env
        let defArmIdx? := arms.findIdx? (·.hasDefault)
        let defExpr ← jumpToTarget (defArmIdx?.bind targetForArmIdx)
        let totalCases := arms.foldl (fun acc a => acc + a.vals.length) 0
        let dispatch ←
          if ctx.balancedSwitch && totalCases ≥ switchBisectMin then
            let casePairs ← collectBalancedCasePairs n blocks jumpToTarget arms 0 #[]
            let sortedCases := casePairs.qsort fun a b => a.1 < b.1
            buildSwitchBalancedDispatch n scrA sortedCases defExpr
          else
            let rec buildCases : List (SwitchArm × Nat) → LowerM LExpr
              | [] => pure defExpr
              | (arm, armIdx) :: rest => do
                let elseChain ← buildCases rest
                if arm.vals.isEmpty then pure elseChain
                else
                  let armJump ← jumpToTarget (targetForArmIdx armIdx)
                  let rec testVals : List Int → LowerM LExpr
                    | [] => pure elseChain
                    | v :: vs => do
                      let restTest ← testVals vs
                      emitOp1 .bool [lt, lt] (.cmp .eq lt)
                        [scrA, .imm lt (BitVec.ofInt n v)] "sw_eq" fun eqB =>
                        pure (.jnz eqB armJump restTest)
                  testVals arm.vals
            buildCases arms.zipIdx
        pure (.group compiledBlocks dispatch)
    if fallsOut then
      pure (.group [(brkLbl, brkLvs, afterBody)] entry)
    else
      pure entry

end LeanQbe.T.Frontend.C0
