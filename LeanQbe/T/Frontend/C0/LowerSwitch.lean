module

public import LeanQbe.T.Frontend.C0.LowerBase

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

public section

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

/-! ## Shared OPT-12 Balanced `.ult` Bisection Builder -/

/-- Minimum case count for automatic OPT-12 balanced `.ult` switch bisection.
Switches with fewer than `switchBisectMin` cases use a compact linear `.cmp .eq` ladder. -/
def switchBisectMin : Nat := 8

/-- Build a balanced `.ult` binary decision tree over sorted indices `[lo, hi)`.
Splits at `mid = (lo + hi) / 2` comparing `scrA < keyAt mid` (unsigned `Ty.bits n`) and calls
`mkLeaf lo nextVar` when `lo + 1 ≥ hi`. -/
def buildBalancedUltTree (n : Nat) (scrA : LArg)
    (keyAt : Nat → Nat) (mkLeaf : Nat → Nat → LExpr × Nat)
    (lo hi nextVar : Nat) (cmpName : String := "tcmp") : LExpr × Nat :=
  let lt := Ty.bits n
  if h : lo + 1 ≥ hi then
    mkLeaf lo nextVar
  else
    let mid := (lo + hi) / 2
    let vId := nextVar + 1
    let cVar : LVar := { id := vId, name := cmpName, ty := .bool }
    let (tBranch, nv1) := buildBalancedUltTree n scrA keyAt mkLeaf lo mid vId cmpName
    let (eBranch, nv2) := buildBalancedUltTree n scrA keyAt mkLeaf mid hi nv1 cmpName
    let op : LOp := ⟨[.bool], [lt, lt], .cmp .ult lt,
      [scrA, .imm lt (BitVec.ofNat n (keyAt mid))]⟩
    (.let_ op [cVar] (.jnz (.var cVar.id .bool) tBranch eBranch), nv2)
termination_by hi - lo
decreasing_by all_goals omega

/-! ## Inline `static const` Lookup Table Lowering (`ext5`) -/

def evalConstIdxOpt (ctx : LowerCtx) (env : LocalEnv) : Expr → Except String (Option Int)
  | .intLit v _ _ => pure (some v)
  | .boolLit b => pure (some (if b then 1 else 0))
  | .var nm =>
    if (lookupEnv? env nm).isSome then pure none
    else pure (ctx.enums.get? nm)
  | .unary .pos a => evalConstIdxOpt ctx env a
  | .unary .neg a => do pure ((← evalConstIdxOpt ctx env a).map (-·))
  | .unary .bitnot a => do pure ((← evalConstIdxOpt ctx env a).map fun v => -(v + 1))
  | .unary .lognot a => do
    pure ((← evalConstIdxOpt ctx env a).map fun v => if v == 0 then 1 else 0)
  | .binary op a b => do
    let some va ← evalConstIdxOpt ctx env a | pure none
    let some vb ← evalConstIdxOpt ctx env b | pure none
    let v ← evalConstBinOp op va vb
    pure (some v)
  | .ternary c t e => do
    let some vc ← evalConstIdxOpt ctx env c | pure none
    if vc != 0 then evalConstIdxOpt ctx env t else evalConstIdxOpt ctx env e
  | _ => pure none

/-- Build the balanced `.ult` decision-tree `LExpr` for a constant table jumping to `jLbl`,
reusing `buildBalancedUltTree`. -/
def buildConstTableTreeLExpr (jLbl : Nat) (idxArg : LArg)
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
def lowerConstTableLookupWith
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
          let sh := match tbl.elemBits with
            | 8 => 3 | 16 => 4 | 32 => 5 | 64 => 6 | _ => 0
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
def lowerRodataTableLookupWith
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
            let sh := match elemSz with | 2 => 1 | 4 => 2 | _ => 3
            emitOp1 i64 [i64, i64] (.shl i64) [idx64, .imm i64 (BitVec.ofNat 64 sh)]
              "ro_off" addAndLoad
          else
            emitOp1 i64 [i64, i64] (.mul i64) [idx64, .imm i64 (BitVec.ofNat 64 elemSz)]
              "ro_off" addAndLoad

/-! ## `else if` Flattening & Structured `switch` Lowering (`ext2` + OPT-12) -/

def collectIfChain : Stmt → List (Expr × Stmt) × Stmt
  | .ifStmt c t (some e@(.ifStmt _ _ _)) =>
    let (arms, tail) := collectIfChain e
    ((c, t) :: arms, tail)
  | .ifStmt c t els? => ([(c, t)], els?.getD .empty)
  | s => ([], s)

private def isEmptyArmBody (ss : List Stmt) : Bool :=
  ss.all fun | .empty => true | _ => false

private def stmtHasTopDecl : Stmt → Bool
  | .decl _ _ _ => true
  | .labelStmt _ s => stmtHasTopDecl s
  | _ => false

private structure SwitchBlockInfo : Type where
  armIdx : Nat
  arm : SwitchArm
  vars : List (Nat × String × C0Type × Ty)
  lblId : Nat
  lvs : List LVar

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
def lowerSwitchWith
    (lowerExprFn : LowerCtx → LocalEnv → Expr → (C0Type → LArg → LowerM LExpr) → LowerM LExpr)
    (lowerStmtListFn :
      LowerCtx → LocalEnv → List Stmt → (LocalEnv → LowerM LExpr) → LowerM LExpr)
    (ctx : LowerCtx) (env : LocalEnv) (scrut : Expr) (arms : List SwitchArm)
    (k : LocalEnv → LowerM LExpr) : LowerM LExpr := do
  if (arms.filter (·.hasDefault)).length > 1 then
    throw "duplicate 'default' label in switch"
  let fallsOut := stmtMayFallThrough (.switchStmt scrut arms)
  let mut blocks : List SwitchBlockInfo := []
  let mut prevFalls := false
  let mut chainMut : Std.HashSet String := {}
  let nArms := arms.length
  for idx in [:nArms] do
    let arm := arms[idx]!
    if isEmptyArmBody arm.body then
      pure ()
    else
      let armFalls := stmtBlockFallThrough arm.body
      if armFalls && idx + 1 < nArms && arm.body.any stmtHasTopDecl then
        throw "local declaration in fallthrough switch arm must be inside a '{ ... }' block"
      let armVars ← if prevFalls then
          MonadExcept.ofExcept (selectJoinVars env chainMut)
        else pure []
      let armLbl ← freshLblId
      let armLvs ← allocJoinVars armVars
      blocks := blocks ++ [{ armIdx := idx, arm, vars := armVars, lblId := armLbl, lvs := armLvs }]
      if armFalls then
        prevFalls := true
        chainMut := setUnion chainMut (stmtMutatedLocals false false (.block arm.body))
      else
        prevFalls := false
        chainMut := {}
  let checkScrutAndCases (scrTy : C0Type) : LowerM Nat := do
    let pty := intPromote scrTy
    let n := intBitWidth pty
    if n == 0 then
      throw "switch condition must have integer type"
    let mut seenCases : Std.HashSet Nat := {}
    for arm in arms do
      for v in arm.vals do
        let key := (BitVec.ofInt n v).toNat
        if seenCases.contains key then
          throw s!"duplicate case value {v} in switch"
        seenCases := seenCases.insert key
    pure n
  if blocks.isEmpty then
    lowerExprFn ctx env scrut fun sty _ => do
      let _ ← checkScrutAndCases sty
      if fallsOut then k env else pure .hlt
  else
    let mut brkLbl : Nat := 0
    let mut brkLvs : List LVar := []
    let mut jVars : List (Nat × String × C0Type × Ty) := []
    let mut afterBody : LExpr := .hlt
    let mut ctxSw : LowerCtx := { ctx with breakTarget := none }
    if fallsOut then
      let mutSet :=
        arms.foldl (fun acc a => setUnion acc (stmtMutatedLocals false false (.block a.body))) {}
      jVars ← MonadExcept.ofExcept (selectJoinVars env mutSet)
      brkLbl ← freshLblId
      brkLvs ← allocJoinVars jVars
      recordGroup "switch_join" s!"sw_{brkLbl}" brkLvs
      let brkTarget : JumpTarget := { lblId := brkLbl, vars := jVars }
      let envAfter := rebindJoinVars env jVars brkLvs
      afterBody ← k envAfter
      ctxSw := { ctx with breakTarget := some brkTarget }
    let jumpBrk : LocalEnv → LowerM LExpr := fun envCur =>
      if fallsOut then do
        let args ← MonadExcept.ofExcept (snapshotArgs envCur jVars)
        pure (.jump brkLbl (brkLvs.map (·.ty)) args)
      else pure .hlt
    for blk in blocks do
      recordGroup "switch_arm" s!"sw_arm_{blk.lblId}" blk.lvs
    let mut compiledBlocks : List (Nat × List LVar × LExpr) := []
    let mut bi := 0
    for blk in blocks do
      let armEnv := rebindJoinVars env blk.vars blk.lvs
      let nextBlk? := blocks[bi + 1]?
      let bodyExpr ← lowerStmtListFn ctxSw armEnv blk.arm.body fun envNext =>
        match nextBlk? with
        | some nxt => do
          let args ← MonadExcept.ofExcept (snapshotArgs envNext nxt.vars)
          pure (.jump nxt.lblId (nxt.lvs.map (·.ty)) args)
        | none => jumpBrk envNext
      compiledBlocks := compiledBlocks ++ [(blk.lblId, blk.lvs, bodyExpr)]
      bi := bi + 1
    let entry ← lowerExprFn ctx env scrut fun sty sa => do
      let n ← checkScrutAndCases sty
      let pty := intPromote sty
      convertVal ctx.layout sty pty sa fun scrA => do
        let lt := Ty.bits n
        let targetForArmIdx (armIdx : Nat) : Option SwitchBlockInfo :=
          blocks.find? fun blk => armIdx ≤ blk.armIdx
        let jumpToTarget (tgt? : Option SwitchBlockInfo) : LowerM LExpr :=
          match tgt? with
          | some blk => do
            let args ← MonadExcept.ofExcept (snapshotArgs env blk.vars)
            pure (.jump blk.lblId (blk.lvs.map (·.ty)) args)
          | none => jumpBrk env
        let defArmIdx? := arms.findIdx? (·.hasDefault)
        let defExpr ← jumpToTarget (defArmIdx?.bind targetForArmIdx)
        let totalCases := arms.foldl (fun acc a => acc + a.vals.length) 0
        let dispatch ←
          if ctx.balancedSwitch && totalCases ≥ switchBisectMin then
            let mut casePairs : Array (Nat × LExpr) := #[]
            for (arm, armIdx) in arms.zipIdx do
              if !arm.vals.isEmpty then
                let armJump ← jumpToTarget (targetForArmIdx armIdx)
                for v in arm.vals do
                  casePairs := casePairs.push ((BitVec.ofInt n v).toNat, armJump)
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
