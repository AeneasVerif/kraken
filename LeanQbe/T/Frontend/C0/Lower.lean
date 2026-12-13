module

public import LeanQbe.T.Frontend.C0.LowerBase
public import LeanQbe.T.Frontend.C0.RoWritePass
public import LeanQbe.T.Frontend.C0.LowerSwitch
public import LeanQbe.T.Frontend.C0.ConstStructLower

/-!
# Shape-Stable PHOAS-First Lowering

Lowers `C0.TranslationUnit` into explicit typed SSA/join-point representation (`LFn` / `LExpr`)
together with `#c0_shape` metadata (`FnShape` / `GroupShape`), delegating core IR/helpers to
`LowerBase` and `switch`/OPT-12/const-table lowering to `LowerSwitch`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

open LeanQbe.T

/-! ## Mutually Recursive Expression, Condition, Call, and Statement Lowering -/

private partial def resolveExprCasts (env : LayoutEnv) : Expr → Except String Expr
  | .cast ty sub => do
    pure (.cast (← resolveType env ty) (← resolveExprCasts env sub))
  | .unary op sub => do
    pure (.unary op (← resolveExprCasts env sub))
  | .binary op a b => do
    pure (.binary op (← resolveExprCasts env a) (← resolveExprCasts env b))
  | .ternary c t e => do
    pure (.ternary (← resolveExprCasts env c) (← resolveExprCasts env t) (← resolveExprCasts env e))
  | e => pure e

private partial def isConstIdxExprCand (ctx : LowerCtx) (env : LocalEnv) : Expr → Bool
  | .intLit _ _ _ | .boolLit _ => true
  | .var nm => (lookupEnv? env nm).isNone && ctx.enums.contains nm
  | .cast _ sub => isConstIdxExprCand ctx env sub
  | .unary .pos sub | .unary .neg sub | .unary .bitnot sub | .unary .lognot sub =>
    isConstIdxExprCand ctx env sub
  | .binary _ a b => isConstIdxExprCand ctx env a && isConstIdxExprCand ctx env b
  | .ternary c t e =>
    isConstIdxExprCand ctx env c && isConstIdxExprCand ctx env t && isConstIdxExprCand ctx env e
  | _ => false

private partial def exprTakesDirectVarAddr (nm : String) : Expr → Bool
  | .unary .addrOf (.var x) => x == nm
  | .unary _ sub | .cast _ sub | .sizeofExpr sub | .field sub _ | .arrow sub _ =>
    exprTakesDirectVarAddr nm sub
  | .binary _ l r | .index l r =>
    exprTakesDirectVarAddr nm l || exprTakesDirectVarAddr nm r
  | .ternary c t f =>
    exprTakesDirectVarAddr nm c || exprTakesDirectVarAddr nm t || exprTakesDirectVarAddr nm f
  | .call _ args => args.any (exprTakesDirectVarAddr nm)
  | .callInd callee args =>
    exprTakesDirectVarAddr nm callee || args.any (exprTakesDirectVarAddr nm)
  | _ => false

private partial def lvalTakesDirectVarAddr (nm : String) : LVal → Bool
  | .var _ => false
  | .deref p | .arrow p _ => exprTakesDirectVarAddr nm p
  | .index a i => exprTakesDirectVarAddr nm a || exprTakesDirectVarAddr nm i
  | .dot b _ => lvalTakesDirectVarAddr nm b

mutual
  private partial def stmtsTakeDirectVarAddr (nm : String) : List Stmt → Bool
    | [] => false
    | s :: rest =>
      match s with
      | .decl _ dnm init =>
        let inInit := match init with
          | .zeroInit => false
          | .expr e => exprTakesDirectVarAddr nm e
        if dnm == nm then inInit else inInit || stmtsTakeDirectVarAddr nm rest
      | .callStmt lhs _ args =>
        let inArgs := args.any (exprTakesDirectVarAddr nm)
        let inLhs := lhs.any fun | .lval lv => lvalTakesDirectVarAddr nm lv | _ => false
        let shadows := lhs.any fun | .decl _ dnm => dnm == nm | _ => false
        if shadows then inArgs || inLhs else inArgs || inLhs || stmtsTakeDirectVarAddr nm rest
      | .callIndStmt lhs callee args =>
        let inC := exprTakesDirectVarAddr nm callee
        let inArgs := args.any (exprTakesDirectVarAddr nm)
        let inLhs := lhs.any fun | .lval lv => lvalTakesDirectVarAddr nm lv | _ => false
        let shadows := lhs.any fun | .decl _ dnm => dnm == nm | _ => false
        if shadows then inC || inArgs || inLhs
        else inC || inArgs || inLhs || stmtsTakeDirectVarAddr nm rest
      | _ => stmtTakesDirectVarAddr nm s || stmtsTakeDirectVarAddr nm rest

  private partial def stmtTakesDirectVarAddr (nm : String) : Stmt → Bool
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .staticAssertStmt _ _ => false
    | .block ss => stmtsTakeDirectVarAddr nm ss
    | .decl _ _ .zeroInit => false
    | .decl _ _ (.expr e) => exprTakesDirectVarAddr nm e
    | .assign lv _ rhs => lvalTakesDirectVarAddr nm lv || exprTakesDirectVarAddr nm rhs
    | .incDec lv _ => lvalTakesDirectVarAddr nm lv
    | .callStmt lhs _ args =>
      args.any (exprTakesDirectVarAddr nm) ||
        lhs.any fun | .lval lv => lvalTakesDirectVarAddr nm lv | _ => false
    | .callIndStmt lhs callee args =>
      exprTakesDirectVarAddr nm callee || args.any (exprTakesDirectVarAddr nm) ||
        lhs.any fun | .lval lv => lvalTakesDirectVarAddr nm lv | _ => false
    | .ifStmt c t e? =>
      exprTakesDirectVarAddr nm c || stmtTakesDirectVarAddr nm t ||
        (e?.map (stmtTakesDirectVarAddr nm) |>.getD false)
    | .whileStmt c b | .doWhileStmt b c =>
      exprTakesDirectVarAddr nm c || stmtTakesDirectVarAddr nm b
    | .forStmt init? cond? step? b =>
      let initList := match init? with
        | none => []
        | some (.block ss) => ss
        | some st => [st]
      let tailStmts : List Stmt :=
        (match cond? with | some c => [.assumeStmt c] | none => []) ++
        (match step? with | some st => [st] | none => []) ++ [b]
      stmtsTakeDirectVarAddr nm (initList ++ tailStmts)
    | .switchStmt sc arms =>
      exprTakesDirectVarAddr nm sc || arms.any fun a => stmtsTakeDirectVarAddr nm a.body
    | .retStmt es => es.any (exprTakesDirectVarAddr nm)
    | .labelStmt _ inner => stmtTakesDirectVarAddr nm inner
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ => exprTakesDirectVarAddr nm c
end

/-- True iff `ss` takes the address of local `nm` of resolved type `rty` (for pointers/scalars,
only direct `&nm` counts — `&ptr[i]` takes the address of the pointee, NOT `ptr`!). -/
private def stmtsTakeAddrForType (rty : C0Type) (nm : String) (ss : List Stmt) : Bool :=
  match rty with
  | .tuple _ | .void => false
  | .structRef _ | .unionRef _ | .anonAggregate _ _ | .array _ _ =>
    stmtsTakeAddrOfLocal nm ss
  | _ => stmtsTakeDirectVarAddr nm ss

private def tryEvalConstIdx (ctx : LowerCtx) (env : LocalEnv) (e : Expr) :
    Except String (Option Int) := do
  if !isConstIdxExprCand ctx env e then
    pure none
  else
    let e' ← resolveExprCasts ctx.layout e
    pure (some (← evalConstIntExpr ctx.layout ctx.enums e'))

private def isAddressableLocalType : C0Type → Bool
  | .tuple _ | .void => false
  | _ => true

private def expandRetC0Tys (env : LayoutEnv) (rRet : C0Type) : Except String (List C0Type) := do
  match ← resolveType env rRet with
  | .void => pure []
  | .tuple ts =>
    ts.flatMapM fun t => do
      let rt ← resolveType env t
      if ← isTwoRegStruct16B env rt then pure [rt, rt] else pure [rt]
  | t =>
    if ← isTwoRegStruct16B env t then pure [t, t] else pure [t]

private def extractRegularSubfield (env : LayoutEnv) (wordVal : LArg)
    (wordBits bitOff fsz : Nat) (rf : C0Type) (k : C0Type → LArg → LowerM LExpr) :
    LowerM LExpr := do
  if rf == .bool || (rf matches .int _ _) then
    return ← extractBitsFromWord env wordVal wordBits bitOff (fsz * 8) rf k
  let lt ← MonadExcept.ofExcept (lowerScalarTy env rf)
  if lt == .bits wordBits && bitOff == 0 then
    return ← k rf wordVal
  let extractW := fsz * 8
  let afterShift (shifted : LArg) : LowerM LExpr :=
    convertVal env (.int false wordBits) (.int false extractW) shifted fun tr => do
      propagateRoOnly wordVal tr
      if rf == .f64 then
        if extractW != 64 then
          throw s!"cannot extract f64 subfield of width {extractW} bits"
        emitOp1 f64 [i64] (.bitcast i64 f64 rfl) [tr] "b2f" fun f => do
          propagateRoOnly tr f
          k .f64 f
      else if tr.ty == lt then k rf tr
      else if rf matches .fnPtr _ _ then
        throw s!"cannot extract misaligned/non-64-bit fnPtr subfield ({extractW} bits)"
      else convertVal env (.int false extractW) rf tr (k rf)
  if bitOff == 0 then
    return ← afterShift wordVal
  emitOp1 (.bits wordBits) [.bits wordBits, .bits wordBits] (.lshr (.bits wordBits))
    [wordVal, .imm (.bits wordBits) (BitVec.ofNat wordBits bitOff)] "flds" fun sh => do
      propagateRoOnly wordVal sh
      afterShift sh

mutual
  private partial def lowerIndexAddr (ctx : LowerCtx) (env : LocalEnv) (arrE idxE : Expr)
      (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
    lowerExpr ctx env arrE fun pty pa => do
      let elemTy ← match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr elem | .array elem _ => pure elem
        | t => throw s!"indexing requires pointer or array, got {repr t}"
      let (elemSz, _) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout elemTy)
      lowerExpr ctx env idxE fun ity ia =>
        convertVal ctx.layout ity .i64 ia fun idx64 =>
          if elemSz == 1 then
            emitOp1 i64 [i64, i64] (.add i64) [pa, idx64] "elt" fun res => do
              propagateRoDynOffset pa res
              k elemTy res
          else
            emitOp1 i64 [i64, i64] (.mul i64) [idx64, .imm i64 (BitVec.ofNat 64 elemSz)]
              "mul" fun off =>
              emitOp1 i64 [i64, i64] (.add i64) [pa, off] "elt" fun res => do
                propagateRoDynOffset pa res
                k elemTy res

  private partial def lowerMemRoot (ctx : LowerCtx) (env : LocalEnv) (root : Expr)
      (chain : List String) (k : C0Type → LArg → Nat → FieldLoc → LowerM LExpr) : LowerM LExpr := do
    let finish (aggTy : C0Type) (addr : LArg) (baseOff : Nat) : LowerM LExpr := do
      let (off, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
      k aggTy addr (baseOff + off) loc
    match root with
    | .unary .deref ptrE =>
      lowerExpr ctx env ptrE fun pty pa => do
        match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr aggTy => finish aggTy pa 0
        | t => throw s!"'*' requires pointer, got {repr t}"
    | .arrow ptrE fld0 =>
      lowerExpr ctx env ptrE fun pty pa => do
        match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr aggTy =>
          let (off, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy (fld0 :: chain))
          k aggTy pa off loc
        | t => throw s!"'->' requires pointer, got {repr t}"
    | .index arrE idxE =>
      lowerIndexAddr ctx env arrE idxE fun elemTy pa => finish elemTy pa 0
    | _ => throw "field access base must be an aggregate pointer/index or register local"

  private partial def lowerAddrOfExpr (ctx : LowerCtx) (env : LocalEnv) (e : Expr)
      (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
    let finishRegular (pa : LArg) (off : Nat) (loc : FieldLoc) (fld : String) :=
      match loc with
      | .regular fOff fty _ =>
        let addrTy := match fty with | .array elem _ => C0Type.ptr elem | t => C0Type.ptr t
        addOffset pa (off + fOff) (k addrTy)
      | .bitfield _ _ _ _ _ => throw s!"cannot take address of bitfield '{fld}'"
    match e with
    | .arrow ptrE fld =>
      lowerExpr ctx env ptrE fun pty pa => do
        match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr aggTy =>
          let loc ← MonadExcept.ofExcept (lookupField ctx.layout aggTy fld)
          finishRegular pa 0 loc fld
        | t => throw s!"'->' requires pointer, got {repr t}"
    | .field base fld =>
      let (root, chain) := collectFieldChain base [fld]
      match root with
      | .var nm =>
        match lookupEnv? env nm with
        | some { val := .mem aggTy ptr, .. } =>
          let (off, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
          finishRegular ptr off loc fld
        | some _ => throw s!"cannot take address of local variable '&{nm}' in C0"
        | none =>
          match ctx.constStructs.get? nm with
          | some cs =>
            let (off, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout cs.ty chain)
            emitRoAddr cs.name s!"ro_{cs.name}" fun ptr => finishRegular ptr off loc fld
          | none => throw s!"cannot take address of local variable '&{nm}' in C0"
      | _ => lowerMemRoot ctx env root chain fun _ pa off loc => finishRegular pa off loc fld
    | .index (.var nm) idxE =>
      if (lookupEnv? env nm).isNone && ctx.constTables.contains nm then
        if ctx.rodataTables then
          lowerIndexAddr ctx env (.var nm) idxE fun elemTy pa => k (.ptr elemTy) pa
        else
          throw s!"cannot take address '&{nm}[...]' of inline constant table (use c0_rodata_blob!)"
      else if (lookupEnv? env nm).isNone && ctx.callTables.contains nm then
        throw s!"cannot take address '&{nm}[...]' of call_table '{nm}'"
      else
        lowerIndexAddr ctx env (.var nm) idxE fun elemTy pa => k (.ptr elemTy) pa
    | .index arrE idxE => lowerIndexAddr ctx env arrE idxE fun elemTy pa => k (.ptr elemTy) pa
    | .unary .deref ptrE => lowerExpr ctx env ptrE k
    | .var nm =>
      match lookupEnv? env nm with
      | some { val := .mem c0ty ptr, .. } => k (.ptr c0ty) ptr
      | some _ => throw s!"cannot take address of local variable '&{nm}' in C0"
      | none =>
        if let some cs := ctx.constStructs.get? nm then
          let addrTy := match cs.ty with | .array elem _ => C0Type.ptr elem | t => C0Type.ptr t
          emitRoAddr cs.name s!"ro_{cs.name}" (k addrTy)
        else if ctx.constTables.contains nm then
          if ctx.rodataTables then
            match ctx.constTables.get? nm with
            | some tbl => emitRoAddr tbl.name s!"ro_{tbl.name}" (k (.ptr tbl.elemTy))
            | none => throw s!"unknown constant table '{nm}'"
          else
            throw s!"cannot take address '&{nm}' of inline constant table (use c0_rodata_blob!)"
        else if ctx.callTables.contains nm then
          throw s!"cannot take address '&{nm}' of call_table '{nm}'"
        else if let some fd := ctx.fns.get? nm then
          if ctx.exits.contains nm then
            throw s!"cannot take address of exit symbol '{nm}'"
          emitFnAddr fd.name s!"fp_{fd.name}" (k (.fnPtr fd.retTy (fd.params.map (·.1))))
        else if let some sg := ctx.externs.get? nm then
          if ctx.exits.contains nm then
            throw s!"cannot take address of exit symbol '{nm}'"
          emitFnAddr sg.name s!"fp_{sg.name}" (k (.fnPtr sg.retTy (sg.params.map (·.1))))
        else
          throw s!"cannot take address of local variable '&{nm}' in C0"
    | _ => throw "address-of '&' is only supported on memory lvalues (e->f, p[i], *p)"

  private partial def lowerExpr (ctx : LowerCtx) (env : LocalEnv) (e : Expr)
      (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
    match e with
    | .intLit v suf isDec => let (ty, arg) := coerceIntLit v suf isDec; k ty arg
    | .floatLit bits => k .f64 (.imm f64 (BitVec.ofNat 64 bits.toNat))
    | .boolLit b => k .bool (.imm .bool b)
    | .null => k (.ptr .void) (.imm i64 0#64)
    | .var nm =>
      match lookupEnv? env nm with
      | some { declId := did, val := .scalar ty a, .. } => do
        if (← get).roDeclIds.contains did then markLArgRo a
        k ty a
      | some { val := .mem ty ptr, .. } => loadMemScalar ctx.layout ty ptr k
      | some { val := .pair16 _ _ _, .. } =>
        throw s!"16-byte struct variable '{nm}' cannot be used as a scalar"
      | some { val := .tup _, .. } => throw s!"tuple variable '{nm}' cannot be used as a scalar"
      | none =>
        if let some tbl := ctx.constTables.get? nm then
          if ctx.rodataTables then
            emitRoAddr tbl.name s!"ro_{tbl.name}" (k (.ptr tbl.elemTy))
          else
            throw s!"inline constant table '{nm}' cannot decay to pointer; {
              ""}index {nm}[i] or use c0_rodata_blob!"
        else if let some cs := ctx.constStructs.get? nm then
          let rcs ← MonadExcept.ofExcept (resolveType ctx.layout cs.ty)
          match rcs with
          | .array elem _ => emitRoAddr cs.name s!"ro_{cs.name}" (k (.ptr elem))
          | _ => emitRoAddr cs.name s!"ro_{cs.name}" fun addr =>
              loadMemScalar ctx.layout rcs addr k
        else if ctx.callTables.contains nm then
          throw s!"call_table '{nm}' cannot be used as a scalar value; invoke as {nm}[idx](args)"
        else if let some v := ctx.enums.get? nm then
          let (ty, arg) := coerceIntLit v .none true; k ty arg
        else if let some fd := ctx.fns.get? nm then
          if ctx.exits.contains nm then
            throw s!"cannot take address of exit symbol '{nm}'"
          emitFnAddr fd.name s!"fp_{fd.name}" (k (.fnPtr fd.retTy (fd.params.map (·.1))))
        else if let some sg := ctx.externs.get? nm then
          if ctx.exits.contains nm then
            throw s!"cannot take address of exit symbol '{nm}'"
          emitFnAddr sg.name s!"fp_{sg.name}" (k (.fnPtr sg.retTy (sg.params.map (·.1))))
        else throw s!"unbound local variable '{nm}'"
    | .cast dstTy sub =>
      lowerExpr ctx env sub fun srcTy a =>
        convertVal ctx.layout srcTy dstTy a (isNullConst := isNullPtrConst sub) fun ca => do
          propagateRo a ca
          k (← MonadExcept.ofExcept (resolveType ctx.layout dstTy)) ca
    | .sizeofTy ty =>
      let (sz, _) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout ty)
      k .u64 (.imm i64 (BitVec.ofNat 64 sz))
    | .sizeofExpr sub =>
      let ty ← MonadExcept.ofExcept (inferTy ctx env sub false true)
      let (sz, _) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout ty)
      k .u64 (.imm i64 (BitVec.ofNat 64 sz))
    | .offsetof ty fld =>
      let off ← MonadExcept.ofExcept (fieldByteOffset ctx.layout ty fld)
      k .u64 (.imm i64 (BitVec.ofNat 64 off))
    | .unary .pos sub =>
      lowerExpr ctx env sub fun ty a =>
        let pty := intPromote ty
        convertVal ctx.layout ty pty a fun pa => do
          propagateRo a pa
          k pty pa
    | .unary .neg sub =>
      lowerExpr ctx env sub fun ty a => do
        let rty ← MonadExcept.ofExcept (resolveType ctx.layout ty)
        if rty == .f64 then emitOp1 f64 [f64] (.fneg f64) [a] "fneg" (k .f64)
        else
          let pty := intPromote rty
          convertVal ctx.layout rty pty a fun pa => do
            propagateRo a pa
            let lt ← MonadExcept.ofExcept (lowerScalarTy ctx.layout pty)
            emitOp1 lt [lt] (.neg lt) [pa] "neg" fun res => do
              propagateRo pa res
              k pty res
    | .unary .bitnot sub =>
      lowerExpr ctx env sub fun ty a =>
        let pty := intPromote ty
        convertVal ctx.layout ty pty a fun pa => do
          propagateRo a pa
          let lt ← MonadExcept.ofExcept (lowerScalarTy ctx.layout pty)
          emitOp1 lt [lt] (.not lt) [pa] "bnot" fun res => do
            propagateRo pa res
            k pty res
    | .unary .lognot sub =>
      lowerExpr ctx env sub fun ty a =>
        convertVal ctx.layout ty .bool a fun ba =>
          emitOp1 .bool [.bool] (.not .bool) [ba] "lnot" (k .bool)
    | .unary .deref ptrE =>
      lowerExpr ctx env ptrE fun pty pa => do
        match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr elem => loadMemScalar ctx.layout elem pa k
        | .fnPtr ret ps => k (.fnPtr ret ps) pa
        | t => throw s!"cannot dereference non-pointer type {repr t}"
    | .unary .addrOf sub => lowerAddrOfExpr ctx env sub k
    | .field base fld =>
      let (root, chain) := collectFieldChain base [fld]
      match root with
      | .var nm =>
        match lookupEnv? env nm with
        | some { val := .mem aggTy ptr, .. } =>
          let (off, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
          loadFieldFromAddr ctx.layout ptr off loc k
        | some { val := .scalar aggTy regVal, .. } =>
          let (byteOff, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
          let (aggSz, _) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout aggTy)
          match loc with
          | .regular fOff fty fsz =>
            let rf ← MonadExcept.ofExcept (resolveType ctx.layout fty)
            let bitOff := (byteOff + fOff) * 8
            if bitOff == 0 && fsz == aggSz then
              let lt ← MonadExcept.ofExcept (lowerScalarTy ctx.layout rf)
              if lt == regVal.ty then k rf regVal
              else extractRegularSubfield ctx.layout regVal (aggSz * 8) 0 fsz rf k
            else extractRegularSubfield ctx.layout regVal (aggSz * 8) bitOff fsz rf k
          | .bitfield uOff _ lBit w dty =>
            extractBitsFromWord ctx.layout regVal (aggSz * 8) ((byteOff + uOff) * 8 + lBit) w dty k
        | some { val := .pair16 aggTy lo hi, .. } =>
          let (byteOff, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
          match loc with
          | .regular fOff fty fsz =>
            let rf ← MonadExcept.ofExcept (resolveType ctx.layout fty)
            let off := byteOff + fOff
            let (word, bitOff) ←
              if off + fsz ≤ 8 then pure (lo, off * 8)
              else if off ≥ 8 && off + fsz ≤ 16 then pure (hi, (off - 8) * 8)
              else throw s!"field '{fld}' at offset {off} (size {fsz}) straddles 8-byte boundary"
            if bitOff == 0 && fsz == 8 then
              let lt ← MonadExcept.ofExcept (lowerScalarTy ctx.layout rf)
              if lt == i64 then k rf word
              else extractRegularSubfield ctx.layout word 64 0 8 rf k
            else extractRegularSubfield ctx.layout word 64 bitOff fsz rf k
          | .bitfield uOff _ lBit w dty =>
            let uByte := byteOff + uOff
            let word := if uByte < 8 then lo else hi
            let bitOff := (uByte % 8) * 8 + lBit
            extractBitsFromWord ctx.layout word 64 bitOff w dty k
        | some _ => throw s!"cannot take field '{fld}' of non-aggregate local"
        | none =>
          match ctx.constStructs.get? nm with
          | some cs =>
            let (off, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout cs.ty chain)
            emitRoAddr cs.name s!"ro_{cs.name}" fun ptr =>
              loadFieldFromAddr ctx.layout ptr off loc k
          | none => throw s!"cannot take field '{fld}' of non-aggregate local"
      | _ => lowerMemRoot ctx env root chain fun _ pa off loc =>
        loadFieldFromAddr ctx.layout pa off loc k
    | .arrow ptrE fld =>
      lowerExpr ctx env ptrE fun pty pa => do
        match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr aggTy =>
          let loc ← MonadExcept.ofExcept (lookupField ctx.layout aggTy fld)
          loadFieldFromAddr ctx.layout pa 0 loc k
        | t => throw s!"'->' requires pointer to struct/union, got {repr t}"
    | .index (.var nm) idxE =>
      if (lookupEnv? env nm).isNone then
        if let some tbl := ctx.constTables.get? nm then
          let idxE' := match (tryEvalConstIdx ctx env idxE).toOption.join with
            | some cIdx => .intLit cIdx .none true
            | none => idxE
          if ctx.rodataTables then
            lowerRodataTableLookupWith lowerExpr ctx env tbl idxE' k
          else
            lowerConstTableLookupWith lowerExpr ctx env tbl idxE' k
        else if ctx.callTables.contains nm then
          throw s!"call_table '{nm}[...]' must be invoked directly as {nm}[idx](args)"
        else
          lowerIndexAddr ctx env (.var nm) idxE fun elemTy pa =>
            loadMemScalar ctx.layout elemTy pa k
      else
        lowerIndexAddr ctx env (.var nm) idxE fun elemTy pa =>
          loadMemScalar ctx.layout elemTy pa k
    | .index arrE idxE =>
      lowerIndexAddr ctx env arrE idxE fun elemTy pa =>
        loadMemScalar ctx.layout elemTy pa k
    | .binary .logand _ _ | .binary .logor _ _ =>
      let jLbl ← freshLblId
      let jVar ← freshLVar "cond_v" .bool
      recordGroup "cond_join" s!"cj_{jLbl}" [jVar]
      let joinBody ← k .bool (.var jVar.id .bool)
      let entry ← lowerCond ctx env e
        (pure (.jump jLbl [.bool] [.imm .bool true]))
        (pure (.jump jLbl [.bool] [.imm .bool false]))
      pure (.group [(jLbl, [jVar], joinBody)] entry)
    | .binary op lhs rhs => lowerBinOp ctx env op lhs rhs k
    | .ternary cond thn els =>
      let resTy ← MonadExcept.ofExcept (inferTy ctx env e)
      let lt ← MonadExcept.ofExcept (lowerScalarTy ctx.layout resTy)
      let jLbl ← freshLblId
      let jVar ← freshLVar "tern" lt
      recordGroup "ternary_join" s!"tern_{jLbl}" [jVar]
      let thnCode ← lowerExpr ctx env thn fun t1 a1 =>
        convertVal ctx.layout t1 resTy a1 (isNullConst := isNullPtrConst thn) fun ca => do
          propagateRo a1 ca
          propagateRo ca (.var jVar.id lt)
          pure (.jump jLbl [lt] [ca])
      let elsCode ← lowerExpr ctx env els fun t2 a2 =>
        convertVal ctx.layout t2 resTy a2 (isNullConst := isNullPtrConst els) fun ca => do
          propagateRo a2 ca
          propagateRo ca (.var jVar.id lt)
          pure (.jump jLbl [lt] [ca])
      let joinBody ← k resTy (.var jVar.id lt)
      let entry ← lowerCond ctx env cond (pure thnCode) (pure elsCode)
      pure (.group [(jLbl, [jVar], joinBody)] entry)
    | .call fn args =>
      let disp := (parseCallTableCallee? fn).getD fn
      lowerCallExpr ctx env fn args fun
        | [(ty, arg)] => k ty arg
        | _ => throw s!"call to '{disp}' in expression position must return 1 value"
    | .callInd callee args =>
      lowerIndOrTableCall ctx env callee args fun
        | [(ty, arg)] => k ty arg
        | _ => throw "indirect call in expression position must return 1 value"

  private partial def lowerBinOp (ctx : LowerCtx) (env : LocalEnv) (op : BinOp)
      (lhs rhs : Expr) (k : C0Type → LArg → LowerM LExpr) : LowerM LExpr := do
    lowerExpr ctx env lhs fun t1 a1 =>
      lowerExpr ctx env rhs fun t2 a2 => do
        let rt1 ← MonadExcept.ofExcept (resolveType ctx.layout t1)
        let rt2 ← MonadExcept.ofExcept (resolveType ctx.layout t2)
        let ptrArith (elem : C0Type) (ptrVal : LArg) (idxTy : C0Type) (idxVal : LArg)
            (isAdd : Bool) (outTy : C0Type) : LowerM LExpr := do
          let (sz, _) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout elem)
          convertVal ctx.layout idxTy .i64 idxVal fun idx64 =>
            let go := fun off =>
              let code := if isAdd then OpCode.add i64 else OpCode.sub i64
              emitOp1 i64 [i64, i64] code [ptrVal, off] "pstep" fun res => do
                propagateRoDynOffset ptrVal res
                k outTy res
            if sz == 1 then go idx64
            else emitOp1 i64 [i64, i64] (.mul i64) [idx64, .imm i64 (BitVec.ofNat 64 sz)] "pmul" go
        match op, rt1, rt2 with
        | .eq, .fnPtr r1 ps1, .fnPtr r2 ps2 | .ne, .fnPtr r1 ps1, .fnPtr r2 ps2 =>
          if r1 != r2 || ps1 != ps2 then
            throw s!"cannot compare incompatible function-pointer types {repr rt1} and {repr rt2}"
          let cmpOp ← MonadExcept.ofExcept (cmpOpOf op false)
          emitOp1 .bool [i64, i64] (.cmp cmpOp i64) [a1, a2] "fpcmp" (k .bool)
        | .eq, .fnPtr _ _, _ | .ne, .fnPtr _ _, _ =>
          if !isNullPtrConst rhs then
            throw s!"cannot compare function pointer with non-null {repr rt2}"
          let cmpOp ← MonadExcept.ofExcept (cmpOpOf op false)
          emitOp1 .bool [i64, i64] (.cmp cmpOp i64) [a1, .imm i64 0#64] "fpcmp" (k .bool)
        | .eq, _, .fnPtr _ _ | .ne, _, .fnPtr _ _ =>
          if !isNullPtrConst lhs then
            throw s!"cannot compare non-null {repr rt1} with function pointer"
          let cmpOp ← MonadExcept.ofExcept (cmpOpOf op false)
          emitOp1 .bool [i64, i64] (.cmp cmpOp i64) [.imm i64 0#64, a2] "fpcmp" (k .bool)
        | _, .fnPtr _ _, _ | _, _, .fnPtr _ _ =>
          throw s!"operator {repr op} is not supported on function pointers (only '==' and '!=')"
        | .add, .ptr elem, _ => ptrArith elem a1 rt2 a2 true rt1
        | .add, _, .ptr elem => ptrArith elem a2 rt1 a1 true rt2
        | .sub, .ptr elem, .ptr _ =>
          let (sz, _) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout elem)
          if sz == 0 then throw "cannot subtract pointers to zero-sized type"
          emitOp1 i64 [i64, i64] (.sub i64) [a1, a2] "pdiff" fun diff =>
            if sz == 1 then k .i64 diff
            else
              emitOp1 i64 [i64, i64] (.sdiv 64) [diff, .imm i64 (BitVec.ofNat 64 sz)]
                "pdiv" (k .i64)
        | .sub, .ptr elem, _ => ptrArith elem a1 rt2 a2 false rt1
        | _, .ptr _, .ptr _ =>
          let cmpOp ← MonadExcept.ofExcept (cmpOpOf op false)
          emitOp1 .bool [i64, i64] (.cmp cmpOp i64) [a1, a2] "pcmp" (k .bool)
        | _, .ptr _, _ =>
          convertVal ctx.layout rt2 (.ptr .void) a2 fun a2p => do
            let cmpOp ← MonadExcept.ofExcept (cmpOpOf op false)
            emitOp1 .bool [i64, i64] (.cmp cmpOp i64) [a1, a2p] "pcmp" (k .bool)
        | _, _, .ptr _ =>
          convertVal ctx.layout rt1 (.ptr .void) a1 fun a1p => do
            let cmpOp ← MonadExcept.ofExcept (cmpOpOf op false)
            emitOp1 .bool [i64, i64] (.cmp cmpOp i64) [a1p, a2] "pcmp" (k .bool)
        | .shl, _, _ | .shr, _, _ =>
          let p1 := intPromote rt1; let p2 := intPromote rt2
          convertVal ctx.layout rt1 p1 a1 fun ca1 =>
            convertVal ctx.layout rt2 p2 a2 fun ca2 =>
              convertVal ctx.layout p2 p1 ca2 fun shiftAmt => do
                propagateRo a1 ca1
                propagateRo a2 ca2
                propagateRo ca2 shiftAmt
                let lt ← MonadExcept.ofExcept (lowerScalarTy ctx.layout p1)
                let code := if op == .shl then OpCode.shl lt
                            else if isSignedInt p1 then OpCode.ashr lt else OpCode.lshr lt
                emitOp1 lt [lt, lt] code [ca1, shiftAmt] "sh" fun res => do
                  if roPreservingBinOp op then
                    propagateRoDynOffset ca1 res
                    propagateRoDynOffset shiftAmt res
                  k p1 res
        | _, _, _ =>
          let cty ← MonadExcept.ofExcept (usualArithType rt1 rt2)
          convertVal ctx.layout rt1 cty a1 fun ca1 =>
            convertVal ctx.layout rt2 cty a2 fun ca2 => do
              if cty == .f64 then
                match op with
                | .add => emitOp1 f64 [f64, f64] (.fadd f64) [ca1, ca2] "fadd" (k .f64)
                | .sub => emitOp1 f64 [f64, f64] (.fsub f64) [ca1, ca2] "fsub" (k .f64)
                | .mul => emitOp1 f64 [f64, f64] (.fmul f64) [ca1, ca2] "fmul" (k .f64)
                | .div => emitOp1 f64 [f64, f64] (.fdiv f64) [ca1, ca2] "fdiv" (k .f64)
                | .eq => emitOp1 .bool [f64, f64] (.fcmp .eq f64) [ca1, ca2] "feq" (k .bool)
                | .ne => emitOp1 .bool [f64, f64] (.fcmp .ne f64) [ca1, ca2] "fne" (k .bool)
                | .lt => emitOp1 .bool [f64, f64] (.fcmp .lt f64) [ca1, ca2] "flt" (k .bool)
                | .le => emitOp1 .bool [f64, f64] (.fcmp .le f64) [ca1, ca2] "fle" (k .bool)
                | .gt => emitOp1 .bool [f64, f64] (.fcmp .gt f64) [ca1, ca2] "fgt" (k .bool)
                | .ge => emitOp1 .bool [f64, f64] (.fcmp .ge f64) [ca1, ca2] "fge" (k .bool)
                | _ => throw s!"invalid operator {repr op} on f64"
              else
                let signed := isSignedInt cty
                let n := intBitWidth cty
                let lt := Ty.bits n
                let propIntRo (res : LArg) : LowerM LExpr := do
                  if roPreservingBinOp op then
                    propagateRoDynOffset a1 res
                    propagateRoDynOffset a2 res
                    propagateRoDynOffset ca1 res
                    propagateRoDynOffset ca2 res
                  k cty res
                match op with
                | .add => emitOp1 lt [lt, lt] (.add lt) [ca1, ca2] "add" propIntRo
                | .sub => emitOp1 lt [lt, lt] (.sub lt) [ca1, ca2] "sub" propIntRo
                | .mul => emitOp1 lt [lt, lt] (.mul lt) [ca1, ca2] "mul" propIntRo
                | .bitand => emitOp1 lt [lt, lt] (.and lt) [ca1, ca2] "and" propIntRo
                | .bitor => emitOp1 lt [lt, lt] (.or lt) [ca1, ca2] "or" propIntRo
                | .bitxor => emitOp1 lt [lt, lt] (.xor lt) [ca1, ca2] "xor" propIntRo
                | .div =>
                  emitOp1 lt [lt, lt] (if signed then .sdiv n else .udiv n) [ca1, ca2]
                    "div" propIntRo
                | .mod =>
                  emitOp1 lt [lt, lt] (if signed then .srem n else .urem n) [ca1, ca2]
                    "rem" propIntRo
                | _ =>
                  let cmpOp ← MonadExcept.ofExcept (cmpOpOf op signed)
                  emitOp1 .bool [lt, lt] (.cmp cmpOp lt) [ca1, ca2] "cmp" (k .bool)

  private partial def lowerCond (ctx : LowerCtx) (env : LocalEnv) (c : Expr)
      (onTrue onFalse : LowerM LExpr) : LowerM LExpr := do
    match c with
    | .unary .lognot sub => lowerCond ctx env sub onFalse onTrue
    | .binary .logand lhs rhs =>
      let fCode ← onFalse
      match fCode with
      | .jump _ _ _ | .ret _ _ | .exit _ _ _ | .hlt =>
        lowerCond ctx env lhs (lowerCond ctx env rhs onTrue (pure fCode)) (pure fCode)
      | _ =>
        let jLbl ← freshLblId
        recordGroup "sc_false" s!"scf_{jLbl}" []
        let right ← lowerCond ctx env rhs onTrue (pure (.jump jLbl [] []))
        let entry ← lowerCond ctx env lhs (pure right) (pure (.jump jLbl [] []))
        pure (.group [(jLbl, [], fCode)] entry)
    | .binary .logor lhs rhs =>
      let tCode ← onTrue
      match tCode with
      | .jump _ _ _ | .ret _ _ | .exit _ _ _ | .hlt =>
        lowerCond ctx env lhs (pure tCode) (lowerCond ctx env rhs (pure tCode) onFalse)
      | _ =>
        let jLbl ← freshLblId
        recordGroup "sc_true" s!"sct_{jLbl}" []
        let right ← lowerCond ctx env rhs (pure (.jump jLbl [] [])) onFalse
        let entry ← lowerCond ctx env lhs (pure (.jump jLbl [] [])) (pure right)
        pure (.group [(jLbl, [], tCode)] entry)
    | _ =>
      lowerExpr ctx env c fun ty a =>
        convertVal ctx.layout ty .bool a fun ba => do
          pure (.jnz ba (← onTrue) (← onFalse))

  private partial def lowerPair16Expr (ctx : LowerCtx) (env : LocalEnv) (e : Expr)
      (k : C0Type → LArg → LArg → LowerM LExpr) : LowerM LExpr := do
    let loadPair16 (aggTy : C0Type) (pa : LArg) : LowerM LExpr :=
      emitLoad i64 pa "p16_lo" fun lo => do
        propagateRoOnly pa lo
        propagateRoMemLoad 8 pa lo
        propagateSlotPtrLoad pa lo
        addOffset pa 8 fun p8 =>
          emitLoad i64 p8 "p16_hi" fun hi => do
            propagateRoOnly p8 hi
            propagateRoMemLoad 8 p8 hi
            propagateSlotPtrLoad p8 hi
            k aggTy lo hi
    match e with
    | .var nm =>
      match lookupEnv? env nm with
      | some { val := .pair16 ty lo hi, .. } => k ty lo hi
      | some { val := .mem ty ptr, .. } => loadPair16 ty ptr
      | some _ => throw s!"expected 16-byte struct variable '{nm}'"
      | none =>
        match ctx.constStructs.get? nm with
        | some cs => emitRoAddr cs.name s!"ro_{cs.name}" fun addr => loadPair16 cs.ty addr
        | none => throw s!"expected 16-byte struct variable '{nm}'"
    | .field base fld =>
      let (root, chain) := collectFieldChain base [fld]
      match root with
      | .var nm =>
        match lookupEnv? env nm with
        | some { val := .pair16 aggTy lo hi, .. } =>
          let (byteOff, loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
          match loc with
          | .regular fOff fty fsz =>
            if byteOff + fOff == 0 && fsz == 16 then
              k (← MonadExcept.ofExcept (resolveType ctx.layout fty)) lo hi
            else throw s!"field '{fld}' is not a 16-byte struct at offset 0"
          | _ => throw s!"field '{fld}' is not a 16-byte struct"
        | _ =>
          lowerAddrOfExpr ctx env e fun pty pa => do
            match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
            | .ptr aggTy => loadPair16 aggTy pa
            | t => throw s!"expected pointer to 16-byte struct, got {repr t}"
      | _ =>
        lowerAddrOfExpr ctx env e fun pty pa => do
          match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
          | .ptr aggTy => loadPair16 aggTy pa
          | t => throw s!"expected pointer to 16-byte struct, got {repr t}"
    | .unary .deref _ | .arrow _ _ | .index _ _ =>
      lowerAddrOfExpr ctx env e fun pty pa => do
        match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr aggTy => loadPair16 aggTy pa
        | t => throw s!"expected pointer to 16-byte struct, got {repr t}"
    | .call fn args =>
      let disp := (parseCallTableCallee? fn).getD fn
      lowerCallExpr ctx env fn args fun
        | [(ty, lo), (_, hi)] => k ty lo hi
        | _ => throw s!"call to '{disp}' must return a 16-byte struct (2 words)"
    | .callInd callee args =>
      lowerIndOrTableCall ctx env callee args fun
        | [(ty, lo), (_, hi)] => k ty lo hi
        | _ => throw "indirect call must return a 16-byte struct (2 words)"
    | .ternary cond thn els =>
      let resTy ← MonadExcept.ofExcept (inferTy ctx env e)
      let jLbl ← freshLblId
      let jLo ← freshLVar "tern_lo" i64
      let jHi ← freshLVar "tern_hi" i64
      recordGroup "ternary_join" s!"tern_{jLbl}" [jLo, jHi]
      registerJoinVars jLbl [jLo, jHi]
      let thnCode ← lowerPair16Expr ctx env thn fun _ lo hi =>
        emitJoinJump jLbl [i64, i64] [lo, hi]
      let elsCode ← lowerPair16Expr ctx env els fun _ lo hi =>
        emitJoinJump jLbl [i64, i64] [lo, hi]
      let joinBody ← k resTy (.var jLo.id i64) (.var jHi.id i64)
      let entry ← lowerCond ctx env cond (pure thnCode) (pure elsCode)
      pure (.group [(jLbl, [jLo, jHi], joinBody)] entry)
    | _ => throw s!"unsupported 16-byte struct expression: {repr e}"

  private partial def lowerCallArgs (ctx : LowerCtx) (env : LocalEnv)
      (paramTys : List C0Type) (args : List Expr)
      (k : List (C0Type × LArg) → LowerM LExpr)
      (mutFlags? : Option (List Bool) := none)
      (mutFields : List (Nat × List String) := []) : LowerM LExpr := do
    unless paramTys.length == args.length do
      throw s!"call argument count mismatch: expected {paramTys.length}, got {args.length}"
    let rec go (idx : Nat) (pts : List C0Type) (es : List Expr) (acc : List (C0Type × LArg)) :
        LowerM LExpr := do
      match pts, es with
      | [], [] => k acc
      | pt :: pts', e :: es' =>
        let rpt ← MonadExcept.ofExcept (resolveType ctx.layout pt)
        if ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rpt) then
          lowerPair16Expr ctx env e fun _ lo hi => do
            let st ← get
            let mutWords := mutFields.filterMap fun (mIdx, flds) =>
              if mIdx == idx then some flds else none
            let baseMut := (mutFlags?.bind (·[idx]?)).getD false && mutWords.isEmpty
            let chkWord (isHi : Bool) : Bool :=
              baseMut || mutWords.any fun fs =>
                fs.isEmpty ||
                match resolveValFieldRange? ctx.layout rpt fs with
                | some (off, sz) => if isHi then off + sz > 8 else off < 8
                | none => true
            let chkLo := chkWord false
            let chkHi := chkWord true
            if (chkLo && isRoLArg st lo) || (chkHi && isRoLArg st hi) then
              throw "cannot pass read-only '.rodata' pointer to mutating parameter"
            for (chk, w) in [(chkLo, lo), (chkHi, hi)] do
              if chk then
                if let .var id _ := w then
                  if let some pIdx := st.paramLVarToIdx.get? id then
                    modify fun s => { s with mutatedParamIdxs := s.mutatedParamIdxs.insert pIdx }
            go (idx + 1) pts' es' (acc ++ [(rpt, lo), (rpt, hi)])
        else
          lowerExpr ctx env e fun et a =>
            convertVal ctx.layout et rpt a (isNullConst := isNullPtrConst e) fun ca => do
              propagateRo a ca
              if (mutFlags?.bind (·[idx]?)).getD false ||
                  mutFields.any (fun (mIdx, _) => mIdx == idx) then
                let st ← get
                if isRoLArg st ca then
                  throw "cannot pass read-only '.rodata' pointer to mutating parameter"
                if let .var id _ := ca then
                  if let some pIdx := st.paramLVarToIdx.get? id then
                    modify fun s => { s with mutatedParamIdxs := s.mutatedParamIdxs.insert pIdx }
              go (idx + 1) pts' es' (acc ++ [(rpt, ca)])
      | _, _ => throw "arity mismatch"
    go 0 paramTys args []

  private partial def lowerCallExpr (ctx : LowerCtx) (env : LocalEnv)
      (fn : String) (args : List Expr)
      (k : List (C0Type × LArg) → LowerM LExpr) : LowerM LExpr := do
    let propRo (srcs dsts : List LArg) : LowerM Unit := do
      for s in srcs do
        for d in dsts do
          propagateRoDynOffset s d
    let checkStorePtr (vp : LArg) : LowerM Unit := do
      let st ← get
      if isRoLArg st vp then
        throw "cannot modify read-only '.rodata' / 'const' target"
      if let .var id _ := vp then
        if let some pIdx := st.paramLVarToIdx.get? id then
          modify fun s => { s with mutatedParamIdxs := s.mutatedParamIdxs.insert pIdx }
    let unaryBit (w : Nat) (mkOp : OpCode [.bits w] [.bits w]) (nm : String) (x : Expr) :=
      let cty := C0Type.int false w
      let ty := Ty.bits w
      lowerCallArgs ctx env [cty] [x] fun
        | [(_, vx)] => emitOp1 ty [ty] mkOp [vx] nm fun r => do
          propagateRoDynOffset vx r
          k [(cty, r)]
        | _ => pure .hlt
    let binBit (w : Nat) (mkOp : OpCode [.bits w, .bits w] [.bits w]) (nm : String) (x y : Expr) :=
      let cty := C0Type.int false w
      let ty := Ty.bits w
      lowerCallArgs ctx env [cty, cty] [x, y] fun
        | [(_, vx), (_, vy)] => emitOp1 ty [ty, ty] mkOp [vx, vy] nm fun r => do
          propRo [vx, vy] [r]
          k [(cty, r)]
        | _ => pure .hlt
    match fn, args with
    | "c0_rotl32", [x, s] => binBit 32 (.rotl i32) "rotl" x s
    | "c0_rotr32", [x, s] => binBit 32 (.rotr i32) "rotr" x s
    | "c0_rotl64", [x, s] => binBit 64 (.rotl i64) "rotl" x s
    | "c0_rotr64", [x, s] => binBit 64 (.rotr i64) "rotr" x s
    | "c0_clz32", [x] => unaryBit 32 (.clz 32) "clz" x
    | "c0_clz64", [x] => unaryBit 64 (.clz 64) "clz" x
    | "c0_ctz32", [x] => unaryBit 32 (.ctz 32) "ctz" x
    | "c0_ctz64", [x] => unaryBit 64 (.ctz 64) "ctz" x
    | "c0_popcnt32", [x] => unaryBit 32 (.popcnt 32) "pop" x
    | "c0_popcnt64", [x] => unaryBit 64 (.popcnt 64) "pop" x
    | "c0_addc64", [a, b, cin] =>
      lowerCallArgs ctx env [.u64, .u64, .bool] [a, b, cin] fun
        | [(_, va), (_, vb), (_, vc)] =>
          emitOp [i64, .bool] [i64, i64, .bool] (.addc 64) [va, vb, vc] "addc" fun
            | [s, c] => do
              propRo [va, vb, vc] [s, c]
              k [(.u64, s), (.bool, c)]
            | _ => pure .hlt
        | _ => pure .hlt
    | "c0_subb64", [a, b, bin] =>
      lowerCallArgs ctx env [.u64, .u64, .bool] [a, b, bin] fun
        | [(_, va), (_, vb), (_, vb0)] =>
          emitOp [i64, .bool] [i64, i64, .bool] (.subb 64) [va, vb, vb0] "subb" fun
            | [d, bOut] => do
              propRo [va, vb, vb0] [d, bOut]
              k [(.u64, d), (.bool, bOut)]
            | _ => pure .hlt
        | _ => pure .hlt
    | "c0_umul128", [a, b] =>
      lowerCallArgs ctx env [.u64, .u64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp [i64, i64] [i64, i64] (.umulw 64) [va, vb] "umul" fun
            | [lo, hi] => do
              propRo [va, vb] [lo, hi]
              k [(.u64, lo), (.u64, hi)]
            | _ => pure .hlt
        | _ => pure .hlt
    | "c0_f64_to_bits", [d] =>
      lowerCallArgs ctx env [.f64] [d] fun
        | [(_, vd)] =>
          emitOp1 i64 [f64] (.bitcast f64 i64 rfl) [vd] "f2b" fun r => do
            propagateRoDynOffset vd r
            k [(.u64, r)]
        | _ => pure .hlt
    | "c0_bits_to_f64", [u] =>
      lowerCallArgs ctx env [.u64] [u] fun
        | [(_, vu)] =>
          emitOp1 f64 [i64] (.bitcast i64 f64 rfl) [vu] "b2f" fun r => do
            propagateRoDynOffset vu r
            k [(.f64, r)]
        | _ => pure .hlt
    | "c0_f64_abs", [d] =>
      lowerCallArgs ctx env [.f64] [d] fun
        | [(_, vd)] =>
          emitOp1 f64 [f64] (.fabs f64) [vd] "fabs" fun r => do
            propagateRoOnly vd r
            k [(.f64, r)]
        | _ => pure .hlt
    | "c0_f64_sqrt", [d] =>
      lowerCallArgs ctx env [.f64] [d] fun
        | [(_, vd)] =>
          emitOp1 f64 [f64] (.fsqrt f64) [vd] "fsqrt" fun r => do
            propagateRoOnly vd r
            k [(.f64, r)]
        | _ => pure .hlt
    | "c0_f64_fma", [a, b, c] =>
      lowerCallArgs ctx env [.f64, .f64, .f64] [a, b, c] fun
        | [(_, va), (_, vb), (_, vc)] =>
          emitOp1 f64 [f64, f64, f64] (.ffma f64) [va, vb, vc] "ffma" fun r => do
            propRo [va, vb, vc] [r]
            k [(.f64, r)]
        | _ => pure .hlt
    | "c0_f64_min", [a, b] =>
      lowerCallArgs ctx env [.f64, .f64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp1 .bool [f64, f64] (.fcmp .lt f64) [va, vb] "flt" fun c =>
            emitOp1 f64 [.bool, f64, f64] (.select f64) [c, va, vb] "fmin" fun r => do
              propRo [va, vb] [r]
              k [(.f64, r)]
        | _ => pure .hlt
    | "c0_f64_max", [a, b] =>
      lowerCallArgs ctx env [.f64, .f64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp1 .bool [f64, f64] (.fcmp .gt f64) [va, vb] "fgt" fun c =>
            emitOp1 f64 [.bool, f64, f64] (.select f64) [c, va, vb] "fmax" fun r => do
              propRo [va, vb] [r]
              k [(.f64, r)]
        | _ => pure .hlt
    | "c0_f64_to_u64_sat", [d] =>
      lowerCallArgs ctx env [.f64] [d] fun
        | [(_, vd)] => emitF64ToU64Sat vd fun r => do
          propagateRoDynOffset vd r
          k [(.u64, r)]
        | _ => pure .hlt
    | "c0_prefetch0", [p] =>
      lowerCallArgs ctx env [.ptr .void] [p] fun
        | [(_, vp)] => emitOp [] [i64] (.prefetch .t0) [vp] "pf0" fun _ => k []
        | _ => pure .hlt
    | "c0_prefetch1", [p] =>
      lowerCallArgs ctx env [.ptr .void] [p] fun
        | [(_, vp)] => emitOp [] [i64] (.prefetch .t1) [vp] "pf1" fun _ => k []
        | _ => pure .hlt
    | "c0_v4f64_zero", [] =>
      k [(.v4f64, .imm (Ty.vec 2 f64) ((0#64, 0#64), (0#64, 0#64)))]
    | "c0_v4f64_splat", [x] =>
      lowerCallArgs ctx env [.f64] [x] fun
        | [(_, vx)] =>
          emitOp1 (Ty.vec 1 f64) [f64, f64] (.mkpair f64 f64) [vx, vx] "v2splat" fun v2 =>
            emitOp1 (Ty.vec 2 f64) [Ty.vec 1 f64, Ty.vec 1 f64]
              (.mkpair (Ty.vec 1 f64) (Ty.vec 1 f64)) [v2, v2] "v4splat" fun r => do
                propagateRoOnly vx r
                k [(.v4f64, r)]
        | _ => pure .hlt
    | "c0_v4f64_loadu", [p] =>
      lowerCallArgs ctx env [.ptr .f64] [p] fun
        | [(_, vp)] => emitLoad (Ty.vec 2 f64) vp "v4ld" fun r => do
          propagateRoOnly vp r
          propagateRoMemLoad 32 vp r
          k [(.v4f64, r)]
        | _ => pure .hlt
    | "c0_v4f64_loadu_f32", [p] =>
      lowerCallArgs ctx env [.ptr .f32] [p] fun
        | [(_, vp)] =>
          emitLoad (Ty.vec 2 f32) vp "v4f32ld" fun x =>
            emitOp1 (Ty.vec 2 f64) [Ty.vec 2 f32] (.vfcvt (Ty.vec 2 f32) (Ty.vec 2 f64))
              [x] "v4cvt" fun r => do
                propagateRoOnly vp r
                propagateRoMemLoad 16 vp r
                k [(.v4f64, r)]
        | _ => pure .hlt
    | "c0_v4f64_storeu", [p, v] =>
      lowerCallArgs ctx env [.ptr .f64, .v4f64] [p, v] fun
        | [(_, vp), (_, vv)] => do
          checkStorePtr vp
          if isRoLArg (← get) vv then
            markMemRangeRo vp 32 (whole := true)
          emitStore (Ty.vec 2 f64) vv vp (k [])
        | _ => pure .hlt
    | "c0_v4f64_add", [a, b] =>
      lowerCallArgs ctx env [.v4f64, .v4f64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp1 (Ty.vec 2 f64) [Ty.vec 2 f64, Ty.vec 2 f64] (.fadd (Ty.vec 2 f64))
            [va, vb] "v4add" fun r => do
              propRo [va, vb] [r]
              k [(.v4f64, r)]
        | _ => pure .hlt
    | "c0_v4f64_sub", [a, b] =>
      lowerCallArgs ctx env [.v4f64, .v4f64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp1 (Ty.vec 2 f64) [Ty.vec 2 f64, Ty.vec 2 f64] (.fsub (Ty.vec 2 f64))
            [va, vb] "v4sub" fun r => do
              propRo [va, vb] [r]
              k [(.v4f64, r)]
        | _ => pure .hlt
    | "c0_v4f64_mul", [a, b] =>
      lowerCallArgs ctx env [.v4f64, .v4f64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp1 (Ty.vec 2 f64) [Ty.vec 2 f64, Ty.vec 2 f64] (.fmul (Ty.vec 2 f64))
            [va, vb] "v4mul" fun r => do
              propRo [va, vb] [r]
              k [(.v4f64, r)]
        | _ => pure .hlt
    | "c0_v4f64_fma", [a, b, c] =>
      lowerCallArgs ctx env [.v4f64, .v4f64, .v4f64] [a, b, c] fun
        | [(_, va), (_, vb), (_, vc)] =>
          emitOp1 (Ty.vec 2 f64) [Ty.vec 2 f64, Ty.vec 2 f64, Ty.vec 2 f64]
            (.ffma (Ty.vec 2 f64)) [va, vb, vc] "v4fma" fun r => do
              propRo [va, vb, vc] [r]
              k [(.v4f64, r)]
        | _ => pure .hlt
    | "c0_v4f64_abs", [a] =>
      lowerCallArgs ctx env [.v4f64] [a] fun
        | [(_, va)] =>
          emitOp1 (Ty.vec 2 f64) [Ty.vec 2 f64] (.fabs (Ty.vec 2 f64))
            [va] "v4abs" fun r => do
              propagateRoOnly va r
              k [(.v4f64, r)]
        | _ => pure .hlt
    | "c0_v4f64_hsum", [v] =>
      lowerCallArgs ctx env [.v4f64] [v] fun
        | [(_, vv)] =>
          emitOp [Ty.vec 1 f64, Ty.vec 1 f64] [Ty.vec 2 f64]
            (.unpair (Ty.vec 1 f64) (Ty.vec 1 f64)) [vv] "v4u" fun
              | [lo, hi] =>
                emitOp [f64, f64] [Ty.vec 1 f64] (.unpair f64 f64) [lo] "v2lo" fun
                  | [s0, s1] =>
                    emitOp [f64, f64] [Ty.vec 1 f64] (.unpair f64 f64) [hi] "v2hi" fun
                      | [s2, s3] =>
                        emitOp1 f64 [f64, f64] (.fadd f64) [s0, s1] "hs01" fun a01 =>
                          emitOp1 f64 [f64, f64] (.fadd f64) [s2, s3] "hs23" fun a23 =>
                            emitOp1 f64 [f64, f64] (.fadd f64) [a01, a23] "hsum" fun r => do
                              propagateRoOnly vv r
                              k [(.f64, r)]
                      | _ => pure .hlt
                  | _ => pure .hlt
              | _ => pure .hlt
        | _ => pure .hlt
    | "c0_v8f64_zero", [] =>
      k [(.v8f64, .imm (Ty.vec 3 f64) (((0#64, 0#64), (0#64, 0#64)), ((0#64, 0#64), (0#64, 0#64))))]
    | "c0_v8f64_splat", [x] =>
      lowerCallArgs ctx env [.f64] [x] fun
        | [(_, vx)] =>
          emitOp1 (Ty.vec 1 f64) [f64, f64] (.mkpair f64 f64) [vx, vx] "v2splat" fun v2 =>
            emitOp1 (Ty.vec 2 f64) [Ty.vec 1 f64, Ty.vec 1 f64]
              (.mkpair (Ty.vec 1 f64) (Ty.vec 1 f64)) [v2, v2] "v4splat" fun v4 =>
                emitOp1 (Ty.vec 3 f64) [Ty.vec 2 f64, Ty.vec 2 f64]
                  (.mkpair (Ty.vec 2 f64) (Ty.vec 2 f64)) [v4, v4] "v8splat" fun r => do
                    propagateRoOnly vx r
                    k [(.v8f64, r)]
        | _ => pure .hlt
    | "c0_v8f64_loadu", [p] =>
      lowerCallArgs ctx env [.ptr .f64] [p] fun
        | [(_, vp)] => emitLoad (Ty.vec 3 f64) vp "v8ld" fun r => do
          propagateRoOnly vp r
          propagateRoMemLoad 64 vp r
          k [(.v8f64, r)]
        | _ => pure .hlt
    | "c0_v8f64_storeu", [p, v] =>
      lowerCallArgs ctx env [.ptr .f64, .v8f64] [p, v] fun
        | [(_, vp), (_, vv)] => do
          checkStorePtr vp
          if isRoLArg (← get) vv then
            markMemRangeRo vp 64 (whole := true)
          emitStore (Ty.vec 3 f64) vv vp (k [])
        | _ => pure .hlt
    | "c0_v8f64_add", [a, b] =>
      lowerCallArgs ctx env [.v8f64, .v8f64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp1 (Ty.vec 3 f64) [Ty.vec 3 f64, Ty.vec 3 f64] (.fadd (Ty.vec 3 f64))
            [va, vb] "v8add" fun r => do
              propRo [va, vb] [r]
              k [(.v8f64, r)]
        | _ => pure .hlt
    | "c0_v8f64_sub", [a, b] =>
      lowerCallArgs ctx env [.v8f64, .v8f64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp1 (Ty.vec 3 f64) [Ty.vec 3 f64, Ty.vec 3 f64] (.fsub (Ty.vec 3 f64))
            [va, vb] "v8sub" fun r => do
              propRo [va, vb] [r]
              k [(.v8f64, r)]
        | _ => pure .hlt
    | "c0_v8f64_mul", [a, b] =>
      lowerCallArgs ctx env [.v8f64, .v8f64] [a, b] fun
        | [(_, va), (_, vb)] =>
          emitOp1 (Ty.vec 3 f64) [Ty.vec 3 f64, Ty.vec 3 f64] (.fmul (Ty.vec 3 f64))
            [va, vb] "v8mul" fun r => do
              propRo [va, vb] [r]
              k [(.v8f64, r)]
        | _ => pure .hlt
    | "c0_v8f64_fma", [a, b, c] =>
      lowerCallArgs ctx env [.v8f64, .v8f64, .v8f64] [a, b, c] fun
        | [(_, va), (_, vb), (_, vc)] =>
          emitOp1 (Ty.vec 3 f64) [Ty.vec 3 f64, Ty.vec 3 f64, Ty.vec 3 f64]
            (.ffma (Ty.vec 3 f64)) [va, vb, vc] "v8fma" fun r => do
              propRo [va, vb, vc] [r]
              k [(.v8f64, r)]
        | _ => pure .hlt
    | "c0_v8f64_abs", [a] =>
      lowerCallArgs ctx env [.v8f64] [a] fun
        | [(_, va)] =>
          emitOp1 (Ty.vec 3 f64) [Ty.vec 3 f64] (.fabs (Ty.vec 3 f64))
            [va] "v8abs" fun r => do
              propagateRoOnly va r
              k [(.v8f64, r)]
        | _ => pure .hlt
    | "c0_v8f64_hsum", [v] =>
      lowerCallArgs ctx env [.v8f64] [v] fun
        | [(_, vv)] =>
          emitOp [Ty.vec 2 f64, Ty.vec 2 f64] [Ty.vec 3 f64]
            (.unpair (Ty.vec 2 f64) (Ty.vec 2 f64)) [vv] "v8u" fun
              | [lo4, hi4] =>
                emitOp1 (Ty.vec 2 f64) [Ty.vec 2 f64, Ty.vec 2 f64] (.fadd (Ty.vec 2 f64))
                  [lo4, hi4] "v4red" fun s4 =>
                    emitOp [Ty.vec 1 f64, Ty.vec 1 f64] [Ty.vec 2 f64]
                      (.unpair (Ty.vec 1 f64) (Ty.vec 1 f64)) [s4] "v4u" fun
                        | [lo2, hi2] =>
                          emitOp [f64, f64] [Ty.vec 1 f64] (.unpair f64 f64) [lo2] "v2lo" fun
                            | [s0, s1] =>
                              emitOp [f64, f64] [Ty.vec 1 f64] (.unpair f64 f64) [hi2] "v2hi" fun
                                | [s2, s3] =>
                                  emitOp1 f64 [f64, f64] (.fadd f64) [s0, s1] "hs01" fun a01 =>
                                    emitOp1 f64 [f64, f64] (.fadd f64) [s2, s3] "hs23" fun a23 =>
                                      emitOp1 f64 [f64, f64] (.fadd f64) [a01, a23] "hsum"
                                        fun r => do
                                        propagateRoOnly vv r
                                        k [(.f64, r)]
                                | _ => pure .hlt
                            | _ => pure .hlt
                        | _ => pure .hlt
              | _ => pure .hlt
        | _ => pure .hlt
    | _, _ =>
      if let some tblNm := parseCallTableCallee? fn then
        emitTableCall ctx env tblNm args k
      else if (lookupEnv? env fn).isSome || ctx.constStructs.contains fn then
        lowerIndCallExpr ctx env (.var fn) args k
      else if let some fd := ctx.fns.get? fn then
        if fd.isStatic && fd.isInline then
          if ctx.inlineStack.contains fn then
            throw s!"recursive static inline function '{fn}' is not supported in C0"
          lowerCallArgs ctx env (fd.params.map (·.1)) args fun argVals =>
            inlineFunction { ctx with inlineStack := fn :: ctx.inlineStack } fd argVals k
        else
          emitExternalOrDirectCall ctx env fd.name (fd.params.map (·.1)) fd.retTy args k
      else if let some sg := ctx.externs.get? fn then
        emitExternalOrDirectCall ctx env sg.name (sg.params.map (·.1)) sg.retTy args k
      else throw s!"unknown function '{fn}'"

  private partial def lowerIndOrTableCall (ctx : LowerCtx) (env : LocalEnv)
      (callee : Expr) (args : List Expr)
      (k : List (C0Type × LArg) → LowerM LExpr) : LowerM LExpr := do
    match callee with
    | .index (.var tbl) idx =>
      if (lookupEnv? env tbl).isNone && ctx.callTables.contains tbl then
        emitTableCall ctx env tbl (idx :: args) k
      else
        lowerIndCallExpr ctx env callee args k
    | _ => lowerIndCallExpr ctx env callee args k

  private partial def lowerIndCallExpr (ctx : LowerCtx) (env : LocalEnv)
      (callee : Expr) (args : List Expr)
      (k : List (C0Type × LArg) → LowerM LExpr) : LowerM LExpr := do
    lowerExpr ctx env callee fun fpTy fpArg => do
      let (retTy, paramTys) ← match ← MonadExcept.ofExcept (resolveType ctx.layout fpTy) with
        | .fnPtr r ps => pure (r, ps)
        | t => throw s!"cannot call non-function-pointer value of type {repr t}"
      MonadExcept.ofExcept (checkMultiRetAbi ctx.layout "<indirect>" paramTys retTy)
      let tgts ← MonadExcept.ofExcept (roMatchingAddrTakenTargets ctx retTy paramTys)
      let callerSig? := some (retTy, paramTys)
      let (mFlags?, mFields) := roMergedMutInfo ctx tgts paramTys.length callerSig?
      lowerCallArgs ctx env paramTys args (mutFlags? := mFlags?) (mutFields := mFields)
          fun argVals => do
        let pGroups ← MonadExcept.ofExcept (roGroupCallArgs ctx.layout paramTys argVals)
        let asTys := argVals.map fun (_, a) => a.ty
        let callArgs := argVals.map (·.2)
        let rRet ← MonadExcept.ofExcept (resolveType ctx.layout retTy)
        let retC0Tys ← MonadExcept.ofExcept (expandRetC0Tys ctx.layout rRet)
        let bsTys ← MonadExcept.ofExcept (lowerRetTys ctx.layout retTy)
        let binders ← bsTys.mapM (freshLVar "call_ind")
        roPostCallPropagate ctx tgts pGroups binders rRet callerSig?
        let outs := (retC0Tys.zip binders).map fun (ct, lv) => (ct, LArg.var lv.id lv.ty)
        pure (.callInd asTys bsTys fpArg callArgs binders (← k outs))

  private partial def emitTableCall (ctx : LowerCtx) (env : LocalEnv)
      (tblNm : String) (allArgs : List Expr)
      (k : List (C0Type × LArg) → LowerM LExpr) : LowerM LExpr := do
    let idxExpr :: args := allArgs
      | throw s!"internal error: missing index expression for call_table '{tblNm}'"
    let some ct := ctx.callTables.get? tblNm
      | throw s!"unknown call_table '{tblNm}' (indirect calls require a 'call_table' declaration)"
    lowerExpr ctx env idxExpr fun idxTy idxRaw => do
      let rIdx ← MonadExcept.ofExcept (resolveType ctx.layout idxTy)
      let idxOk := match rIdx with
        | .bool => true
        | .int _ w => w ≤ 32
        | _ => false
      unless idxOk do
        throw (s!"call_table '{tblNm}' index must have ≤32-bit integer or bool type " ++
          s!"(cast with '(u32)' if needed), got {repr rIdx}")
      let tblSig? := some (ct.retTy, ct.paramTys)
      let (mFlags?, mFields) := roMergedMutInfo ctx ct.tbl.targets ct.paramTys.length tblSig?
      convertVal ctx.layout rIdx .u32 idxRaw fun idxArg =>
        lowerCallArgs ctx env ct.paramTys args (mutFlags? := mFlags?) (mutFields := mFields)
            fun argVals => do
          let pGroups ← MonadExcept.ofExcept (roGroupCallArgs ctx.layout ct.paramTys argVals)
          let callArgs := argVals.map (·.2)
          let rRet ← MonadExcept.ofExcept (resolveType ctx.layout ct.retTy)
          let retC0Tys ← MonadExcept.ofExcept (expandRetC0Tys ctx.layout rRet)
          let binders ← ct.bsTys.mapM (freshLVar "call_tbl")
          roPostCallPropagate ctx ct.tbl.targets pGroups binders rRet tblSig?
          let outs := (retC0Tys.zip binders).map fun (cty, lv) => (cty, LArg.var lv.id lv.ty)
          pure (.callTable ct.tbl ct.asTys ct.bsTys idxArg callArgs binders (← k outs))

  private partial def emitExternalOrDirectCall (ctx : LowerCtx) (env : LocalEnv)
      (fn : Sym) (paramTys : List C0Type) (retTy : C0Type) (args : List Expr)
      (k : List (C0Type × LArg) → LowerM LExpr) : LowerM LExpr := do
    let mFields := (ctx.roSummary.fnSummaries.getD fn {}).mutFields
    lowerCallArgs ctx env paramTys args (mutFlags? := ctx.fnMutatedParams.get? fn)
        (mutFields := mFields) fun argVals => do
      let pGroups ← MonadExcept.ofExcept (roGroupCallArgs ctx.layout paramTys argVals)
      let asTys := argVals.map fun (_, a) => a.ty
      let callArgs := argVals.map (·.2)
      let rRet ← MonadExcept.ofExcept (resolveType ctx.layout retTy)
      let retC0Tys ← MonadExcept.ofExcept (expandRetC0Tys ctx.layout rRet)
      let bsTys ← MonadExcept.ofExcept (lowerRetTys ctx.layout retTy)
      let binders ← bsTys.mapM (freshLVar "call")
      roPostCallPropagate ctx [fn] pGroups binders rRet
      let outs := (retC0Tys.zip binders).map fun (ct, lv) => (ct, LArg.var lv.id lv.ty)
      pure (.call fn asTys bsTys callArgs binders (← k outs))

  private partial def inlineFunction (ctx : LowerCtx) (fd : FnDef)
      (argVals : List (C0Type × LArg))
      (k : List (C0Type × LArg) → LowerM LExpr) : LowerM LExpr := do
    let rec bindParams (ps : List (C0Type × String)) (vals : List (C0Type × LArg))
        (envAcc : LocalEnv) (spills : List Stmt) : LowerM (LocalEnv × List Stmt) := do
      match ps with
      | [] => pure (envAcc, spills)
      | (pt, nm) :: ps' =>
        let rpt ← MonadExcept.ofExcept (resolveType ctx.layout pt)
        let isAddrTaken := stmtsTakeAddrForType rpt nm fd.body
        let bindNm := if isAddrTaken then s!"{nm}__pin" else nm
        let spills' := if isAddrTaken then
          spills ++ [Stmt.decl rpt nm (.expr (.var bindNm))]
        else spills
        let did ← freshDeclId
        if ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rpt) then
          match vals with
          | (_, lo) :: (_, hi) :: vals' =>
            bindParams ps' vals'
              (envAcc ++ [{ declId := did, name := bindNm, val := .pair16 rpt lo hi }])
              spills'
          | _ => throw s!"internal error: missing 16-byte struct argument for '{nm}'"
        else
          match vals with
          | (ct, a) :: vals' =>
            if isRoLArg (← get) a then
              modify fun s => { s with roDeclIds := s.roDeclIds.insert did }
            bindParams ps' vals'
              (envAcc ++ [{ declId := did, name := bindNm, val := .scalar ct a }])
              spills'
          | _ => throw s!"internal error: missing argument for '{nm}'"
    let (innerEnv, spillDecls) ← bindParams fd.params argVals [] []
    let bodyStmts := spillDecls ++ fd.body
    let rRet ← MonadExcept.ofExcept (resolveType ctx.layout fd.retTy)
    let unexpRetTys : List C0Type := match rRet with | .void => [] | .tuple ts => ts | t => [t]
    let expRetTys ← MonadExcept.ofExcept (expandRetC0Tys ctx.layout rRet)
    let bsTys ← MonadExcept.ofExcept (lowerRetTys ctx.layout fd.retTy)
    let rec hasTopStackDecl : List Stmt → LowerM Bool
      | [] => pure false
      | .decl dty dnm _ :: rest => do
        let rty ← MonadExcept.ofExcept (resolveType ctx.layout dty)
        let is16B ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rty)
        let fm ← if is16B then pure false
          else MonadExcept.ofExcept (isMemOnlyLocalType ctx.layout rty)
        if fm || stmtsTakeAddrForType rty dnm rest then pure true
        else hasTopStackDecl rest
      | _ :: rest => hasTopStackDecl rest
    let hasTopStk ← hasTopStackDecl fd.body
    let retCount := countReturns fd.body
    let endsWithRet := match fd.body.getLast? with | some (.retStmt _) => true | _ => false
    if retCount == 1 && endsWithRet && spillDecls.isEmpty && !hasTopStk then
      let initStmts := fd.body.dropLast
      let lastRet ← match fd.body.getLast! with | .retStmt es => pure es | _ => throw "internal"
      let ctxBody := {
        ctx with
        breakTarget := none, contTarget := none, contInlineStep := none, gotoTargets := {}
        retTy := rRet, retCont := none
      }
      lowerStmtList none ctxBody innerEnv initStmts fun env' =>
        evalAndPassRets ctxBody env' unexpRetTys lastRet k
    else
      let jLbl ← freshLblId
      let jVars ← bsTys.mapM (freshLVar "ret_v")
      recordGroup "inline_ret" s!"iret_{fd.name}_{jLbl}" jVars
      registerJoinVars jLbl jVars
      let ctx' : LowerCtx := {
        ctx with
        breakTarget := none, contTarget := none, contInlineStep := none, gotoTargets := {}
        retTy := rRet
        retCont := some fun vals => emitJoinJump jLbl bsTys (vals.map (·.2))
      }
      let entry ← lowerStmtList none ctx' innerEnv bodyStmts fun _ =>
        if bsTys.isEmpty then emitJoinJump jLbl [] []
        else throw s!"non-void inline function '{fd.name}' reaches end without return"
      let joinOuts := (expRetTys.zip jVars).map fun (ct, lv) => (ct, LArg.var lv.id lv.ty)
      let joinBody ← k joinOuts
      pure (.group [(jLbl, jVars, joinBody)] entry)

  private partial def evalAndPassRets (ctx : LowerCtx) (env : LocalEnv)
      (cts : List C0Type) (es : List Expr)
      (k : List (C0Type × LArg) → LowerM LExpr) : LowerM LExpr := do
    unless cts.length == es.length do
      throw s!"return value count mismatch: expected {cts.length}, got {es.length}"
    let rec go (cs : List C0Type) (xs : List Expr) (acc : List (C0Type × LArg)) :
        LowerM LExpr := do
      match cs, xs with
      | [], [] => k acc
      | ct :: cs', e :: xs' =>
        let rct ← MonadExcept.ofExcept (resolveType ctx.layout ct)
        if ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rct) then
          lowerPair16Expr ctx env e fun _ lo hi =>
            go cs' xs' (acc ++ [(rct, lo), (rct, hi)])
        else
          lowerExpr ctx env e fun et ea =>
            convertVal ctx.layout et rct ea (isNullConst := isNullPtrConst e) fun ca => do
              propagateRo ea ca
              go cs' xs' (acc ++ [(rct, ca)])
      | _, _ => throw "return arity mismatch"
    go cts es []

  private partial def countReturns (ss : List Stmt) : Nat :=
    ss.foldl (fun acc s => acc + countStmt s) 0
  where
    countStmt : Stmt → Nat
      | .retStmt _ => 1
      | .block bs => countReturns bs
      | .ifStmt _ t e? => countStmt t + (e?.map countStmt |>.getD 0)
      | .whileStmt _ b | .doWhileStmt b _ | .forStmt _ _ _ b => countStmt b
      | .switchStmt _ arms =>
        arms.foldl (fun a arm => a + countReturns arm.body) 0
      | .labelStmt _ st => countStmt st
      | _ => 0

  private partial def lowerLValWriteWith (ctx : LowerCtx) (env : LocalEnv) (lv : LVal)
      (op? : Option BinOp) (rhsExpr? : Option Expr) (rhsVal? : Option (C0Type × LArg))
      (k : LocalEnv → LowerM LExpr)
      (rhsPair16? : Option (C0Type × LArg × LArg) := none) : LowerM LExpr := do
    let evalSimpleRhs (kw : C0Type → LArg → LowerM LExpr) : LowerM LExpr :=
      match rhsVal?, rhsExpr? with
      | some (rty, ra), _ => kw rty ra
      | none, some rhsExpr => lowerExpr ctx env rhsExpr kw
      | none, none => throw "internal error: missing rhs in lvalue write"
    let evalPair16Rhs (kw : C0Type → LArg → LArg → LowerM LExpr) : LowerM LExpr :=
      match rhsPair16?, rhsExpr? with
      | some (rty, lo, hi), _ => kw rty lo hi
      | none, some rhsExpr => lowerPair16Expr ctx env rhsExpr kw
      | none, none => throw "internal error: missing 16-byte struct rhs in lvalue write"
    let storePair16At (pa lo hi : LArg) : LowerM LExpr := do
      if isRoLArg (← get) lo then markMemRangeRo pa 8
      recordSlotPtrStore pa lo
      emitStore i64 lo pa (addOffset pa 8 fun p8 => do
        if isRoLArg (← get) hi then markMemRangeRo p8 8
        recordSlotPtrStore p8 hi
        emitStore i64 hi p8 (k env))
    let evalCompOp (bop : BinOp) (curTy : C0Type) (curA : LArg)
        (kw : C0Type → LArg → LowerM LExpr) := do
      let some rhsExpr := rhsExpr?
        | throw "internal error: compound assignment requires expression rhs"
      let tid ← freshDeclId
      let dummyEnv : LocalEnv :=
        env ++ [{ declId := tid, name := "__lval_tmp", val := .scalar curTy curA }]
      lowerBinOp ctx dummyEnv bop (.var "__lval_tmp") rhsExpr kw
    let checkWritablePtr (pa : LArg) : LowerM Unit := do
      let st ← get
      if isRoLArg st pa then
        throw "cannot modify read-only '.rodata' / 'const' target"
      if let .var id _ := pa then
        if let some pIdx := st.paramLVarToIdx.get? id then
          modify fun s => { s with mutatedParamIdxs := s.mutatedParamIdxs.insert pIdx }
    let writeAtPtr (elemTy : C0Type) (pa : LArg) : LowerM LExpr := do
      checkWritablePtr pa
      let re ← MonadExcept.ofExcept (resolveType ctx.layout elemTy)
      if ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout re) then
        if op?.isSome then
          throw "compound assignment on 16-byte struct is not supported"
        evalPair16Rhs fun _ lo hi => storePair16At pa lo hi
      else
        match op? with
        | none =>
          evalSimpleRhs fun rty ra =>
            storeMemScalar ctx.layout re rty pa ra (k env)
              (isNullConst := rhsExpr?.any isNullPtrConst)
        | some bop =>
          loadMemScalar ctx.layout re pa fun curTy curA =>
            evalCompOp bop curTy curA fun rty ra =>
              storeMemScalar ctx.layout re rty pa ra (k env)
                (isNullConst := rhsExpr?.any isNullPtrConst)
    match lv with
    | .var nm =>
      match lookupEnv? env nm with
      | some { val := .mem c0ty ptr, .. } =>
        if c0ty matches .array _ _ then
          throw s!"cannot assign directly to array variable '{nm}'"
        else
          writeAtPtr c0ty ptr
      | some { val := .pair16 c0ty _ _, .. } =>
        if op?.isSome then
          throw s!"compound assignment on 16-byte struct '{nm}' is not supported"
        evalPair16Rhs fun _ lo hi =>
          k (updateEnv env nm (.pair16 c0ty lo hi))
      | some { declId := did, val := .scalar c0ty _, .. } =>
        let evalRhs := fun kVal =>
          match op? with
          | none => evalSimpleRhs kVal
          | some bop =>
            match rhsExpr? with
            | some rhsExpr => lowerBinOp ctx env bop (.var nm) rhsExpr kVal
            | none => throw "internal error: compound assignment requires expression rhs"
        evalRhs fun rhsTy rhsArg =>
          convertVal ctx.layout rhsTy c0ty rhsArg (isNullConst := rhsExpr?.any isNullPtrConst)
            fun cv => do
              propagateRo rhsArg cv
              if isRoLArg (← get) cv then
                modify fun s => { s with roDeclIds := s.roDeclIds.insert did }
              k (updateEnv env nm (.scalar c0ty cv))
      | some _ => throw s!"unbound local variable '{nm}' in assignment"
      | none =>
        if ctx.constStructs.contains nm then
          throw s!"cannot modify read-only constant object '{nm}'"
        else throw s!"unbound local variable '{nm}' in assignment"
    | .deref ptrE =>
      lowerExpr ctx env ptrE fun pty pa => do
        match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr elem => writeAtPtr elem pa
        | t => throw s!"cannot store through non-pointer {repr t}"
    | .arrow ptrE fld =>
      lowerExpr ctx env ptrE fun pty pa => do
        checkWritablePtr pa
        match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
        | .ptr aggTy =>
          let loc ← MonadExcept.ofExcept (lookupField ctx.layout aggTy fld)
          let writeMemLoc := fun () =>
            let writeF := fun rty ra => storeFieldToAddr ctx.layout pa 0 loc rty ra (k env)
              (isNullConst := rhsExpr?.any isNullPtrConst)
            match op? with
            | none => evalSimpleRhs writeF
            | some bop =>
              loadFieldFromAddr ctx.layout pa 0 loc fun curTy curA =>
                evalCompOp bop curTy curA writeF
          match loc with
          | .regular fOff fty _ =>
            if ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout fty) then
              if op?.isSome then
                throw s!"compound assignment on 16-byte struct field '{fld}' is not supported"
              evalPair16Rhs fun _ lo hi =>
                addOffset pa fOff fun fa => storePair16At fa lo hi
            else writeMemLoc ()
          | .bitfield _ _ _ _ _ => writeMemLoc ()
        | t => throw s!"'->' requires pointer, got {repr t}"
    | .index (.var nm) idxE =>
      if (lookupEnv? env nm).isNone && ctx.constTables.contains nm then
        throw s!"cannot modify read-only constant table '{nm}'"
      else if (lookupEnv? env nm).isNone && ctx.constStructs.contains nm then
        throw s!"cannot modify read-only constant object '{nm}'"
      else if (lookupEnv? env nm).isNone && ctx.callTables.contains nm then
        throw s!"cannot modify call_table '{nm}'"
      else
        lowerIndexAddr ctx env (.var nm) idxE fun elemTy pa => writeAtPtr elemTy pa
    | .index arrE idxE =>
      lowerIndexAddr ctx env arrE idxE fun elemTy pa => writeAtPtr elemTy pa
    | .dot baseLv fld =>
      let rec splitDot : LVal → List String → LVal × List String
        | .dot b f, acc => splitDot b (f :: acc)
        | root, acc => (root, acc)
      let (rootLv, chain) := splitDot baseLv [fld]
      let doMemField (aggTy : C0Type) (baseAddr : LArg) (baseOff : Nat) : LowerM LExpr := do
        checkWritablePtr baseAddr
        let (off', loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
        let writeMemLoc := fun () =>
          let writeF := fun rty ra =>
            storeFieldToAddr ctx.layout baseAddr (baseOff + off') loc rty ra (k env)
              (isNullConst := rhsExpr?.any isNullPtrConst)
          match op? with
          | none => evalSimpleRhs writeF
          | some bop =>
            loadFieldFromAddr ctx.layout baseAddr (baseOff + off') loc fun curTy curA =>
              evalCompOp bop curTy curA writeF
        match loc with
        | .regular fOff fty _ =>
          if ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout fty) then
            if op?.isSome then
              throw "compound assignment on 16-byte struct field is not supported"
            evalPair16Rhs fun _ lo hi =>
              addOffset baseAddr (baseOff + off' + fOff) fun fa => storePair16At fa lo hi
          else writeMemLoc ()
        | .bitfield _ _ _ _ _ => writeMemLoc ()
      match rootLv with
      | .deref ptrE =>
        lowerExpr ctx env ptrE fun pty pa => do
          match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
          | .ptr aggTy => doMemField aggTy pa 0
          | t => throw s!"cannot access field on non-pointer {repr t}"
      | .arrow ptrE fld0 =>
        lowerExpr ctx env ptrE fun pty pa => do
          match ← MonadExcept.ofExcept (resolveType ctx.layout pty) with
          | .ptr aggTy =>
            match ← MonadExcept.ofExcept (lookupField ctx.layout aggTy fld0) with
            | .regular off subTy _ => doMemField subTy pa off
            | .bitfield _ _ _ _ _ => throw s!"cannot access field inside bitfield '{fld0}'"
          | t => throw s!"'->' requires pointer, got {repr t}"
      | .index arrE idxE =>
        lowerIndexAddr ctx env arrE idxE fun elemTy pa => doMemField elemTy pa 0
      | .var nm =>
        if (lookupEnv? env nm).isNone && ctx.constStructs.contains nm then
          throw s!"cannot modify read-only constant object '{nm}'"
        match lookupEnv? env nm with
        | some { val := .mem aggTy ptr, .. } =>
          doMemField aggTy ptr 0
        | some { val := .pair16 aggTy lo hi, .. } =>
          let (off', loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
          let (wordIdx, bitOff, width, dty) ← match loc with
            | .regular fOff fty fsz =>
              let off := off' + fOff
              if off + fsz ≤ 8 then pure (0, off * 8, fsz * 8, fty)
              else if off ≥ 8 && off + fsz ≤ 16 then pure (1, (off - 8) * 8, fsz * 8, fty)
              else if off == 0 && fsz == 16 then pure (2, 0, 128, fty)
              else throw s!"field at offset {off} (size {fsz}) straddles 8-byte boundary"
            | .bitfield uOff _ lBit w fty =>
              let uByte := off' + uOff
              if uByte < 8 then pure (0, uByte * 8 + lBit, w, fty)
              else pure (1, (uByte - 8) * 8 + lBit, w, fty)
          if op?.isSome then
            let fldPath := String.intercalate "." chain
            throw ("compound assignment on register bitfield / value field " ++
              s!"'{nm}.{fldPath}' is not supported")
          if wordIdx == 2 then
            evalPair16Rhs fun _ newLo newHi =>
              k (updateEnv env nm (.pair16 aggTy newLo newHi))
          else
            let curWord := if wordIdx == 0 then lo else hi
            let finishWord (newWord : LArg) : LowerM LExpr :=
              if wordIdx == 0 then k (updateEnv env nm (.pair16 aggTy newWord hi))
              else k (updateEnv env nm (.pair16 aggTy lo newWord))
            evalSimpleRhs fun rty ra => do
              let rd ← MonadExcept.ofExcept (resolveType ctx.layout dty)
              convertVal ctx.layout rty rd ra
                  (isNullConst := rhsExpr?.any isNullPtrConst) fun cv => do
                propagateRoOnly ra cv
                scalarValToBits ctx.layout rd 64 cv fun uval => do
                  propagateRoOnly cv uval
                  if width == 64 && bitOff == 0 then
                    finishWord uval
                  else
                    let valMask : BitVec 64 := BitVec.ofNat 64 ((1 <<< width) - 1)
                    let maskStep := fun mv => do
                      let shiftStep := fun sv => do
                        let clearMask : BitVec 64 :=
                          ~~~(BitVec.ofNat 64 (((1 <<< width) - 1) <<< bitOff))
                        emitOp1 i64 [i64, i64] (.and i64) [curWord, .imm i64 clearMask]
                          "rclr" fun cleared =>
                          emitOp1 i64 [i64, i64] (.or i64) [cleared, sv] "rupd" fun updated => do
                            propagateRoOnly curWord updated
                            propagateRoOnly sv updated
                            finishWord updated
                      if bitOff == 0 then shiftStep mv
                      else
                        emitOp1 i64 [i64, i64] (.shl i64)
                          [mv, .imm i64 (BitVec.ofNat 64 bitOff)] "rshl" fun sh => do
                            propagateRoOnly mv sh
                            shiftStep sh
                    if width == 64 then maskStep uval
                    else
                      emitOp1 i64 [i64, i64] (.and i64) [uval, .imm i64 valMask] "rmsk"
                        fun mk => do
                          propagateRoOnly uval mk
                          maskStep mk
        | some { val := .scalar aggTy regVal, .. } =>
          let (off', loc) ← MonadExcept.ofExcept (resolveFieldChain ctx.layout aggTy chain)
          let (aggSz, _) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout aggTy)
          let regBits := aggSz * 8
          let regTy := Ty.bits regBits
          let (bitOff, width, dty) := match loc with
            | .regular fOff fty fsz => ((off' + fOff) * 8, fsz * 8, fty)
            | .bitfield uOff _ lBit w fty => ((off' + uOff) * 8 + lBit, w, fty)
          if op?.isSome then
            let fldPath := String.intercalate "." chain
            throw ("compound assignment on register bitfield / value field " ++
              s!"'{nm}.{fldPath}' is not supported")
          evalSimpleRhs fun rty ra => do
            let rd ← MonadExcept.ofExcept (resolveType ctx.layout dty)
            convertVal ctx.layout rty rd ra
                (isNullConst := rhsExpr?.any isNullPtrConst) fun cv => do
              propagateRoOnly ra cv
              scalarValToBits ctx.layout rd regBits cv fun uval => do
                propagateRoOnly cv uval
                let valMask : BitVec regBits := BitVec.ofNat regBits ((1 <<< width) - 1)
                let maskStep := fun mv => do
                  let shiftStep := fun sv => do
                    if width == regBits && bitOff == 0 then
                      k (updateEnv env nm (.scalar aggTy sv))
                    else
                      let clearMask : BitVec regBits :=
                        ~~~(BitVec.ofNat regBits (((1 <<< width) - 1) <<< bitOff))
                      emitOp1 regTy [regTy, regTy] (.and regTy) [regVal, .imm regTy clearMask]
                        "rclr" fun cleared =>
                        emitOp1 regTy [regTy, regTy] (.or regTy) [cleared, sv]
                          "rupd" fun updated => do
                          propagateRoOnly regVal updated
                          propagateRoOnly sv updated
                          k (updateEnv env nm (.scalar aggTy updated))
                  if bitOff == 0 then shiftStep mv
                  else
                    emitOp1 regTy [regTy, regTy] (.shl regTy)
                      [mv, .imm regTy (BitVec.ofNat regBits bitOff)] "rshl" fun sh => do
                        propagateRoOnly mv sh
                        shiftStep sh
                if width == regBits then maskStep uval
                else
                  emitOp1 regTy [regTy, regTy] (.and regTy) [uval, .imm regTy valMask] "rmsk"
                    fun mk => do
                      propagateRoOnly uval mk
                      maskStep mk
        | _ => throw s!"unbound local '{nm}' in field assignment"
      | .dot _ _ => throw "unreachable"

  private partial def lowerLValWrite (ctx : LowerCtx) (env : LocalEnv) (lv : LVal)
      (op? : Option BinOp) (rhsExpr : Expr) (k : LocalEnv → LowerM LExpr) : LowerM LExpr :=
    lowerLValWriteWith ctx env lv op? (some rhsExpr) none k

  private partial def lowerLValWriteVal (ctx : LowerCtx) (env : LocalEnv) (lv : LVal)
      (rhsTy : C0Type) (rhsArg : LArg) (k : LocalEnv → LowerM LExpr) : LowerM LExpr :=
    lowerLValWriteWith ctx env lv none none (some (rhsTy, rhsArg)) k

  private partial def lowerStmtList (contEnvLen? : Option Nat) (ctx : LowerCtx) (env : LocalEnv)
      (stmts : List Stmt) (k : LocalEnv → LowerM LExpr) : LowerM LExpr := do
    let lastLabelIdx? := Id.run do
      let mut idx : Option Nat := none
      for i in [:stmts.length] do
        if stmts[i]! matches .labelStmt _ _ then idx := some i
      return idx
    match lastLabelIdx? with
    | some idx =>
      let prefixStmts := stmts.take idx
      let suffixStmts := stmts.drop idx
      let (lblName, firstLabeledStmt) ← match suffixStmts.head! with
        | .labelStmt l s => pure (l, s)
        | _ => throw "internal error"
      let afterStmts := firstLabeledStmt :: suffixStmts.tail!
      -- Lower leading statements before the first `goto` to any label in this block so
      -- declarations enter `env`
      let allLbls := stmts.filterMap fun | .labelStmt l _ => some l | _ => none
      let firstUseIdx := (prefixStmts.findIdx? fun st =>
        allLbls.any (stmtHasGoto · st)).getD prefixStmts.length
      if firstUseIdx == prefixStmts.length then
        lowerStmtList contEnvLen? ctx env (prefixStmts ++ afterStmts) k
      else
        let leadStmts := prefixStmts.take firstUseIdx
        let regionStmts := prefixStmts.drop firstUseIdx
        lowerStmtList contEnvLen? ctx env leadStmts fun envMid => do
          let mutSet :=
            regionStmts.foldl (fun acc s => setUnion acc (stmtMutatedLocals false false s)) {}
          let envMutVars ← MonadExcept.ofExcept (selectJoinVars envMid mutSet)
          let lblId ← freshLblId
          let lvs ← allocJoinVars envMutVars
          recordGroup "goto_join" s!"lbl_{lblName}" lvs
          registerJoinVars lblId lvs
          let target : JumpTarget := { lblId, vars := envMutVars }
          let ctxPrefix := { ctx with gotoTargets := ctx.gotoTargets.insert lblName target }
          let prefixBody ← lowerStmtList contEnvLen? ctxPrefix envMid regionStmts fun env' => do
            let args ← MonadExcept.ofExcept (snapshotArgs env' envMutVars)
            emitJoinJump lblId (lvs.map (·.ty)) args
          let envAfter := rebindJoinVars envMid envMutVars lvs
          let suffixBody ← lowerStmtList contEnvLen? ctx envAfter afterStmts k
          pure (.group [(lblId, lvs, suffixBody)] prefixBody)
    | none =>
      lowerPlainStmts contEnvLen? ctx env stmts k

  private partial def lowerPlainStmts (contEnvLen? : Option Nat) (ctx : LowerCtx) (env : LocalEnv)
      (stmts : List Stmt) (k : LocalEnv → LowerM LExpr) : LowerM LExpr := do
    match stmts with
    | [] => k env
    | s :: rest =>
      match s with
      | .ifStmt cond thn els? =>
        if ctx.flattenElseIf && (els? matches some (.ifStmt _ _ _)) then
          let (arms, tail) := collectIfChain s
          let branches := arms.map (·.2) ++ [tail]
          let falling := branches.filter stmtMayFallThrough
          let rec buildChain : List (Expr × LExpr) → LExpr → LowerM LExpr
            | [], tailBody => pure tailBody
            | (c, tb) :: more, tailBody => lowerCond ctx env c (pure tb) (buildChain more tailBody)
          if falling.isEmpty then
            let tBodies ← arms.mapM fun (_, t) => lowerStmt contEnvLen? ctx env t fun _ => pure .hlt
            let tailBody ← lowerStmt contEnvLen? ctx env tail fun _ => pure .hlt
            buildChain (arms.zip tBodies |>.map fun ((c, _), tb) => (c, tb)) tailBody
          else if falling.length == 1 then
            let lowerBranch (b : Stmt) : LowerM LExpr :=
              if stmtMayFallThrough b then
                lowerStmt contEnvLen? ctx env b fun env' =>
                  lowerPlainStmts contEnvLen? ctx env' rest k
              else lowerStmt contEnvLen? ctx env b fun _ => pure .hlt
            let tBodies ← arms.mapM fun (_, t) => lowerBranch t
            let tailBody ← lowerBranch tail
            buildChain (arms.zip tBodies |>.map fun ((c, _), tb) => (c, tb)) tailBody
          else
            let mutSet := falling.foldl
              (fun acc b => setUnion acc (stmtMutatedLocals false false b)) {}
            let mVars ← MonadExcept.ofExcept (selectJoinVars env mutSet)
            let jLbl ← freshLblId
            let jLvs ← allocJoinVars mVars
            recordGroup "if_join" s!"if_{jLbl}" jLvs
            registerJoinVars jLbl jLvs
            let mkJump := fun envBranch => do
              let args ← MonadExcept.ofExcept (snapshotArgs envBranch mVars)
              emitJoinJump jLbl (jLvs.map (·.ty)) args
            let lowerBranch (b : Stmt) : LowerM LExpr :=
              if stmtMayFallThrough b then lowerStmt contEnvLen? ctx env b mkJump
              else lowerStmt contEnvLen? ctx env b fun _ => pure .hlt
            let tBodies ← arms.mapM fun (_, t) => lowerBranch t
            let tailBody ← lowerBranch tail
            let envAfter := rebindJoinVars env mVars jLvs
            let joinBody ← lowerPlainStmts contEnvLen? ctx envAfter rest k
            let entry ← buildChain
              (arms.zip tBodies |>.map fun ((c, _), tb) => (c, tb)) tailBody
            pure (.group [(jLbl, jLvs, joinBody)] entry)
        else
          let els := els?.getD .empty
          let thnFalls := stmtMayFallThrough thn
          let elsFalls := stmtMayFallThrough els
          if !thnFalls && !elsFalls then
            let tBody ← lowerStmt contEnvLen? ctx env thn fun _ => pure .hlt
            let eBody ← lowerStmt contEnvLen? ctx env els fun _ => pure .hlt
            lowerCond ctx env cond (pure tBody) (pure eBody)
          else if thnFalls && !elsFalls then
            let eBody ← lowerStmt contEnvLen? ctx env els fun _ => pure .hlt
            let tBody ← lowerStmt contEnvLen? ctx env thn fun env' =>
              lowerPlainStmts contEnvLen? ctx env' rest k
            lowerCond ctx env cond (pure tBody) (pure eBody)
          else if !thnFalls && elsFalls then
            let tBody ← lowerStmt contEnvLen? ctx env thn fun _ => pure .hlt
            let eBody ← lowerStmt contEnvLen? ctx env els fun env' =>
              lowerPlainStmts contEnvLen? ctx env' rest k
            lowerCond ctx env cond (pure tBody) (pure eBody)
          else
            let mutSet :=
              setUnion (stmtMutatedLocals false false thn) (stmtMutatedLocals false false els)
            let mVars ← MonadExcept.ofExcept (selectJoinVars env mutSet)
            let jLbl ← freshLblId
            let jLvs ← allocJoinVars mVars
            recordGroup "if_join" s!"if_{jLbl}" jLvs
            registerJoinVars jLbl jLvs
            let mkJump := fun envBranch => do
              let args ← MonadExcept.ofExcept (snapshotArgs envBranch mVars)
              emitJoinJump jLbl (jLvs.map (·.ty)) args
            let tBody ← lowerStmt contEnvLen? ctx env thn mkJump
            let eBody ← lowerStmt contEnvLen? ctx env els mkJump
            let envAfter := rebindJoinVars env mVars jLvs
            let joinBody ← lowerPlainStmts contEnvLen? ctx envAfter rest k
            let entry ← lowerCond ctx env cond (pure tBody) (pure eBody)
            pure (.group [(jLbl, jLvs, joinBody)] entry)
      | .whileStmt cond body =>
        lowerLoop contEnvLen? ctx env none (some cond) none body false rest k
      | .doWhileStmt body cond =>
        lowerLoop contEnvLen? ctx env none (some cond) none body true rest k
      | .forStmt init? cond? step? body =>
        match init? with
        | some initS =>
          let initStmts := match initS with | .block ss => ss | s => [s]
          let loopTail := [Stmt.forStmt none cond? step? body]
          let rec checkInitMem : List Stmt → LowerM Bool
            | [] => pure false
            | .decl dty dnm _ :: more => do
              let rty ← MonadExcept.ofExcept (resolveType ctx.layout dty)
              let is16B ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rty)
              let fm ← if is16B then pure false
                else MonadExcept.ofExcept (isMemOnlyLocalType ctx.layout rty)
              if fm || stmtsTakeAddrForType rty dnm (more ++ loopTail) then
                pure true
              else checkInitMem more
            | _ :: more => checkInitMem more
          if ← checkInitMem initStmts then
            lowerPlainStmts contEnvLen? ctx env (.block (initStmts ++ loopTail) :: rest) k
          else
            lowerStmtList contEnvLen? ctx env initStmts fun env' =>
              lowerLoop contEnvLen? ctx env' (some env) cond? step? body false rest k
        | none => lowerLoop contEnvLen? ctx env none cond? step? body false rest k
      | .decl ty nm init =>
        let rty ← MonadExcept.ofExcept (resolveType ctx.layout ty)
        let is16B ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rty)
        let forceMem ← if is16B then pure false
          else MonadExcept.ofExcept (isMemOnlyLocalType ctx.layout rty)
        if forceMem || stmtsTakeAddrForType rty nm rest then
          lowerMemOnlyDecl contEnvLen? ctx env rty nm init rest k
        else
          lowerStmt contEnvLen? ctx env s fun env' => lowerPlainStmts contEnvLen? ctx env' rest k
      | _ =>
        if stmtMayFallThrough s then
          lowerStmt contEnvLen? ctx env s fun env' => lowerPlainStmts contEnvLen? ctx env' rest k
        else
          lowerStmt contEnvLen? ctx env s fun _ => pure .hlt

  private partial def lowerMemOnlyDecl (contEnvLen? : Option Nat) (ctx : LowerCtx)
      (env : LocalEnv) (rty : C0Type) (nm : String) (init : InitVal) (rest : List Stmt)
      (kBlock : LocalEnv → LowerM LExpr) : LowerM LExpr := do
    let runWithInit (emitInit : LArg → Nat → LowerM LExpr → LowerM LExpr) : LowerM LExpr := do
      let (sz, al) ← MonadExcept.ofExcept (typeSizeAlign ctx.layout rty)
      if sz == 0 then
        throw s!"zero-sized stack allocation for '{nm}' is not supported"
      if !checkStackAllocOk sz al then
        throw s!"invalid stack allocation for '{nm}' (size={sz}, align={al})"
      let did ← freshDeclId
      let ptrLv ← freshLVar s!"{nm}_ptr" i64
      modify fun s => { s with memPtrInfo := s.memPtrInfo.insert ptrLv.id (.stack did, some 0) }
      let doneLbl ← freshLblId
      let ptrArg : LArg := .var ptrLv.id i64
      let envInner : LocalEnv := env ++ [{ declId := did, name := nm, val := .mem rty ptrArg }]
      let restBlk := Stmt.block rest
      let falls := stmtBlockFallThrough rest
      let brkTgt? := if stmtHasBreak restBlk then ctx.breakTarget else none
      let contTgt? := if stmtHasContinue restBlk then ctx.contTarget else none
      let activeGotos := ctx.gotoTargets.toList.filter fun (lbl, _) => stmtHasGoto lbl restBlk
      let retCont? := if countReturns rest > 0 then ctx.retCont else none
      -- Fast Case 1: block does not fall through and only returns (top-level or inline ret)
      if !falls && brkTgt?.isNone && contTgt?.isNone && activeGotos.isEmpty then
        let rRet ← MonadExcept.ofExcept (resolveType ctx.layout ctx.retTy)
        let retC0Tys ← MonadExcept.ofExcept (expandRetC0Tys ctx.layout rRet)
        let rsTys ← MonadExcept.ofExcept (lowerRetTys ctx.layout rRet)
        let rsLvs ← rsTys.mapM (freshLVar "sa_ret")
        registerJoinVars doneLbl rsLvs
        let ctxBody : LowerCtx := {
          ctx with
          retCont := some fun vals => emitJoinJump doneLbl rsTys (vals.map (·.2))
        }
        let body ← emitInit ptrArg sz
          (lowerPlainStmts contEnvLen? ctxBody envInner rest fun _ => pure .hlt)
        let kOut ← match retCont? with
          | some rk =>
            let outs := (retC0Tys.zip rsLvs).map fun (ct, lv) => (ct, LArg.var lv.id lv.ty)
            rk outs
          | none =>
            pure (.ret rsTys (rsLvs.map fun lv => .var lv.id lv.ty))
        return .stackalloc sz al ptrLv doneLbl rsLvs body kOut
      -- Fast Case 2: normal fallthrough only (no outer break/continue/goto/inline-ret)
      if falls && brkTgt?.isNone && contTgt?.isNone && activeGotos.isEmpty && retCont?.isNone then
        let mutSet := stmtMutatedLocals false false restBlk
        let fallVars ← MonadExcept.ofExcept (selectJoinVars env mutSet)
        let outLvs ← allocJoinVars fallVars
        registerJoinVars doneLbl outLvs
        let body ← emitInit ptrArg sz
          (lowerPlainStmts contEnvLen? ctx envInner rest fun envEnd => do
            let args ← MonadExcept.ofExcept (snapshotArgs envEnd fallVars)
            emitJoinJump doneLbl (outLvs.map (·.ty)) args)
        let envAfter := rebindJoinVars env fallVars outLvs
        let kOut ← kBlock envAfter
        return .stackalloc sz al ptrLv doneLbl outLvs body kOut
      -- General Case 3: multiple / outer-label exits routed cleanly through `doneLbl`
      let fallVars ←
        if falls then
          MonadExcept.ofExcept (selectJoinVars env (stmtMutatedLocals false false restBlk))
        else pure []
      let mut neededIds : Std.HashSet Nat := {}
      for (id, _, _, _) in fallVars do neededIds := neededIds.insert id
      if let some bt := brkTgt? then
        for (id, _, _, _) in bt.vars do neededIds := neededIds.insert id
      if let some ct := contTgt? then
        for (id, _, _, _) in ct.vars do neededIds := neededIds.insert id
      for (_, gt) in activeGotos do
        for (id, _, _, _) in gt.vars do neededIds := neededIds.insert id
      let mut unionVars : List (Nat × String × C0Type × Ty) := []
      for e in env do
        if neededIds.contains e.declId then
          match e.val with
          | .scalar c0t a =>
            unionVars := unionVars ++ [(e.declId, e.name, c0t, a.ty)]
          | .pair16 c0t _ _ =>
            unionVars := unionVars ++ [
              (e.declId, s!"{e.name}__p16_lo", c0t, i64),
              (e.declId, s!"{e.name}__p16_hi", c0t, i64)]
          | _ => pure ()
      let rRet ← MonadExcept.ofExcept (resolveType ctx.layout ctx.retTy)
      let retC0Tys ← MonadExcept.ofExcept (expandRetC0Tys ctx.layout rRet)
      let rsTys ←
        if retCont?.isSome then MonadExcept.ofExcept (lowerRetTys ctx.layout rRet)
        else pure []
      let tagLv ← freshLVar "sa_tag" i32
      let unionLvs ← allocJoinVars unionVars
      let retLvs ← rsTys.mapM (freshLVar "sa_iret")
      let allOuts := tagLv :: (unionLvs ++ retLvs)
      let allTys := allOuts.map (·.ty)
      registerJoinVars doneLbl allOuts
      let zeroRetArgs := rsTys.map zeroImmForTy
      let mkExitJump (tag : Nat) (envCur : LocalEnv) (retArgs : List LArg := zeroRetArgs) :
          LowerM LExpr := do
        let uArgs ← MonadExcept.ofExcept (snapshotArgs envCur unionVars)
        emitJoinJump doneLbl allTys (.imm i32 (BitVec.ofNat 32 tag) :: (uArgs ++ retArgs))
      let brkProxy? := brkTgt?.map fun bt =>
        { bt with overrideJump := some fun envCur => mkExitJump 1 envCur }
      let contProxy? := contTgt?.map fun ct =>
        { ct with overrideJump := some fun envCur => mkExitJump 2 envCur }
      let mut gotoProxies := ctx.gotoTargets
      for ((lbl, gt), gIdx) in activeGotos.zipIdx do
        gotoProxies := gotoProxies.insert lbl
          { gt with overrideJump := some fun envCur => mkExitJump (3 + gIdx) envCur }
      let retProxy? := match retCont? with
        | some _ =>
          some fun (vals : List (C0Type × LArg)) => mkExitJump 1000 env (vals.map (·.2))
        | none => ctx.retCont
      let ctxInner : LowerCtx := {
        ctx with
        breakTarget := if brkTgt?.isSome then brkProxy? else ctx.breakTarget
        contTarget := if contTgt?.isSome then contProxy? else ctx.contTarget
        gotoTargets := gotoProxies
        retCont := retProxy?
      }
      let body ← emitInit ptrArg sz
        (lowerPlainStmts contEnvLen? ctxInner envInner rest fun envEnd =>
          if falls then mkExitJump 0 envEnd else pure .hlt)
      let envRebound := rebindJoinVars env unionVars unionLvs
      let mut arms : List (Nat × LExpr) := []
      if falls then
        arms := arms ++ [(0, ← kBlock envRebound)]
      if let some bt := brkTgt? then
        arms := arms ++ [(1, ← emitJumpTarget envRebound bt)]
      if let some ct := contTgt? then
        arms := arms ++ [(2, ← emitJumpTarget envRebound ct)]
      for ((_, gt), gIdx) in activeGotos.zipIdx do
        arms := arms ++ [(3 + gIdx, ← emitJumpTarget envRebound gt)]
      if let some rk := retCont? then
        let outs := (retC0Tys.zip retLvs).map fun (ct, lv) => (ct, LArg.var lv.id lv.ty)
        arms := arms ++ [(1000, ← rk outs)]
      let rec buildExitDispatch : List (Nat × LExpr) → LowerM LExpr
        | [] => pure .hlt
        | [(_, onlyE)] => pure onlyE
        | (tag, armE) :: more => do
          let restE ← buildExitDispatch more
          emitOp1 .bool [i32, i32] (.cmp .eq i32)
            [.var tagLv.id i32, .imm i32 (BitVec.ofNat 32 tag)] "sa_eq" fun eqB =>
            pure (.jnz eqB armE restE)
      let kOut ← buildExitDispatch arms
      pure (.stackalloc sz al ptrLv doneLbl allOuts body kOut)
    match init with
    | .zeroInit => runWithInit emitZeroMem
    | .expr initE =>
      if ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rty) then
        lowerPair16Expr ctx env initE fun _ lo hi =>
          runWithInit fun ptrArg _ kNext => do
            if isRoLArg (← get) lo then markMemRangeRo ptrArg 8
            recordSlotPtrStore ptrArg lo
            emitStore i64 lo ptrArg (addOffset ptrArg 8 fun p8 => do
              if isRoLArg (← get) hi then markMemRangeRo p8 8
              recordSlotPtrStore p8 hi
              emitStore i64 hi p8 kNext)
      else if (lowerScalarTy ctx.layout rty).isOk then
        lowerExpr ctx env initE fun ety initArg =>
          runWithInit fun ptrArg _ kNext =>
            storeMemScalar ctx.layout rty ety ptrArg initArg kNext
              (isNullConst := isNullPtrConst initE)
      else
        throw s!"stack-allocated aggregate/array '{nm}' requires '= \{0}' initializer in C0"

  private partial def lowerLoop (outerContLen? : Option Nat) (ctx : LowerCtx) (env : LocalEnv)
      (outerEnvBeforeInit? : Option LocalEnv)
      (cond? : Option Expr) (step? : Option Stmt) (body : Stmt) (isDoWhile : Bool)
      (rest : List Stmt) (k : LocalEnv → LowerM LExpr) : LowerM LExpr := do
    let hasBrk := stmtHasBreak body
    let bodyMutBack := stmtMutatedLocalsBackEdge false body
    let stepMutBack := step?.map (stmtMutatedLocalsBackEdge false) |>.getD {}
    let lVars ← MonadExcept.ofExcept (selectJoinVars env (setUnion bodyMutBack stepMutBack))
    let lpLbl ← freshLblId
    let lpLvs ← allocJoinVars lVars
    recordGroup "loop" s!"lp_{lpLbl}" lpLvs
    registerJoinVars lpLbl lpLvs
    let lpTarget : JumpTarget := { lblId := lpLbl, vars := lVars }
    let envLoop := rebindJoinVars env lVars lpLvs
    let bodyContLen? : Option Nat := some envLoop.length
    let initArgs ← MonadExcept.ofExcept (snapshotArgs env lVars)
    let _ ← emitJoinJump lpLbl (lpLvs.map (·.ty)) initArgs
    let reconcile (envExit : LocalEnv) : LocalEnv :=
      match outerEnvBeforeInit? with
      | none => envExit
      | some orig => envExit.take orig.length
    let jumpLp := fun envCur => do
      let args ← MonadExcept.ofExcept (snapshotArgs envCur lVars)
      emitJoinJump lpLbl (lpLvs.map (·.ty)) args
    let mkDoWhileBody (ctxB : LowerCtx) (exitJump : LocalEnv → LowerM LExpr) : LowerM LExpr := do
      if stmtHasContinue body then
        let contVars ← MonadExcept.ofExcept (selectJoinVars env
          (stmtMutatedLocals false false body))
        let contLbl ← freshLblId
        let contLvs ← allocJoinVars contVars
        recordGroup "do_cont" s!"dc_{contLbl}" contLvs
        registerJoinVars contLbl contLvs
        let contTgt : JumpTarget := { lblId := contLbl, vars := contVars }
        let jumpCont := fun envCur => do
          let args ← MonadExcept.ofExcept (snapshotArgs envCur contVars)
          emitJoinJump contLbl (contLvs.map (·.ty)) args
        let doBody ← lowerStmt bodyContLen? { ctxB with contTarget := some contTgt }
          envLoop body jumpCont
        let envCont := rebindJoinVars env contVars contLvs
        let contCond ← lowerCond ctx envCont (cond?.getD (.boolLit true))
          (jumpLp envCont) (exitJump envCont)
        pure (.group [(contLbl, contLvs, contCond)] doBody)
      else
        lowerStmt bodyContLen? ctxB envLoop body fun envAfterBody =>
          lowerCond ctx envAfterBody (cond?.getD (.boolLit true))
            (jumpLp envAfterBody) (exitJump envAfterBody)

    if hasBrk then
      let mutAny := setUnion (stmtMutatedLocals false false body) stepMutBack
      let brkEnvBase := reconcile env
      let brkVars ← MonadExcept.ofExcept (selectJoinVars brkEnvBase mutAny)
      let brkLbl ← freshLblId
      let brkLvs ← allocJoinVars brkVars
      recordGroup "loop_break" s!"brk_{brkLbl}" brkLvs
      registerJoinVars brkLbl brkLvs
      let brkTarget : JumpTarget := { lblId := brkLbl, vars := brkVars }
      let jumpBrk := fun envCur => do
        let args ← MonadExcept.ofExcept (snapshotArgs envCur brkVars)
        emitJoinJump brkLbl (brkLvs.map (·.ty)) args
      let ctxBody : LowerCtx := { ctx with
        breakTarget := some brkTarget
        contTarget := some lpTarget
        contInlineStep := if isDoWhile then none else step? }
      let lpBody ←
        if isDoWhile then
          mkDoWhileBody ctxBody jumpBrk
        else
          let bodyPlusStep ← lowerStmt bodyContLen? ctxBody envLoop body fun envAfterBody =>
            match step? with
            | some st => lowerStmt none { ctxBody with contInlineStep := none }
                envAfterBody st jumpLp
            | none => jumpLp envAfterBody
          match cond? with
          | some c => lowerCond ctx envLoop c (pure bodyPlusStep) (jumpBrk envLoop)
          | none => pure bodyPlusStep
      let envAfter := rebindJoinVars brkEnvBase brkVars brkLvs
      let afterBody ← lowerPlainStmts outerContLen? ctx envAfter rest k
      let innerGroup :=
        LExpr.group [(lpLbl, lpLvs, lpBody)] (.jump lpLbl (lpLvs.map (·.ty)) initArgs)
      pure (.group [(brkLbl, brkLvs, afterBody)] innerGroup)
    else
      let ctxBody : LowerCtx := { ctx with
        breakTarget := none
        contTarget := some lpTarget
        contInlineStep := if isDoWhile then none else step? }
      let infLoop := match cond? with
        | none => true
        | some (.boolLit true) => true
        | some (.intLit v _ _) => v != 0
        | _ => false
      let exitCont :=
        if infLoop then fun _ => pure .hlt
        else fun envExit => lowerPlainStmts outerContLen? ctx (reconcile envExit) rest k
      let lpBody ←
        if isDoWhile then
          mkDoWhileBody ctxBody exitCont
        else
          let bodyPlusStep ← lowerStmt bodyContLen? ctxBody envLoop body fun envAfterBody =>
            match step? with
            | some st => lowerStmt none { ctxBody with contInlineStep := none }
                envAfterBody st jumpLp
            | none => jumpLp envAfterBody
          match cond? with
          | some c => lowerCond ctx envLoop c (pure bodyPlusStep) (exitCont envLoop)
          | none => pure bodyPlusStep
      pure (.group [(lpLbl, lpLvs, lpBody)] (.jump lpLbl (lpLvs.map (·.ty)) initArgs))

  private partial def lowerStmt (contEnvLen? : Option Nat) (ctx : LowerCtx) (env : LocalEnv)
      (s : Stmt) (k : LocalEnv → LowerM LExpr) : LowerM LExpr := do
    match s with
    | .empty => k env
    | .block ss =>
      lowerStmtList contEnvLen? ctx env ss fun envAfter =>
        k (envAfter.take env.length)
    | .decl ty nm init =>
      let rty ← MonadExcept.ofExcept (resolveType ctx.layout ty)
      if ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rty) then
        let did ← freshDeclId
        match init with
        | .zeroInit =>
          k (env ++ [{ declId := did, name := nm,
                       val := .pair16 rty (.imm i64 0#64) (.imm i64 0#64) }])
        | .expr e =>
          lowerPair16Expr ctx env e fun _ lo hi =>
            k (env ++ [{ declId := did, name := nm, val := .pair16 rty lo hi }])
      else if ← MonadExcept.ofExcept (isMemOnlyLocalType ctx.layout rty) then
        lowerMemOnlyDecl contEnvLen? ctx env rty nm init [] k
      else
        let did ← freshDeclId
        match init with
        | .zeroInit =>
          let lt ← MonadExcept.ofExcept (lowerScalarTy ctx.layout rty)
          let imm0 := zeroImmForTy lt
          k (env ++ [{ declId := did, name := nm, val := .scalar rty imm0 }])
        | .expr e =>
          lowerExpr ctx env e fun ety a =>
            convertVal ctx.layout ety rty a (isNullConst := isNullPtrConst e) fun ca => do
              propagateRo a ca
              if isRoLArg (← get) ca then
                modify fun s => { s with roDeclIds := s.roDeclIds.insert did }
              k (env ++ [{ declId := did, name := nm, val := .scalar rty ca }])
    | .assign lv op? rhs => lowerLValWrite ctx env lv op? rhs k
    | .incDec lv isInc =>
      lowerLValWrite ctx env lv (some (if isInc then .add else .sub)) (.intLit 1 .none) k
    | .callStmt lhs fn args =>
      let disp := (parseCallTableCallee? fn).getD fn
      lowerCallExpr ctx env fn args (bindCallStmtOuts ctx env disp lhs k)
    | .callIndStmt lhs callee args =>
      lowerIndOrTableCall ctx env callee args (bindCallStmtOuts ctx env "<indirect>" lhs k)
    | .breakStmt =>
      match ctx.breakTarget with
      | some tgt => emitJumpTarget env tgt
      | none => throw "`break` outside loop or switch"
    | .continueStmt =>
      match ctx.contTarget with
      | some tgt =>
        let envStep := match contEnvLen? with
          | some n => env.take n
          | none => env
        let envTail := match contEnvLen? with
          | some n => env.drop n
          | none => []
        match ctx.contInlineStep with
        | some step =>
          lowerStmt none { ctx with contInlineStep := none } envStep step fun env' =>
            emitJumpTarget (env' ++ envTail) tgt
        | none =>
          emitJumpTarget (envStep ++ envTail) tgt
      | none => throw "`continue` outside loop"
    | .gotoStmt lbl =>
      match ctx.gotoTargets.get? lbl with
      | some tgt => emitJumpTarget env tgt
      | none => throw s!"goto target '{lbl}' is not a forward label in an enclosing block"
    | .labelStmt _ inner => lowerStmt contEnvLen? ctx env inner k
    | .retStmt es =>
      let retC0Tys : List C0Type := match ctx.retTy with
        | .void => [] | .tuple ts => ts | t => [t]
      evalAndPassRets ctx env retC0Tys es fun acc => do
        let st ← get
        let rec mergeOr : List Bool → List Bool → List Bool
          | [], ys => ys
          | xs, [] => xs
          | x :: xs, y :: ys => (x || y) :: mergeOr xs ys
        let retFlags := acc.map fun (_, a) => isRoLArg st a
        let allRo := !retFlags.isEmpty && retFlags.all id
        modify fun s =>
          { s with
            returnsRo := s.returnsRo || allRo
            returnsRoWords := mergeOr s.returnsRoWords retFlags }
        match ctx.retCont with
        | some rk => rk acc
        | none =>
          let rsTys ← MonadExcept.ofExcept (lowerRetTys ctx.layout ctx.retTy)
          pure (.ret rsTys (acc.map (·.2)))
    | .assumeStmt cond =>
      let body ← k env
      lowerCond ctx env cond (pure body) (pure .hlt)
    | .checkStmt cond line =>
      let body ← k env
      lowerCond ctx env cond (pure body)
        (pure (.exit "c0_abort" [i32] [.imm i32 (BitVec.ofInt 32 line)]))
    | .assertStmt cond line =>
      if ctx.assertAsCheck then
        let body ← k env
        lowerCond ctx env cond (pure body)
          (pure (.exit "c0_abort" [i32] [.imm i32 (BitVec.ofInt 32 line)]))
      else k env
    | .staticAssertStmt cond msg =>
      let varTy? := fun nm =>
        match lookupEnv? env nm with
        | some { val := .scalar t _, .. } | some { val := .mem t _, .. }
        | some { val := .pair16 t _ _, .. } => some t
        | _ =>
          match ctx.constTables.get? nm with
          | some t => some (C0Type.array t.elemTy (some t.vals.length))
          | none => ctx.constStructs.get? nm |>.map (·.ty)
      let cond' ← MonadExcept.ofExcept (resolveExprCasts ctx.layout cond)
      let res ← MonadExcept.ofExcept (evalConstIntExprWithVars ctx.layout ctx.enums varTy? cond')
      if res == 0 then
        throw s!"static assertion failed: \"{msg}\""
      k env
    | .switchStmt scrut arms =>
      lowerSwitchWith lowerExpr (lowerStmtList contEnvLen?) ctx env scrut arms k
    | .ifStmt _ _ _ | .whileStmt _ _ | .doWhileStmt _ _ | .forStmt _ _ _ _ =>
      lowerPlainStmts contEnvLen? ctx env [s] k

  private partial def bindCallStmtOuts (ctx : LowerCtx) (env : LocalEnv) (disp : String)
      (lhs : List CallTarget) (k : LocalEnv → LowerM LExpr)
      (outs : List (C0Type × LArg)) : LowerM LExpr := do
    if lhs.isEmpty then k env
    else
      let mut seenDecls : Std.HashSet String := {}
      for tgt in lhs do
        if let .decl _ nm := tgt then
          if seenDecls.contains nm then
            throw s!"duplicate declaration '{nm}' in multi-return binding"
          seenDecls := seenDecls.insert nm
      let rec bindAll (tgts : List CallTarget) (remOuts : List (C0Type × LArg))
          (eCur : LocalEnv) : LowerM LExpr := do
        match tgts, remOuts with
        | [], [] => k eCur
        | tgt :: moreTgts, (rty, ra) :: restOuts =>
          let rIs16B ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout rty)
          match tgt with
          | .discard =>
            if rIs16B then
              match restOuts with
              | _ :: rest2 => bindAll moreTgts rest2 eCur
              | [] => throw s!"call to '{disp}' returned truncated 16-byte struct"
            else
              bindAll moreTgts restOuts eCur
          | .decl ty nm =>
            let c0ty ← MonadExcept.ofExcept (resolveType ctx.layout ty)
            let tIs16B ← MonadExcept.ofExcept (isTwoRegStruct16B ctx.layout c0ty)
            if tIs16B || rIs16B then
              unless tIs16B && rIs16B do
                throw s!"incompatible 16-byte struct binding for '{nm}'"
              match restOuts with
              | (_, hi) :: rest2 =>
                let did ← freshDeclId
                bindAll moreTgts rest2
                  (eCur ++ [{ declId := did, name := nm, val := .pair16 c0ty ra hi }])
              | [] => throw s!"call to '{disp}' returned truncated 16-byte struct"
            else
              let _ ← MonadExcept.ofExcept (lowerScalarTy ctx.layout c0ty)
              let did ← freshDeclId
              convertVal ctx.layout rty c0ty ra fun ca => do
                propagateRo ra ca
                if isRoLArg (← get) ca then
                  modify fun s => { s with roDeclIds := s.roDeclIds.insert did }
                bindAll moreTgts restOuts
                  (eCur ++ [{ declId := did, name := nm, val := .scalar c0ty ca }])
          | .lval lv =>
            if rIs16B then
              match restOuts with
              | (_, hi) :: rest2 =>
                lowerLValWriteWith ctx eCur lv none none none
                  (fun eNext => bindAll moreTgts rest2 eNext) (some (rty, ra, hi))
              | [] => throw s!"call to '{disp}' returned truncated 16-byte struct"
            else
              lowerLValWriteVal ctx eCur lv rty ra fun eNext =>
                bindAll moreTgts restOuts eNext
        | _, _ =>
          throw s!"call to '{disp}' returned {outs.length} value(s), assigned to {lhs.length}"
      bindAll lhs outs env

end

/-! ## Function & Translation-Unit Lowering -/

private def lowerFnDef (ctx : LowerCtx) (fd : FnDef) :
    Except String (LFn × List Bool × Bool × List Bool) := do
  checkMultiRetAbi ctx.layout fd.name (fd.params.map (·.1)) fd.retTy
  let mut env : LocalEnv := []
  let mut paramLVs : List LVar := []
  let mut st : LowerState := initRoSymMemRanges ctx {}
  let mut spillDecls : List Stmt := []
  for ((pt, nm), pIdx) in fd.params.zipIdx do
    let rpt ← resolveType ctx.layout pt
    let isAddrTaken := stmtsTakeAddrForType rpt nm fd.body
    let bindNm := if isAddrTaken then s!"{nm}__pin" else nm
    if ← isTwoRegStruct16B ctx.layout rpt then
      let lv0 : LVar := { id := st.nextVar, name := s!"{nm}__w0", ty := i64 }
      let lv1 : LVar := { id := st.nextVar + 1, name := s!"{nm}__w1", ty := i64 }
      let did := st.nextDecl
      st := { st with nextVar := st.nextVar + 2, nextDecl := did + 1 }
      paramLVs := paramLVs ++ [lv0, lv1]
      env := env ++ [{ declId := did, name := bindNm,
                       val := .pair16 rpt (.var lv0.id i64) (.var lv1.id i64) }]
    else
      let lt ← lowerScalarTy ctx.layout rpt
      let lv : LVar := { id := st.nextVar, name := nm, ty := lt }
      let did := st.nextDecl
      st := {
        st with
        nextVar := st.nextVar + 1, nextDecl := did + 1
        paramLVarToIdx := st.paramLVarToIdx.insert lv.id pIdx
        memPtrInfo := st.memPtrInfo.insert lv.id (.param pIdx, some 0)
      }
      paramLVs := paramLVs ++ [lv]
      env := env ++ [{ declId := did, name := bindNm, val := .scalar rpt (.var lv.id lt) }]
    if isAddrTaken then
      spillDecls := spillDecls ++ [Stmt.decl rpt nm (.expr (.var bindNm))]
  let bodyStmts := spillDecls ++ fd.body
  let rRet ← resolveType ctx.layout fd.retTy
  let rs ← lowerRetTys ctx.layout rRet
  let ctxFn : LowerCtx := { ctx with retTy := rRet, retCont := none }
  let (body, st') ← (lowerStmtList none ctxFn env bodyStmts fun _ =>
    if rs.isEmpty then pure (.ret [] [])
    else throw s!"non-void function '{fd.name}' reaches end without return").run st
  let shape : FnShape := {
    name := fd.name, params := paramLVs.map fun v => (v.name, v.ty), rets := rs
    groups := st'.groups
  }
  let mutFlags := (List.range fd.params.length).map (st'.mutatedParamIdxs.contains ·)
  pure ({ name := fd.name, params := paramLVs, rs, body, shape }, mutFlags,
    st'.returnsRo, st'.returnsRoWords)

private def resolveCallTables (layout : LayoutEnv) (tu : TranslationUnit)
    (fnDefs : Std.HashMap String FnDef) (externMap : Std.HashMap String FnSig)
    (enumMap : Std.HashMap String Int)
    (constTableMap : Std.HashMap String ResolvedConstTable)
    (pruneInline : Bool) (stackArgs : Bool := false) :
    Except String (List CallTable × Std.HashMap String ResolvedCallTable) := do
  let mut ctMap : Std.HashMap String ResolvedCallTable := {}
  let mut ctList : List CallTable := []
  for td in tu.callTables do
    if td.name.startsWith ".L" || td.name.startsWith callTableCalleePrefix then
      throw s!"invalid call_table name '{td.name}'"
    if ctMap.contains td.name then
      throw s!"duplicate call_table declaration '{td.name}'"
    if fnDefs.contains td.name || externMap.contains td.name then
      throw s!"call_table '{td.name}' collides with function/extern name"
    if constTableMap.contains td.name || enumMap.contains td.name then
      throw s!"call_table '{td.name}' collides with constant/enum name"
    checkMultiRetAbi layout td.name td.paramTys td.retTy
    let asTys ← td.paramTys.flatMapM (lowerParamTys layout)
    let gprCount := (asTys.filter fun | .bool | .bits _ => true | _ => false).length
    if !stackArgs && gprCount > 6 then
      throw (s!"call_table '{td.name}' requires {gprCount} GPR arguments, exceeding the " ++
        "x86-64 6-register ABI ceiling; pack excess arguments into a caller-owned " ++
        "parameter-block struct pointer")
    let bsTys ← lowerRetTys layout td.retTy
    for tgt in td.targets do
      if tgt == "c0_abort" then
        throw s!"call_table '{td.name}' cannot target exit symbol '{tgt}'"
      let (tAs, tBs) ←
        if let some fd := fnDefs.get? tgt then
          if pruneInline && fd.isStatic && fd.isInline then
            throw (s!"call_table '{td.name}' target '{tgt}' cannot be 'static inline' " ++
              "when prune_inline is enabled")
          let fAs ← fd.params.flatMapM fun (t, _) => lowerParamTys layout t
          let fBs ← lowerRetTys layout fd.retTy
          pure (fAs, fBs)
        else if let some sg := externMap.get? tgt then
          let fAs ← sg.params.flatMapM fun (t, _) => lowerParamTys layout t
          let fBs ← lowerRetTys layout sg.retTy
          pure (fAs, fBs)
        else
          throw s!"call_table '{td.name}' references undeclared function '{tgt}'"
      if tAs != asTys || tBs != bsTys then
        throw (s!"call_table '{td.name}' target '{tgt}' signature " ++
          s!"({repr tAs} -> {repr tBs}) does not match table signature " ++
          s!"({repr asTys} -> {repr bsTys})")
    let tbl : CallTable := { name := td.name, targets := td.targets }
    ctList := ctList ++ [tbl]
    ctMap := ctMap.insert td.name {
      tbl, paramTys := td.paramTys, retTy := td.retTy, asTys, bsTys
    }
  pure (ctList, ctMap)

/-- Lower all declarations in a C0 `TranslationUnit` into an `LModule`.
When `pruneInline := true`, `static inline` functions stay available for call-site inlining
but are omitted from `LModule.fns` (`*_fns`). -/
def lowerTranslationUnit (tu : TranslationUnit) (assertAsCheck : Bool := false)
    (pruneInline : Bool := false) (flattenElseIf : Bool := false)
    (balancedSwitch : Bool := true) (rodataTables : Bool := false)
    (stackArgs : Bool := false) : Except String LModule := do
  let layout ← buildLayoutEnv tu (allowRodata := rodataTables)
  let tblList ← buildConstTables layout tu (allowRodata := rodataTables)
  let mut fnDefs : Std.HashMap String FnDef := {}
  let mut allFns : List FnDef := []
  let mut externMap : Std.HashMap String FnSig := {}
  let mut externList : List Extern := []
  let mut enumMap : Std.HashMap String Int := {}
  let mut constTableMap : Std.HashMap String ResolvedConstTable := {}
  let exits : List Sym := ["c0_abort"]
  for tbl in tblList do
    if rodataTables && tbl.name.startsWith ".L" then
      throw s!"invalid rodata table name '{tbl.name}'"
    constTableMap := constTableMap.insert tbl.name tbl
  for d in tu.decls do
    match d with
    | .fnDef fd =>
      fnDefs := fnDefs.insert fd.name fd
      allFns := allFns ++ [fd]
    | .fnDecl sg =>
      if !fnDefs.contains sg.name && !externMap.contains sg.name then
        externMap := externMap.insert sg.name sg
    | .enumConsts items =>
      for (nm, v) in items do enumMap := enumMap.insert nm v
    | _ => pure ()
  for tbl in tblList do
    if fnDefs.contains tbl.name || externMap.contains tbl.name then
      throw s!"constant table '{tbl.name}' collides with function/extern name"
  let (constStructList, extraStrRodata, roAddrTaken) ←
    resolveConstStructs layout enumMap fnDefs externMap exits constTableMap rodataTables tu
  let mut constStructMap : Std.HashMap String ResolvedConstStruct := {}
  for cs in constStructList do
    if cs.name.startsWith ".L" then
      throw s!"invalid constant object name '{cs.name}'"
    if fnDefs.contains cs.name || externMap.contains cs.name then
      throw s!"constant object '{cs.name}' collides with function/extern name"
    constStructMap := constStructMap.insert cs.name cs
  let isKnownFn (nm : String) : Bool := fnDefs.contains nm || externMap.contains nm
  let mut addrTaken := roAddrTaken
  for fd in allFns do
    let fTaken := collectAddrTakenFnsInFn isKnownFn fd
    addrTaken := fTaken.fold (fun acc s => acc.insert s) addrTaken
  let fnOrder := allFns.filter fun fd =>
    !(pruneInline && fd.isStatic && fd.isInline) || addrTaken.contains fd.name
  let (callTableList, callTableMap) ←
    resolveCallTables layout tu fnDefs externMap enumMap constTableMap pruneInline stackArgs
  for (_, sg) in externMap.toList do
    if !fnDefs.contains sg.name && sg.name != "c0_abort" then
      checkMultiRetAbi layout sg.name (sg.params.map (·.1)) sg.retTy
      let as ← sg.params.flatMapM fun (t, _) => lowerParamTys layout t
      let rs ← lowerRetTys layout sg.retTy
      externList := externList ++ [{ name := sg.name, as, rs }]
  let mut roSymSet : Std.HashSet String := {}
  let mut roSymTys : Std.HashMap String C0Type := {}
  for tbl in tblList do
    roSymSet := roSymSet.insert tbl.name
    roSymTys := roSymTys.insert tbl.name (.array tbl.elemTy tbl.vals.length)
  for cs in constStructList do
    roSymSet := roSymSet.insert cs.name
    roSymTys := roSymTys.insert cs.name cs.ty
  let roSummary ← checkRoWritesInUnit layout allFns roSymSet roSymTys addrTaken callTableMap
  let mut ctx : LowerCtx := {
    layout, fns := fnDefs, externs := externMap, enums := enumMap
    constTables := constTableMap, constStructs := constStructMap, rodataTables
    callTables := callTableMap, exits
    fnMutatedParams := roSummary.fnMutatedParams, roRetFns := roSummary.roRetFns
    addrTaken, roSummary
    assertAsCheck, flattenElseIf, balancedSwitch
  }
  let mut lfnsRev : List LFn := []
  for fd in fnOrder do
    let (lfn, mutFlags, retRo, retWords) ← lowerFnDef ctx fd
    lfnsRev := lfn :: lfnsRev
    let mergedMut :=
      match ctx.fnMutatedParams.get? fd.name with
      | some prev => (prev.zip mutFlags).map fun (a, b) => a || b
      | none => mutFlags
    ctx := {
      ctx with
      fnMutatedParams := ctx.fnMutatedParams.insert fd.name mergedMut
      roRetFns := if retRo then ctx.roRetFns.insert fd.name else ctx.roRetFns
      roRetWords := if retWords.any id then ctx.roRetWords.insert fd.name retWords
        else ctx.roRetWords
    }
  let lfns := lfnsRev.reverse
  let rodataList : List RodataDef :=
    (if rodataTables then tblList.map (·.toRodataDef) else []) ++
    extraStrRodata ++ constStructList.map (·.rodata)
  pure { fns := lfns, externs := externList, exits,
         callTables := callTableList, rodata := rodataList }

end LeanQbe.T.Frontend.C0
