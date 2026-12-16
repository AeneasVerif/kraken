module
import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Sym.Simp
public meta import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperRoTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTacticsCore

/-!
# `framecalc` hybrid C0 stepper tactic engine (`C0StepperTactics`)
Internal `meta` implementation of `fstep`, `fsteps`, `fsteps_nogrp`, `ftactic =>`, `fcall`,
and `fcall!`, imported via `meta import` by `LeanQbe.T.Logic.FrameCalc.C0Stepper` so compiled
`meta` IR (`Lean.IR.declMapExt`) stays out of `C0Stepper.olean`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

-- Compact pure `Expr` / `Meta` / error helpers (avoid `mkAppM` & `throwError` bloat)
@[noinline] private def argAt (e : Expr) (i : Nat) : Expr := e.getArg! i
@[noinline] private def bwNm (s : String) : Name :=
  Name.str (Name.str (Name.str `LeanQbe "T") "BytesWord") s
@[noinline] private def headNm (s : String) : Name := Name.str (Name.str `FC "Head") s
@[noinline] private def instM (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  modifyGet fun s => let (r, mctx) := Lean.instantiateMVarsCore s.mctx e; (r, { s with mctx })
@[noinline] private def assignM (m : MVarId) (v : Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx m v }
@[noinline] private def isAssignedM (m : MVarId) : MetaM Bool := do
  return ((← getMCtx).getExprAssignmentCore? m).isSome
@[noinline] private def isDefEqRed (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth (withReducible (isDefEq a b))
@[noinline] private def isDefEqDef (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withNewMCtxDepth (withDefault (isDefEq a b))
@[noinline] private def failMsg {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) msg)
@[noinline] private def failStr {α : Type} (s : String) : MetaM α :=
  failMsg (MessageData.ofFormat s)
@[noinline] private def failExpr {α : Type} (pfx : String) (e : Expr) (sfx : String := "") :
    MetaM α :=
  let m := MessageData.ofFormat pfx ++ MessageData.ofExpr e
  failMsg (if sfx.isEmpty then m else m ++ MessageData.ofFormat sfx)
@[noinline] private def mkNatBin (op hInst inst : Name) (a b : Expr) : Expr :=
  let n := mkConst ``Nat
  mkApp6 (mkConst op [.zero, .zero, .zero]) n n n
    (mkApp2 (mkConst hInst [.zero]) n (mkConst inst)) a b
@[noinline] private def mkNatAdd (a b : Expr) : Expr :=
  mkNatBin ``HAdd.hAdd ``instHAdd ``instAddNat a b
@[noinline] private def mkNatSub (a b : Expr) : Expr :=
  mkNatBin ``HSub.hSub ``instHSub ``instSubNat a b
@[noinline] private def mkNatMul (a b : Expr) : Expr :=
  mkNatBin ``HMul.hMul ``instHMul ``instMulNat a b
@[noinline] private def mkNatMod (a b : Expr) : Expr :=
  mkNatBin ``HMod.hMod ``instHMod ``Nat.instMod a b
@[noinline] private def mkNatPow (a b : Expr) : Expr :=
  let n := mkConst ``Nat
  let inst := mkApp3 (mkConst ``instHPow [.zero, .zero]) n n
    (mkApp2 (mkConst ``instPowNat [.zero]) n (mkConst ``instNatPowNat))
  mkApp6 (mkConst ``HPow.hPow [.zero, .zero, .zero]) n n n inst a b
@[noinline] private def mkNatRel (op inst : Name) (a b : Expr) : Expr :=
  mkApp4 (mkConst op [.zero]) (mkConst ``Nat) (mkConst inst) a b
@[noinline] private def mkNatLe (a b : Expr) : Expr := mkNatRel ``LE.le ``instLENat a b
@[noinline] private def mkNatLt (a b : Expr) : Expr := mkNatRel ``LT.lt ``instLTNat a b
@[noinline] private def mkNatEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) a b
@[noinline] private def mkBoolEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) a b
@[noinline] private def mkListU8Eq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) a b
@[noinline] private def mkPropHint (pf ty : Expr) : Expr := mkApp2 (mkConst ``id [.zero]) ty pf
@[noinline] private def mkNatRefl (a : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) a
@[noinline] private def mkEqMp (lhs rhs hEq pf : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.mp [.zero]) lhs rhs hEq pf
@[noinline] private def mkStoreInt (m addr nLit vInt : Expr) : Expr :=
  mkApp5 (mkConst ``Mem.storeInt) (mkNatLit 64) m addr nLit vInt
@[noinline] private def mkWpApp (ro? : Option (Expr × Option Expr)) (Γ rs Q X e m : Expr) :
    Expr :=
  match ro? with
  | none => mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X e m
  | some (ro, none) => mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, e, m]
  | some (ro, some Ψ) => mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, e, m]

-- 1-arg `BaseIO` monad compression for `MetaM` (`MFast`) and `GrindContextM` (`GFast`).
private abbrev MEnv :=
  Meta.Context × IO.Ref Meta.State × Core.Context × IO.Ref Core.State × IO.Ref (Option Exception)
private abbrev MFast := ReaderT MEnv BaseIO
@[inline] private def mCtx (e : MEnv) := e.1
@[inline] private def mSt (e : MEnv) := e.2.1
@[inline] private def mCCtx (e : MEnv) := e.2.2.1
@[inline] private def mCSt (e : MEnv) := e.2.2.2.1
@[inline] private def mErr (e : MEnv) := e.2.2.2.2
@[noinline, nospecialize] private def runMFast {α : Type} (k : MFast α) : MetaM α :=
  fun mc ms cc cs => do
    let errRef ← IO.mkRef (none : Option Exception)
    let r ← k (mc, ms, cc, cs, errRef)
    if let some ex ← errRef.get then throw ex
    return r
@[noinline, nospecialize] private def liftMF {α : Type} [Inhabited α] (act : MetaM α) :
    MFast α := fun e => do
  if (← (mErr e).get).isSome then return default
  match ← (act (mCtx e) (mSt e) (mCCtx e) (mCSt e)).toBaseIO with
  | .ok a => return a
  | .error ex => (mErr e).set (some ex); return default
@[noinline] private def failMF {α : Type} [Inhabited α] (msg : MessageData) : MFast α := fun e => do
  if (← (mErr e).get).isNone then (mErr e).set (some (.error (mCCtx e).ref msg))
  return default
@[noinline] private def instMF (x : Expr) : MFast Expr := fun e => do
  if !x.hasMVar then return x
  let ms ← (mSt e).get
  let (r, mctx) := Lean.instantiateMVarsCore ms.mctx x
  (mSt e).set { ms with mctx }; return r
@[noinline] private def assignMF (id : MVarId) (val : Expr) : MFast Unit := fun e => do
  if (← (mErr e).get).isSome then return ()
  let ms ← (mSt e).get
  (mSt e).set { ms with mctx := Lean.assignExp ms.mctx id val }
@[noinline] private def isAssignedMF (id : MVarId) : MFast Bool := fun e => do
  return ((← (mSt e).get).mctx.getExprAssignmentCore? id).isSome
@[noinline] private def inferTypeMF (x : Expr) : MFast Expr := liftMF (inferType x)
@[noinline] private def isDefEqRedMF (a b : Expr) : MFast Bool := liftMF (isDefEqRed a b)
@[noinline] private def isDefEqDefMF (a b : Expr) : MFast Bool := liftMF (isDefEqDef a b)
@[noinline] private def isPropMF (x : Expr) : MFast Bool := liftMF (isProp x)
private abbrev GEnv :=
  IO.Ref FC.FrameState × Elab.Tactic.Grind.Context × IO.Ref Elab.Tactic.Grind.State ×
  Elab.Term.Context × IO.Ref Elab.Term.State × Meta.Context × IO.Ref Meta.State ×
  Core.Context × IO.Ref Core.State × IO.Ref (Option Exception)
private abbrev GFast := ReaderT GEnv BaseIO
@[noinline, nospecialize] private def runGFast {α : Type} (k : GFast α) : FC.GrindContextM α :=
  fun fsRef gCtx gSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let r ← k (fsRef, gCtx, gSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef)
    if let some ex ← errRef.get then throw ex
    return r
@[noinline, nospecialize] private def liftG {α : Type} [Inhabited α]
    (act : FC.GrindContextM α) : GFast α := fun e => do
  if (← e.2.2.2.2.2.2.2.2.2.get).isSome then return default
  match ← (act e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1
      e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1).toBaseIO with
  | .ok a => return a
  | .error ex => e.2.2.2.2.2.2.2.2.2.set (some ex); return default
@[noinline, nospecialize] private def withCtxG {α : Type} [Inhabited α]
    (act : FC.GrindContextM α) : GFast α := liftG (FC.withCtx act)
@[noinline] private def failG {α : Type} [Inhabited α] (msg : MessageData) : GFast α := fun e => do
  if (← e.2.2.2.2.2.2.2.2.2.get).isNone then
    e.2.2.2.2.2.2.2.2.2.set (some (.error e.2.2.2.2.2.2.2.1.ref msg))
  return default

/-- The value of an argument: `Arg.var x` / `Arg.imm v` with tuple projections reduced. -/
private def argVal (a : Expr) : Sym.SymM Expr := do
  let v ← if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
    pure a.appArg!
  else withDefault do
    let v ← withReducible (whnf (← mkAppM ``LeanQbe.T.Arg.val #[a]))
    match ← unfoldDefinition? v with
    | some v' => whnfCore v'
    | none => pure v
  FC.normMemSym v
private def natVal (e : Expr) : MetaM Nat := do
  let e ← whnf e
  match e.nat? <|> e.rawNatLit? with
  | some n => return n
  | none => failMsg (MessageData.ofFormat "fstep: not a numeral" ++ indentExpr e)

/-- Matches `bs = Int.toBytes n (BitVec.toInt x)` with `x : BitVec w` and returns `some x`. -/
private def toBytesBv? (bs : Expr) (n : Nat) (w : Expr) : MetaM (Option Expr) := do
  let bs := bs.consumeMData
  unless bs.isAppOfArity ``Int.toBytes 2 && FC.natLit? (argAt bs 0) == some n do return none
  let xInt := argAt bs 1
  unless xInt.isAppOfArity ``BitVec.toInt 2 do return none
  unless ← isDefEqRed (argAt xInt 0) w do return none
  return some (argAt xInt 1)

/-- Matches `bs = Int.toBytes n (Int.ofNat (BitVec.toNat x))` (or `Nat.cast (BitVec.toNat x)`)
with `x : BitVec w` and returns `some x`. -/
private def toBytesNatBv? (bs : Expr) (n : Nat) (w : Expr) : MetaM (Option Expr) := do
  let bs := bs.consumeMData
  unless bs.isAppOfArity ``Int.toBytes 2 && FC.natLit? (argAt bs 0) == some n do return none
  let z := (argAt bs 1).consumeMData
  let xNat? : Option Expr :=
    if z.isAppOfArity ``Int.ofNat 1 then some z.appArg!
    else if (z.isAppOfArity ``Nat.cast 3 || z.isAppOfArity ``NatCast.natCast 3) &&
        (argAt z 0).isConstOf ``Int then some z.appArg!
    else none
  let some xNat := xNat? | return none
  let xNat := xNat.consumeMData
  unless xNat.isAppOfArity ``BitVec.toNat 2 do return none
  unless ← isDefEqRed (argAt xNat 0) w do return none
  return some (argAt xNat 1)
private def decodeBytesWordPure? (env : Environment) (useBW : Bool) (memE addr w : Expr)
    (n : Nat) (f : FC.Store.Framed) : Option (Expr × Expr × Bool) :=
  let bs := f.bs.consumeMData
  if n == 1 && bs.isAppOfArity ``List.cons 3 &&
      (argAt bs 2).consumeMData.isAppOfArity ``List.nil 1 && FC.natLit? w == some 8 then
    let b := argAt bs 1
    some (mkAppN (mkConst ``loadVal_singleton_u8_of_bytes) #[memE, addr, b, f.R, f.hmem],
      mkApp (mkConst ``UInt8.toBitVec) b, false)
  else
    let bwStr? : Option String :=
      if n == 2 && FC.natLit? w == some 16 then some "16"
      else if n == 4 && FC.natLit? w == some 32 then some "32"
      else if n == 8 && FC.natLit? w == some 64 then some "64"
      else none
    let encHit? : Option (Expr × Expr × Bool) :=
      if !env.contains (bwNm "loadVal_bytes_u32ToBytesLE") then none
      else match bwStr? with
      | none => none
      | some wStr =>
        if bs.isAppOfArity (bwNm ("u" ++ wStr ++ "ToBytesLE")) 1 then
          let v := bs.appArg!
          some (mkAppN (mkConst (bwNm ("loadVal_bytes_u" ++ wStr ++ "ToBytesLE")))
            #[memE, addr, v, f.R, f.hmem], v, false)
        else if bs.isAppOfArity (bwNm ("u" ++ wStr ++ "ToBytesBE")) 1 then
          let v := bs.appArg!
          some (mkAppN (mkConst (bwNm ("loadVal_bytes_u" ++ wStr ++ "ToBytesBE")))
            #[memE, addr, v, f.R, f.hmem], mkApp (mkConst (bwNm ("bswap" ++ wStr))) v, false)
        else none
    match encHit? with
    | some r => some r
    | none =>
      if !useBW || !bs.isAppOfArity ``List.take 3 || FC.natLit? (argAt bs 1) != some n then none
      else
        let inner := (argAt bs 2).consumeMData
        let (rawBs, off?) :=
          if inner.isAppOfArity ``List.drop 3 then (argAt inner 2, some (argAt inner 1))
          else (inner, none)
        let offE := off?.getD (mkNatLit 0)
        if n == 1 && FC.natLit? w == some 8 then
          let z := mkRawNatLit 0
          let u8Zero := mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``UInt8) z
            (mkApp (mkConst ``UInt8.instOfNat) z)
          let getDE := mkApp4 (mkConst ``List.getD [.zero]) (mkConst ``UInt8) rawBs offE u8Zero
          let hl := match off? with
            | some off =>
              mkAppN (mkConst ``loadVal_bytes_getD_u8)
                #[memE, addr, rawBs, off, f.R, f.hmem, f.hlen]
            | none =>
              mkAppN (mkConst ``loadVal_bytes_getD_u8_zero)
                #[memE, addr, rawBs, f.R, f.hmem, f.hlen]
          some (hl, mkApp (mkConst ``UInt8.toBitVec) getDE, false)
        else if !env.contains (bwNm "loadVal_bytes_readU32LE") then none
        else match bwStr? with
        | none => none
        | some wStr =>
          let v := mkApp2 (mkConst (bwNm ("readU" ++ wStr ++ "LE"))) rawBs offE
          let hl := match off? with
            | some off =>
              mkAppN (mkConst (bwNm ("loadVal_bytes_readU" ++ wStr ++ "LE")))
                #[memE, addr, rawBs, off, f.R, f.hmem, f.hlen]
            | none =>
              mkAppN (mkConst (bwNm ("loadVal_bytes_readU" ++ wStr ++ "LE_zero")))
                #[memE, addr, rawBs, f.R, f.hmem, f.hlen]
          some (hl, v, false)
private def decodeBytesWordLoad? (memE addr w : Expr) (n : Nat) (isFloat : Bool)
    (f : FC.Store.Framed) (hw : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  if isFloat then return none
  let bs := f.bs.consumeMData
  if let some x ← toBytesNatBv? bs n w then
    let hl := mkAppN (mkConst ``loadVal_toBytes_nat_bv_of_bytes)
      #[w, memE, addr, x, f.R, f.hmem, hw]
    return some (hl, x, false)
  return decodeBytesWordPure? (← getEnv) (FC.framecalc.bytesWord.get (← getOptions))
    memE addr w n f

/-- Compact bound proof `n ≤ 2 ^ 64` (1-const lookup for `n ∈ {1, 2, 4, 8}`, `decide` fallback). -/
private def mkBytesBoundRawProof (n : Nat) : MetaM Expr := do
  match n with
  | 1 => return mkConst ``ty_bytes_le_u64_1
  | 2 => return mkConst ``ty_bytes_le_u64_2
  | 4 => return mkConst ``ty_bytes_le_u64_4
  | 8 => return mkConst ``ty_bytes_le_u64_8
  | _ => mkDecideProof (mkNatLe (mkNatLit n) (mkNatPow (mkNatLit 2) (mkNatLit 64)))
private def mkLoadToBytesEq (toBytesEqThm : Name) (canonArg memE addr bsOrig bsMid x : Expr)
    (hMid? : Option Expr) (f : FC.Store.Framed) (bytesT w hw : Expr) : MetaM (Expr × Expr) := do
  let (x', hAll?) ← match ← FC.reduceRecordProjChainProof? x (unfoldAfterStep := true) with
    | some (x', hx) =>
      let m0 := bsMid.consumeMData
      let hToB ← mkCongrArg m0.appFn! (← mkCongrArg (argAt m0 1).appFn! hx)
      let hAll ← match hMid? with | some hm => mkEqTrans hm hToB | none => pure hToB
      pure (x', some hAll)
    | none => pure (x, hMid?)
  let some hAll := hAll? | return (mkAppN (mkConst toBytesEqThm) #[], x')
  let toB := mkApp2 (mkConst ``Int.toBytes) bytesT (mkApp2 (mkConst ``BitVec.toInt) w x')
  let heq' := mkPropHint hAll (mkListU8Eq bsOrig toB)
  return (mkAppN (mkConst toBytesEqThm) #[canonArg, memE, addr, bsOrig, x', f.R, f.hmem, heq', hw],
    x')

/-- One load step in the session (for `wp`, `wpRo`, and `wpRoInd`). -/
private def stepLoad (args : Array Expr) (t a k : Expr) (using? : Option Expr)
    (roLoad? : Option (Expr × Option Expr × Expr × Bool × Option (Bool × Expr)) := none) :
    FC.GrindContextM Expr := runGFast do
  let (Γ, rs, Q, X, m) := match roLoad? with
    | none => (args[0]!, args[1]!, args[2]!, args[3]!, args[5]!)
    | some (_, none, _, _, _) => (args[1]!, args[2]!, args[3]!, args[4]!, args[6]!)
    | some (_, some _, _, _, _) => (args[1]!, args[3]!, args[4]!, args[5]!, args[7]!)
  let memE := match roLoad? with | none => m | some (_, _, memE, _, _) => memE
  let (addr, n, w, canonArg, canonT, isFloat) ← withCtxG do
    let t' ← whnfR t
    let (w, canonArg, canonT, isFloat) ←
      if t'.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
        let w := t'.appArg!
        pure (w, w, mkApp (mkConst ``LeanQbe.T.Ty.bits) w, false)
      else if t'.isAppOfArity ``LeanQbe.T.Ty.float 1 then
        let fmt := t'.appArg!
        pure (mkApp (mkConst ``LeanQbe.T.Fmt.width) fmt, fmt,
          mkApp (mkConst ``LeanQbe.T.Ty.float) fmt, true)
      else failExpr "fstep: load of unsupported non-scalar type " t
    let addr ← Elab.Tactic.Grind.liftGrindM (argVal a)
    pure (addr, ← natVal (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t), w, canonArg, canonT, isFloat)
  let (toBytesEqThm, toBytesThm, rawLoadThm) :=
    if isFloat then
      (``loadVal_toBytes_float_of_bytes_eq, ``loadVal_toBytes_float_of_bytes,
        ``loadVal_float_of_bytes)
    else
      (``loadVal_toBytes_bv_of_bytes_eq, ``loadVal_toBytes_bv_of_bytes, ``loadVal_bits_of_bytes)
  let some f ← liftG (some <$> FC.Store.frameAccess memE addr (mkNatLit n) using?) | return default
  liftG (FC.Store.keepOpening f)
  let bytesT := mkApp (mkConst ``LeanQbe.T.Ty.bytes) canonT
  let hw ← withCtxG (mkBytesBoundRawProof n)
  let (hl, v, decoded) ← withCtxG do
    if let some x ← toBytesBv? f.bs n w then
      if let some (x', hx) ← FC.reduceRecordProjChainProof? x (unfoldAfterStep := true) then
        let m0 := f.bs.consumeMData
        let hToB ← mkCongrArg m0.appFn! (← mkCongrArg (argAt m0 1).appFn! hx)
        let toB' := mkApp2 (mkConst ``Int.toBytes) bytesT (mkApp2 (mkConst ``BitVec.toInt) w x')
        let heq' := mkPropHint hToB (mkListU8Eq f.bs toB')
        let hl := mkAppN (mkConst toBytesEqThm)
          #[canonArg, memE, addr, f.bs, x', f.R, f.hmem, heq', hw]
        return (hl, x', false)
      return (mkAppN (mkConst toBytesThm) #[canonArg, memE, addr, x, f.R, f.hmem, hw], x, false)
    let whole? ← match ← Elab.Tactic.Grind.liftGrindM (FC.Bytes.rewriteWholeSliceSym? f.bs) with
      | none => pure none
      | some (mid, hmid) =>
        match ← toBytesBv? mid n w with
        | none => pure none
        | some x =>
          some <$> mkLoadToBytesEq toBytesEqThm canonArg memE addr f.bs mid x (some hmid)
            f bytesT w hw
    if let some (hl, x) := whole? then return (hl, x, false)
    if let some res ← decodeBytesWordLoad? memE addr w n isFloat f hw then return res
    let hl := mkAppN (mkConst rawLoadThm) #[canonArg, memE, addr, f.bs, f.R, f.hmem, f.hlen, hw]
    return (hl, mkApp2 (mkConst ``BitVec.ofInt) w (mkApp (mkConst ``Int.ofBytes) f.bs), true)
  let ld ← if decoded then
      liftG (do FC.addLet (← MonadQuotation.addMacroScope `ld) (← FC.withCtx (inferType v)) v)
    else pure v
  let roPair? := roLoad?.map fun (ro, psi?, _, _, _) => (ro, psi?)
  let cont ← liftG (FC.newCont (mkWpApp roPair? Γ rs Q X (mkApp k ld).headBeta m))
  match roLoad? with
  | none => return mkAppN (mkConst ``wp_load_of) #[rs, Γ, Q, X, t, a, k, m, v, hl, cont]
  | some (ro, none, _, false, _) =>
    return mkAppN (mkConst (headNm "head_wpRo_load_mem"))
      #[ro, Γ, rs, Q, X, m, t, a, k, v, hl, cont]
  | some (ro, some Ψ, _, false, _) =>
    return mkAppN (mkConst (headNm "head_wpRoInd_load_mem"))
      #[ro, Γ, Ψ, rs, Q, X, m, t, a, k, v, hl, cont]
  | some (ro, psi?, _, true, roDisj?) =>
    let some (isSymm, hdisj) := roDisj? |
      failG (MessageData.ofFormat
        "fstep (wpRo): loading from ro.mem requires `m.inter ro.mem = ∅` in context")
    match psi? with
    | none =>
      let nm := headNm (if isSymm then "head_wpRo_load_ro_symm" else "head_wpRo_load_ro")
      return mkAppN (mkConst nm) #[ro, Γ, rs, Q, X, m, t, a, k, v, hdisj, hl, cont]
    | some Ψ =>
      let nm := headNm (if isSymm then "head_wpRoInd_load_ro_symm" else "head_wpRoInd_load_ro")
      return mkAppN (mkConst nm) #[ro, Γ, Ψ, rs, Q, X, m, t, a, k, v, hdisj, hl, cont]
private def compactStoreSepThm? (isFl : Bool) (argE : Expr) (n wN : Nat) : Option Name :=
  if !isFl then
    match n, wN with
    | 1, 8 => some ``wp_store_i8_sep
    | 2, 16 => some ``wp_store_i16_sep
    | 4, 32 => some ``wp_store_i32_sep
    | 8, 64 => some ``wp_store_i64_sep
    | _, _ => none
  else if n == 4 && wN == 32 && argE.consumeMData.isConstOf ``LeanQbe.T.Fmt.s then
    some ``wp_store_f32_sep
  else if n == 8 && wN == 64 && argE.consumeMData.isConstOf ``LeanQbe.T.Fmt.d then
    some ``wp_store_f64_sep
  else none

/-- One store step (for `wp`, `wpRo`, and `wpRoInd`). -/
private def stepStore (args : Array Expr) (t v a k : Expr) (using? : Option Expr)
    (roStore? : Option (Expr × Option Expr × Option (Bool × Expr)) := none) :
    FC.GrindContextM Expr := runGFast do
  let (Γ, rs, Q, X, m) := match roStore? with
    | none => (args[0]!, args[1]!, args[2]!, args[3]!, args[5]!)
    | some (_, none, _) => (args[1]!, args[2]!, args[3]!, args[4]!, args[6]!)
    | some (_, some _, _) => (args[1]!, args[3]!, args[4]!, args[5]!, args[7]!)
  let (addr, val, n, bvStoreInfo?) ← withCtxG do
    let t' ← whnfR t
    let n ← natVal (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t)
    let bvStoreInfo? ←
      if t'.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
        let w := t'.appArg!
        let wN ← natVal w
        pure (if wN == 8 * n then some (false, w, w, wN) else none)
      else if t'.isAppOfArity ``LeanQbe.T.Ty.float 1 then
        let fmt := t'.appArg!
        let w := mkApp (mkConst ``LeanQbe.T.Fmt.width) fmt
        let wN ← natVal w
        pure (if wN == 8 * n then some (true, fmt, w, wN) else none)
      else pure none
    let addr ← Elab.Tactic.Grind.liftGrindM (argVal a)
    let val ← Elab.Tactic.Grind.liftGrindM (argVal v)
    pure (addr, val, n, bvStoreInfo?)
  let nLit := mkNatLit n
  let (newMem, vInt) ← withCtxG do
    if let some (_, _, wE, _) := bvStoreInfo? then
      let vInt := mkApp2 (mkConst ``BitVec.toInt) wE val
      pure (mkStoreInt m addr nLit vInt, vInt)
    else
      let newMem ← mkAppM ``LeanQbe.T.storeMem #[m, t, addr, val]
      let some unf ← unfoldDefinition? newMem | failStr "fstep: cannot unfold storeMem"
      pure (newMem, unf.appArg!)
  let framed ← liftG (FC.Store.frameAccessAll m addr nLit using?)
  let some f0 := framed[0]? |
    failG (MessageData.ofFormat "fstep: no hypothesis about the heap frames the store at " ++
      MessageData.ofExpr addr)
  let memTy ← withCtxG (inferType m)
  let opts := (← read).2.2.2.2.2.2.2.1.options
  if FC.framecalc.compactSteps.get opts && roStore?.isNone && framed.size == 1 then
    if let some (isFl, argE, wE, wN) := bvStoreInfo? then
      let m' ← liftG (do FC.addLet (← MonadQuotation.addMacroScope `m') memTy newMem)
      let sc ← liftG FC.getSC
      let bytesAtom := mkApp2 (mkConst ``LeanQbe.T.bytes) addr
        (mkApp2 (mkConst ``Int.toBytes) nLit vInt)
      let hpostTy := mkApp (sc.mkSep bytesAtom f0.R) m'
      let hpost ← liftG <| FC.addImplWrap `hpost hpostTy fun hkLam => do
        let fbs ← instM f0.bs
        let fR ← instM f0.R
        let fhmem ← instM f0.hmem
        let fhlen ← instM f0.hlen
        if let some thmNm := compactStoreSepThm? isFl argE n wN then
          return mkAppN (mkConst thmNm) #[rs, Γ, Q, X, v, a, k, m, fbs, fR, fhmem, fhlen, hkLam]
        let hn := mkPropHint (mkNatRefl (mkNatLit wN)) (mkNatEq wE (mkNatMul (mkNatLit 8) nLit))
        let hw ← mkBytesBoundRawProof n
        let thmNm := if isFl then ``wp_store_float_sep_of else ``wp_store_bits_sep_of
        return mkAppN (mkConst thmNm)
          #[rs, Γ, Q, X, argE, nLit, v, a, k, m, fbs, fR, hn, hw, fhmem, fhlen, hkLam]
      liftG (FC.Store.repackAndAddPost nLit vInt m' f0 hpost)
      return ← liftG (FC.newCont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k m'))
  let hw ← withCtxG (mkBytesBoundRawProof n)
  let hok := mkAppN (mkConst ``storeOk_of_sep) #[t, m, addr, f0.bs, f0.R, f0.hmem, f0.hlen, hw]
  let m' ← liftG (do FC.addLet (← MonadQuotation.addMacroScope `m') memTy newMem)
  liftG (FC.Store.addPostFacts m addr nLit vInt m' framed)
  if let some (ro, _, some (isSymm, hdisjRaw)) := roStore? then
    let roMem := mkApp (mkConst ``LeanQbe.T.RoState.mem) ro
    let (disjProp, disjPf) ← withCtxG do
      let hdisj ← if isSymm then mkAppM (headNm "head_wpRo_disj_symm") #[hdisjRaw]
        else pure hdisjRaw
      let hok' := mkPropHint hok (mkApp3 (mkConst ``LeanQbe.T.storeOk) m t addr)
      let pf ← match bvStoreInfo? with
        | some (isFl, _, wE, wN) =>
          let hn := mkPropHint (mkNatRefl (mkNatLit wN)) (mkNatEq wE (mkNatMul (mkNatLit 8) nLit))
          let thm := headNm (if isFl then "storeInt_float_inter_eq_empty"
            else "storeInt_bits_inter_eq_empty")
          mkAppM thm #[val, hn, hdisj, hok']
        | none => mkAppM (headNm "storeMem_roDisj_of") #[hdisj, val, hok']
      let emptyMem ← mkAppOptM ``EmptyCollection.emptyCollection #[some memTy, none]
      let prop ← mkEq (← mkAppM ``Std.ExtHashMap.inter #[m', roMem]) emptyMem
      pure (prop, mkPropHint pf prop)
    discard <| liftG (FC.addHave `hdisjRo disjProp disjPf)
  let roPair? := roStore?.map fun (ro, psi?, _) => (ro, psi?)
  let cont ← liftG (FC.newCont (mkWpApp roPair? Γ rs Q X k m'))
  withCtxG do
    let aVal ← mkAppM ``LeanQbe.T.Arg.val #[a]
    let hok' := mkPropHint hok (mkApp3 (mkConst ``LeanQbe.T.storeOk) m t aVal)
    let pfx : Array Expr := match roPair? with
      | none => #[rs, Γ, Q, X]
      | some (ro, none) => #[rs, ro, Γ, Q, X]
      | some (ro, some Ψ) => #[rs, ro, Γ, Ψ, Q, X]
    if let some (isFl, argE, wE, wN) := bvStoreInfo? then
      let postMem := mkStoreInt m aVal nLit
        (mkApp2 (mkConst ``BitVec.toInt) wE (mkApp2 (mkConst ``LeanQbe.T.Arg.val) t v))
      let hn := mkPropHint (mkNatRefl (mkNatLit wN)) (mkNatEq wE (mkNatMul (mkNatLit 8) nLit))
      let hk' := mkPropHint cont (mkWpApp roPair? Γ rs Q X k postMem)
      let thmNm := match roPair?, isFl with
        | none, true => ``wp_store_float_of
        | none, false => ``wp_store_bits_of
        | some (_, none), true => headNm "head_wpRo_store_float_of"
        | some (_, none), false => headNm "head_wpRo_store_bits_of"
        | some (_, some _), true => headNm "head_wpRoInd_store_float_of"
        | some (_, some _), false => headNm "head_wpRoInd_store_bits_of"
      return mkAppN (mkConst thmNm) (pfx ++ #[argE, nLit, v, a, k, m, hn, hok', hk'])
    let thmNm := match roPair? with
      | none => ``wp_store_of
      | some (_, none) => headNm "head_wpRo_store_of"
      | some (_, some _) => headNm "head_wpRoInd_store_of"
    return mkAppN (mkConst thmNm) (pfx ++ #[t, v, a, k, m, hok', cont])

/-- The `wp` goal's arguments and its program head, if any. -/
public def wpHead? (g : MVarId) : MetaM (Option (Array Expr × Expr)) := do
  let ty := (← instM (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return none
  let args := ty.getAppArgs
  let e := FC.HeadCore.peelBlocksGet args[4]!
  if isExprHeadRo e then return some (args, e)
  let e' := FC.HeadCore.peelBlocksGet (← whnfR e)
  let e'' ← if isExprHeadRo e' then pure e' else whnfR e'
  return some (args, e'')
@[noinline] public def lctxDecls (lctx : LocalContext) : Array LocalDecl :=
  let decls := lctx.decls
  let rec go : Nat → Nat → Array LocalDecl → Array LocalDecl
    | 0, _, acc => acc
    | rem + 1, i, acc =>
      if h : i < decls.size then
        let acc' := match decls[i] with
          | some d => if d.isImplementationDetail then acc else acc.push d
          | none => acc
        go rem (i + 1) acc'
      else acc
  go decls.size 0 #[]
@[noinline] private def lctxExtends (parent sub : LocalContext) : Bool :=
  let decls := parent.decls
  let rec go : Nat → Nat → Bool
    | 0, _ => true
    | rem + 1, i =>
      if h : i < decls.size then
        let ok := match decls[i] with | some d => sub.contains d.fvarId | none => true
        ok && go rem (i + 1)
      else true
  go decls.size 0
@[noinline] private def addLCtxFVars (lctx : LocalContext) (acc : Std.HashSet FVarId) :
    Std.HashSet FVarId :=
  let decls := lctx.decls
  let rec go : Nat → Nat → Std.HashSet FVarId → Std.HashSet FVarId
    | 0, _, s => s
    | rem + 1, i, s =>
      if h : i < decls.size then
        let s' := match decls[i] with | some d => s.insert d.fvarId | none => s
        go rem (i + 1) s'
      else s
  go decls.size 0 acc
private def splitNewScan (m : MVarId) (parent : LocalContext) (decls : Array LocalDecl) :
    Nat → Nat → MetaM (Option (FVarId × Expr))
  | 0, _ => return none
  | rem + 1, i => do
    if h : i < decls.size then
      let d := decls[i]
      if !parent.contains d.fvarId && !d.isLet then
        let ty ← whnfR (← instM d.type)
        if !(← FC.isSpatialHyp ty) && (ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2) then
          return some (d.fvarId, ty)
      splitNewScan m parent decls rem (i + 1)
    else return none
private def splitNewGo (parent : LocalContext) : Nat → MVarId → MetaM MVarId
  | 0, m => return m
  | fuel + 1, m => m.withContext do
    let decls := lctxDecls (← getLCtx)
    let some (fid, ty) ← splitNewScan m parent decls decls.size 0 | return m
    let m ← m.replaceLocalDeclDefEq fid ty
    let #[sg] ← m.cases fid | return m
    splitNewGo parent fuel sg.mvarId

/-- Split the existential and conjunctive hypotheses that are not in `parent`. -/
public def splitNew (m : MVarId) (parent : LocalContext) : MetaM MVarId :=
  splitNewGo parent 512 m

/-- Structural normalisation of C0 terms in `SymM` without `simp` or unfolding. -/
public def normC0Step (valToBitVec : Bool) : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``Prod.fst 3 then
    let st := e.appArg!
    if st.isAppOfArity ``Prod.mk 4 then return .step (argAt st 2) (done := true)
  if e.isAppOfArity ``Prod.snd 3 then
    let st := e.appArg!
    if st.isAppOfArity ``Prod.mk 4 then return .step (argAt st 3) (done := true)
  if e.isAppOfArity ``LeanQbe.T.Arg.val 2 then
    let a := e.appArg!
    if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
      return .step a.appArg! (done := true)
  if e.isAppOfArity ``LeanQbe.T.vals 2 then
    let ts := (argAt e 0).consumeMData
    let xs := argAt e 1
    if ts.isAppOf ``List.nil then return .step (mkConst ``Unit.unit) (done := true)
    if ts.isAppOfArity ``List.cons 3 && xs.isAppOfArity ``Prod.mk 4 then
      let t := argAt ts 1; let restTs := argAt ts 2
      let hd := mkApp2 (mkConst ``LeanQbe.T.Arg.val) t (argAt xs 2)
      let tl := mkApp2 (mkConst ``LeanQbe.T.vals) restTs (argAt xs 3)
      let valT := mkApp (mkConst ``LeanQbe.T.Val) t
      let tupTl := mkApp3 (mkConst ``LeanQbe.T.Tup)
        (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) restTs
      return .step (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) valT tupTl hd tl) (done := false)
  if valToBitVec && e.isAppOfArity ``LeanQbe.T.Val 1 && !e.appArg!.hasLooseBVars then
    let t ← withReducible (whnf e.appArg!)
    if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
      let bv ← Sym.shareCommonWithoutChecks (mkApp (mkConst ``BitVec) t.appArg!)
      return .step bv (done := true)
  return .rfl

public def normC0Term (e : Expr) (valToBitVec := false) : Sym.SymM Expr := do
  let e ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e)
  Sym.dsimp e (methods := { post := normC0Step valToBitVec })
private def hasConstAny (e : Expr) (targets : Array Name) : Bool :=
  (e.find? fun sub =>
    match sub.constName? with | some n => targets.contains n | none => false).isSome
private def mentionsSpatialOrWp (e : Expr) : Bool :=
  hasConstAny e #[
    ``Std.ExtHashMap, ``Std.ExtHashMap.sep, `LeanQbe.T.Mem, `Kraken.Mem,
    `LeanQbe.T.wp, `LeanQbe.T.Func.wp, `LeanQbe.T.wpRo, `LeanQbe.T.Func.wpRo,
    `LeanQbe.T.wpRoInd, `LeanQbe.T.Func.wpRoInd, `LeanQbe.T.Post, `LeanQbe.T.XPost,
    ``LeanQbe.T.bytes, ``LeanQbe.T.region, ``LeanQbe.T.cell, ``LeanQbe.T.cell64,
    ``LeanQbe.T.array, ``LeanQbe.T.array64]
private def natBinPair? (e : Expr) (hOp nOp : Name) : Option (Expr × Expr) :=
  if e.isAppOfArity hOp 6 && (argAt e 0).isConstOf ``Nat then some (argAt e 4, argAt e 5)
  else if e.isAppOfArity nOp 2 then some (argAt e 0, argAt e 1)
  else none
private def evalNormIdxNatGo : Nat → Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e0 =>
    let e := e0.consumeMData
    match e.rawNatLit? with
    | some n => some n
    | none =>
      if e.isAppOfArity ``OfNat.ofNat 3 && (argAt e 0).isConstOf ``Nat then
        evalNormIdxNatGo fuel (argAt e 1)
      else if e.isAppOfArity ``Nat.succ 1 then
        (evalNormIdxNatGo fuel e.appArg!).map (· + 1)
      else if e.isAppOfArity ``BitVec.toNat 2 then
        match evalNormIdxNatGo fuel (argAt e 0) with
        | some w =>
          if w > 256 then none
          else
            let v := (argAt e 1).consumeMData
            if v.isAppOfArity ``BitVec.ofNat 2 || v.isAppOfArity ``OfNat.ofNat 3 then
              (evalNormIdxNatGo fuel (argAt v 1)).map (· % 2 ^ w)
            else none
        | none => none
      else
        let fn := e.getAppFn
        let nArgs := e.getAppNumArgs
        let pair? : Option (Expr × Expr × Bool) :=
          if nArgs == 6 && (argAt e 0).isConstOf ``Nat then some (argAt e 4, argAt e 5, true)
          else if nArgs == 2 then some (argAt e 0, argAt e 1, false)
          else none
        match pair? with
        | none => none
        | some (ae, be, isH) =>
          match evalNormIdxNatGo fuel ae, evalNormIdxNatGo fuel be with
          | some a, some b =>
            if fn.isConstOf (if isH then ``HAdd.hAdd else ``Nat.add) then some (a + b)
            else if fn.isConstOf (if isH then ``HSub.hSub else ``Nat.sub) then some (a - b)
            else if fn.isConstOf (if isH then ``HMul.hMul else ``Nat.mul) then some (a * b)
            else if fn.isConstOf (if isH then ``HDiv.hDiv else ``Nat.div) then some (a / b)
            else if fn.isConstOf (if isH then ``HMod.hMod else ``Nat.mod) then some (a % b)
            else if fn.isConstOf (if isH then ``HPow.hPow else ``Nat.pow) && b ≤ 256 then
              some (a ^ b)
            else none
          | _, _ => none
private def evalNormIdxNat? (e : Expr) : Option Nat := evalNormIdxNatGo 64 e
private def twoPowExp? (e0 : Expr) : Option Nat :=
  match natBinPair? e0.consumeMData ``HPow.hPow ``Nat.pow with
  | some (b, ex) => if evalNormIdxNat? b == some 2 then evalNormIdxNat? ex else none
  | none => none
private def hasNestedOrOfNatMod (e : Expr) : Bool :=
  (e.find? fun sub =>
    match natBinPair? sub.consumeMData ``HMod.hMod ``Nat.mod with
    | some (inner, m) =>
      let i0 := inner.consumeMData
      (natBinPair? i0 ``HMod.hMod ``Nat.mod).isSome ||
        (i0.isAppOfArity ``BitVec.toNat 2 &&
          let bv := (argAt i0 1).consumeMData
          bv.isAppOfArity ``BitVec.ofNat 2 || bv.isAppOfArity ``BitVec.setWidth 3 ||
            bv.isAppOfArity ``BitVec.zeroExtend 3) ||
        ((twoPowExp? m).isSome && hasConstAny i0 #[``HSub.hSub, ``Nat.sub, ``BitVec.toNat])
    | none => false).isSome
private def hasTwoPowMod (e : Expr) : Bool :=
  (e.find? fun sub =>
    match natBinPair? sub.consumeMData ``HMod.hMod ``Nat.mod with
    | some (_, m) => (twoPowExp? m).isSome
    | none => false).isSome
private def hasBitVecOfNatToNat (e : Expr) : Bool :=
  (e.find? fun sub =>
    let s := sub.consumeMData
    s.isAppOfArity ``BitVec.toNat 2 && (argAt s 1).consumeMData.isAppOfArity ``OfNat.ofNat 3).isSome
private def needsBvIdxNorm (ty : Expr) : Bool :=
  if ty.hasExprMVar then false
  else
    let nonDep := match ty.consumeMData with
      | .forallE _ _ b _ => !b.hasLooseBVar 0 | _ => true
    nonDep && !mentionsSpatialOrWp ty &&
      ((hasConstAny ty #[``BitVec.toNat] &&
        hasConstAny ty #[
          ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``HMul.hMul, ``HSub.hSub,
          ``BitVec.setWidth, ``BitVec.zeroExtend, ``HAnd.hAnd, ``Complement.complement]) ||
       (hasConstAny ty #[``GetElem.getElem] && (hasBitVecOfNatToNat ty || hasTwoPowMod ty)) ||
       hasNestedOrOfNatMod ty)

public def normIdxEvalGround : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if e0.hasFVar || e0.hasMVar || e0.hasLooseBVars then return .rfl
  if e0.isAppOfArity ``Eq 3 || e0.isAppOfArity ``Ne 3 || e0.isAppOfArity ``Iff 2 ||
     e0.isAppOfArity ``LT.lt 4 || e0.isAppOfArity ``LE.le 4 ||
     e0.isAppOfArity ``GT.gt 4 || e0.isAppOfArity ``GE.ge 4 then
    return .rfl
  if let some w := twoPowExp? e0 then
    if w > 8 then return .rfl
  if e0.isAppOfArity ``HSub.hSub 6 && (argAt e0 0).isConstOf ``Nat then
    if (twoPowExp? (argAt e0 4)).any (· > 8) then return .rfl
  if !e0.isRawNatLit && (← inferType e0).isConstOf ``Nat then
    if let some v := evalNormIdxNat? e0 then
      if v ≤ 65536 then
        let vE ← Sym.share (mkNatLit v)
        if Sym.isSameExpr e vE then return .rfl
        return .step vE (mkNatRefl vE) (done := true)
    return .rfl
  Sym.Simp.evalGround {} e0
private def normIdxGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    ematch := 0, branches := 8, splits := 4, splitIte := true,
    splitMatch := false, splitIndPred := false, splitImp := false,
    ext := false, funext := false, mbtc := false }
private def runChildBoundedGrind? (goal1 : Meta.Grind.Goal) (prop : Expr)
    (methods : Meta.Grind.MethodsRef) (ctx : Meta.Grind.Context) (st : Meta.Grind.State) :
    Sym.SymM (Option Expr) := do
  let prop ← Sym.instantiateMVarsS prop
  if prop.hasExprMVar then return none
  let ctx' : Meta.Grind.Context := { ctx with config := normIdxGrindConfig ctx.config }
  let savedIssues ← Sym.getIssues
  try
    let res ← (do
      let decl ← goal1.mvarId.getDecl
      let mvar ← mkFreshExprMVarAt decl.lctx decl.localInstances prop .syntheticOpaque
      let some mContra ← mvar.mvarId!.byContra? | return none
      let (fvar, mContra) ← mContra.intro1
      let g2 := { goal1 with mvarId := mContra }
      let g2 ← Meta.Grind.GoalM.run' g2 do
        let d ← fvar.getDecl
        let r ← Meta.Grind.preprocess d.type
        let pf ← r.getProof
        Meta.Grind.add r.expr (mkEqMp d.type r.expr pf d.toExpr)
      if (← Meta.Grind.solve g2).isSome then return none
      let pf ← instM mvar
      if pf.hasSyntheticSorry || pf.hasExprMVar then return none
      return some pf : Meta.Grind.GrindM (Option Expr)) methods ctx' |>.run' st
    return res
  catch _ => return none
  finally modifyThe Sym.State fun s => { s with issues := savedIssues }
private abbrev ChildTier2Cache :=
  Option (MVarId × Meta.Grind.Goal × Meta.Grind.State × Array (Expr × Option Expr))
private def lookupExprCache (arr : Array (Expr × Option Expr)) (k : Expr) :
    Nat → Nat → Option (Option Expr)
  | 0, _ => none
  | rem + 1, i =>
    if h : i < arr.size then
      if arr[i].1 == k then some arr[i].2 else lookupExprCache arr k rem (i + 1)
    else none
private def mkChildTier2Factory :
    Meta.Grind.GrindM (MVarId → Expr → Sym.SymM (Option Expr)) := do
  let methods ← Meta.Grind.getMethodsRef
  let ctx ← readThe Meta.Grind.Context
  let st0 ← get
  let cacheRef ← IO.mkRef (none : ChildTier2Cache)
  let buildFor (cur : MVarId) : Sym.SymM (Meta.Grind.Goal × Meta.Grind.State) := do
    let decl ← cur.getDecl
    (do
      let pm ← mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
      let g0 ← Meta.Grind.mkGoal pm.mvarId!
      let g1 ← Meta.Grind.GoalM.run' g0 <|
        withLCtx decl.lctx decl.localInstances (FC.internaliseDecls decl.lctx {})
      return (g1, ← get) : Meta.Grind.GrindM _) methods ctx |>.run' st0
  return fun cur prop => do
    let (goal1, st, memo) ← match ← cacheRef.get with
      | some (mid, g1, s1, m) =>
        if mid == cur then pure (g1, s1, m)
        else
          let (g1', s1') ← buildFor cur
          cacheRef.set (some (cur, g1', s1', #[]))
          pure (g1', s1', #[])
      | none =>
        let (g1', s1') ← buildFor cur
        cacheRef.set (some (cur, g1', s1', #[]))
        pure (g1', s1', #[])
    if let some cached := lookupExprCache memo prop memo.size 0 then return cached
    let res ← runChildBoundedGrind? goal1 prop methods ctx st
    cacheRef.set (some (cur, goal1, st, memo.push (prop, res)))
    return res
private initialize normIdxThmsRef : IO.Ref (Option Sym.Simp.Theorems) ← IO.mkRef none
private def normIdxThmNames : Array Name := #[
  ``normIdx_bv64_mul4_toNat, ``normIdx_bv64_mul8_toNat,
  ``BitVec.toNat_add, ``BitVec.toNat_sub, ``BitVec.toNat_mul,
  ``BitVec.toNat_udiv, ``BitVec.toNat_umod, ``BitVec.toNat_and, ``BitVec.toNat_not,
  ``BitVec.toNat_setWidth, ``BitVec.toNat_ofNat, ``BitVec.truncate_eq_setWidth,
  ``normIdx_toNat_zeroExtend,
  ``normIdx_toNat_shiftLeft_nat, ``normIdx_toNat_shiftLeft_bv,
  ``normIdx_toNat_ushiftRight_nat, ``normIdx_toNat_ushiftRight_bv,
  ``normIdx_toNat_OfNat, ``normIdx_bv32_setWidth64_toNat,
  ``normIdx_bv32_shr1_nat_toNat, ``normIdx_bv32_shr1_toNat,
  ``normIdx_bv32_and_7fffffff_toNat,
  ``normIdx_ofNat32_toNat_mod_32, ``normIdx_ofNat64_toNat_mod_64,
  ``normIdx_ofNat32_toNat_mod_64, ``normIdx_ofNat16_toNat_mod_16,
  ``normIdx_ofNat8_toNat_mod_8,
  ``Nat.add_zero, ``Nat.zero_add, ``Nat.mul_one, ``Nat.one_mul,
  ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.sub_zero, ``Nat.div_one,
  ``Nat.shiftLeft_eq, ``Nat.shiftRight_eq_div_pow,
  ``normIdx_mod_add_mod, ``normIdx_add_mod_mod,
  ``normIdx_mod_mul_mod, ``normIdx_mul_mod_mod, ``normIdx_mod_mod,
  ``normIdx_mod_2pow32_mod_32, ``normIdx_mod_2pow64_mod_64,
  ``normIdx_mod_2pow32_mod_64, ``normIdx_mod_2pow16_mod_16,
  ``normIdx_mod_2pow8_mod_8, ``normIdx_mod_256_mod_8,
  ``normIdx_mod_2pow16_mod_2pow32, ``normIdx_mod_256_mod_2pow32,
  ``normIdx_mod_2pow16_mod_32, ``normIdx_mod_256_mod_32,
  ``normIdx_nat_not_le, ``normIdx_nat_not_lt,
  ``normIdx_not_not_lt, ``normIdx_not_not_le,
  ``normIdx_bv_lt, ``normIdx_bv_le]
private def insertNormIdxThmsGo (nms : Array Name) :
    Nat → Nat → Sym.Simp.Theorems → MetaM Sym.Simp.Theorems
  | 0, _, thms => return thms
  | rem + 1, i, thms => do
    if h : i < nms.size then
      let thms' := thms.insert (← Sym.Simp.mkTheoremFromDecl nms[i])
      insertNormIdxThmsGo nms rem (i + 1) thms'
    else return thms
private def getNormIdxThms : MetaM Sym.Simp.Theorems := do
  if let some thms ← normIdxThmsRef.get then return thms
  let nms := normIdxThmNames
  let thms ← insertNormIdxThmsGo nms nms.size 0 {}
  normIdxThmsRef.set (some thms)
  return thms
private def normIdxDivAndMask : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  if let some (num, den) := natBinPair? e0 ``HDiv.hDiv ``Nat.div then
    if let some cv := evalNormIdxNat? den then
      if cv > 0 then
        if let some (a, b) := natBinPair? num.consumeMData ``HMul.hMul ``Nat.mul then
          if evalNormIdxNat? a == some cv then
            let hPos ← mkDecideProof (mkNatLt (mkNatLit 0) den)
            let pf := mkPropHint (mkApp3 (mkConst ``normIdx_mul_div_cancel_left) den b hPos)
              (mkNatEq e b)
            return .step b pf
          if evalNormIdxNat? b == some cv then
            let hPos ← mkDecideProof (mkNatLt (mkNatLit 0) den)
            let pf := mkPropHint (mkApp3 (mkConst ``normIdx_mul_div_cancel_right) den a hPos)
              (mkNatEq e a)
            return .step a pf
  if let some (a, m) := natBinPair? e0 ``HAnd.hAnd ``Nat.land then
    if let some mv := evalNormIdxNat? m then
      if mv > 0 && (mv &&& (mv + 1)) == 0 then
        let kE := mkNatLit (Nat.log2 (mv + 1))
        let e' := mkNatMod a (mkNatPow (mkNatLit 2) kE)
        let pf := mkPropHint (mkApp2 (mkConst ``Nat.and_two_pow_sub_one_eq_mod) a kE) (mkNatEq e e')
        return .step e' pf
  return .rfl
private def collectModWrapTermsGo (m : Expr) :
    Nat → Expr → Array Expr → Array Expr → Nat → Array Expr × Array Expr × Nat
  | 0, e, pos, neg, wraps => (pos.push e, neg, wraps)
  | fuel + 1, e, pos, neg, wraps =>
    let e0 := e.consumeMData
    match natBinPair? e0 ``HAdd.hAdd ``Nat.add with
    | some (a, b) =>
      let (p1, n1, w1) := collectModWrapTermsGo m fuel a pos neg wraps
      collectModWrapTermsGo m fuel b p1 n1 w1
    | none =>
      match natBinPair? e0 ``HSub.hSub ``Nat.sub with
      | some (lhs, rhs) =>
        let sameMod := lhs == m ||
          ((twoPowExp? m).isSome && twoPowExp? lhs == twoPowExp? m) ||
          ((evalNormIdxNat? m).isSome && evalNormIdxNat? lhs == evalNormIdxNat? m)
        if sameMod then (pos, neg.push rhs, wraps + 1) else (pos.push e, neg, wraps)
      | none => (pos.push e, neg, wraps)
private def mkNatSumExpr (xs : Array Expr) : Expr :=
  match xs[0]? with
  | none => mkNatLit 0
  | some x0 =>
    let rec go : Nat → Nat → Expr → Expr
      | 0, _, acc => acc
      | rem + 1, i, acc => if h : i < xs.size then go rem (i + 1) (mkNatAdd acc xs[i]) else acc
    go (xs.size - 1) 1 x0
private def normIdxWrapElim (tier2 : Expr → Sym.SymM (Option Expr)) : Sym.Simp.Simproc :=
    fun e => do
  let some (t, m) := natBinPair? e.consumeMData ``HMod.hMod ``Nat.mod | return .rfl
  if (twoPowExp? m).isSome || (evalNormIdxNat? m).any (· > 0) then
    if let some hLt ← tier2 (mkNatLt t m) then
      return .step t (mkPropHint (mkApp3 (mkConst ``normIdx_wrap_elim) t m hLt) (mkNatEq e t))
    let (pos, neg, wraps) := collectModWrapTermsGo m 64 t #[] #[] 0
    if wraps ≥ 1 && !pos.isEmpty && !neg.isEmpty then
      let r ← Sym.shareCommon (mkNatSub (mkNatSumExpr pos) (mkNatSumExpr neg))
      if let some hLt ← tier2 (mkNatLt r m) then
        let kE := mkNatLit wraps
        let eqRhs := mkNatAdd r (mkNatMul m kE)
        if let some hEq ← tier2 (mkNatEq t eqRhs) then
          let pf := mkPropHint (mkApp6 (mkConst ``normIdx_multi_wrap_elim) t r kE m hEq hLt)
            (mkNatEq e r)
          return .step r pf
  return .rfl
private def collapseNestedOfNatStep : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let val := argAt e 1
    if (argAt e 0).isConstOf ``Nat && val.isAppOfArity ``OfNat.ofNat 3 &&
       (argAt e 2).isAppOfArity ``instOfNatNat 1 then
      return .step val
  return .rfl
private def runNormIdxSymGo (methods : Sym.Simp.Methods) :
    Nat → Expr → Option Expr → Sym.SymM (Expr × Option Expr)
  | 0, cur, pfAcc? => return (cur, pfAcc?)
  | rem + 1, cur, pfAcc? => do
    let e0 ← instM cur
    let ePre ← Sym.preprocessExpr e0
    match ← Sym.simp ePre methods with
    | .rfl _ _ => return (e0, pfAcc?)
    | .step next h _ _ =>
      let pfAcc' ← match pfAcc? with
        | none => pure (some h)
        | some acc => pure (some (← mkEqTrans acc h))
      runNormIdxSymGo methods rem next pfAcc'
private def normDeclsC0Go (parent : LocalContext) (collapseOfNat : Bool)
    (decls : Array LocalDecl) : Nat → Nat → MVarId → Meta.Grind.GrindM MVarId
  | 0, _, m => return m
  | rem + 1, i, m => do
    if h : i < decls.size then
      let d := decls[i]
      let m ← if parent.contains d.fvarId then pure m
        else do
          let ty ← instM d.type
          let ty' ← if collapseOfNat then
              Sym.dsimp (← Sym.shareCommonWithoutChecks ty)
                (methods := { post := collapseNestedOfNatStep })
            else normC0Term ty (valToBitVec := true)
          if ty' != ty then m.replaceLocalDeclDefEq d.fvarId ty' else pure m
      normDeclsC0Go parent collapseOfNat decls rem (i + 1) m
    else return m
private def collectNormIdxCandsGo (cur : MVarId) (parent : LocalContext)
    (decls : Array LocalDecl) : Nat → Nat → Array FVarId → MetaM (Array FVarId)
  | 0, _, acc => return acc
  | rem + 1, i, acc => do
    if h : i < decls.size then
      let d := decls[i]
      let acc ← if parent.contains d.fvarId || d.isLet then pure acc
        else do
          let ty ← instM d.type
          if !(← cur.withContext (isProp ty)) then pure acc
          else if ← cur.withContext (FC.isSpatialHyp ty) then pure acc
          else if needsBvIdxNorm ty then pure (acc.push d.fvarId) else pure acc
      collectNormIdxCandsGo cur parent decls rem (i + 1) acc
    else return acc
private def remapCandIdsGo (subst : FVarSubst) : Nat → Nat → Array FVarId → Array FVarId
  | 0, _, arr => arr
  | rem + 1, j, arr =>
    if h : j < arr.size then
      let arr' := match subst.get arr[j] with
        | .fvar newId => arr.set j newId
        | _ => arr
      remapCandIdsGo subst rem (j + 1) arr'
    else arr
private def runNormIdxCandsGo (thms : Sym.Simp.Theorems)
    (tier2For : MVarId → Expr → Sym.SymM (Option Expr)) :
    Nat → Nat → Array FVarId → MVarId → Meta.Grind.GrindM MVarId
  | 0, _, _, cur => return cur
  | rem + 1, i, candIds, cur => do
    if h : i < candIds.size then
      let fid := candIds[i]
      let (cur', subst) ← cur.withContext do
        let some decl := (← getLCtx).find? fid | return (cur, ({} : FVarSubst))
        let ty ← instM decl.type
        let methods : Sym.Simp.Methods := {
          pre := Sym.Simp.simpControl >> Sym.Simp.simpArrowTelescope
          post := normIdxEvalGround <|> thms.rewrite <|> normIdxDivAndMask <|>
            normIdxWrapElim (tier2For cur)
        }
        let (ty', pf?) ← runNormIdxSymGo methods 3 ty none
        let some hEq := pf? | return (cur, ({} : FVarSubst))
        let res ← cur.replaceLocalDecl fid ty' hEq
        return (res.mvarId, res.subst)
      let candIds' := if cur' != cur then
          remapCandIdsGo subst (candIds.size - (i + 1)) (i + 1) candIds
        else candIds
      runNormIdxCandsGo thms tier2For rem (i + 1) candIds' cur'
    else return cur

/-- Normalise C0 terms in new local declarations and, when `framecalc.normIdx = true`,
normalise new pure `Prop` hypotheses containing `BitVec.toNat` ops. -/
private def normNewGoal (m : MVarId) (parent : LocalContext) :
    Meta.Grind.GrindM MVarId := m.withContext do
  let d1 := lctxDecls (← m.getDecl).lctx
  let mut m ← normDeclsC0Go parent false d1 d1.size 0 m
  if (← wpHead? m).isNone then
    let target ← instM (← m.getType)
    let target' ← normC0Term target
    if target' != target then m ← m.replaceTargetDefEq target'
  unless FC.framecalc.normIdx.get (← getOptions) do return m
  let d2 := lctxDecls (← m.getDecl).lctx
  m ← normDeclsC0Go parent true d2 d2.size 0 m
  let cur ← splitNew m parent
  let d3 := lctxDecls (← cur.getDecl).lctx
  let candIds ← collectNormIdxCandsGo cur parent d3 d3.size 0 #[]
  if candIds.isEmpty then return cur
  let thms ← getNormIdxThms
  let tier2For ← mkChildTier2Factory
  runNormIdxCandsGo thms tier2For candIds.size 0 candIds cur

/-- A goal produced by a `TacticM` step from the Grind goal `g` (whose context is `parent`). -/
public def childGoal (g : Meta.Grind.Goal) (parent : LocalContext) (m : MVarId) :
    GrindTacticM Meta.Grind.Goal := do
  let normIdx := FC.framecalc.normIdx.get (← getOptions)
  let m ← Elab.Tactic.Grind.liftGrindM (normNewGoal m parent)
  let m ← if normIdx then pure m else splitNew m parent
  let d ← m.getDecl
  let extends_ := lctxExtends parent d.lctx
  Elab.Tactic.Grind.liftGrindM do
    let (g0, known) ← if extends_ then pure ({ g with mvarId := m }, parent)
      else pure (← Meta.Grind.mkGoal m, {})
    Meta.Grind.GoalM.run' g0 <| withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx known)

/-- A jump to a loop head or join point whose hypothesis is in context (`hJ : ∀ xs m, Inv xs m → J
xs m` from `wp_loop_inv`, or the back-edge `ih`): apply it only when the choice is forced —
exactly one local hypothesis has the goal's head predicate as its conclusion, and applying it
leaves only proof obligations — with the tuple `match`es reduced via `Sym.dsimp`. -/
private def splitJoinSepAtomsGo : Nat → Expr → Array Expr → Array Expr
  | 0, e, acc => acc.push e
  | fuel + 1, e, acc =>
    let e := e.consumeMData
    if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
      splitJoinSepAtomsGo fuel e.appArg! (splitJoinSepAtomsGo fuel e.appFn!.appArg! acc)
    else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc
    else acc.push e
private def splitJoinSepAtoms (e : Expr) : Array Expr := splitJoinSepAtomsGo 64 e #[]
private def mkStructFieldMVarsGo :
    Nat → Expr → Array Expr → Array MVarId → MetaM (Option (Array Expr × Array MVarId))
  | 0, _, fArgs, mvs => return some (fArgs, mvs)
  | rem + 1, curTy, fArgs, mvs => do
    let .forallE n d b _ ← whnf curTy | return none
    let fv ← mkFreshExprMVar d .natural n
    mkStructFieldMVarsGo rem (b.instantiate1 fv) (fArgs.push fv) (mvs.push fv.mvarId!)
@[noinline] private def runOnMVars (f : MVarId → MetaM Bool) (arr : Array MVarId) :
    Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    if h : i < arr.size then discard <| f arr[i]; runOnMVars f arr rem (i + 1)
private def etaExpandStructMVarGo : Nat → MVarId → MetaM Bool
  | 0, _ => return false
  | fuel + 1, m => do
    if ← isAssignedM m then return false
    let ty ← whnf (← instM (← m.getType))
    let .const structName lvls := ty.getAppFn | return false
    let env ← getEnv
    unless isStructure env structName && !isClass env structName do return false
    let ctor := getStructureCtor env structName
    let some (.ctorInfo ctorVal) := env.find? ctor.name | return false
    if ctorVal.numFields == 0 || ctorVal.numFields > 16 then return false
    let ctorFn := mkAppN (mkConst ctor.name lvls) (ty.getAppArgs.take ctorVal.numParams)
    let some (fieldArgs, newMVars) ← mkStructFieldMVarsGo ctorVal.numFields (← inferType ctorFn)
      #[] #[] | return false
    if ← isDefEq (mkMVar m) (mkAppN ctorFn fieldArgs) then
      runOnMVars (etaExpandStructMVarGo fuel) newMVars newMVars.size 0
      return true
    return false
private def arrHasMVar (arr : Array MVarId) (x : MVarId) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | rem + 1, i => if h : i < arr.size then (arr[i] == x) || go rem (i + 1) else false
  go arr.size 0
private def addNonPropMVar (mv : MVarId) (out : Array MVarId) : MFast (Array MVarId) := do
  if arrHasMVar out mv || (← isAssignedMF mv) then return out
  let mTy ← instMF (← liftMF mv.getType)
  if ← isPropMF mTy then return out
  return out.push mv
private def addNonPropMVarsArr (mvs : Array MVarId) :
    Nat → Nat → Array MVarId → MFast (Array MVarId)
  | 0, _, out => return out
  | rem + 1, i, out => do
    if h : i < mvs.size then addNonPropMVarsArr mvs rem (i + 1) (← addNonPropMVar mvs[i] out)
    else return out
private def collectUnassignedNonPropMVarsGo : List MVarId → Array MVarId → MFast (Array MVarId)
  | [], out => return out
  | g :: gs, out => do
    let out ← if ← isAssignedMF g then pure out
      else do
        let out1 ← addNonPropMVar g out
        let ty ← instMF (← liftMF g.getType)
        let (_, st) ← liftMF ((Meta.collectMVars ty).run {})
        addNonPropMVarsArr st.result st.result.size 0 out1
    collectUnassignedNonPropMVarsGo gs out
private def unfoldPredHeadOnce? (p : Expr) : MetaM (Option Expr) := do
  let p := p.cleanupAnnotations.headBeta
  let some fnName := p.getAppFn.constName? | return none
  if fnName == ``Std.ExtHashMap.sep || fnName == ``Std.ExtHashMap.emp || fnName == ``Eq ||
      fnName == `LeanQbe.T.bytes || fnName == `LeanQbe.T.region ||
      fnName == `LeanQbe.T.cell || fnName == `LeanQbe.T.cell64 ||
      fnName == `LeanQbe.T.array || fnName == `LeanQbe.T.array64 ||
      (← FC.protectedSpatialHeadHookRef.get) fnName then
    return none
  let some unf ← withDefault (unfoldDefinition? p) | return none
  let unf := unf.cleanupAnnotations.headBeta
  match unf with
  | .lam _ _ (.app f (.bvar 0)) _ => return some (if !f.hasLooseBVar 0 then f else unf)
  | _ => return some unf
private def tryDefEqDefault (a b : Expr) : MetaM Bool := do
  let s ← saveState
  if ← withDefault (isDefEq a b) then return true
  restoreState s
  return false
private def collectJoinAndConjunctsGo : Nat → Expr → Array Expr → Array Expr
  | 0, e, acc => acc.push e
  | fuel + 1, e, acc =>
    let e := e.consumeMData
    if e.isAppOfArity ``And 2 then
      collectJoinAndConjunctsGo fuel e.appArg! (collectJoinAndConjunctsGo fuel e.appFn!.appArg! acc)
    else acc.push e
private def isMVarOrStructProjGo : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let e := e.consumeMData.headBeta
    if e.isMVar then true
    else if e.isProj then isMVarOrStructProjGo fuel e.projExpr!
    else if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
      isMVarOrStructProjGo fuel (argAt e 2)
    else false
private def pushUniqueMVarsGo (src : Array MVarId) :
    Nat → Nat → Array MVarId → Array MVarId
  | 0, _, dst => dst
  | rem + 1, i, dst =>
    if h : i < src.size then
      let mv := src[i]
      pushUniqueMVarsGo src rem (i + 1) (if arrHasMVar dst mv then dst else dst.push mv)
    else dst
private def collectContextMVars (m : MVarId) : MetaM (Array MVarId) := m.withContext do
  let (_, stTgt) ← (Meta.collectMVars (← instM (← m.getType))).run {}
  let seen := pushUniqueMVarsGo stTgt.result stTgt.result.size 0 #[]
  let decls := lctxDecls (← getLCtx)
  let rec go : Nat → Nat → Array MVarId → MetaM (Array MVarId)
    | 0, _, acc => return acc
    | rem + 1, i, acc => do
      if h : i < decls.size then
        let (_, stD) ← (Meta.collectMVars (← instM decls[i].type)).run {}
        go rem (i + 1) (pushUniqueMVarsGo stD.result stD.result.size 0 acc)
      else return acc
  go decls.size 0 seen
private def filterUnassignedGo : List MVarId → MFast (List MVarId)
  | [] => return []
  | g :: gs => do
    let rest ← filterUnassignedGo gs
    if ← isAssignedMF g then return rest else return g :: rest
private def allGoalsPropGo : List MVarId → MFast Bool
  | [] => return true
  | g :: gs => do
    let ok ← liftMF (g.withContext do isProp (← instM (← g.getType)))
    if ok then allGoalsPropGo gs else return false
private def allMVarsInPre (preMVars mvs : Array MVarId) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if h : i < mvs.size then arrHasMVar preMVars mvs[i] && allMVarsInPre preMVars mvs rem (i + 1)
    else true
private def collectSpatialHypsGo (decls : Array LocalDecl) :
    Nat → Nat → Array (LocalDecl × Expr × Expr) → MFast (Array (LocalDecl × Expr × Expr))
  | 0, _, acc => return acc
  | rem + 1, i, acc => do
    if h : i < decls.size then
      let d := decls[i]
      let acc ← if d.isAuxDecl then pure acc
        else match ← liftMF (do FC.spatialView? (← instM d.type)) with
          | some (p, m) => pure (acc.push (d, p, m))
          | none => pure acc
      collectSpatialHypsGo decls rem (i + 1) acc
    else return acc
private def sameMemMF (a b : Expr) : MFast Bool :=
  if a == b then return true else liftMF (withNewMCtxDepth (isDefEq a b))
private def matchWholeSpatialGo (g : MVarId) (gTy gPred gMem : Expr)
    (hyps : Array (LocalDecl × Expr × Expr)) : Nat → Nat → MFast Bool
  | 0, _ => return false
  | rem + 1, i => do
    if h : i < hyps.size then
      let (d, dPred, dMem) := hyps[i]
      if ← sameMemMF gMem dMem then
        if ← liftMF (tryDefEqDefault gPred dPred) then
          let dTyInst ← instMF d.type
          let gTyInst ← instMF gTy
          if ← liftMF (tryDefEqDefault gTyInst dTyInst) then assignMF g d.toExpr
          return true
      matchWholeSpatialGo g gTy gPred gMem hyps rem (i + 1)
    else return false
private def findUniqueAtomDefEq (ga : Expr) (dAtoms : Array Expr) :
    Nat → Nat → Option Expr → MFast (Option Expr)
  | 0, _, cand? => return cand?
  | rem + 1, i, cand? => do
    if h : i < dAtoms.size then
      let a := dAtoms[i]
      let ok ← liftMF do
        let s ← saveState
        let r ← withDefault (isDefEq ga a)
        restoreState s
        return r
      if ok then
        if cand?.isSome then return none
        findUniqueAtomDefEq ga dAtoms rem (i + 1) (some a)
      else findUniqueAtomDefEq ga dAtoms rem (i + 1) cand?
    else return cand?
private def matchGoalAtomsGo (gAtoms dAtoms : Array Expr) : Nat → Nat → Bool → MFast Bool
  | 0, _, hit => return hit
  | rem + 1, i, hit => do
    if h : i < gAtoms.size then
      let ga ← instMF gAtoms[i]
      let hit ← if !ga.hasExprMVar then pure hit
        else match ← findUniqueAtomDefEq ga dAtoms dAtoms.size 0 none with
          | some winA => if ← liftMF (tryDefEqDefault ga winA) then pure true else pure hit
          | none => pure hit
      matchGoalAtomsGo gAtoms dAtoms rem (i + 1) hit
    else return hit
private def matchSplitSpatialGo (g : MVarId) (gTy gPred gMem : Expr) (gUnf? : Option Expr)
    (gAtoms : Array Expr) (hyps : Array (LocalDecl × Expr × Expr)) : Nat → Nat → MFast Bool
  | 0, _ => return false
  | rem + 1, i => do
    if h : i < hyps.size then
      let (d, dPred, dMem) := hyps[i]
      if ← sameMemMF gMem dMem then
        let dUnf? ← liftMF (unfoldPredHeadOnce? dPred)
        let dAtoms := splitJoinSepAtoms (dUnf?.getD dPred)
        let hit0 ← matchGoalAtomsGo gAtoms dAtoms gAtoms.size 0 false
        let hit ← if hit0 then pure true
          else match gUnf?, dUnf? with
            | some gUnf, some dUnf => liftMF (tryDefEqDefault gUnf dUnf)
            | _, _ => pure false
        if hit then
          let gPredNow ← instMF gPred
          if !gPredNow.hasExprMVar then
            liftMF do
              let sc ← FC.mkSepCtx (← inferType dMem)
              if let some eq? ← sc.provePermEq? dPred gPredNow then
                let pf := mkPropHint (← FC.castHeap d.toExpr eq? dMem) (← instM gTy)
                assignM g pf
          return true
      matchSplitSpatialGo g gTy gPred gMem gUnf? gAtoms hyps rem (i + 1)
    else return false
private def findUniquePropHypGo (gTy : Expr) (lctxArr : Array LocalDecl) :
    Nat → Nat → Option LocalDecl → MFast (Option LocalDecl)
  | 0, _, matchD => return matchD
  | rem + 1, i, matchD => do
    if h : i < lctxArr.size then
      let d := lctxArr[i]
      if d.isAuxDecl then findUniquePropHypGo gTy lctxArr rem (i + 1) matchD
      else do
        let dTy ← instMF d.type
        if dTy.hasExprMVar then findUniquePropHypGo gTy lctxArr rem (i + 1) matchD
        else
          let ok ← liftMF do
            let saved ← saveState
            let r ← withDefault (isDefEq gTy dTy)
            restoreState saved
            return r
          if ok then
            if matchD.isSome then return none
            findUniquePropHypGo gTy lctxArr rem (i + 1) (some d)
          else findUniquePropHypGo gTy lctxArr rem (i + 1) matchD
    else return matchD
private def matchConjSpatialAtoms (cPred : Expr) (cUnf? : Option Expr) (dAtoms : Array Expr) :
    Nat → Nat → MFast Bool
  | 0, _ => return false
  | rem + 1, i => do
    if h : i < dAtoms.size then
      let a := dAtoms[i]
      if ← liftMF (tryDefEqDefault cPred a) then return true
      if let some cUnf := cUnf? then
        let cAtoms := splitJoinSepAtoms cUnf
        if cAtoms.size == 1 then
          if ← liftMF (tryDefEqDefault cAtoms[0]! a) then return true
      matchConjSpatialAtoms cPred cUnf? dAtoms rem (i + 1)
    else return false
private def matchConjSpatialHyps (cPred cMem : Expr) (hyps : Array (LocalDecl × Expr × Expr)) :
    MFast Bool := do
  let rec wholeGo : Nat → Nat → MFast Bool
    | 0, _ => return false
    | rem + 1, i => do
      if h : i < hyps.size then
        let (_, dPred, dMem) := hyps[i]
        if ← sameMemMF cMem dMem then
          if ← liftMF (tryDefEqDefault cPred dPred) then return true
        wholeGo rem (i + 1)
      else return false
  if ← wholeGo hyps.size 0 then return true
  let cUnf? ← liftMF (unfoldPredHeadOnce? cPred)
  let rec splitGo : Nat → Nat → MFast Bool
    | 0, _ => return false
    | rem + 1, i => do
      if h : i < hyps.size then
        let (_, dPred, dMem) := hyps[i]
        if ← sameMemMF cMem dMem then
          let dUnf? ← liftMF (unfoldPredHeadOnce? dPred)
          let dAtoms := splitJoinSepAtoms (dUnf?.getD dPred)
          if ← matchConjSpatialAtoms cPred cUnf? dAtoms dAtoms.size 0 then return true
        splitGo rem (i + 1)
      else return false
  splitGo hyps.size 0
private def unifyAndConjunctsGo (conjs : Array Expr) (hyps : Array (LocalDecl × Expr × Expr)) :
    Nat → Nat → Bool → MFast Bool
  | 0, _, ch => return ch
  | rem + 1, i, ch => do
    if h : i < conjs.size then
      let c ← instMF conjs[i]
      let ch' ← match c.eq? with
        | some (_, lhs, rhs) =>
          if (isMVarOrStructProjGo 16 lhs && !rhs.hasExprMVar) ||
              (isMVarOrStructProjGo 16 rhs && !lhs.hasExprMVar) then
            if ← liftMF (tryDefEqDefault lhs rhs) then pure true else pure ch
          else pure ch
        | none =>
          match ← liftMF (FC.spatialView? c) with
          | some (cPred, cMem) =>
            if c.hasExprMVar then
              if ← matchConjSpatialHyps cPred cMem hyps then pure true else pure ch
            else pure ch
          | none => pure ch
      unifyAndConjunctsGo conjs hyps rem (i + 1) ch'
    else return ch
private def unifyOneJoinGoal (g : MVarId) (lctxArr : Array LocalDecl)
    (hyps : Array (LocalDecl × Expr × Expr)) : MFast Bool := do
  if ← isAssignedMF g then return false
  let gTy ← instMF (← liftMF g.getType)
  if let some (_, lhs, rhs) := gTy.eq? then
    if (isMVarOrStructProjGo 16 lhs && !rhs.hasExprMVar) ||
        (isMVarOrStructProjGo 16 rhs && !lhs.hasExprMVar) then
      if ← liftMF (tryDefEqDefault lhs rhs) then
        let lhs' ← instMF lhs
        if !lhs'.hasExprMVar then
          assignMF g (← liftMF (mkEqRefl lhs'))
          return true
  if let some (gPred, gMem) ← liftMF (FC.spatialView? gTy) then
    if gTy.hasExprMVar then
      if ← matchWholeSpatialGo g gTy gPred gMem hyps hyps.size 0 then return true
      let gUnf? ← liftMF (unfoldPredHeadOnce? gPred)
      let gAtoms := splitJoinSepAtoms (gUnf?.getD gPred)
      if ← matchSplitSpatialGo g gTy gPred gMem gUnf? gAtoms hyps hyps.size 0 then return true
  if gTy.hasExprMVar then
    if ← isPropMF gTy then
    if let some d ← findUniquePropHypGo gTy lctxArr lctxArr.size 0 none then
      if ← liftMF (do tryDefEqDefault gTy (← instM d.type)) then
        assignMF g d.toExpr
        return true
  if gTy.consumeMData.isAppOfArity ``And 2 && gTy.hasExprMVar then
    let conjs := collectJoinAndConjunctsGo 64 gTy #[]
    return ← unifyAndConjunctsGo conjs hyps conjs.size 0 false
  return false
private def unifyJoinPassList (lctxArr : Array LocalDecl) (hyps : Array (LocalDecl × Expr × Expr)) :
    List MVarId → Bool → MFast Bool
  | [], ch => return ch
  | g :: gs, ch => do
    let hit ← unifyOneJoinGoal g lctxArr hyps
    unifyJoinPassList lctxArr hyps gs (ch || hit)
private def runJoinUnifyRounds (lctxArr : Array LocalDecl)
    (hyps : Array (LocalDecl × Expr × Expr)) (gsCur : List MVarId) : Nat → MFast (List MVarId)
  | 0 => filterUnassignedGo gsCur
  | rem + 1 => do
    if ← unifyJoinPassList lctxArr hyps gsCur false then
      runJoinUnifyRounds lctxArr hyps gsCur rem
    else filterUnassignedGo gsCur
private def etaExpandFreshGo (freshMVs : Array MVarId) : Nat → Nat → Bool → MFast Bool
  | 0, _, exp => return exp
  | rem + 1, i, exp => do
    if h : i < freshMVs.size then
      let mv := freshMVs[i]
      let exp' ← if ← isAssignedMF mv then pure exp
        else if ← liftMF (etaExpandStructMVarGo 3 mv) then pure true else pure exp
      etaExpandFreshGo freshMVs rem (i + 1) exp'
    else return exp
private def resolveJoinSubgoals (m : MVarId) (preMVars : Array MVarId)
    (gs0 : List MVarId) (unifyGhost : Bool) : MetaM (List MVarId) := m.withContext <| runMFast do
  let checkRem (gs : List MVarId) : MFast Unit := do
    unless ← allGoalsPropGo gs do
      failMF (MessageData.ofFormat "applyJoinHyp?: unresolved non-proof argument")
    let remMVs ← collectUnassignedNonPropMVarsGo gs #[]
    unless allMVarsInPre preMVars remMVs remMVs.size 0 do
      failMF (MessageData.ofFormat "applyJoinHyp?: unresolved non-proof argument")
  let gs ← filterUnassignedGo gs0
  if !unifyGhost then checkRem gs; return gs
  let freshMVs ← collectUnassignedNonPropMVarsGo gs #[]
  let lctxArr := lctxDecls (mCtx (← read)).lctx
  let hyps ← collectSpatialHypsGo lctxArr lctxArr.size 0 #[]
  let gs1 ← runJoinUnifyRounds lctxArr hyps gs 4
  let gs2 ← if ← etaExpandFreshGo freshMVs freshMVs.size 0 false then
      runJoinUnifyRounds lctxArr hyps gs1 4
    else pure gs1
  checkRem gs2
  return gs2
private def findJoinCandGo (j : FVarId) (unifyGhost : Bool) (decls : Array LocalDecl) :
    Nat → Nat → Array LocalDecl → MetaM (Option Expr)
  | 0, _, #[d] => return some d.toExpr
  | 0, _, _ => return none
  | rem + 1, i, cands => do
    if h : i < decls.size then
      let d := decls[i]
      let concl ← forallTelescopeReducing d.type fun _ c => pure c
      let head := if unifyGhost then (FC.Head.reduceSmall concl).consumeMData.getAppFn
        else concl.getAppFn
      let cands' := if head == .fvar j then cands.push d else cands
      findJoinCandGo j unifyGhost decls rem (i + 1) cands'
    else match cands with | #[d] => return some d.toExpr | _ => return none
private def etaExpandMetaArgsGo (mvars : Array Expr) : Nat → Nat → MetaM Unit
  | 0, _ => pure ()
  | rem + 1, i => do
    if h : i < mvars.size then
      let id := mvars[i].mvarId!
      unless ← isAssignedM id do
        unless ← isProp (← instM (← id.getType)) do
          discard <| etaExpandStructMVarGo 3 id
      etaExpandMetaArgsGo mvars rem (i + 1)
private def collectUnassignedMVarList (mvars : Array Expr) :
    Nat → Nat → List MVarId → MetaM (List MVarId)
  | 0, _, acc => return acc.reverse
  | rem + 1, i, acc => do
    if h : i < mvars.size then
      let id := mvars[i].mvarId!
      let acc' := if ← isAssignedM id then acc else id :: acc
      collectUnassignedMVarList mvars rem (i + 1) acc'
    else return acc.reverse
private def dsimpJoinGoals (m : Sym.DSimp.Methods) : List MVarId → Sym.SymM (List MVarId)
  | [] => return []
  | g :: gs => do
    let g' ← g.withContext do
      let t ← instM (← g.getType)
      let t' ← Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs t)) (methods := m)
      if t' != t then g.replaceTargetDefEq t' else pure g
    return g' :: (← dsimpJoinGoals m gs)
@[noinline, nospecialize] private def tryMetaOpt {α : Type} (act : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  try some <$> act catch _ => restoreState s; return none

/-- Apply a join/loop hypothesis (or explicit `proof?`) to a continuation-jump goal `m`. -/
public def applyJoinHypWith? (m : MVarId) (proof? : Option Expr := none)
    (unifyGhost : Bool := true) : Sym.SymM (Option (List MVarId)) := m.withContext do
  let some gs ← withDefault do
    let pf? ← match proof? with
      | some p => pure (some p)
      | none =>
        let ty0 ← instM (← m.getType)
        let ty := if unifyGhost then FC.Head.reduceSmall ty0 else ty0
        let .fvar j := ty.getAppFn | pure none
        let skipPost ← if unifyGhost then
            pure ((← instM (← inferType (.fvar j))).consumeMData.isAppOf ``LeanQbe.T.Post)
          else pure false
        if skipPost then pure none
        else
          let decls := lctxDecls (← getLCtx)
          findJoinCandGo j unifyGhost decls decls.size 0 #[]
    let some pf := pf? | return (none : Option (List MVarId))
    if !unifyGhost then
      tryMetaOpt do
        let gs ← runMFast (filterUnassignedGo (← m.apply pf))
        unless ← runMFast (allGoalsPropGo gs) do
          failStr "applyJoinHyp?: unresolved non-proof argument"
        pure gs
    else
      let preMVars ← collectContextMVars m
      tryMetaOpt do
        let s ← saveState
        let gs ← try m.apply pf
          catch _ =>
            restoreState s
            let (mvars, _, concl) ← forallMetaTelescopeReducing (← instM (← inferType pf))
            etaExpandMetaArgsGo mvars mvars.size 0
            unless ← withDefault (isDefEq concl (← instM (← m.getType))) do
              failStr "applyJoinHyp?: conclusion mismatch"
            assignM m (mkAppN pf mvars)
            collectUnassignedMVarList mvars mvars.size 0 []
        resolveJoinSubgoals m preMVars gs true
    | return none
  let dsimpMethods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >> Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch
  }
  return some (← dsimpJoinGoals dsimpMethods gs)
private def applyJoinHyp? (m : MVarId) : Sym.SymM (Option (List MVarId)) :=
  applyJoinHypWith? m none false
@[noinline, nospecialize] private def withFstepTrace {α : Type}
    (hdr : Except Exception α → GrindTacticM MessageData) (k : GrindTacticM α) :
    GrindTacticM α :=
  withTraceNode `fstep hdr k
@[noinline, nospecialize] private def mapListG {α β : Type} (f : α → GrindTacticM β) :
    List α → GrindTacticM (List β)
  | [] => return []
  | x :: xs => return (← f x) :: (← mapListG f xs)

/-- Internalise the new declarations of `gs` into `g`'s E-graph. -/
public def childGoals (g : Meta.Grind.Goal) (parent : LocalContext) (gs : List MVarId) :
    GrindTacticM (List Meta.Grind.Goal) :=
  withFstepTrace (fun _ => return MessageData.ofFormat s!"child goals: {gs.length}") do
    mapListG (childGoal g parent) gs

-- Tag-encoded `StepResult` avoids leaking a private inductive into pub `.olean`.
-- tag: 0 = notSteppable, 1 = stepped (goals), 2 = stuck (report)
private abbrev StepResult := UInt8 × List Meta.Grind.Goal × MessageData
@[inline] private def srNotSteppable : StepResult := (0, [], .nil)
@[inline] private def srStepped (gs : List Meta.Grind.Goal) : StepResult := (1, gs, .nil)
@[inline] private def srStuck (msg : MessageData) : StepResult := (2, [], msg)
private def runMemStep (g : Meta.Grind.Goal) (k : FC.GrindContextM Expr) :
    GrindTacticM StepResult := do
  let b : Elab.Tactic.Grind.SavedState ← saveState
  try return srStepped (← FC.runSessionOn g {} k)
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    restoreState b
    return srStuck e.toMessageData

/-- Hook for in-`Grind` `Expr.jnz` stepping + `FastPropBv`/bounded-Grind dead-branch pruning
(registered by `C0StepperCore`). -/
public initialize jnzStepHookRef :
    IO.Ref (Meta.Grind.Goal → Array Expr → Expr → GrindTacticM (Option (List Meta.Grind.Goal))) ←
  IO.mkRef fun _ _ _ => pure none
private def tryUnfoldFuncWpRo (g : Meta.Grind.Goal) (ty0 : Expr) (nm : Name) (argIdx : Nat) :
    GrindTacticM (Option StepResult) := do
  unless ty0.isAppOf nm && ty0.getAppNumArgs > argIdx do return none
  let parent := (← g.mvarId.getDecl).lctx
  let some c := (argAt ty0 argIdx).consumeMData.getAppFn.constName? | return none
  let m1 ← Meta.unfoldTarget g.mvarId nm
  return some (srStepped (← childGoals g parent [← Meta.unfoldTarget m1 c]))

-- 1-arg `BaseIO` monad compression for `GrindTacticM` (`GTFast`).
private abbrev GTEnv :=
  Elab.Tactic.Grind.Context × IO.Ref Elab.Tactic.Grind.State × Elab.Term.Context ×
  IO.Ref Elab.Term.State × Meta.Context × IO.Ref Meta.State × Core.Context ×
  IO.Ref Core.State × IO.Ref (Option Exception)
private abbrev GTFast := ReaderT GTEnv BaseIO
@[noinline, nospecialize] private def runGTFast {α : Type} (k : GTFast α) : GrindTacticM α :=
  fun gCtx gSt tCtx tSt mCtx mSt cCtx cSt => do
    let errRef ← IO.mkRef (none : Option Exception)
    let r ← k (gCtx, gSt, tCtx, tSt, mCtx, mSt, cCtx, cSt, errRef)
    if let some ex ← errRef.get then throw ex
    return r
@[noinline, nospecialize] private def liftGT {α : Type} [Inhabited α] (act : GrindTacticM α) :
    GTFast α := fun e => do
  if (← e.2.2.2.2.2.2.2.2.get).isSome then return default
  match ← (act e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1
      e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1).toBaseIO with
  | .ok a => return a
  | .error ex => e.2.2.2.2.2.2.2.2.set (some ex); return default
@[noinline, nospecialize] private def liftMetaGT {α : Type} [Inhabited α] (act : MetaM α) :
    GTFast α := fun e => do
  if (← e.2.2.2.2.2.2.2.2.get).isSome then return default
  match ← (act e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1).toBaseIO with
  | .ok a => return a
  | .error ex => e.2.2.2.2.2.2.2.2.set (some ex); return default

/-- One hybrid step on a Grind goal (`sym =>` mode). -/
private def fstepGoal (g : Meta.Grind.Goal) (using? : Option Expr := none)
    (unrollGroup : Bool := true) : GrindTacticM StepResult := runGTFast do
  if let some (args, e) ← liftMetaGT (g.mvarId.withContext (wpHead? g.mvarId)) then
    if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      let ea := e.getAppArgs
      return ← liftGT (runMemStep g (stepLoad args ea[3]! ea[4]! ea[5]! using?))
    if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let ea := e.getAppArgs
      return ← liftGT (runMemStep g (stepStore args ea[3]! ea[4]! ea[5]! ea[6]! using?))
    if !unrollGroup && e.isAppOf ``LeanQbe.T.Expr.group then return srNotSteppable
    if using?.isNone && e.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      let hook ← jnzStepHookRef.get
      if let some gs ← liftGT (hook g args e) then return srStepped gs
  let ty0 ← liftMetaGT <| g.mvarId.withContext do
    return (← instM (← g.mvarId.getType)).cleanupAnnotations
  if let some r ← liftGT (tryUnfoldFuncWpRo g ty0 ``LeanQbe.T.Func.wpRo 4) then return r
  if let some r ← liftGT (tryUnfoldFuncWpRo g ty0 ``LeanQbe.T.Func.wpRoInd 5) then return r
  let env := (← (← read).2.2.2.2.2.2.2.1.get).env
  if env.contains (headNm "head_wpRo_roAddr") then
    let roMatch? ← liftMetaGT <| g.mvarId.withContext do
      if let some (ra, e) ← wpRoHead? g.mvarId then pure (some (ra, e, false))
      else if let some (ra, e) ← wpRoIndHead? g.mvarId then pure (some (ra, e, true))
      else pure none
    if let some (roArgs, e, isInd) := roMatch? then
      let ro := roArgs[0]!
      let psi? := if isInd then some roArgs[2]! else none
      let m := if isInd then roArgs[7]! else roArgs[6]!
      let roMem := mkApp (mkConst ``LeanQbe.T.RoState.mem) ro
      if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
        let ea := e.getAppArgs
        let rMem ← liftGT (runMemStep g
          (stepLoad roArgs ea[3]! ea[4]! ea[5]! using? (some (ro, psi?, m, false, none))))
        if rMem.1 == 1 then return rMem
        let roDisj? ← liftMetaGT (g.mvarId.withContext (findRoDisjHyp m roMem))
        return ← liftGT (runMemStep g
          (stepLoad roArgs ea[3]! ea[4]! ea[5]! using? (some (ro, psi?, roMem, true, roDisj?))))
      if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
        let ea := e.getAppArgs
        let roDisj? ← liftMetaGT (g.mvarId.withContext (findRoDisjHyp m roMem))
        return ← liftGT (runMemStep g
          (stepStore roArgs ea[3]! ea[4]! ea[5]! ea[6]! using? (some (ro, psi?, roDisj?))))
      if !unrollGroup && e.isAppOf ``LeanQbe.T.Expr.group then return srNotSteppable
      if using?.isNone then
        let parent := (← liftMetaGT g.mvarId.getDecl).lctx
        let gs? ← liftGT <| try
          some <$> Tactic.run g.mvarId (Tactic.withoutRecover do
            unless ← stepWpRoNonMem g.mvarId roArgs e unrollGroup (isInd := isInd) do
              failStr "fstep (wpRo): no step applies")
        catch _ => pure none
        if let some gs := gs? then
          if gs != [g.mvarId] then return srStepped (← liftGT (childGoals g parent gs))
        return srNotSteppable
  if let some u := using? then
    let _ : Unit ← liftMetaGT
      (failExpr "fstep: `using " u "` applies to loads and stores; the next step is not one")
    return srNotSteppable
  let parent := (← liftMetaGT g.mvarId.getDecl).lctx
  let joined? ← liftGT <| withFstepTrace (fun _ => return MessageData.ofFormat "join hypothesis") do
    Elab.Tactic.Grind.liftGrindM (applyJoinHyp? g.mvarId)
  if let some gs := joined? then return srStepped (← liftGT (childGoals g parent gs))
  let gs? ← liftGT <| withFstepTrace (fun _ => return MessageData.ofFormat "c0_hstep") do
    try
      some <$> Tactic.run g.mvarId (Tactic.withoutRecover do
        match ← FC.HeadCore.headStepOnceRes { unrollGroup } with
        | .progressed => pure ()
        | .stuck => failStr "c0_hstep: no step applies"
        | .memFailed msg => failMsg msg)
    catch e =>
      trace[framecalc.match] "fstep: c0_hstep failed: {e.toMessageData}"
      pure none
  let some gs := gs? | return srNotSteppable
  if gs == [g.mvarId] then return srNotSteppable
  return srStepped (← liftGT (childGoals g parent gs))

public def runFtacticImpl (seq : TSyntax ``Parser.Tactic.tacticSeq) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId (Tactic.evalTactic seq)
  Elab.Tactic.Grind.replaceMainGoal (← mapListG (childGoal g parent) gs)
private def normExitGoal (g : Meta.Grind.Goal) : GrindTacticM Meta.Grind.Goal := do
  match ← Tactic.run g.mvarId (do setGoals [← FC.Head.normStoppedGoal (← getMainGoal)]) with
  | [m1] => return { g with mvarId := m1 }
  | _ => return g

public def runFstepImpl (u : Option Term) (normExit : Bool := true) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let using? ← g.mvarId.withContext do u.mapM (fun t => FC.elabUsing t)
  let r ← g.mvarId.withContext (fstepGoal g using?)
  if r.1 == 1 then
    let gs ← if normExit then mapListG normExitGoal r.2.1 else pure r.2.1
    Elab.Tactic.Grind.replaceMainGoal gs
  else if r.1 == 0 then failStr "fstep: nothing to step"
  else failMsg r.2.2
private def hasAtLeastTwoStepsGo : Nat → Expr → Nat → Bool
  | 0, _, seen => seen ≥ 2
  | fuel + 1, e, seen =>
    if seen ≥ 2 then true
    else
      let e := FC.HeadCore.peelBlocksGet e
      if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
        match e.appArg! with
        | .lam _ _ b _ => hasAtLeastTwoStepsGo fuel b (seen + 1)
        | _ => seen + 1 ≥ 2
      else if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
        hasAtLeastTwoStepsGo fuel e.appArg! (seen + 1)
      else false

/-- Hoist a compound postcondition `Q` of a `wp`/`wpRo`/`wpRoInd` goal into a single `.implDetail`
`let Q_fc := Q` ONCE before `fsteps`. -/
public def hoistWpPostForFsteps? (g : Meta.Grind.Goal) :
    GrindTacticM (Meta.Grind.Goal × Option (FVarId × Expr)) := do
  unless FC.framecalc.compactSteps.get (← getOptions) do return (g, none)
  let res? ← g.mvarId.withContext do
    let ty := (← instM (← g.mvarId.getType)).cleanupAnnotations
    let idxPair? : Option (Nat × Nat) :=
      if ty.isAppOfArity ``LeanQbe.T.wp 6 then some (2, 4)
      else if ty.isAppOfArity ``LeanQbe.T.wpRo 7 then some (3, 5)
      else if ty.isAppOfArity ``LeanQbe.T.wpRoInd 8 then some (4, 6)
      else none
    let some (qIdx, eIdx) := idxPair? | return none
    let args := ty.getAppArgs
    let Q := args[qIdx]!
    if Q.isFVar || Q.isConst || Q.isMVar || Q.hasExprMVar then return none
    unless hasAtLeastTwoStepsGo 4 args[eIdx]! 0 do return none
    if (← Q.numObjs) < 60 then return none
    let mDef ← g.mvarId.define (← MonadQuotation.addMacroScope `Q_fc) (← inferType Q) Q
    let (qFv, mIntro) ← mDef.intro1P
    let ty' := mkAppN ty.getAppFn (args.set! qIdx (.fvar qFv))
    let mChanged ← mIntro.withContext (mIntro.replaceTargetDefEq ty')
    let d ← mChanged.getDecl
    let mClean ← mkFreshExprMVarAt (d.lctx.setKind qFv .implDetail) d.localInstances d.type
      .syntheticOpaque d.userName
    assignM mChanged mClean
    return some (mClean.mvarId!, qFv, Q)
  match res? with
  | some (mNew, qFv, Q) => return ({ g with mvarId := mNew }, some (qFv, Q))
  | none => return (g, none)

/-- Unfold and clear a hoisted `Q_fc` postcondition on a residual goal at `fsteps` exit. -/
public def unhoistWpPostAtExit (g : Meta.Grind.Goal) (qFv : FVarId) (Q : Expr) :
    GrindTacticM Meta.Grind.Goal := do
  let mNew ← Elab.Tactic.Grind.liftGrindM <| g.mvarId.withContext do
    let mut cur := g.mvarId
    let tgt ← instM (← cur.getType)
    if tgt.containsFVar qFv then
      let tgt1 := (tgt.replace fun s => if s == .fvar qFv then some Q else none).headBeta
      let tgt2 ← if (← wpHead? cur).isNone then normC0Term tgt1 else pure tgt1
      cur ← cur.replaceTargetDefEq tgt2
    cur.tryClear qFv
  return { g with mvarId := mNew }
private def isWpExitTarget (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  let ty := (← instM (← mvarId.getType)).cleanupAnnotations
  return ty.isAppOf ``LeanQbe.T.wp || ty.isAppOf ``LeanQbe.T.wpRo ||
    ty.isAppOf ``LeanQbe.T.wpRoInd || ty.isAppOf ``LeanQbe.T.Func.wp ||
    ty.isAppOf ``LeanQbe.T.Func.wpRo || ty.isAppOf ``LeanQbe.T.Func.wpRoInd
private def stripForallBodyGo : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, e => match e.consumeMData with
    | .forallE _ _ b _ => stripForallBodyGo fuel b
    | other => other
private def arrHasFVar (arr : Array FVarId) (x : FVarId) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | rem + 1, i => if h : i < arr.size then (arr[i] == x) || go rem (i + 1) else false
  go arr.size 0
private def exprMentionsAnyFVar (e : Expr) (arr : Array FVarId) : Bool :=
  let rec go : Nat → Nat → Bool
    | 0, _ => false
    | rem + 1, i =>
      if h : i < arr.size then e.containsFVar arr[i] || go rem (i + 1) else false
  go arr.size 0
private def eraseFVarsMentioned (ty : Expr) (val? : Option Expr) (arr : Array FVarId) :
    Array FVarId × Bool :=
  let rec go : Nat → Nat → Array FVarId → Bool → Array FVarId × Bool
    | 0, _, out, ch => (out, ch)
    | rem + 1, i, out, ch =>
      if h : i < arr.size then
        let id := arr[i]
        let hit := ty.containsFVar id || (val?.map (·.containsFVar id)).getD false
        if hit then go rem (i + 1) out true else go rem (i + 1) (out.push id) ch
      else (out, ch)
  go arr.size 0 #[] false
private def pruneDeadLivenessStep (decls : Array LocalDecl) (candConts : Array FVarId) :
    Nat → Array FVarId → Array FVarId → MFast (Array FVarId × Array FVarId)
  | 0, dC, dH => return (dC, dH)
  | fuel + 1, dC, dH => do
    let rec scanDecls :
        Nat → Nat → Array FVarId → Array FVarId → Bool → MFast (Array FVarId × Array FVarId × Bool)
      | 0, _, dc, dh, ch => return (dc, dh, ch)
      | rem + 1, i, dc, dh, ch => do
        if h : i < decls.size then
          let d := decls[i]
          if arrHasFVar dc d.fvarId || arrHasFVar dh d.fvarId then
            scanDecls rem (i + 1) dc dh ch
          else
            let ty ← instMF d.type
            let val? ← match d.value? with | some v => some <$> instMF v | none => pure none
            let (dc', ch1) := eraseFVarsMentioned ty val? dc
            let (dh', ch2) := eraseFVarsMentioned ty val? dh
            scanDecls rem (i + 1) dc' dh' (ch || ch1 || ch2)
        else return (dc, dh, ch)
    let (dC1, dH1, ch1) ← scanDecls decls.size 0 dC dH false
    let lctx := (mCtx (← read)).lctx
    let rec filterHyps : Nat → Nat → Array FVarId → Bool → MFast (Array FVarId × Bool)
      | 0, _, out, ch => return (out, ch)
      | rem + 1, i, out, ch => do
        if h : i < dH1.size then
          let hid := dH1[i]
          let keep ← match lctx.find? hid with
            | none => pure true
            | some hd =>
              let hTy ← instMF hd.type
              let stillDead := exprMentionsAnyFVar hTy dC1
              let rec revived : Nat → Nat → Bool
                | 0, _ => false
                | r + 1, j =>
                  if hj : j < candConts.size then
                    let cid := candConts[j]
                    (!arrHasFVar dC1 cid && hTy.containsFVar cid) || revived r (j + 1)
                  else false
              pure (stillDead && !revived candConts.size 0)
          if keep then filterHyps rem (i + 1) (out.push hid) ch
          else filterHyps rem (i + 1) out true
        else return (out, ch)
    let (dH2, ch2) ← filterHyps dH1.size 0 #[] false
    if ch1 || ch2 then pruneDeadLivenessStep decls candConts fuel dC1 dH2 else return (dC1, dH2)

/-- Prune dead join-continuation (`Cont`) local declarations and their companion guard hyps. -/
public def pruneDeadContsOnGoal (mvarId : MVarId) (entryFVars : Std.HashSet FVarId) :
    MetaM (MVarId × Array FVarId) := mvarId.withContext <| runMFast do
  let lctx := (mCtx (← read)).lctx
  let decls := lctxDecls lctx
  let tgt ← instMF (← liftMF mvarId.getType)
  let rec findConts : Nat → Nat → Array FVarId → MFast (Array FVarId)
    | 0, _, acc => return acc
    | rem + 1, i, acc => do
      if h : i < decls.size then
        let d := decls[i]
        let acc' ← if d.isAuxDecl || d.isLet ||
            (entryFVars.contains d.fvarId && !d.userName.hasMacroScopes) ||
            tgt.containsFVar d.fvarId then pure acc
          else if (← instMF d.type).cleanupAnnotations.isAppOf ``LeanQbe.T.Cont then
            pure (acc.push d.fvarId)
          else pure acc
        findConts rem (i + 1) acc'
      else return acc
  let candConts ← findConts decls.size 0 #[]
  if candConts.isEmpty then return (mvarId, #[])
  let rec findHyps : Nat → Nat → Array FVarId → MFast (Array FVarId)
    | 0, _, acc => return acc
    | rem + 1, i, acc => do
      if h : i < decls.size then
        let d := decls[i]
        let acc' ← if d.isAuxDecl || d.isLet || arrHasFVar candConts d.fvarId ||
            (entryFVars.contains d.fvarId && !d.userName.hasMacroScopes) ||
            tgt.containsFVar d.fvarId then pure acc
          else
            let ty ← instMF d.type
            if exprMentionsAnyFVar ty candConts then
              if (← isPropMF ty) && exprMentionsAnyFVar (stripForallBodyGo 64 ty) candConts then
                pure (acc.push d.fvarId)
              else pure acc
            else pure acc
        findHyps rem (i + 1) acc'
      else return acc
  let candHyps ← findHyps decls.size 0 #[]
  let (deadConts, deadHyps) ← pruneDeadLivenessStep decls candConts
    (candConts.size + candHyps.size + 1) candConts candHyps
  if deadConts.isEmpty && deadHyps.isEmpty then return (mvarId, #[])
  let rec clearRev : Nat → MVarId → Array FVarId → MFast (MVarId × Array FVarId)
    | 0, cur, cleared => return (cur, cleared)
    | rem + 1, cur, cleared => do
      if h : rem < decls.size then
        let fid := decls[rem].fvarId
        if arrHasFVar deadConts fid || arrHasFVar deadHyps fid then
          let next ← liftMF (cur.tryClear fid)
          if next != cur then clearRev rem next (cleared.push fid)
          else clearRev rem cur cleared
        else clearRev rem cur cleared
      else return (cur, cleared)
  clearRev decls.size mvarId #[]

/-- Clean up residual `fsteps` / `Ws` unfocus goals. -/
public def foldPkChains (g : Meta.Grind.Goal) (entryFVars : Std.HashSet FVarId)
    (doFoldPk : Bool := true) (pruneDeadConts : Bool := false) (foldOnWp : Bool := false) :
    GrindTacticM (Option Meta.Grind.Goal) := do
  let mut cur := g.mvarId
  let mut clearedFVars : Array FVarId := #[]
  if pruneDeadConts then
    let (mPruned, cleared) ← Elab.Tactic.Grind.liftGrindM (pruneDeadContsOnGoal cur entryFVars)
    cur := mPruned; clearedFVars := cleared
  let prunedInGrind ← if !clearedFVars.isEmpty then
      Elab.Tactic.Grind.liftGrindM do
        let (hit, _) ← Meta.Grind.GoalM.run g do
          clearedFVars.anyM fun fid => do
            Meta.Grind.alreadyInternalized (← Meta.Grind.shareCommon (.fvar fid))
        return hit
    else pure false
  let mut needRebuild := prunedInGrind
  let runFold ← if doFoldPk then
      if foldOnWp then pure true else pure (!(← Elab.Tactic.Grind.liftGrindM (isWpExitTarget cur)))
    else pure false
  if runFold then
    let eg? := if !clearedFVars.isEmpty then none else some g
    let (mNew?, foldedLCtx) ← Elab.Tactic.Grind.liftGrindM <|
      FC.foldPkOnGoal cur .wildcard (egoal? := eg?) (entryFVars? := some entryFVars)
    match mNew? with
    | none => return none
    | some mNew => cur := mNew; needRebuild := needRebuild || foldedLCtx
  if cur == g.mvarId then return some g
  if needRebuild then
    let g' ← Elab.Tactic.Grind.liftGrindM do
      let g0 ← Meta.Grind.mkGoal cur
      let d ← cur.getDecl
      Meta.Grind.GoalM.run' g0 <| withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx {})
    return some g'
  return some { g with mvarId := cur }
private def traceFstepGoals : List Meta.Grind.Goal → GrindTacticM Unit
  | [] => pure ()
  | g' :: gs => do
    trace[fstep] "{MessageData.ofGoal g'.mvarId}"
    traceFstepGoals gs
private def finishExitGoal (g : Meta.Grind.Goal) (hoistedQ? : Option (FVarId × Expr))
    (entryFVars : Std.HashSet FVarId) (doFoldPk doPruneDeadConts : Bool) :
    GrindTacticM (Option Meta.Grind.Goal) := do
  let g ← normExitGoal g
  let g ← match hoistedQ? with
    | some (qFv, Q) => unhoistWpPostAtExit g qFv Q
    | none => pure g
  if doFoldPk || doPruneDeadConts then
    foldPkChains g entryFVars (doFoldPk := doFoldPk) (pruneDeadConts := doPruneDeadConts)
  else return some g
private def fstepsLoopGo (unrollGroup : Bool) (budget : Nat) (hoistedQ? : Option (FVarId × Expr))
    (entryFVars : Std.HashSet FVarId) (doFoldPk doPruneDeadConts : Bool) :
    Nat → List Meta.Grind.Goal → List Meta.Grind.Goal →
    GrindTacticM (List Meta.Grind.Goal × List Meta.Grind.Goal)
  | 0, todo, doneRev => return (todo, doneRev)
  | _, [], doneRev => return ([], doneRev)
  | fuel + 1, g :: rest, doneRev => do
    Core.checkSystem "fsteps"
    if ← isAssignedM g.mvarId then
      return ← fstepsLoopGo unrollGroup budget hoistedQ? entryFVars doFoldPk doPruneDeadConts
        fuel rest doneRev
    let kind ← g.mvarId.withContext do
      let head ← match ← wpHead? g.mvarId with
        | some (_, e) => pure e.getAppFn
        | none => pure (← instM (← g.mvarId.getType)).getAppFn
      addMessageContext (MessageData.ofExpr head)
    let mark : Except Exception StepResult → MessageData
      | .ok (1, gs, _) => kind ++ MessageData.ofFormat s!" ⟶ {gs.length} goal(s)"
      | .ok (0, _, _) => kind ++ MessageData.ofFormat ": not steppable"
      | .ok (_, _, _) => kind ++ MessageData.ofFormat ": stuck"
      | .error _ => kind ++ MessageData.ofFormat ": failed"
    let h0 ← IO.getNumHeartbeats
    let r ← withFstepTrace (fun r => return mark r) do
      let r ← g.mvarId.withContext (fstepGoal g (unrollGroup := unrollGroup))
      let used := ((← IO.getNumHeartbeats) - h0) / 1000
      if budget > 0 && used > budget then
        failMsg (MessageData.ofFormat "fsteps: a step on" ++ indentD kind ++
          MessageData.ofFormat s!"\nused {used}k heartbeats, over fstep.stepBudget = {budget}k")
      if r.1 == 1 then traceFstepGoals r.2.1
      else if r.1 == 2 then trace[fstep] "{r.2.2}"
      return r
    if r.1 == 1 then
      fstepsLoopGo unrollGroup budget hoistedQ? entryFVars doFoldPk doPruneDeadConts
        fuel (r.2.1 ++ rest) doneRev
    else
      let foldThis := r.1 == 0 && doFoldPk
      let doneRev' ← match ← finishExitGoal g hoistedQ? entryFVars foldThis doPruneDeadConts with
        | some g' => pure (g' :: doneRev)
        | none => pure doneRev
      fstepsLoopGo unrollGroup budget hoistedQ? entryFVars doFoldPk doPruneDeadConts
        fuel rest doneRev'
private def collectEntryFVarsGo :
    List Meta.Grind.Goal → Std.HashSet FVarId → GrindTacticM (Std.HashSet FVarId)
  | [], acc => return acc
  | g :: gs, acc => do collectEntryFVarsGo gs (addLCtxFVars (← g.mvarId.getDecl).lctx acc)

public def runFstepsImpl (unrollGroup : Bool) (budget : Nat) : GrindTacticM Unit := do
  let todo0 ← Elab.Tactic.Grind.getGoals
  let (todo, hoistedQ?) ← match todo0 with
    | [g0] =>
      let (g0', hq?) ← hoistWpPostForFsteps? g0
      pure ([g0'], hq?)
    | _ => pure (todo0, none)
  let opts ← getOptions
  let doFoldPk := FC.framecalc.foldPk.get opts
  let doPruneDeadConts := FC.framecalc.pruneDeadConts.get opts
  let entryFVars ← if doFoldPk || doPruneDeadConts then collectEntryFVarsGo todo {} else pure {}
  let (remTodo, doneRev) ← fstepsLoopGo unrollGroup budget hoistedQ? entryFVars
    doFoldPk doPruneDeadConts 10000 todo []
  let remTodo' ← match hoistedQ? with
    | some (qFv, Q) => mapListG (unhoistWpPostAtExit · qFv Q) remTodo
    | none => pure remTodo
  Elab.Tactic.Grind.setGoals (doneRev.reverse ++ remTodo')

/-! ## `fsteps_straight` (in `sym =>`) & Pure-`MetaM` Guard Tactics (`fguard*`) -/

/-- Run `fsteps_straight` inside `sym =>`. -/
public def runGrindFstepsStraightImpl (strict : Bool := false) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId (FC.HeadCore.runFstepsStraight strict 10000)
  let gs' ← mapListG (fun m => do
    let d ← m.getDecl
    if d.lctx.size == parent.size && lctxExtends parent d.lctx then pure { g with mvarId := m }
    else childGoal g parent m) gs
  Elab.Tactic.Grind.replaceMainGoal gs'
private def mkBoolNotEq (b : Expr) (isTrue : Bool) (pf : Expr) : MetaM (Expr × Expr) := do
  let ty := mkBoolEq b (mkConst (if isTrue then ``Bool.false else ``Bool.true))
  let p := mkApp (mkConst (if isTrue then ``Bool.not_eq_true' else ``Bool.not_eq_false')) b
  return (ty, mkEqMp (← inferType pf) ty p pf)
private def simplifyClosedBvToNatSide (e : Expr) : MetaM Expr := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``BitVec.toNat 2 then
    if let some (_, val) := FC.Head.bvLitVal? (argAt e0 1) then
      let lit := mkNatLit val
      if ← isDefEqDef e0 lit then return lit
  return e
private def cleanNatRelBvLits (ty pf : Expr) : MetaM (Expr × Expr) := do
  let ty0 := ty.consumeMData
  if (ty0.isAppOfArity ``LT.lt 4 || ty0.isAppOfArity ``LE.le 4) &&
      (argAt ty0 0).consumeMData.isConstOf ``Nat then
    let a := argAt ty0 2; let b := argAt ty0 3
    let a' ← simplifyClosedBvToNatSide a
    let b' ← simplifyClosedBvToNatSide b
    if a' != a || b' != b then
      let ty' := mkApp4 ty0.getAppFn (argAt ty0 0) (argAt ty0 1) a' b'
      if ← isDefEqDef ty' ty0 then return (ty', mkPropHint pf ty')
  return (ty, pf)
private def peelCmpEvalBits (e0 : Expr) : Expr :=
  let e := (FC.Head.reduceSmall e0).consumeMData.headBeta.consumeMData
  if e.isAppOfArity ``LeanQbe.T.liftCmp 5 then
    let o := (argAt e 0).consumeMData
    let t := (argAt e 1).consumeMData
    if let some (wE, _) := FC.Head.tyBitsWidthExpr? t then
      mkApp4 (mkConst ``LeanQbe.T.CmpOp.evalBits) o wE
        (FC.Head.reduceSmall (argAt e 3)) (FC.Head.reduceSmall (argAt e 4))
    else e
  else e

public def unwrapNe? (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Ne 3 then some (argAt e 0, argAt e 1, argAt e 2)
  else match e.not? with | some inner => inner.consumeMData.eq? | none => none
private def normalizeEqValType (ty pf : Expr) : MetaM (Expr × Expr) := do
  let ty0 := ty.consumeMData
  let pair? : Option (Name × Expr × Expr × Expr) :=
    match ty0.eq? with
    | some (eqTy, a, b) => some (``Eq, eqTy, a, b)
    | none => (unwrapNe? ty0).map fun (eqTy, a, b) => (``Ne, eqTy, a, b)
  if let some (headNm, eqTy, a, b) := pair? then
    if eqTy.isAppOfArity ``LeanQbe.T.Val 1 then
      if let some (wE, _) := FC.Head.tyBitsWidthExpr? eqTy.appArg! then
        let ty' := mkApp3 (mkConst headNm [.succ .zero]) (mkApp (mkConst ``BitVec) wE) a b
        if ← isDefEqDef ty' ty0 then return (ty', mkPropHint pf ty')
  return (ty, pf)
private def cmpOpLem? : Option Name → Option Name
  | some ``LeanQbe.T.CmpOp.eq  => some ``LeanQbe.T.evalBits_eq_beq
  | some ``LeanQbe.T.CmpOp.ne  => some ``LeanQbe.T.evalBits_ne_bne
  | some ``LeanQbe.T.CmpOp.ult => some ``LeanQbe.T.evalBits_ult_eq
  | some ``LeanQbe.T.CmpOp.ule => some ``LeanQbe.T.evalBits_ule_eq
  | some ``LeanQbe.T.CmpOp.ugt => some ``LeanQbe.T.evalBits_ugt_eq
  | some ``LeanQbe.T.CmpOp.uge => some ``LeanQbe.T.evalBits_uge_eq
  | some ``LeanQbe.T.CmpOp.slt => some ``LeanQbe.T.evalBits_slt_eq
  | some ``LeanQbe.T.CmpOp.sle => some ``LeanQbe.T.evalBits_sle_eq
  | some ``LeanQbe.T.CmpOp.sgt => some ``LeanQbe.T.evalBits_sgt_eq
  | some ``LeanQbe.T.CmpOp.sge => some ``LeanQbe.T.evalBits_sge_eq
  | _ => none
private def normBeqBne? (iffNm : Name) (lhs pf : Expr) : MetaM (Option (Expr × Expr)) := do
  try
    let iff ← mkAppOptM iffNm #[some (argAt lhs 0), some (argAt lhs 1), none,
      some (argAt lhs 2), some (argAt lhs 3)]
    let pf' ← mkAppM ``Iff.mp #[iff, pf]
    return some (← normalizeEqValType (← inferType pf') pf')
  catch _ => return none
private def normBvUltUle? (eqLem : Name) (notConv? : Option Name) (lhs pf : Expr) :
    MetaM (Option (Expr × Expr)) := do
  try
    let hEq := mkApp3 (mkConst eqLem) (argAt lhs 0) (argAt lhs 1) (argAt lhs 2)
    let some (_, _, resTy) := (← inferType hEq).eq? | return none
    let pf1 := mkEqMp (← inferType pf) resTy hEq pf
    match notConv? with
    | none => return some (← cleanNatRelBvLits resTy pf1)
    | some convNm =>
      let pf2 ← mkAppM convNm #[pf1]
      return some (← cleanNatRelBvLits (← inferType pf2) pf2)
  catch _ => return none
private def normBvSltSle? (isSlt isTrue : Bool) (lhs rhs pf : Expr) :
    MetaM (Option (Expr × Expr)) := do
  try
    let aI ← mkAppM ``BitVec.toInt #[argAt lhs 1]
    let bI ← mkAppM ``BitVec.toInt #[argAt lhs 2]
    let rel ← if isSlt then mkAppM ``LT.lt #[aI, bI] else mkAppM ``LE.le #[aI, bI]
    let decEq := mkBoolEq (← mkAppM ``decide #[rel]) rhs
    if ← isDefEqDef decEq (← inferType pf) then
      let pfDec := mkPropHint pf decEq
      if isTrue then
        let pf' ← mkAppM ``of_decide_eq_true #[pfDec]
        return some (← inferType pf', pf')
      let pfNot ← mkAppM ``of_decide_eq_false #[pfDec]
      let iff ← mkAppM (if isSlt then ``Int.not_lt else ``Int.not_le) #[aI, bI]
      let pf' ← mkAppM ``Iff.mp #[iff, pfNot]
      return some (← inferType pf', pf')
    return none
  catch _ => return none
private def normDecideCond? (isTrue : Bool) (pf : Expr) : MetaM (Option (Expr × Expr)) := do
  try
    if isTrue then
      let pf' ← mkAppM ``of_decide_eq_true #[pf]
      return some (← cleanNatRelBvLits (← inferType pf') pf')
    let pfNot ← mkAppM ``of_decide_eq_false #[pf]
    let notTy ← inferType pfNot
    if let some inner := notTy.not? then
      let i0 := inner.consumeMData
      if i0.isAppOfArity ``LT.lt 4 && (argAt i0 0).consumeMData.isConstOf ``Nat then
        let pfLe ← mkAppM ``Nat.le_of_not_lt #[pfNot]
        return some (← cleanNatRelBvLits (← inferType pfLe) pfLe)
      if i0.isAppOfArity ``LE.le 4 && (argAt i0 0).consumeMData.isConstOf ``Nat then
        let pfLt ← mkAppM ``Nat.lt_of_not_le #[pfNot]
        return some (← cleanNatRelBvLits (← inferType pfLt) pfLt)
    return some (notTy, pfNot)
  catch _ => return none
private def normGuardCondProofGo : Nat → Expr → Expr → MFast (Expr × Expr)
  | 0, ty0, pf0 => return (ty0, pf0)
  | fuel + 1, ty0, pf0 => do
    let ty := ty0.consumeMData.headBeta.consumeMData
    let some (eqTy, lhs0, rhs0) := ty.eq? | return (ty0, pf0)
    unless eqTy.consumeMData.isConstOf ``Bool do return (ty0, pf0)
    let rhs := rhs0.consumeMData
    let isTrue ← if rhs.isConstOf ``Bool.true then pure true
      else if rhs.isConstOf ``Bool.false then pure false
      else return (ty0, pf0)
    let lhs1 := peelCmpEvalBits lhs0
    let (lhs, pf) ← if lhs1 != lhs0 then
        let ty1 := mkBoolEq lhs1 rhs
        if ← isDefEqDefMF ty1 ty then pure (lhs1, mkPropHint pf0 ty1)
        else pure (lhs0.consumeMData, pf0)
      else pure (lhs1.consumeMData, pf0)
    if lhs.isAppOfArity ``LeanQbe.T.CmpOp.evalBits 4 then
      if let some lem := cmpOpLem? (argAt lhs 0).consumeMData.getAppFn.constName? then
        let step? ← liftMF <| try
          let hEv := mkApp3 (mkConst lem) (argAt lhs 1) (argAt lhs 2) (argAt lhs 3)
          match (← inferType hEv).eq? with
          | some (_, _, lhs') =>
            let hEq ← mkCongrFun
              (← mkCongrArg (mkApp (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)) hEv) rhs
            let ty' := mkBoolEq lhs' rhs
            pure (some (ty', mkEqMp (← inferType pf) ty' hEq pf))
          | none => pure none
        catch _ => pure none
        if let some (ty', pf') := step? then return ← normGuardCondProofGo fuel ty' pf'
    if lhs.isAppOfArity ``Bool.not 1 then
      let step? ← liftMF <| try some <$> mkBoolNotEq lhs.appArg! isTrue pf catch _ => pure none
      if let some (ty', pf') := step? then return ← normGuardCondProofGo fuel ty' pf'
    if lhs.isAppOfArity ``BEq.beq 4 then
      let nm := if isTrue then ``beq_iff_eq else ``beq_eq_false_iff_ne
      if let some r ← liftMF (normBeqBne? nm lhs pf) then return r
    if lhs.isAppOfArity ``bne 4 then
      let nm := if isTrue then ``bne_iff_ne else ``bne_eq_false_iff_eq
      if let some r ← liftMF (normBeqBne? nm lhs pf) then return r
    if lhs.isAppOfArity ``BitVec.ult 3 then
      let nm := if isTrue then ``LeanQbe.T.bv_c0_ult_true else ``LeanQbe.T.bv_c0_ult_false
      let conv? := if isTrue then none else some ``Nat.le_of_not_lt
      if let some r ← liftMF (normBvUltUle? nm conv? lhs pf) then return r
    if lhs.isAppOfArity ``BitVec.ule 3 then
      let nm := if isTrue then ``LeanQbe.T.bv_c0_ule_true else ``LeanQbe.T.bv_c0_ule_false
      let conv? := if isTrue then none else some ``Nat.lt_of_not_le
      if let some r ← liftMF (normBvUltUle? nm conv? lhs pf) then return r
    if lhs.isAppOfArity ``BitVec.slt 3 || lhs.isAppOfArity ``BitVec.sle 3 then
      let isSlt := lhs.isAppOfArity ``BitVec.slt 3
      if let some r ← liftMF (normBvSltSle? isSlt isTrue lhs rhs pf) then return r
    if lhs.isAppOfArity ``decide 2 then
      if let some r ← liftMF (normDecideCond? isTrue pf) then return r
    return (ty, pf)

/-- Pure-`MetaM` `O(1)` normalizer for a branch condition `pf : ty` (`vc = true`/`false`). -/
public def normGuardCondProof (ty0 pf0 : Expr) (fuel : Nat := 6) : MetaM (Expr × Expr) :=
  runMFast (normGuardCondProofGo fuel ty0 pf0)

/-- Canonicalize `@OfNat.ofNat (BitVec w) n _` literals to `BitVec.ofNat w n`. -/
public def canonBvOfNat (e : Expr) : MetaM Expr :=
  pure <| e.replace fun sub =>
    if sub.isAppOfArity ``OfNat.ofNat 3 && !sub.hasLooseBVars then
      match FC.Head.bvTypeWidth? (argAt sub 0) with
      | some w => some (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (argAt sub 1))
      | none => none
    else none

/-- Normalize a freshly introduced guard hypothesis `hcId` in place. -/
public def normGuardCondHyp (g : MVarId) (hcId : FVarId) : MetaM (MVarId × FVarId × Expr) := do
  let res? ← g.withContext do
    let d ← hcId.getDecl
    let ty0 ← instM d.type
    let (ty1, pf1) ← normGuardCondProof ty0 (.fvar hcId)
    let ty2 ← canonBvOfNat ty1
    let (tyFin, pfFin) ← if ty2 != ty1 then
        if ← isDefEqDef ty2 ty1 then pure (ty2, mkPropHint pf1 ty2) else pure (ty1, pf1)
      else pure (ty1, pf1)
    if tyFin == ty0 then return none
    return some (d.userName, tyFin, pfFin)
  match res? with
  | none => return (g, hcId, ← g.withContext (do instM (← hcId.getType)))
  | some (nm, ty1, pf1) =>
    let (newId, gInt) ← (← g.assert nm ty1 pf1).intro1P
    return (← gInt.tryClear hcId, newId, ty1)
private def withBoundedGuardHeartbeats {α : Type} (budget : Nat) (x : MetaM α) :
    MetaM (Option α) := do
  let saved ← saveState
  let cur ← IO.getNumHeartbeats
  let c ← readThe Core.Context
  let budgetRaw := budget * 1000
  let rem := if c.maxHeartbeats == 0 then budgetRaw
    else c.maxHeartbeats - min c.maxHeartbeats (cur - c.initHeartbeats)
  let cap := min rem budgetRaw
  if cap == 0 then return none
  try
    some <$> withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats := cur, maxHeartbeats := cap }) x
  catch e =>
    restoreState saved
    if e.isInterrupt then throw e
    return none
private def assignFalseElim (arm : MVarId) (pfFalse : Expr) : MetaM Unit := arm.withContext do
  assignM arm (mkApp2 (mkConst ``False.elim [.zero]) (← instM (← arm.getType)) pfFalse)

/-- Kernel-checked `O(1)` prover for a closed decidable `Prop`. -/
public def proveClosedDecideKernel? (p : Expr) : MetaM (Option Expr) := do
  if p.hasFVar || p.hasMVar then return none
  try
    let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
    let dec ← instM (mkApp2 (mkConst ``decide) p inst)
    if dec.hasFVar || dec.hasMVar then return none
    if Lean.Kernel.isDefEqGuarded (← getEnv) {} dec (mkConst ``Bool.true) then
      let hRefl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      return some (mkApp3 (mkConst ``of_decide_eq_true) p inst hRefl)
    return none
  catch _ => return none
private def eqPairMatchDir (la ra lb rb : Expr) : MFast UInt8 := do
  if (← isDefEqRedMF la lb) && (← isDefEqRedMF ra rb) then return 1
  if (← isDefEqRedMF la rb) && (← isDefEqRedMF ra lb) then return 2
  return 0
private def findDirectLctxContraGo (hcId : FVarId) (hc hcTy : Expr) (decls : Array LocalDecl) :
    Nat → Nat → MFast (Option Expr)
  | 0, _ => return none
  | rem + 1, i => do
    if h : i < decls.size then
      let d := decls[i]
      if d.isAuxDecl || d.fvarId == hcId then
        return ← findDirectLctxContraGo hcId hc hcTy decls rem (i + 1)
      let dTy := (← instMF d.type).consumeMData
      if dTy.hasExprMVar then
        return ← findDirectLctxContraGo hcId hc hcTy decls rem (i + 1)
      if let some (_, la, ra) := unwrapNe? hcTy then
        if let some (_, lb, rb) := dTy.eq? then
          let dir ← eqPairMatchDir la ra lb rb
          if dir == 1 then return some (mkApp hc d.toExpr)
          if dir == 2 then return some (mkApp hc (← liftMF (mkEqSymm d.toExpr)))
      else if let some (_, la, ra) := hcTy.eq? then
        if let some (_, lb, rb) := unwrapNe? dTy then
          let dir ← eqPairMatchDir la ra lb rb
          if dir == 1 then return some (mkApp d.toExpr hc)
          if dir == 2 then return some (mkApp d.toExpr (← liftMF (mkEqSymm hc)))
      if let some inner := hcTy.not? then
        if ← isDefEqRedMF inner dTy then return some (mkApp hc d.toExpr)
      if let some inner := dTy.not? then
        if ← isDefEqRedMF inner hcTy then return some (mkApp d.toExpr hc)
      findDirectLctxContraGo hcId hc hcTy decls rem (i + 1)
    else return none
private def tryTier1NegRel (decl : MetavarDecl) (arm hc prop : Expr) (notThm? : Option Name) :
    MFast Bool := do
  let mGoal ← liftMF (mkFreshExprMVarAt decl.lctx decl.localInstances prop .syntheticOpaque)
  if ← liftMF (FC.Wnf.tryCloseGoalTier1 mGoal.mvarId!) then
    let pf ← instMF mGoal
    if !pf.hasSyntheticSorry && !pf.hasExprMVar then
      let pfNot ← match notThm? with
        | some nm => liftMF (mkAppM nm #[pf])
        | none => pure pf
      liftMF (assignFalseElim arm.mvarId! (mkApp pfNot hc))
      return true
  return false

/-- Pure-`MetaM` dead-branch pruner (ZERO `Meta.Grind` spinup). -/
public def tryPruneDeadGuardArm (arm : MVarId) (hcId : FVarId) (hcTy0 : Expr) : MetaM Bool := do
  let saved ← saveState
  try
    let ok ← arm.withContext <| runMFast do
      let hcTy := (← instMF hcTy0).consumeMData
      let hc := Expr.fvar hcId
      if hcTy.isConstOf ``False then liftMF (assignFalseElim arm hc); return true
      if let some (eqTy, la, ra) := hcTy.eq? then
        if eqTy.consumeMData.isConstOf ``Bool &&
            ((la.isConstOf ``Bool.true && ra.isConstOf ``Bool.false) ||
             (la.isConstOf ``Bool.false && ra.isConstOf ``Bool.true)) then
          let tgt ← instMF (← liftMF arm.getType)
          assignMF arm (← liftMF (mkAppOptM ``Bool.noConfusion #[some tgt, none, none, some hc]))
          return true
      if let some (_, la, ra) := unwrapNe? hcTy then
        let same ← if la == ra then pure true
          else if !la.hasFVar && !ra.hasFVar && !la.hasMVar && !ra.hasMVar then isDefEqDefMF la ra
          else isDefEqRedMF la ra
        if same then
          liftMF (do assignFalseElim arm (mkApp hc (← mkEqRefl la))); return true
      if let some hNot ← liftMF (proveClosedDecideKernel? (mkNot hcTy)) then
        liftMF (assignFalseElim arm (mkApp hNot hc)); return true
      let decls := lctxDecls (mCtx (← read)).lctx
      if let some pfF ← findDirectLctxContraGo hcId hc hcTy decls decls.size 0 then
        liftMF (assignFalseElim arm pfF); return true
      let isArith := hcTy.eq?.isSome || (unwrapNe? hcTy).isSome ||
        hcTy.isAppOfArity ``LT.lt 4 || hcTy.isAppOfArity ``LE.le 4
      if isArith && !hcTy.hasExprMVar then
        let some decl ← liftMF (some <$> arm.getDecl) | return false
        let mFalse ← liftMF (mkFreshExprMVarAt decl.lctx decl.localInstances (mkConst ``False)
          .syntheticOpaque)
        let mut gF := mFalse.mvarId!
        if let some (eqTy, la, ra) := hcTy.eq? then
          let w? ← match FC.Head.bvTypeWidth? eqTy with
            | some w => pure (some w)
            | none => liftMF (do return FC.FastPropBv.bitVecWidth? (← withReducible (whnf eqTy)))
          if let some w := w? then
            let natEq? ← match FC.Head.bvLitVal? ra, FC.Head.bvLitVal? la with
              | some (_, v), _ =>
                let toNatF := mkApp (mkConst ``BitVec.toNat) (mkNatLit w)
                let pfN ← liftMF (mkAppM ``congrArg #[toNatF, hc])
                let propN := mkNatEq (mkApp toNatF la) (mkNatLit v)
                if ← isDefEqDefMF propN (← inferTypeMF pfN) then
                  pure (some (propN, mkPropHint pfN propN))
                else pure none
              | none, some (_, v) =>
                let toNatF := mkApp (mkConst ``BitVec.toNat) (mkNatLit w)
                let pfN ← liftMF (mkAppM ``congrArg #[toNatF, hc])
                let propN := mkNatEq (mkNatLit v) (mkApp toNatF ra)
                if ← isDefEqDefMF propN (← inferTypeMF pfN) then
                  pure (some (propN, mkPropHint pfN propN))
                else pure none
              | none, none => pure none
            if let some (propN, pfN) := natEq? then
              gF := (← liftMF (do (← gF.assert `_hc_toNat propN pfN).intro1P)).2
        if hcTy.isAppOfArity ``LE.le 4 && (argAt hcTy 0).consumeMData.isConstOf ``Nat then
          if ← tryTier1NegRel decl (mkMVar arm) hc (mkNatLt (argAt hcTy 3) (argAt hcTy 2))
              (some ``Nat.not_le_of_gt) then return true
        if hcTy.isAppOfArity ``LT.lt 4 && (argAt hcTy 0).consumeMData.isConstOf ``Nat then
          if ← tryTier1NegRel decl (mkMVar arm) hc (mkNatLe (argAt hcTy 3) (argAt hcTy 2))
              (some ``Nat.not_lt_of_ge) then return true
        if ← tryTier1NegRel decl (mkMVar arm) hc (mkNot hcTy) none then return true
        let solved? ← liftMF <| withBoundedGuardHeartbeats 25000 do
          FC.Wnf.runOmegaWithBounds gF; return true
        if solved?.isSome then
          let pfFalse ← instMF mFalse
          if !pfFalse.hasSyntheticSorry && !pfFalse.hasExprMVar then
            liftMF (assignFalseElim arm pfFalse); return true
      return false
    unless ok do restoreState saved
    return ok
  catch e =>
    restoreState saved
    if e.isInterrupt then throw e
    return false

/-- Split a `wp … (.jnz c e1 e2) m` (or guard conjunction) into `(hTrue, hFalse)`. -/
public def splitGuardJnz (g0 : MVarId) : TacticM (MVarId × MVarId) := do
  setGoals [g0]
  let _ ← FC.HeadCore.headStepsLoop
    { unrollGroup := true, splitJnz := false, stepMem := false } 10000
  let g ← getMainGoal
  let ty ← g.withContext do return (← instM (← g.getType)).consumeMData.headBeta.consumeMData
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then
    let wpArgs := ty.getAppArgs
    let e ← g.withContext (FC.Head.whnfHeadExpr wpArgs[4]!)
    if e.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      let c := argAt e 3
      let vc := FC.Head.reduceArgVal (mkConst ``LeanQbe.T.Ty.bool) c
      return ← g.withContext <| FC.Head.assignHead2 g ``FC.Head.head_wp_jnz
        #[wpArgs[0]!, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[5]!, c, vc,
          argAt e 4, argAt e 5, FC.Head.mkRefl0 (mkConst ``Bool) vc]
    failExpr "fguard: expected `Expr.jnz` after `fsteps_straight`, got head `" e.getAppFn "`"
  if ty.isAppOfArity ``And 2 then
    match ← g.apply (mkConst ``And.intro) with
    | [h1, h2] => return (h1, h2)
    | _ => failStr "fguard: failed to split conjunction guard"
  failMsg (MessageData.ofFormat
    "fguard: goal is neither `wp … (.jnz …)` nor a guard conjunction:" ++ indentExpr ty)
private def introAndNormArm (arm : MVarId) (nm? : Option Ident) :
    TacticM (MVarId × FVarId × Expr) := do
  let useName := match nm? with | some id => id.getId | none => `hc
  let (hcId0, arm1) ← arm.intro useName
  arm1.withContext (normGuardCondHyp arm1 hcId0)
private def processGuardArm (arm : MVarId) (nm? : Option Ident) : TacticM (Option MVarId) := do
  let (arm1, hcId, hcTy) ← introAndNormArm arm nm?
  if ← tryPruneDeadGuardArm arm1 hcId hcTy then return none
  let arm2 ← if nm?.isNone && hcTy.isConstOf ``True then arm1.tryClear hcId else pure arm1
  return some (← FC.Head.normStoppedGoal arm2)

/-- `fguard` (optional `=> hT hF`). -/
public def runFguardImpl (hT? hF? : Option Ident) : TacticM Unit := do
  let gs0 ← getUnsolvedGoals
  let some g0 := gs0.head? | throwNoGoalsToBeSolved
  let (h1, h2) ← splitGuardJnz g0
  let a1? ← processGuardArm h1 hT?
  let a2? ← processGuardArm h2 hF?
  let out := (match a1? with | some g => [g] | none => []) ++
    (match a2? with | some g => [g] | none => [])
  setGoals (out ++ gs0.tail)
private def tryExactTerm (t : Syntax) : TacticM Bool := do
  let s ← saveState
  try closeMainGoalUsing `exact fun type _ => elabTermEnsuringType t type; return true
  catch _ => s.restore; return false

/-- `fguard_ok herr (=> h)`. -/
public def runFguardOkImpl (herrStx : Term) (hOk? : Option Ident) : TacticM Unit := do
  let gs0 ← getUnsolvedGoals
  let some g0 := gs0.head? | throwNoGoalsToBeSolved
  let (h1, h2) ← splitGuardJnz g0
  let (armT, hcTId, _) ← introAndNormArm h1 none
  setGoals [armT]
  FC.HeadCore.runFstepsStraight false 10000
  let hcTName ← (← getMainGoal).withContext do return (← hcTId.getDecl).userName
  unless ← tryExactTerm herrStx do
    unless ← tryExactTerm (Syntax.mkApp herrStx #[mkIdent hcTName]) do
      evalApplyLikeTactic (fun g e => g.apply e (term? := some (MessageData.ofFormat "`" ++
        MessageData.ofExpr e ++ MessageData.ofFormat "`"))) herrStx
  let errRem ← getUnsolvedGoals
  let (armF, hcFId, hcFTy) ← introAndNormArm h2 hOk?
  let armF' ← if hOk?.isNone && hcFTy.isConstOf ``True then armF.tryClear hcFId else pure armF
  setGoals (errRem ++ [← FC.Head.normStoppedGoal armF'] ++ gs0.tail)

/-- `fguard_split hT (, hF)? => tac`. -/
public def runFguardSplitTacImpl (hT : Ident) (hF? : Option Ident)
    (tac : TSyntax ``Parser.Tactic.tacticSeq) : TacticM Unit := do
  let gs0 ← getUnsolvedGoals
  let some g0 := gs0.head? | throwNoGoalsToBeSolved
  let (h1, h2) ← splitGuardJnz g0
  let (armT, _, _) ← introAndNormArm h1 (some hT)
  setGoals [armT]
  FC.HeadCore.runFstepsStraight false 10000
  evalTactic tac
  let trueRem ← getUnsolvedGoals
  let (armF, hcFId, hcFTy) ← introAndNormArm h2 hF?
  let falseGoals ← if ← tryPruneDeadGuardArm armF hcFId hcFTy then pure []
    else
      let armF' ← if hF?.isNone then armF.tryClear hcFId else pure armF
      pure [← FC.Head.normStoppedGoal armF']
  setGoals (trueRem ++ falseGoals ++ gs0.tail)

/-- Run a guard tactic inside `sym =>` mode, reusing the ambient E-graph cleanly. -/
public def runGrindGuardTac (tac : TacticM Unit) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId tac
  Elab.Tactic.Grind.replaceMainGoal (← mapListG (childGoal g parent) gs)

/-- Helper for `fcall!` OOM postprocessing: step straight-line `let_`s to `jnz`, split, and
prune the dead arm (returning the single surviving live arm). -/
public def stepOomGuardPrune? (g0 : MVarId) : TacticM (Option MVarId) := do
  let saved ← saveState
  try
    let (h1, h2) ← splitGuardJnz g0
    let (a1, id1, ty1) ← introAndNormArm h1 none
    let dead1 ← tryPruneDeadGuardArm a1 id1 ty1
    let (a2, id2, ty2) ← introAndNormArm h2 none
    let dead2 ← tryPruneDeadGuardArm a2 id2 ty2
    if dead1 && !dead2 then return some (← FC.Head.normStoppedGoal (← a2.tryClear id2))
    if dead2 && !dead1 then return some (← FC.Head.normStoppedGoal (← a1.tryClear id1))
    restoreState saved
    return none
  catch _ =>
    restoreState saved
    return none

end FC.C0Stepper

end
