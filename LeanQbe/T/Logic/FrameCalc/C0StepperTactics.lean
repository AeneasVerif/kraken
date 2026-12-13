module

import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Sym.Simp
public meta import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperRoTactics

/-!
# `framecalc` hybrid C0 stepper tactic engine (`C0StepperTactics`)

Internal `meta` implementation of `fstep`, `fsteps`, `fsteps_nogrp`, `ftactic =>`, `fcall`,
and `fcall!`, imported via `meta import` by `LeanQbe.T.Logic.FrameCalc.C0Stepper` so compiled
`meta` IR (`Lean.IR.declMapExt`) stays out of `C0Stepper.olean`.
-/

set_option autoImplicit false

meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

/-- The value of an argument: `Arg.var x` / `Arg.imm v` with tuple projections reduced. -/
private def argVal (a : Expr) : Sym.SymM Expr := do
  let v ← if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
    pure a.appArg!
  else withDefault do
    let v ← mkAppM ``LeanQbe.T.Arg.val #[a]
    let v ← withReducible (whnf v)
    match ← unfoldDefinition? v with
    | some v' => whnfCore v'
    | none => pure v
  FC.normMemSym v

private def natVal (e : Expr) : MetaM Nat := do
  let e ← whnf e
  match e.nat? <|> e.rawNatLit? with
  | some n => return n
  | none => throwError "fstep: not a numeral{indentExpr e}"

/-- Matches `bs = Int.toBytes n (BitVec.toInt x)` with `x : BitVec w` and returns `some x`. -/
private def toBytesBv? (bs : Expr) (n : Nat) (w : Expr) : MetaM (Option Expr) := do
  let bs := bs.consumeMData
  unless bs.isAppOfArity ``Int.toBytes 2 do return none
  unless FC.natLit? (bs.getArg! 0) == some n do return none
  let xInt := bs.getArg! 1
  unless xInt.isAppOfArity ``BitVec.toInt 2 do return none
  unless ← withNewMCtxDepth (withReducible (isDefEq (xInt.getArg! 0) w)) do return none
  return some (xInt.getArg! 1)

/-- Matches `bs = Int.toBytes n (Int.ofNat (BitVec.toNat x))` (or `Nat.cast (BitVec.toNat x)`)
with `x : BitVec w` and returns `some x`. -/
private def toBytesNatBv? (bs : Expr) (n : Nat) (w : Expr) : MetaM (Option Expr) := do
  let bs := bs.consumeMData
  unless bs.isAppOfArity ``Int.toBytes 2 do return none
  unless FC.natLit? (bs.getArg! 0) == some n do return none
  let z := (bs.getArg! 1).consumeMData
  let xNat? : Option Expr :=
    if z.isAppOfArity ``Int.ofNat 1 then some z.appArg!
    else if (z.isAppOfArity ``Nat.cast 3 || z.isAppOfArity ``NatCast.natCast 3) &&
        (z.getArg! 0).isConstOf ``Int then some z.appArg!
    else none
  let some xNat := xNat? | return none
  let xNat := xNat.consumeMData
  unless xNat.isAppOfArity ``BitVec.toNat 2 do return none
  unless ← withNewMCtxDepth (withReducible (isDefEq (xNat.getArg! 0) w)) do return none
  return some (xNat.getArg! 1)

/-- Direct `BytesWord` / singleton-byte / raw-slice load decoder for `stepLoad`.
Returns `some (hl, v, needsLet)`:
- Always decodes `[b]` (`i8`), `Int.toBytes k (x.toNat : Int)`, and
  `BytesWord.u{16,32,64}ToBytes{LE,BE} x`.
- When `framecalc.bytesWord = true`, also decodes raw slices `(bs.drop off).take k` / `bs.take k`
  for `k ∈ {1, 2, 4, 8}` directly to `(bs.getD off 0).toBitVec` or
  `BytesWord.readU{16,32,64}LE bs off`. -/
private def decodeBytesWordLoad? (memE addr w : Expr) (n : Nat) (isFloat : Bool)
    (f : FC.Store.Framed) (hw : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  if isFloat then return none
  let bs := f.bs.consumeMData
  -- 1. `Int.toBytes k (x.toNat : Int)`
  if let some x ← toBytesNatBv? bs n w then
    let hl := mkAppN (mkConst ``loadVal_toBytes_nat_bv_of_bytes)
      #[w, memE, addr, x, f.R, f.hmem, hw]
    return some (hl, x, false)
  -- 2. Singleton `[b]` for `i8`
  if n == 1 && bs.isAppOfArity ``List.cons 3 &&
      (bs.getArg! 2).consumeMData.isAppOfArity ``List.nil 1 then
    if FC.natLit? w == some 8 then
      let b := bs.getArg! 1
      let v := mkApp (mkConst ``UInt8.toBitVec) b
      let hl := mkAppN (mkConst ``loadVal_singleton_u8_of_bytes) #[memE, addr, b, f.R, f.hmem]
      return some (hl, v, false)
  let env ← getEnv
  -- 3. `BytesWord.u{16,32,64}ToBytes{LE,BE} v` (when `BytesWord` is in env)
  if env.contains `LeanQbe.T.BytesWord.loadVal_bytes_u32ToBytesLE then
    if n == 2 && FC.natLit? w == some 16 then
      if bs.isAppOfArity `LeanQbe.T.BytesWord.u16ToBytesLE 1 then
        let v := bs.appArg!
        let hl := mkAppN (mkConst `LeanQbe.T.BytesWord.loadVal_bytes_u16ToBytesLE)
          #[memE, addr, v, f.R, f.hmem]
        return some (hl, v, false)
      if bs.isAppOfArity `LeanQbe.T.BytesWord.u16ToBytesBE 1 then
        let v := bs.appArg!
        let hl := mkAppN (mkConst `LeanQbe.T.BytesWord.loadVal_bytes_u16ToBytesBE)
          #[memE, addr, v, f.R, f.hmem]
        return some (hl, mkApp (mkConst `LeanQbe.T.BytesWord.bswap16) v, false)
    if n == 4 && FC.natLit? w == some 32 then
      if bs.isAppOfArity `LeanQbe.T.BytesWord.u32ToBytesLE 1 then
        let v := bs.appArg!
        let hl := mkAppN (mkConst `LeanQbe.T.BytesWord.loadVal_bytes_u32ToBytesLE)
          #[memE, addr, v, f.R, f.hmem]
        return some (hl, v, false)
      if bs.isAppOfArity `LeanQbe.T.BytesWord.u32ToBytesBE 1 then
        let v := bs.appArg!
        let hl := mkAppN (mkConst `LeanQbe.T.BytesWord.loadVal_bytes_u32ToBytesBE)
          #[memE, addr, v, f.R, f.hmem]
        return some (hl, mkApp (mkConst `LeanQbe.T.BytesWord.bswap32) v, false)
    if n == 8 && FC.natLit? w == some 64 then
      if bs.isAppOfArity `LeanQbe.T.BytesWord.u64ToBytesLE 1 then
        let v := bs.appArg!
        let hl := mkAppN (mkConst `LeanQbe.T.BytesWord.loadVal_bytes_u64ToBytesLE)
          #[memE, addr, v, f.R, f.hmem]
        return some (hl, v, false)
      if bs.isAppOfArity `LeanQbe.T.BytesWord.u64ToBytesBE 1 then
        let v := bs.appArg!
        let hl := mkAppN (mkConst `LeanQbe.T.BytesWord.loadVal_bytes_u64ToBytesBE)
          #[memE, addr, v, f.R, f.hmem]
        return some (hl, mkApp (mkConst `LeanQbe.T.BytesWord.bswap64) v, false)
  -- 4. Opt-in `framecalc.bytesWord = true`: decode `(rawBs.drop off).take n` / `rawBs.take n`
  if FC.framecalc.bytesWord.get (← getOptions) && bs.isAppOfArity ``List.take 3 &&
      FC.natLit? (bs.getArg! 1) == some n then
    let inner := (bs.getArg! 2).consumeMData
    let (rawBs, off?) :=
      if inner.isAppOfArity ``List.drop 3 then (inner.getArg! 2, some (inner.getArg! 1))
      else (inner, none)
    if n == 1 && FC.natLit? w == some 8 then
      let offE := off?.getD (mkNatLit 0)
      let u8Zero ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``UInt8), some (mkRawNatLit 0), none]
      let getDE := mkApp4 (mkConst ``List.getD [.zero]) (mkConst ``UInt8) rawBs offE u8Zero
      let v := mkApp (mkConst ``UInt8.toBitVec) getDE
      let hl := match off? with
        | some off =>
          mkAppN (mkConst ``loadVal_bytes_getD_u8) #[memE, addr, rawBs, off, f.R, f.hmem, f.hlen]
        | none =>
          mkAppN (mkConst ``loadVal_bytes_getD_u8_zero)
            #[memE, addr, rawBs, f.R, f.hmem, f.hlen]
      return some (hl, v, false)
    if env.contains `LeanQbe.T.BytesWord.loadVal_bytes_readU32LE then
      let matchInfo? : Option (Name × Name × Name) :=
        if n == 2 && FC.natLit? w == some 16 then
          some (`LeanQbe.T.BytesWord.readU16LE, `LeanQbe.T.BytesWord.loadVal_bytes_readU16LE,
            `LeanQbe.T.BytesWord.loadVal_bytes_readU16LE_zero)
        else if n == 4 && FC.natLit? w == some 32 then
          some (`LeanQbe.T.BytesWord.readU32LE, `LeanQbe.T.BytesWord.loadVal_bytes_readU32LE,
            `LeanQbe.T.BytesWord.loadVal_bytes_readU32LE_zero)
        else if n == 8 && FC.natLit? w == some 64 then
          some (`LeanQbe.T.BytesWord.readU64LE, `LeanQbe.T.BytesWord.loadVal_bytes_readU64LE,
            `LeanQbe.T.BytesWord.loadVal_bytes_readU64LE_zero)
        else none
      if let some (readFn, thmOff, thmZero) := matchInfo? then
        let offE := off?.getD (mkNatLit 0)
        let v := mkApp2 (mkConst readFn) rawBs offE
        let hl := match off? with
          | some off => mkAppN (mkConst thmOff) #[memE, addr, rawBs, off, f.R, f.hmem, f.hlen]
          | none => mkAppN (mkConst thmZero) #[memE, addr, rawBs, f.R, f.hmem, f.hlen]
        return some (hl, v, false)
  return none

/-- Compact bound proof `n ≤ 2 ^ 64` (1-const lookup for `n ∈ {1, 2, 4, 8}`, `decide` fallback). -/
private def mkBytesBoundRawProof (n : Nat) : MetaM Expr := do
  match n with
  | 1 => return mkConst ``ty_bytes_le_u64_1
  | 2 => return mkConst ``ty_bytes_le_u64_2
  | 4 => return mkConst ``ty_bytes_le_u64_4
  | 8 => return mkConst ``ty_bytes_le_u64_8
  | _ =>
    let u64Bound ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    mkDecideProof (← mkAppM ``LE.le #[mkNatLit n, u64Bound])

/-- One load step in the session (for `wp`, `wpRo`, and `wpRoInd`); returns the root's proof
skeleton. When `roLoad? = some (ro, psi?, memE, fromRo, roDisj?)`, steps `wpRo`/`wpRoInd`. -/
private def stepLoad (args : Array Expr) (t a k : Expr) (using? : Option Expr)
    (roLoad? : Option (Expr × Option Expr × Expr × Bool × Option (Bool × Expr)) := none) :
    FC.GrindContextM Expr := do
  let (Γ, rs, Q, X, m) := match roLoad? with
    | none => (args[0]!, args[1]!, args[2]!, args[3]!, args[5]!)
    | some (_, none, _, _, _) => (args[1]!, args[2]!, args[3]!, args[4]!, args[6]!)
    | some (_, some _, _, _, _) => (args[1]!, args[3]!, args[4]!, args[5]!, args[7]!)
  let memE := match roLoad? with | none => m | some (_, _, memE, _, _) => memE
  let (addr, n, w, canonArg, canonT, isFloat) ← FC.withCtx do
    let t' ← whnfR t
    let (w, canonArg, canonT, isFloat) ←
      if t'.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
        let w := t'.appArg!
        pure (w, w, mkApp (mkConst ``LeanQbe.T.Ty.bits) w, false)
      else if t'.isAppOfArity ``LeanQbe.T.Ty.float 1 then
        let fmt := t'.appArg!
        let w := mkApp (mkConst ``LeanQbe.T.Fmt.width) fmt
        pure (w, fmt, mkApp (mkConst ``LeanQbe.T.Ty.float) fmt, true)
      else
        throwError "fstep: load of unsupported non-scalar type {t}"
    let addr ← Elab.Tactic.Grind.liftGrindM (argVal a)
    pure (addr, ← natVal (mkApp (mkConst ``LeanQbe.T.Ty.bytes) t), w, canonArg, canonT, isFloat)
  let (toBytesEqThm, toBytesThm, rawLoadThm) :=
    if isFloat then
      (``loadVal_toBytes_float_of_bytes_eq, ``loadVal_toBytes_float_of_bytes,
        ``loadVal_float_of_bytes)
    else
      (``loadVal_toBytes_bv_of_bytes_eq, ``loadVal_toBytes_bv_of_bytes, ``loadVal_bits_of_bytes)
  let f ← FC.Store.frameAccess memE addr (mkNatLit n) using?
  FC.Store.keepOpening f
  let bytesT := mkApp (mkConst ``LeanQbe.T.Ty.bytes) canonT
  let hw ← FC.withCtx (mkBytesBoundRawProof n)
  let (hl, v, decoded) ← match ← FC.withCtx (toBytesBv? f.bs n w) with
    | some x =>
      let (hl, x') ← FC.withCtx do
        match ← FC.reduceRecordProjChainProof? x (unfoldAfterStep := true) with
        | some (x', hx) =>
          let bs0 := f.bs.consumeMData
          let hInt ← mkCongrArg (bs0.getArg! 1).appFn! hx
          let hToB ← mkCongrArg bs0.appFn! hInt
          let toB' ← mkAppM ``Int.toBytes #[bytesT, ← mkAppM ``BitVec.toInt #[x']]
          let heq' ← mkExpectedTypeHint hToB (← mkEq f.bs toB')
          let hl := mkAppN (mkConst toBytesEqThm)
            #[canonArg, memE, addr, f.bs, x', f.R, f.hmem, heq', hw]
          pure (hl, x')
        | none =>
          let hl := mkAppN (mkConst toBytesThm) #[canonArg, memE, addr, x, f.R, f.hmem, hw]
          pure (hl, x)
      pure (hl, x', false)
    | none =>
      let whole? ← FC.withCtx do
        let some (mid, hmid) ← Elab.Tactic.Grind.liftGrindM (FC.Bytes.rewriteWholeSliceSym? f.bs)
          | return none
        let some x ← toBytesBv? mid n w | return none
        let (x', hmid') ← match ← FC.reduceRecordProjChainProof? x (unfoldAfterStep := true) with
          | some (x', hx) =>
            let mid0 := mid.consumeMData
            let hInt ← mkCongrArg (mid0.getArg! 1).appFn! hx
            let hToB ← mkCongrArg mid0.appFn! hInt
            pure (x', ← mkEqTrans hmid hToB)
          | none => pure (x, hmid)
        let toB ← mkAppM ``Int.toBytes #[bytesT, ← mkAppM ``BitVec.toInt #[x']]
        let heq' ← mkExpectedTypeHint hmid' (← mkEq f.bs toB)
        let hl := mkAppN (mkConst toBytesEqThm)
          #[canonArg, memE, addr, f.bs, x', f.R, f.hmem, heq', hw]
        return some (hl, x')
      match whole? with
      | some (hl, x) => pure (hl, x, false)
      | none =>
        match ← FC.withCtx (decodeBytesWordLoad? memE addr w n isFloat f hw) with
        | some res => pure res
        | none =>
          let (hl, v) ← FC.withCtx do
            let hl := mkAppN (mkConst rawLoadThm)
              #[canonArg, memE, addr, f.bs, f.R, f.hmem, f.hlen, hw]
            let v := mkApp2 (mkConst ``BitVec.ofInt) w (mkApp (mkConst ``Int.ofBytes) f.bs)
            pure (hl, v)
          pure (hl, v, true)
  let ld ← if decoded then
      FC.addLet (← MonadQuotation.addMacroScope `ld) (← FC.withCtx (inferType v)) v
    else pure v
  let cont ← FC.newCont (← FC.withCtx do
    match roLoad? with
    | none => return mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k ld).headBeta m
    | some (ro, none, _, _, _) =>
      return mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, (mkApp k ld).headBeta, m]
    | some (ro, some Ψ, _, _, _) =>
      return mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, (mkApp k ld).headBeta, m])
  FC.withCtx do
    match roLoad? with
    | none => return mkAppN (mkConst ``wp_load_of) #[rs, Γ, Q, X, t, a, k, m, v, hl, cont]
    | some (ro, none, _, false, _) =>
      return mkAppN (mkConst `FC.Head.head_wpRo_load_mem)
        #[ro, Γ, rs, Q, X, m, t, a, k, v, hl, cont]
    | some (ro, some Ψ, _, false, _) =>
      return mkAppN (mkConst `FC.Head.head_wpRoInd_load_mem)
        #[ro, Γ, Ψ, rs, Q, X, m, t, a, k, v, hl, cont]
    | some (ro, psi?, _, true, roDisj?) =>
      let some (isSymm, hdisj) := roDisj? |
        throwError "fstep (wpRo): loading from ro.mem requires `m.inter ro.mem = ∅` in context"
      match psi? with
      | none =>
        let thmNm := if isSymm then `FC.Head.head_wpRo_load_ro_symm else `FC.Head.head_wpRo_load_ro
        return mkAppN (mkConst thmNm) #[ro, Γ, rs, Q, X, m, t, a, k, v, hdisj, hl, cont]
      | some Ψ =>
        let thmNm := if isSymm then `FC.Head.head_wpRoInd_load_ro_symm
                     else `FC.Head.head_wpRoInd_load_ro
        return mkAppN (mkConst thmNm) #[ro, Γ, Ψ, rs, Q, X, m, t, a, k, v, hdisj, hl, cont]

/-- One store step (for `wp`, `wpRo`, and `wpRoInd`): transports every framing hypothesis about `m`
to `m'`, and propagates `m'.inter ro.mem = ∅` when `roDisj?` is present. -/
private def stepStore (args : Array Expr) (t v a k : Expr) (using? : Option Expr)
    (roStore? : Option (Expr × Option Expr × Option (Bool × Expr)) := none) :
    FC.GrindContextM Expr := do
  let (Γ, rs, Q, X, m) := match roStore? with
    | none => (args[0]!, args[1]!, args[2]!, args[3]!, args[5]!)
    | some (_, none, _) => (args[1]!, args[2]!, args[3]!, args[4]!, args[6]!)
    | some (_, some _, _) => (args[1]!, args[3]!, args[4]!, args[5]!, args[7]!)
  let (addr, val, n, bvStoreInfo?) ← FC.withCtx do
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
  let (newMem, vInt) ← FC.withCtx do
    if bvStoreInfo?.isSome then
      let vInt ← mkAppM ``BitVec.toInt #[val]
      let newMem ← mkAppM ``Mem.storeInt #[m, addr, mkNatLit n, vInt]
      pure (newMem, vInt)
    else
      let newMem ← mkAppM ``LeanQbe.T.storeMem #[m, t, addr, val]
      let some unf ← unfoldDefinition? newMem | throwError "fstep: cannot unfold storeMem"
      pure (newMem, unf.appArg!)
  let framed ← FC.Store.frameAccessAll m addr (mkNatLit n) using?
  let some f0 := framed[0]? |
    throwError "fstep: no hypothesis about the heap frames the store at {addr}"
  -- Compact single-framing store path: passes `f0.hmem` and `f0.hlen` ONCE to a fused
  -- `wp_store_*_sep` lemma (eliminating `storeOk_of_sep`, `Mem.storeInt_sep`, duplicate framing
  -- proof terms, 67-obj `of_decide_eq_true` bounds, and continuation `id` type hints).
  if FC.framecalc.compactSteps.get (← getOptions) && roStore?.isNone && framed.size == 1 then
    if let some (isFl, argE, wE, wN) := bvStoreInfo? then
      let memTy ← FC.withCtx (inferType m)
      let m' ← FC.addLet (← MonadQuotation.addMacroScope `m') memTy newMem
      let hpostTy ← FC.withCtx do
        let newBs ← mkAppM ``Int.toBytes #[mkNatLit n, vInt]
        let bytesAtom := mkApp2 (mkConst ``LeanQbe.T.bytes) addr newBs
        let sepE ← mkAppM ``Std.ExtHashMap.sep #[bytesAtom, f0.R]
        pure (mkApp sepE m')
      let hpost ← FC.addImplWrap `hpost hpostTy fun hkLam => do
        let fbs ← instantiateMVars f0.bs
        let fR ← instantiateMVars f0.R
        let fhmem ← instantiateMVars f0.hmem
        let fhlen ← instantiateMVars f0.hlen
        if !isFl && n == 1 && wN == 8 then
          return mkAppN (mkConst ``wp_store_i8_sep)
            #[rs, Γ, Q, X, v, a, k, m, fbs, fR, fhmem, fhlen, hkLam]
        else if !isFl && n == 2 && wN == 16 then
          return mkAppN (mkConst ``wp_store_i16_sep)
            #[rs, Γ, Q, X, v, a, k, m, fbs, fR, fhmem, fhlen, hkLam]
        else if !isFl && n == 4 && wN == 32 then
          return mkAppN (mkConst ``wp_store_i32_sep)
            #[rs, Γ, Q, X, v, a, k, m, fbs, fR, fhmem, fhlen, hkLam]
        else if !isFl && n == 8 && wN == 64 then
          return mkAppN (mkConst ``wp_store_i64_sep)
            #[rs, Γ, Q, X, v, a, k, m, fbs, fR, fhmem, fhlen, hkLam]
        else if isFl && n == 4 && wN == 32 && argE.consumeMData.isConstOf ``LeanQbe.T.Fmt.s then
          return mkAppN (mkConst ``wp_store_f32_sep)
            #[rs, Γ, Q, X, v, a, k, m, fbs, fR, fhmem, fhlen, hkLam]
        else if isFl && n == 8 && wN == 64 && argE.consumeMData.isConstOf ``LeanQbe.T.Fmt.d then
          return mkAppN (mkConst ``wp_store_f64_sep)
            #[rs, Γ, Q, X, v, a, k, m, fbs, fR, fhmem, fhlen, hkLam]
        else
          let hn ← mkExpectedTypeHint (← mkEqRefl (mkNatLit wN))
            (← mkEq wE (← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit n]))
          let hw ← mkBytesBoundRawProof n
          let thmNm := if isFl then ``wp_store_float_sep_of else ``wp_store_bits_sep_of
          return mkAppN (mkConst thmNm)
            #[rs, Γ, Q, X, argE, mkNatLit n, v, a, k, m, fbs, fR, hn, hw, fhmem, fhlen, hkLam]
      FC.Store.repackAndAddPost (mkNatLit n) vInt m' f0 hpost
      return ← FC.newCont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k m')
  let hok ← FC.withCtx do
    let hw ← mkBytesBoundRawProof n
    return mkAppN (mkConst ``storeOk_of_sep) #[t, m, addr, f0.bs, f0.R, f0.hmem, f0.hlen, hw]
  let memTy ← FC.withCtx (inferType m)
  let m' ← FC.addLet (← MonadQuotation.addMacroScope `m') memTy newMem
  FC.Store.addPostFacts m addr (mkNatLit n) vInt m' framed
  if let some (ro, _, some (isSymm, hdisjRaw)) := roStore? then
    let roMem := mkApp (mkConst ``LeanQbe.T.RoState.mem) ro
    let (disjProp, disjPf) ← FC.withCtx do
      let hdisj ← if isSymm then mkAppM `FC.Head.head_wpRo_disj_symm #[hdisjRaw] else pure hdisjRaw
      let hok' ← mkExpectedTypeHint hok (← mkAppM ``LeanQbe.T.storeOk #[m, t, addr])
      let pf ←
        if let some (isFl, _, wE, wN) := bvStoreInfo? then
          let hn ← mkExpectedTypeHint (← mkEqRefl (mkNatLit wN))
            (← mkEq wE (← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit n]))
          let thm := if isFl then `FC.Head.storeInt_float_inter_eq_empty
                     else `FC.Head.storeInt_bits_inter_eq_empty
          mkAppM thm #[val, hn, hdisj, hok']
        else
          mkAppM `FC.Head.storeMem_roDisj_of #[hdisj, val, hok']
      let emptyMem ← mkAppOptM ``EmptyCollection.emptyCollection #[some memTy, none]
      let prop ← mkEq (← mkAppM ``Std.ExtHashMap.inter #[m', roMem]) emptyMem
      pure (prop, ← mkExpectedTypeHint pf prop)
    discard <| FC.addHave `hdisjRo disjProp disjPf
  let cont ← FC.newCont <| match roStore? with
    | none => mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k m'
    | some (ro, none, _) => mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, k, m']
    | some (ro, some Ψ, _) => mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, k, m']
  FC.withCtx do
    let aVal ← mkAppM ``LeanQbe.T.Arg.val #[a]
    let hok' ← mkExpectedTypeHint hok (← mkAppM ``LeanQbe.T.storeOk #[m, t, aVal])
    let postMem? ← bvStoreInfo?.mapM fun _ => do
      mkAppM ``Mem.storeInt
        #[m, aVal, mkNatLit n, ← mkAppM ``BitVec.toInt #[← mkAppM ``LeanQbe.T.Arg.val #[v]]]
    match roStore? with
    | none =>
      if let some (isFl, argE, wE, wN) := bvStoreInfo? then
        let hn ← mkExpectedTypeHint (← mkEqRefl (mkNatLit wN))
          (← mkEq wE (← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit n]))
        let hk' ← mkExpectedTypeHint cont (mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X k postMem?.get!)
        let thmNm := if isFl then ``wp_store_float_of else ``wp_store_bits_of
        return mkAppN (mkConst thmNm) #[rs, Γ, Q, X, argE, mkNatLit n, v, a, k, m, hn, hok', hk']
      else
        return mkAppN (mkConst ``wp_store_of) #[rs, Γ, Q, X, t, v, a, k, m, hok', cont]
    | some (ro, none, _) =>
      if let some (isFl, argE, wE, wN) := bvStoreInfo? then
        let hn ← mkExpectedTypeHint (← mkEqRefl (mkNatLit wN))
          (← mkEq wE (← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit n]))
        let hk' ← mkExpectedTypeHint cont
          (mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, k, postMem?.get!])
        let thmNm := if isFl then `FC.Head.head_wpRo_store_float_of
                     else `FC.Head.head_wpRo_store_bits_of
        return mkAppN (mkConst thmNm)
          #[rs, ro, Γ, Q, X, argE, mkNatLit n, v, a, k, m, hn, hok', hk']
      else
        return mkAppN (mkConst `FC.Head.head_wpRo_store_of)
          #[rs, ro, Γ, Q, X, t, v, a, k, m, hok', cont]
    | some (ro, some Ψ, _) =>
      if let some (isFl, argE, wE, wN) := bvStoreInfo? then
        let hn ← mkExpectedTypeHint (← mkEqRefl (mkNatLit wN))
          (← mkEq wE (← mkAppM ``HMul.hMul #[mkNatLit 8, mkNatLit n]))
        let hk' ← mkExpectedTypeHint cont
          (mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, k, postMem?.get!])
        let thmNm := if isFl then `FC.Head.head_wpRoInd_store_float_of
                     else `FC.Head.head_wpRoInd_store_bits_of
        return mkAppN (mkConst thmNm)
          #[rs, ro, Γ, Ψ, Q, X, argE, mkNatLit n, v, a, k, m, hn, hok', hk']
      else
        return mkAppN (mkConst `FC.Head.head_wpRoInd_store_of)
          #[rs, ro, Γ, Ψ, Q, X, t, v, a, k, m, hok', cont]

/-- The `wp` goal's arguments and its program head, if any. Mirrors `FC.Head.whnfHeadExpr`:
peels `Blocks.get` both before and after `whnfR`. -/
public def wpHead? (g : MVarId) : MetaM (Option (Array Expr × Expr)) := do
  -- `have`/`show` leave annotations on the goal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return none
  let args := ty.getAppArgs
  let e := FC.HeadCore.peelBlocksGet args[4]!
  if isExprHeadRo e then
    return some (args, e)
  let e' := FC.HeadCore.peelBlocksGet (← whnfR e)
  let e'' ← if isExprHeadRo e' then pure e' else whnfR e'
  return some (args, e'')

@[noinline] public def lctxDecls (lctx : LocalContext) : Array LocalDecl :=
  lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d

/-- Split the existential and conjunctive hypotheses that are not in `parent` (an invariant
`∃ bs', … ∧ (bytes a bs' ⋆ R) m ∧ …` becomes `bs'` and its parts), so heap facts are hypotheses of
the form `P m` and pure facts reach the E-graph one by one. -/
public partial def splitNew (m : MVarId) (parent : LocalContext) : MetaM MVarId := m.withContext do
  for d in lctxDecls (← getLCtx) do
    if parent.contains d.fvarId || d.isLet then continue
    -- reducible only: `(P ⋆ R) m` must stay a heap fact, not become `∃ a b, …`
    let ty ← whnfR (← instantiateMVars d.type)
    if ← FC.isSpatialHyp ty then continue
    if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
      let m ← m.replaceLocalDeclDefEq d.fvarId ty
      let #[sg] ← m.cases d.fvarId | return m
      return ← splitNew sg.mvarId parent
  return m

/-- Structural normalisation of C0 terms in `SymM` without `simp` or unfolding:
- `Arg.val (.var _ x)` and `Arg.val (.imm _ v)` reduce to `x` / `v`;
- `Prod` projections of pair literals (`Prod.fst`/`Prod.snd`/`.1`/`.2`) reduce to their fields;
- when `valToBitVec` is set (declaration types), `Val t` where `t` reduces at reducible
  transparency to `Ty.bits n` is rewritten to `BitVec n`. Grind matches types syntactically, and
  its bit-vector rules do not fire at `Val (.bits n)`. -/
public def normC0Step (valToBitVec : Bool) : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``Prod.fst 3 then
    let st := e.appArg!
    if st.isAppOfArity ``Prod.mk 4 then
      return .step (st.getArg! 2) (done := true)
  if e.isAppOfArity ``Prod.snd 3 then
    let st := e.appArg!
    if st.isAppOfArity ``Prod.mk 4 then
      return .step (st.getArg! 3) (done := true)
  if e.isAppOfArity ``LeanQbe.T.Arg.val 2 then
    let a := e.appArg!
    if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
      return .step a.appArg! (done := true)
  if e.isAppOfArity ``LeanQbe.T.vals 2 then
    let ts := (e.getArg! 0).consumeMData
    let xs := e.getArg! 1
    if ts.isAppOf ``List.nil then
      return .step (mkConst ``Unit.unit) (done := true)
    else if ts.isAppOfArity ``List.cons 3 && xs.isAppOfArity ``Prod.mk 4 then
      let t := ts.getArg! 1
      let restTs := ts.getArg! 2
      let hd := mkApp2 (mkConst ``LeanQbe.T.Arg.val) t (xs.getArg! 2)
      let tl := mkApp2 (mkConst ``LeanQbe.T.vals) restTs (xs.getArg! 3)
      let valT := mkApp (mkConst ``LeanQbe.T.Val) t
      let tupTl := mkApp3 (mkConst ``LeanQbe.T.Tup)
        (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) restTs
      let prod := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) valT tupTl hd tl
      return .step prod (done := false)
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
    match sub.constName? with
    | some n => targets.contains n
    | none => false).isSome

private def mentionsSpatialOrWp (e : Expr) : Bool :=
  hasConstAny e #[
    ``Std.ExtHashMap, ``Std.ExtHashMap.sep,
    `LeanQbe.T.Mem, `Kraken.Mem,
    `LeanQbe.T.wp, `LeanQbe.T.Func.wp, `LeanQbe.T.wpRo, `LeanQbe.T.Func.wpRo,
    `LeanQbe.T.wpRoInd, `LeanQbe.T.Func.wpRoInd,
    `LeanQbe.T.Post, `LeanQbe.T.XPost,
    ``LeanQbe.T.bytes, ``LeanQbe.T.region, ``LeanQbe.T.cell, ``LeanQbe.T.cell64,
    ``LeanQbe.T.array, ``LeanQbe.T.array64
  ]

private partial def evalNormIdxNat? (e0 : Expr) : Option Nat := do
  let e := e0.consumeMData
  if let some n := e.rawNatLit? then return n
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Nat then
    return ← evalNormIdxNat? (e.getArg! 1)
  if e.isAppOfArity ``Nat.succ 1 then
    return (← evalNormIdxNat? e.appArg!) + 1
  if e.isAppOfArity ``BitVec.toNat 2 then
    let w ← evalNormIdxNat? (e.getArg! 0)
    if w > 256 then failure
    let v := (e.getArg! 1).consumeMData
    if v.isAppOfArity ``BitVec.ofNat 2 || v.isAppOfArity ``OfNat.ofNat 3 then
      return (← evalNormIdxNat? (v.getArg! 1)) % 2 ^ w
    failure
  let fn := e.getAppFn
  let args := e.getAppArgs
  if args.size == 6 && (args[0]!).isConstOf ``Nat then
    let a ← evalNormIdxNat? args[4]!
    let b ← evalNormIdxNat? args[5]!
    if fn.isConstOf ``HAdd.hAdd then return a + b
    if fn.isConstOf ``HSub.hSub then return a - b
    if fn.isConstOf ``HMul.hMul then return a * b
    if fn.isConstOf ``HDiv.hDiv then return a / b
    if fn.isConstOf ``HMod.hMod then return a % b
    if fn.isConstOf ``HPow.hPow then if b ≤ 256 then return a ^ b else failure
  if args.size == 2 then
    let a ← evalNormIdxNat? args[0]!
    let b ← evalNormIdxNat? args[1]!
    if fn.isConstOf ``Nat.add then return a + b
    if fn.isConstOf ``Nat.sub then return a - b
    if fn.isConstOf ``Nat.mul then return a * b
    if fn.isConstOf ``Nat.div then return a / b
    if fn.isConstOf ``Nat.mod then return a % b
    if fn.isConstOf ``Nat.pow then if b ≤ 256 then return a ^ b else failure
  failure

private def twoPowExp? (e0 : Expr) : Option Nat :=
  let e := e0.consumeMData
  if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat &&
      evalNormIdxNat? (e.getArg! 4) == some 2 then
    evalNormIdxNat? (e.getArg! 5)
  else if e.isAppOfArity ``Nat.pow 2 && evalNormIdxNat? (e.getArg! 0) == some 2 then
    evalNormIdxNat? (e.getArg! 1)
  else none

private def hasNestedOrOfNatMod (e : Expr) : Bool :=
  (e.find? fun sub =>
    let s := sub.consumeMData
    let modPair? :=
      if s.isAppOfArity ``HMod.hMod 6 && (s.getArg! 0).isConstOf ``Nat then
        some (s.getArg! 4, s.getArg! 5)
      else if s.isAppOfArity ``Nat.mod 2 then
        some (s.getArg! 0, s.getArg! 1)
      else none
    match modPair? with
    | some (inner, m) =>
      let i0 := inner.consumeMData
      (i0.isAppOfArity ``HMod.hMod 6 && (i0.getArg! 0).isConstOf ``Nat) ||
        i0.isAppOfArity ``Nat.mod 2 ||
        (i0.isAppOfArity ``BitVec.toNat 2 &&
          let bv := (i0.getArg! 1).consumeMData
          bv.isAppOfArity ``BitVec.ofNat 2 || bv.isAppOfArity ``BitVec.setWidth 3 ||
            bv.isAppOfArity ``BitVec.zeroExtend 3) ||
        ((twoPowExp? m).isSome &&
          hasConstAny i0 #[``HSub.hSub, ``Nat.sub, ``BitVec.toNat])
    | none => false).isSome

private def hasTwoPowMod (e : Expr) : Bool :=
  (e.find? fun sub =>
    let s := sub.consumeMData
    let m? :=
      if s.isAppOfArity ``HMod.hMod 6 && (s.getArg! 0).isConstOf ``Nat then some (s.getArg! 5)
      else if s.isAppOfArity ``Nat.mod 2 then some (s.getArg! 1)
      else none
    m?.any fun m => (twoPowExp? m).isSome).isSome

private def hasBitVecOfNatToNat (e : Expr) : Bool :=
  (e.find? fun sub =>
    let s := sub.consumeMData
    s.isAppOfArity ``BitVec.toNat 2 &&
      (s.getArg! 1).consumeMData.isAppOfArity ``OfNat.ofNat 3).isSome

private def needsBvIdxNorm (ty : Expr) : Bool :=
  if ty.hasExprMVar then false
  else
    let nonDep := match ty.consumeMData with
      | .forallE _ _ b _ => !b.hasLooseBVar 0
      | _ => true
    nonDep && !mentionsSpatialOrWp ty &&
      ((hasConstAny ty #[``BitVec.toNat] &&
        hasConstAny ty #[
          ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight,
          ``HMul.hMul, ``HSub.hSub, ``BitVec.setWidth, ``BitVec.zeroExtend, ``HAnd.hAnd,
          ``Complement.complement
        ]) ||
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
  if e0.isAppOfArity ``HSub.hSub 6 && (e0.getArg! 0).isConstOf ``Nat then
    if (twoPowExp? (e0.getArg! 4)).any (· > 8) then return .rfl
  if !e0.isRawNatLit && (← inferType e0).isConstOf ``Nat then
    if let some v := evalNormIdxNat? e0 then
      if v ≤ 65536 then
        let vE ← Sym.share (mkNatLit v)
        if Sym.isSameExpr e vE then return .rfl
        let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) vE
        return .step vE pf (done := true)
    return .rfl
  Sym.Simp.evalGround {} e0

private def normIdxGrindConfig (base : Lean.Grind.Config := {}) : Lean.Grind.Config :=
  { base with
    ematch := 0
    branches := 8
    splits := 4
    splitIte := true
    splitMatch := false
    splitIndPred := false
    splitImp := false
    ext := false
    funext := false
    mbtc := false }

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
        Meta.Grind.add r.expr (mkApp4 (mkConst ``Eq.mp [Level.zero]) d.type r.expr pf d.toExpr)
      if (← Meta.Grind.solve g2).isSome then
        return none
      let pf ← instantiateMVars mvar
      if pf.hasSyntheticSorry || pf.hasExprMVar then return none
      return some pf : Meta.Grind.GrindM (Option Expr)) methods ctx' |>.run' st
    return res
  catch _ =>
    return none
  finally
    modifyThe Sym.State fun s => { s with issues := savedIssues }

private abbrev ChildTier2Cache :=
  Option (MVarId × Meta.Grind.Goal × Meta.Grind.State × Std.HashMap Expr (Option Expr))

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
          cacheRef.set (some (cur, g1', s1', {}))
          pure (g1', s1', {})
      | none =>
        let (g1', s1') ← buildFor cur
        cacheRef.set (some (cur, g1', s1', {}))
        pure (g1', s1', {})
    if let some cached := memo[prop]? then return cached
    let res ← runChildBoundedGrind? goal1 prop methods ctx st
    cacheRef.set (some (cur, goal1, st, memo.insert prop res))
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
  ``normIdx_toNat_OfNat,
  ``normIdx_bv32_setWidth64_toNat,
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
  ``normIdx_bv_lt, ``normIdx_bv_le
]

private def getNormIdxThms : MetaM Sym.Simp.Theorems := do
  if let some thms ← normIdxThmsRef.get then return thms
  let mut thms : Sym.Simp.Theorems := {}
  for d in normIdxThmNames do
    thms := thms.insert (← Sym.Simp.mkTheoremFromDecl d)
  normIdxThmsRef.set (some thms)
  return thms

private def normIdxDivAndMask : Sym.Simp.Simproc := fun e => do
  let e0 := e.consumeMData
  let div? :=
    if e0.isAppOfArity ``HDiv.hDiv 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.div 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  if let some (num, den) := div? then
    if let some cv := evalNormIdxNat? den then
      if cv > 0 then
        let mul? :=
          let n0 := num.consumeMData
          if n0.isAppOfArity ``HMul.hMul 6 && (n0.getArg! 0).isConstOf ``Nat then
            some (n0.getArg! 4, n0.getArg! 5)
          else if n0.isAppOfArity ``Nat.mul 2 then
            some (n0.getArg! 0, n0.getArg! 1)
          else none
        if let some (a, b) := mul? then
          if evalNormIdxNat? a == some cv then
            let hPos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, den])
            let pf ← mkExpectedTypeHint
              (mkApp3 (mkConst ``normIdx_mul_div_cancel_left) den b hPos) (← mkEq e b)
            return .step b pf
          if evalNormIdxNat? b == some cv then
            let hPos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, den])
            let pf ← mkExpectedTypeHint
              (mkApp3 (mkConst ``normIdx_mul_div_cancel_right) den a hPos) (← mkEq e a)
            return .step a pf
  let and? :=
    if e0.isAppOfArity ``HAnd.hAnd 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.land 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  if let some (a, m) := and? then
    if let some mv := evalNormIdxNat? m then
      if mv > 0 && (mv &&& (mv + 1)) == 0 then
        let k := Nat.log2 (mv + 1)
        let kE := mkNatLit k
        let powE ← mkAppM ``HPow.hPow #[mkNatLit 2, kE]
        let e' ← mkAppM ``HMod.hMod #[a, powE]
        let pf ← mkExpectedTypeHint
          (mkApp2 (mkConst ``Nat.and_two_pow_sub_one_eq_mod) a kE) (← mkEq e e')
        return .step e' pf
  return .rfl

private partial def collectModWrapTerms (m : Expr) (e : Expr)
    (pos neg : Array Expr) (wraps : Nat) : Array Expr × Array Expr × Nat :=
  let e0 := e.consumeMData
  let addPair? :=
    if e0.isAppOfArity ``HAdd.hAdd 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.add 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  if let some (a, b) := addPair? then
    let (p1, n1, w1) := collectModWrapTerms m a pos neg wraps
    collectModWrapTerms m b p1 n1 w1
  else
    let subPair? :=
      if e0.isAppOfArity ``HSub.hSub 6 && (e0.getArg! 0).isConstOf ``Nat then
        some (e0.getArg! 4, e0.getArg! 5)
      else if e0.isAppOfArity ``Nat.sub 2 then
        some (e0.getArg! 0, e0.getArg! 1)
      else none
    if let some (lhs, rhs) := subPair? then
      let sameMod := lhs == m ||
        ((twoPowExp? m).isSome && twoPowExp? lhs == twoPowExp? m) ||
        ((evalNormIdxNat? m).isSome && evalNormIdxNat? lhs == evalNormIdxNat? m)
      if sameMod then (pos, neg.push rhs, wraps + 1)
      else (pos.push e, neg, wraps)
    else (pos.push e, neg, wraps)

private def mkNatSumExpr (xs : Array Expr) : MetaM Expr := do
  let some x0 := xs[0]? | return mkNatLit 0
  xs.extract 1 xs.size |>.foldlM (fun acc x => mkAppM ``HAdd.hAdd #[acc, x]) x0

private def normIdxWrapElim (tier2 : Expr → Sym.SymM (Option Expr)) : Sym.Simp.Simproc :=
    fun e => do
  let e0 := e.consumeMData
  let mod? :=
    if e0.isAppOfArity ``HMod.hMod 6 && (e0.getArg! 0).isConstOf ``Nat then
      some (e0.getArg! 4, e0.getArg! 5)
    else if e0.isAppOfArity ``Nat.mod 2 then
      some (e0.getArg! 0, e0.getArg! 1)
    else none
  let some (t, m) := mod? | return .rfl
  if (twoPowExp? m).isSome || (evalNormIdxNat? m).any (· > 0) then
    let prop ← mkAppM ``LT.lt #[t, m]
    if let some hLt ← tier2 prop then
      let pf ← mkExpectedTypeHint (mkApp3 (mkConst ``normIdx_wrap_elim) t m hLt) (← mkEq e t)
      return .step t pf
    let (pos, neg, wraps) := collectModWrapTerms m t #[] #[] 0
    if wraps ≥ 1 && !pos.isEmpty && !neg.isEmpty then
      let posE ← mkNatSumExpr pos
      let negE ← mkNatSumExpr neg
      let r ← Sym.shareCommon (← mkAppM ``HSub.hSub #[posE, negE])
      let ltProp ← mkAppM ``LT.lt #[r, m]
      if let some hLt ← tier2 ltProp then
        let kRaw := mkRawNatLit wraps
        let kE := mkApp3 (mkConst ``OfNat.ofNat [Level.zero])
          (mkConst ``Nat) kRaw (mkApp (mkConst ``instOfNatNat) kRaw)
        let eqRhs ← mkAppM ``HAdd.hAdd #[r, ← mkAppM ``HMul.hMul #[m, kE]]
        let eqProp ← mkEq t eqRhs
        if let some hEq ← tier2 eqProp then
          let pf ← mkExpectedTypeHint
            (mkApp6 (mkConst ``normIdx_multi_wrap_elim) t r kE m hEq hLt) (← mkEq e r)
          return .step r pf
  return .rfl

private def collapseNestedOfNatStep : Sym.DSimp.DSimproc := fun e => do
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty := e.getArg! 0
    let val := e.getArg! 1
    let inst := e.getArg! 2
    if ty.isConstOf ``Nat && val.isAppOfArity ``OfNat.ofNat 3 &&
       inst.isAppOfArity ``instOfNatNat 1 then
      return .step val
  return .rfl

private def runNormIdxSym (ty : Expr) (methods : Sym.Simp.Methods) :
    Sym.SymM (Expr × Option Expr) := do
  let run1 (e : Expr) : Sym.SymM (Expr × Option Expr) := do
    let e0 ← instantiateMVars e
    let ePre ← Sym.preprocessExpr e0
    match ← Sym.simp ePre methods with
    | .rfl _ _ => return (e0, none)
    | .step e' h _ _ => return (e', some h)
  let mut cur := ty
  let mut pfAcc? : Option Expr := none
  for _ in [:3] do
    let (next, pf?) ← run1 cur
    let some h := pf? | break
    pfAcc? ← match pfAcc? with
      | none => pure (some h)
      | some acc => pure (some (← mkEqTrans acc h))
    cur := next
  return (cur, pfAcc?)

/-- Normalise C0 terms in new local declarations (including `Val (.bits n)` → `BitVec n`) and, for
non-`wp` goals, in the target (where call-spec instantiations leave `Arg.val` terms).
When `framecalc.normIdx = true`, also splits new `Exists`/`And` declarations and normalizes
new non-spatial pure `Prop` hypotheses containing `BitVec.toNat` with bitvector/scaling ops. -/
private def normNewGoal (m : MVarId) (parent : LocalContext) :
    Meta.Grind.GrindM MVarId := m.withContext do
  let mut m := m
  for d in lctxDecls (← m.getDecl).lctx do
    if parent.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    let ty' ← normC0Term ty (valToBitVec := true)
    if ty' != ty then
      m ← m.replaceLocalDeclDefEq d.fvarId ty'
  if (← wpHead? m).isNone then
    let target ← instantiateMVars (← m.getType)
    let target' ← normC0Term target
    if target' != target then
      m ← m.replaceTargetDefEq target'
  unless FC.framecalc.normIdx.get (← getOptions) do
    return m
  for d in lctxDecls (← m.getDecl).lctx do
    if parent.contains d.fvarId then continue
    let ty ← instantiateMVars d.type
    let ty' ← Sym.dsimp (← Sym.shareCommonWithoutChecks ty)
      (methods := { post := collapseNestedOfNatStep })
    if ty' != ty then
      m ← m.replaceLocalDeclDefEq d.fvarId ty'
  let mut cur ← splitNew m parent
  let mut candIds : Array FVarId := #[]
  for d in lctxDecls (← cur.getDecl).lctx do
    if parent.contains d.fvarId || d.isLet then continue
    let ty ← instantiateMVars d.type
    if !(← cur.withContext (isProp ty)) then continue
    if ← cur.withContext (FC.isSpatialHyp ty) then continue
    if needsBvIdxNorm ty then
      candIds := candIds.push d.fvarId
  if candIds.isEmpty then
    return cur
  let thms ← getNormIdxThms
  let tier2For ← mkChildTier2Factory
  for i in [:candIds.size] do
    let fid := candIds[i]!
    let (cur', subst) ← cur.withContext do
      let some decl := (← getLCtx).find? fid | return (cur, ({} : FVarSubst))
      let ty ← instantiateMVars decl.type
      let methods : Sym.Simp.Methods := {
        pre := Sym.Simp.simpControl >> Sym.Simp.simpArrowTelescope
        post := normIdxEvalGround <|> thms.rewrite <|> normIdxDivAndMask <|>
          normIdxWrapElim (tier2For cur)
      }
      let (ty', pf?) ← runNormIdxSym ty methods
      let some hEq := pf? | return (cur, ({} : FVarSubst))
      let res ← cur.replaceLocalDecl fid ty' hEq
      return (res.mvarId, res.subst)
    if cur' != cur then
      for j in [i + 1 : candIds.size] do
        if let .fvar newId := subst.get candIds[j]! then
          candIds := candIds.set! j newId
    cur := cur'
  return cur

/-- A goal produced by a `TacticM` step from the Grind goal `g` (whose context is `parent`): its new
hypotheses are split (`splitNew`), and it keeps `g`'s E-graph, internalising only the declarations
it added. A goal whose context dropped some of `parent`'s declarations gets a fresh E-graph. -/
public def childGoal (g : Meta.Grind.Goal) (parent : LocalContext) (m : MVarId) :
    GrindTacticM Meta.Grind.Goal := do
  let normIdx := FC.framecalc.normIdx.get (← getOptions)
  let m ← Elab.Tactic.Grind.liftGrindM (normNewGoal m parent)
  let m ← if normIdx then pure m else splitNew m parent
  let d ← m.getDecl
  let extends_ := parent.foldl (fun ok x => ok && d.lctx.contains x.fvarId) true
  Elab.Tactic.Grind.liftGrindM do
    let (g0, known) ← if extends_ then pure ({ g with mvarId := m }, parent)
      else pure (← Meta.Grind.mkGoal m, {})
    Meta.Grind.GoalM.run' g0 <| withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx known)

/-- A jump to a loop head or join point whose hypothesis is in context (`hJ : ∀ xs m, Inv xs m → J
xs m` from `wp_loop_inv`, or the back-edge `ih`): apply it only when the choice is forced —
exactly one local hypothesis has the goal's head predicate as its conclusion, and applying it
leaves only proof obligations — with the tuple `match`es reduced via `Sym.dsimp`. -/
private partial def splitJoinSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    splitJoinSepAtoms e.appArg! (splitJoinSepAtoms e.appFn!.appArg! acc)
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc
  else acc.push e

private partial def etaExpandStructMVar? (m : MVarId) (fuel : Nat := 3) : MetaM Bool := do
  if fuel == 0 || (← m.isAssigned) then return false
  let ty ← whnf (← instantiateMVars (← m.getType))
  let .const structName lvls := ty.getAppFn | return false
  let env ← getEnv
  unless isStructure env structName && !isClass env structName do return false
  let ctor := getStructureCtor env structName
  let ctorVal ← getConstInfoCtor ctor.name
  if ctorVal.numFields == 0 || ctorVal.numFields > 16 then return false
  let params := ty.getAppArgs.take ctorVal.numParams
  let ctorFn := mkAppN (mkConst ctor.name lvls) params
  let mut curTy ← inferType ctorFn
  let mut fieldArgs : Array Expr := #[]
  let mut newMVars : Array MVarId := #[]
  for _ in [:ctorVal.numFields] do
    curTy ← whnf curTy
    let .forallE n d b _ := curTy | return false
    let fv ← mkFreshExprMVar d .natural n
    fieldArgs := fieldArgs.push fv
    newMVars := newMVars.push fv.mvarId!
    curTy := b.instantiate1 fv
  let val := mkAppN ctorFn fieldArgs
  if ← isDefEq (mkMVar m) val then
    for fm in newMVars do
      discard <| etaExpandStructMVar? fm (fuel - 1)
    return true
  return false

private def collectUnassignedNonPropMVars (gs : List MVarId) : MetaM (Array MVarId) := do
  let mut seen : Std.HashSet MVarId := {}
  let mut out : Array MVarId := #[]
  let addMV (mv : MVarId) (seen : Std.HashSet MVarId) (out : Array MVarId) :
      MetaM (Std.HashSet MVarId × Array MVarId) := do
    if seen.contains mv || (← mv.isAssigned) then return (seen, out)
    let mTy ← instantiateMVars (← mv.getType)
    if ← isProp mTy then return (seen, out)
    return (seen.insert mv, out.push mv)
  for g in gs do
    if ← g.isAssigned then continue
    let (s, o) ← addMV g seen out
    seen := s; out := o
    let ty ← instantiateMVars (← g.getType)
    let (_, st) ← (Meta.collectMVars ty).run {}
    for mv in st.result do
      let (s', o') ← addMV mv seen out
      seen := s'; out := o'
  return out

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
  | .lam _ _ (.app f (.bvar 0)) _ =>
    return some (if !f.hasLooseBVar 0 then f else unf)
  | _ => return some unf

private def tryDefEqDefault (a b : Expr) : MetaM Bool := do
  let s ← saveState
  if ← withDefault (isDefEq a b) then
    return true
  restoreState s
  return false

private partial def collectJoinAndConjuncts (e : Expr) (acc : Array Expr := #[]) :
    Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    collectJoinAndConjuncts e.appArg! (collectJoinAndConjuncts e.appFn!.appArg! acc)
  else
    acc.push e

private partial def isMVarOrStructProj (e : Expr) : Bool :=
  let e := e.consumeMData.headBeta
  if e.isMVar then true
  else if e.isProj then isMVarOrStructProj e.projExpr!
  else if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    isMVarOrStructProj (e.getArg! 2)
  else false

private def collectContextMVars (m : MVarId) : MetaM (Std.HashSet MVarId) := m.withContext do
  let mut seen : Std.HashSet MVarId := {}
  let (_, stTgt) ← (Meta.collectMVars (← instantiateMVars (← m.getType))).run {}
  for mv in stTgt.result do
    seen := seen.insert mv
  for d in lctxDecls (← getLCtx) do
    let (_, stD) ← (Meta.collectMVars (← instantiateMVars d.type)).run {}
    for mv in stD.result do
      seen := seen.insert mv
  return seen

private def resolveJoinSubgoals (m : MVarId) (preMVars : Std.HashSet MVarId)
    (gs0 : List MVarId) (unifyGhost : Bool) : MetaM (List MVarId) := m.withContext do
  let mut gs ← gs0.filterM fun g => return !(← g.isAssigned)
  if !unifyGhost then
    unless ← gs.allM (fun g => g.withContext do isProp (← instantiateMVars (← g.getType))) do
      throwError "applyJoinHyp?: unresolved non-proof argument"
    let remMVs ← collectUnassignedNonPropMVars gs
    for mv in remMVs do
      unless preMVars.contains mv do
        throwError "applyJoinHyp?: unresolved non-proof argument"
    return gs
  let freshMVs ← collectUnassignedNonPropMVars gs
  -- Collect spatial hyps in caller context once.
  let lctxArr := lctxDecls (← getLCtx)
  let mut spatialHyps : Array (LocalDecl × Expr × Expr) := #[]
  for d in lctxArr do
    if d.isAuxDecl then continue
    let dTy ← instantiateMVars d.type
    if let some (dPred, dMem) ← FC.spatialView? dTy then
      spatialHyps := spatialHyps.push (d, dPred, dMem)
  let runUnifyPass (gsCur : List MVarId) : MetaM (List MVarId) := do
    for _ in [:4] do
      let mut changed := false
      for g in gsCur do
        if ← g.isAssigned then continue
        let gTy ← instantiateMVars (← g.getType)
        if let some (_, lhs, rhs) := gTy.eq? then
          if (isMVarOrStructProj lhs && !rhs.hasExprMVar) ||
              (isMVarOrStructProj rhs && !lhs.hasExprMVar) then
            if ← tryDefEqDefault lhs rhs then
              let lhs' ← instantiateMVars lhs
              if !lhs'.hasExprMVar then
                g.assign (← mkEqRefl lhs')
                changed := true
                continue
        if let some (gPred, gMem) ← FC.spatialView? gTy then
          if gTy.hasExprMVar then
            let mut matched := false
            for (d, dPred, dMem) in spatialHyps do
              if !(gMem == dMem || (← withNewMCtxDepth (isDefEq gMem dMem))) then continue
              if ← tryDefEqDefault gPred dPred then
                let dTyInst ← instantiateMVars d.type
                let gTyInst ← instantiateMVars gTy
                if ← tryDefEqDefault gTyInst dTyInst then
                  g.assign d.toExpr
                changed := true
                matched := true
                break
            if matched then continue
            let gUnf? ← unfoldPredHeadOnce? gPred
            let gAtoms := splitJoinSepAtoms (gUnf?.getD gPred)
            for (d, dPred, dMem) in spatialHyps do
              if !(gMem == dMem || (← withNewMCtxDepth (isDefEq gMem dMem))) then continue
              let dUnf? ← unfoldPredHeadOnce? dPred
              let dAtoms := splitJoinSepAtoms (dUnf?.getD dPred)
              let mut hit := false
              for ga0 in gAtoms do
                let ga ← instantiateMVars ga0
                if !ga.hasExprMVar then continue
                let mut candA? : Option Expr := none
                let mut ambig := false
                for a in dAtoms do
                  let sProbe ← saveState
                  let ok ← withDefault (isDefEq ga a)
                  restoreState sProbe
                  if ok then
                    if candA?.isSome then ambig := true; break
                    candA? := some a
                if !ambig then
                  if let some winA := candA? then
                    if ← tryDefEqDefault ga winA then
                      hit := true
              if !hit then
                if let (some gUnf, some dUnf) := (gUnf?, dUnf?) then
                  if ← tryDefEqDefault gUnf dUnf then
                    hit := true
              if hit then
                let gPredNow ← instantiateMVars gPred
                if !gPredNow.hasExprMVar then
                  let sc ← FC.mkSepCtx (← inferType dMem)
                  if let some eq? ← sc.provePermEq? dPred gPredNow then
                    let pf ← mkExpectedTypeHint (← FC.castHeap d.toExpr eq? dMem)
                      (← instantiateMVars gTy)
                    g.assign pf
                changed := true
                break
            if changed then continue
        if gTy.hasExprMVar && (← isProp gTy) then
          let mut matchD : Option LocalDecl := none
          let mut multi := false
          for d in lctxArr do
            if d.isAuxDecl then continue
            let dTy ← instantiateMVars d.type
            if dTy.hasExprMVar then continue
            let saved ← saveState
            if ← withDefault (isDefEq gTy dTy) then
              restoreState saved
              if matchD.isSome then multi := true; break
              matchD := some d
            else
              restoreState saved
          if !multi then
            if let some d := matchD then
              if ← tryDefEqDefault gTy (← instantiateMVars d.type) then
                g.assign d.toExpr
                changed := true
                continue
        if gTy.consumeMData.isAppOfArity ``And 2 && gTy.hasExprMVar then
          for c0 in collectJoinAndConjuncts gTy do
            let c ← instantiateMVars c0
            if let some (_, lhs, rhs) := c.eq? then
              if (isMVarOrStructProj lhs && !rhs.hasExprMVar) ||
                  (isMVarOrStructProj rhs && !lhs.hasExprMVar) then
                if ← tryDefEqDefault lhs rhs then
                  changed := true
            else if let some (cPred, cMem) ← FC.spatialView? c then
              if c.hasExprMVar then
                let mut matched := false
                for (_d, dPred, dMem) in spatialHyps do
                  if !(cMem == dMem || (← withNewMCtxDepth (isDefEq cMem dMem))) then continue
                  if ← tryDefEqDefault cPred dPred then
                    changed := true; matched := true; break
                unless matched do
                  let cUnf? ← unfoldPredHeadOnce? cPred
                  for (_d, dPred, dMem) in spatialHyps do
                    if !(cMem == dMem || (← withNewMCtxDepth (isDefEq cMem dMem))) then continue
                    let dUnf? ← unfoldPredHeadOnce? dPred
                    let dAtoms := splitJoinSepAtoms (dUnf?.getD dPred)
                    let mut hit := false
                    for a in dAtoms do
                      if ← tryDefEqDefault cPred a then
                        hit := true; break
                      if let some cUnf := cUnf? then
                        let cAtoms := splitJoinSepAtoms cUnf
                        if cAtoms.size == 1 then
                          if ← tryDefEqDefault cAtoms[0]! a then
                            hit := true; break
                    if hit then
                      changed := true; break
      unless changed do break
    gsCur.filterM fun g => return !(← g.isAssigned)
  -- Pass 0: whole-term unification before structure eta-expansion.
  gs ← runUnifyPass gs
  -- Pass 1: eta-expand remaining unassigned structure/Prod ghost mvars and unify again.
  let mut expanded := false
  for mv in freshMVs do
    unless ← mv.isAssigned do
      if ← etaExpandStructMVar? mv then
        expanded := true
  if expanded then
    gs ← runUnifyPass gs
  unless ← gs.allM (fun g => g.withContext do isProp (← instantiateMVars (← g.getType))) do
    throwError "applyJoinHyp?: unresolved non-proof argument"
  let remMVs ← collectUnassignedNonPropMVars gs
  for mv in remMVs do
    unless preMVars.contains mv do
      throwError "applyJoinHyp?: unresolved non-proof argument"
  return gs

/-- Apply a join/loop hypothesis (or explicit `proof?`) to a continuation-jump goal `m`,
unifying ghost-state binders (`Prod`/structures + spatial hypotheses) and normalizing subgoals. -/
public def applyJoinHypWith? (m : MVarId) (proof? : Option Expr := none)
    (unifyGhost : Bool := true) : Sym.SymM (Option (List MVarId)) := m.withContext do
  let some gs ← withDefault do
    let pf? ← match proof? with
      | some p => pure (some p)
      | none =>
        let ty ← instantiateMVars (← m.getType)
        let ty := if unifyGhost then FC.Head.reduceSmall ty else ty
        let .fvar j := ty.getAppFn | pure none
        let skipPost ← if unifyGhost then
            let jTy := (← instantiateMVars (← inferType (.fvar j))).consumeMData
            pure (jTy.isAppOf ``LeanQbe.T.Post)
          else pure false
        if skipPost then pure none
        else
          let mut cands : Array LocalDecl := #[]
          for d in lctxDecls (← getLCtx) do
            let concl ← forallTelescopeReducing d.type fun _ c => pure c
            let head := if unifyGhost then (FC.Head.reduceSmall concl).consumeMData.getAppFn
              else concl.getAppFn
            if head == .fvar j then
              cands := cands.push d
          match cands with
          | #[d] => pure (some d.toExpr)
          | _ => pure none
    let some pf := pf? | return (none : Option (List MVarId))
    if !unifyGhost then
      (observing? (do
        let gs ← m.apply pf
        let gs ← gs.filterM fun g => return !(← g.isAssigned)
        unless ← gs.allM (fun g => g.withContext do isProp (← instantiateMVars (← g.getType))) do
          throwError "applyJoinHyp?: unresolved non-proof argument"
        pure gs) : MetaM _)
    else
      let preMVars ← collectContextMVars m
      let applyWithMetaFallback : MetaM (List MVarId) := do
        let s ← saveState
        try
          return ← m.apply pf
        catch _ =>
          restoreState s
          let pfTy ← instantiateMVars (← inferType pf)
          let (mvars, _, concl) ← forallMetaTelescopeReducing pfTy
          for mv in mvars do
            unless ← mv.mvarId!.isAssigned do
              let mTy ← instantiateMVars (← mv.mvarId!.getType)
              unless ← isProp mTy do
                discard <| etaExpandStructMVar? mv.mvarId!
          let mTy ← instantiateMVars (← m.getType)
          unless ← withDefault (isDefEq concl mTy) do
            throwError "applyJoinHyp?: conclusion mismatch"
          m.assign (mkAppN pf mvars)
          let mut out : List MVarId := []
          for mv in mvars do
            unless ← mv.mvarId!.isAssigned do
              out := out ++ [mv.mvarId!]
          return out
      (observing? (do
        let gs ← applyWithMetaFallback
        resolveJoinSubgoals m preMVars gs true) : MetaM _)
    | return none
  let dsimpMethods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch
  }
  let gs' ← gs.mapM fun g => g.withContext do
    let t ← instantiateMVars (← g.getType)
    let tShared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs t)
    let t' ← Sym.dsimp tShared (methods := dsimpMethods)
    if t' != t then g.replaceTargetDefEq t' else pure g
  return some gs'

private def applyJoinHyp? (m : MVarId) : Sym.SymM (Option (List MVarId)) :=
  applyJoinHypWith? m none false

/-- Internalise the new declarations of `gs` into `g`'s E-graph. -/
public def childGoals (g : Meta.Grind.Goal) (parent : LocalContext) (gs : List MVarId) :
    GrindTacticM (List Meta.Grind.Goal) :=
  withTraceNode `fstep (fun _ => return m!"child goals: {gs.length}") do
    gs.mapM (childGoal g parent)

/-- Outcome of trying one hybrid step on a Grind goal. -/
private inductive StepResult where
  | stepped (goals : List Meta.Grind.Goal)
  | notSteppable
  | stuck (report : MessageData)

private def runMemStep (g : Meta.Grind.Goal) (k : FC.GrindContextM Expr) :
    GrindTacticM StepResult := do
  let b : Elab.Tactic.Grind.SavedState ← saveState
  try
    return .stepped (← FC.runSessionOn g {} k)
  catch e =>
    if e.isInterrupt || e.isRuntime then throw e
    restoreState b
    return .stuck e.toMessageData

/-- Hook for in-`Grind` `Expr.jnz` stepping + `FastPropBv`/bounded-Grind dead-branch pruning
(registered by `C0StepperCore`). -/
public initialize jnzStepHookRef :
    IO.Ref (Meta.Grind.Goal → Array Expr → Expr → GrindTacticM (Option (List Meta.Grind.Goal))) ←
  IO.mkRef fun _ _ _ => pure none

/-- One hybrid step on a Grind goal (`sym =>` mode). Memory steps run a framecalc session on the
goal's E-graph, returning `.stuck` when framing fails; `Expr.jnz` steps directly inside the Grind
session with `FastPropBv`/bounded-Grind dead-branch pruning; anything else is one `c0_hstep`, whose
new declarations (`J`, `hJ`, lets) are added to the goal's E-graph. Nothing is ever
re-internalised, and the ambient `Sym` state (hash-consing table, caches) spans the whole run.
When `unrollGroup := false`, stepping stops before `Expr.group` (matching `c0_hsteps_nogrp`). -/
private def fstepGoal (g : Meta.Grind.Goal) (using? : Option Expr := none)
    (unrollGroup : Bool := true) : GrindTacticM StepResult := do
  if let some (args, e) ← g.mvarId.withContext (wpHead? g.mvarId) then
    if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      let ea := e.getAppArgs
      return ← runMemStep g (stepLoad args ea[3]! ea[4]! ea[5]! using?)
    if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let ea := e.getAppArgs
      return ← runMemStep g (stepStore args ea[3]! ea[4]! ea[5]! ea[6]! using?)
    if !unrollGroup && e.isAppOf ``LeanQbe.T.Expr.group then
      return .notSteppable
    if using?.isNone && e.isAppOfArity ``LeanQbe.T.Expr.jnz 6 then
      if let some gs ← (← jnzStepHookRef.get) g args e then
        return .stepped gs
  -- SLRO `Func.wpRo` / `Func.wpRoInd` unfolding
  let ty0 ← g.mvarId.withContext do
    return (← instantiateMVars (← g.mvarId.getType)).cleanupAnnotations
  if ty0.isAppOf ``LeanQbe.T.Func.wpRo && ty0.getAppNumArgs ≥ 5 then
    let parent := (← g.mvarId.getDecl).lctx
    if let some c := (ty0.getArg! 4).consumeMData.getAppFn.constName? then
      let gs ← Tactic.run g.mvarId (evalTactic (← `(tactic|
        unfold LeanQbe.T.Func.wpRo $(mkIdent c):ident)))
      return .stepped (← childGoals g parent gs)
  if ty0.isAppOf ``LeanQbe.T.Func.wpRoInd && ty0.getAppNumArgs ≥ 6 then
    let parent := (← g.mvarId.getDecl).lctx
    if let some c := (ty0.getArg! 5).consumeMData.getAppFn.constName? then
      let gs ← Tactic.run g.mvarId (evalTactic (← `(tactic|
        unfold LeanQbe.T.Func.wpRoInd $(mkIdent c):ident)))
      return .stepped (← childGoals g parent gs)
  -- SLRO `wpRo` / `wpRoInd` stepping (active when `WpRoHeadRules` is imported)
  if (← getEnv).contains `FC.Head.head_wpRo_roAddr then
    let roMatch? ← g.mvarId.withContext do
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
        let rMem ← runMemStep g
          (stepLoad roArgs ea[3]! ea[4]! ea[5]! using? (some (ro, psi?, m, false, none)))
        match rMem with
        | .stepped gs => return .stepped gs
        | _ =>
          let roDisj? ← g.mvarId.withContext (findRoDisjHyp m roMem)
          return ← runMemStep g
            (stepLoad roArgs ea[3]! ea[4]! ea[5]! using? (some (ro, psi?, roMem, true, roDisj?)))
      if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
        let ea := e.getAppArgs
        let roDisj? ← g.mvarId.withContext (findRoDisjHyp m roMem)
        return ← runMemStep g
          (stepStore roArgs ea[3]! ea[4]! ea[5]! ea[6]! using? (some (ro, psi?, roDisj?)))
      if !unrollGroup && e.isAppOf ``LeanQbe.T.Expr.group then
        return .notSteppable
      if using?.isNone then
        let parent := (← g.mvarId.getDecl).lctx
        let gs? ← try
          some <$> Tactic.run g.mvarId (Tactic.withoutRecover do
            unless ← stepWpRoNonMem g.mvarId roArgs e unrollGroup (isInd := isInd) do
              throwError "fstep (wpRo): no step applies")
        catch _ => pure none
        if let some gs := gs? then
          if gs != [g.mvarId] then
            return .stepped (← childGoals g parent gs)
        return .notSteppable
  if let some u := using? then
    throwError "fstep: `using {u}` applies to loads and stores; the next step is not one"
  let parent := (← g.mvarId.getDecl).lctx
  -- a jump to a loop head / join point with its hypothesis in context
  let joined? ← withTraceNode `fstep (fun _ => return m!"join hypothesis") do
    Elab.Tactic.Grind.liftGrindM (applyJoinHyp? g.mvarId)
  if let some gs := joined? then return .stepped (← childGoals g parent gs)
  let gs? ← withTraceNode `fstep (fun _ => return m!"c0_hstep") do
    try
      some <$> Tactic.run g.mvarId (Tactic.withoutRecover do
        match ← FC.HeadCore.headStepOnceRes { unrollGroup } with
        | .progressed => pure ()
        | .stuck => throwError "c0_hstep: no step applies"
        | .memFailed msg => throwError msg)
    catch e =>
      trace[framecalc.match] "fstep: c0_hstep failed: {e.toMessageData}"
      pure none
  let some gs := gs? | return .notSteppable
  if gs == [g.mvarId] then return .notSteppable
  return .stepped (← childGoals g parent gs)

public def runFtacticImpl (seq : TSyntax ``Parser.Tactic.tacticSeq) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let gs ← Tactic.run g.mvarId (Tactic.evalTactic seq)
  Elab.Tactic.Grind.replaceMainGoal (← gs.mapM (childGoal g parent))

private def normExitGoal (g : Meta.Grind.Goal) : GrindTacticM Meta.Grind.Goal := do
  let m' ← Tactic.run g.mvarId (do
    let m ← getMainGoal
    setGoals [← FC.Head.normStoppedGoal m])
  match m' with
  | [m1] => return { g with mvarId := m1 }
  | _ => return g

public def runFstepImpl (u : Option Term) (normExit : Bool := true) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let using? ← g.mvarId.withContext do u.mapM (fun t => FC.elabUsing t)
  match ← g.mvarId.withContext (fstepGoal g using?) with
  | .stepped gs =>
    let gs ← if normExit then gs.mapM normExitGoal else pure gs
    Elab.Tactic.Grind.replaceMainGoal gs
  | .notSteppable => throwError "fstep: nothing to step"
  | .stuck report => throwError report

/-- Returns `true` if `e` has at least two visible straight-line steps (avoids hoisting `Q_fc`
on tiny 1-step `fsteps_nogrp` invocations). -/
private partial def hasAtLeastTwoSteps (e : Expr) (seen : Nat := 0) : Bool :=
  if seen ≥ 2 then true
  else
    let e := FC.HeadCore.peelBlocksGet e
    if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 || e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      match e.appArg! with
      | .lam _ _ b _ => hasAtLeastTwoSteps b (seen + 1)
      | _ => seen + 1 ≥ 2
    else if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      hasAtLeastTwoSteps e.appArg! (seen + 1)
    else false

/-- Hoist a compound postcondition `Q` of a `wp`/`wpRo`/`wpRoInd` goal into a single `.implDetail`
`let Q_fc := Q` ONCE before `fsteps`, avoiding repeated de Bruijn copies of `Q` across every store
depth. Only fires when `Q` is large (`≥ 60` objs) and the program has `≥ 2` straight-line steps.
Returns `(g', some (qFv, Q))` when hoisted. -/
public def hoistWpPostForFsteps? (g : Meta.Grind.Goal) :
    GrindTacticM (Meta.Grind.Goal × Option (FVarId × Expr)) := do
  unless FC.framecalc.compactSteps.get (← getOptions) do return (g, none)
  let res? ← g.mvarId.withContext do
    let ty0 ← instantiateMVars (← g.mvarId.getType)
    let ty := ty0.cleanupAnnotations
    let idxPair? : Option (Nat × Nat) :=
      if ty.isAppOfArity ``LeanQbe.T.wp 6 then some (2, 4)
      else if ty.isAppOfArity ``LeanQbe.T.wpRo 7 then some (3, 5)
      else if ty.isAppOfArity ``LeanQbe.T.wpRoInd 8 then some (4, 6)
      else none
    let some (qIdx, eIdx) := idxPair? | return none
    let args := ty.getAppArgs
    let Q := args[qIdx]!
    if Q.isFVar || Q.isConst || Q.isMVar || Q.hasExprMVar then return none
    unless hasAtLeastTwoSteps args[eIdx]! do return none
    if (← Q.numObjs) < 60 then return none
    let qTy ← inferType Q
    let qName ← MonadQuotation.addMacroScope `Q_fc
    let mDef ← g.mvarId.define qName qTy Q
    let (qFv, mIntro) ← mDef.intro1P
    let ty' := mkAppN ty.getAppFn (args.set! qIdx (.fvar qFv))
    let mChanged ← mIntro.withContext (mIntro.replaceTargetDefEq ty')
    let d ← mChanged.getDecl
    let lctx' := d.lctx.setKind qFv .implDetail
    let mClean ← mkFreshExprMVarAt lctx' d.localInstances d.type .syntheticOpaque d.userName
    mChanged.assign mClean
    return some (mClean.mvarId!, qFv, Q)
  match res? with
  | some (mNew, qFv, Q) => return ({ g with mvarId := mNew }, some (qFv, Q))
  | none => return (g, none)

/-- Unfold and clear a hoisted `Q_fc` postcondition on a residual goal at `fsteps` exit so user
goals never observe `Q_fc`. -/
public def unhoistWpPostAtExit (g : Meta.Grind.Goal) (qFv : FVarId) (Q : Expr) :
    GrindTacticM Meta.Grind.Goal := do
  let mNew ← Elab.Tactic.Grind.liftGrindM <| g.mvarId.withContext do
    let mut cur := g.mvarId
    let tgt ← instantiateMVars (← cur.getType)
    if tgt.containsFVar qFv then
      let tgt1 := (tgt.replace fun s => if s == .fvar qFv then some Q else none).headBeta
      let tgt2 ← if (← wpHead? cur).isNone then normC0Term tgt1 else pure tgt1
      cur ← cur.replaceTargetDefEq tgt2
    cur ← cur.tryClear qFv
    return cur
  return { g with mvarId := mNew }

private def isWpExitTarget (mvarId : MVarId) : MetaM Bool := mvarId.withContext do
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  return ty.isAppOf ``LeanQbe.T.wp || ty.isAppOf ``LeanQbe.T.wpRo ||
    ty.isAppOf ``LeanQbe.T.wpRoInd || ty.isAppOf ``LeanQbe.T.Func.wp ||
    ty.isAppOf ``LeanQbe.T.Func.wpRo || ty.isAppOf ``LeanQbe.T.Func.wpRoInd

private partial def stripForallBody (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE _ _ b _ => stripForallBody b
  | other => other

/-- Prune dead join-continuation (`Cont`) local declarations and their companion continuation-guard
hypotheses (`∀ ..., ... → J ...`) that are no longer referenced by the goal target or any retained
live local declaration. Only prunes decls introduced during `fsteps` (`∉ entryFVars`) or bearing
inaccessible macro-scoped names (`J✝`, `a✝`), so user-named pre-existing hyps are untouched. -/
public def pruneDeadContsOnGoal (mvarId : MVarId) (entryFVars : Std.HashSet FVarId) :
    MetaM (MVarId × Array FVarId) := mvarId.withContext do
  let lctx ← getLCtx
  let tgt ← instantiateMVars (← mvarId.getType)
  let mut candConts : Std.HashSet FVarId := {}
  for d in lctx do
    if d.isImplementationDetail || d.isAuxDecl || d.isLet then continue
    if entryFVars.contains d.fvarId && !d.userName.hasMacroScopes then continue
    if tgt.containsFVar d.fvarId then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    if ty.isAppOf ``LeanQbe.T.Cont then
      candConts := candConts.insert d.fvarId
  if candConts.isEmpty then
    return (mvarId, #[])
  let mut candHyps : Std.HashSet FVarId := {}
  for d in lctx do
    if d.isImplementationDetail || d.isAuxDecl || d.isLet then continue
    if candConts.contains d.fvarId then continue
    if entryFVars.contains d.fvarId && !d.userName.hasMacroScopes then continue
    if tgt.containsFVar d.fvarId then continue
    let ty ← instantiateMVars d.type
    let mentionsCand := candConts.toList.any (ty.containsFVar ·)
    if !mentionsCand then continue
    if !(← isProp ty) then continue
    let concl := stripForallBody ty
    if candConts.toList.any (concl.containsFVar ·) then
      candHyps := candHyps.insert d.fvarId
  let mut deadConts := candConts
  let mut deadHyps := candHyps
  let mut changed := true
  while changed do
    changed := false
    for d in lctx do
      let fid := d.fvarId
      if deadConts.contains fid || deadHyps.contains fid then continue
      let ty ← instantiateMVars d.type
      let val? ← d.value?.mapM instantiateMVars
      let mentions (id : FVarId) : Bool :=
        ty.containsFVar id || (val?.map (·.containsFVar id)).getD false
      for j in deadConts.toList do
        if mentions j then
          deadConts := deadConts.erase j
          changed := true
      for h in deadHyps.toList do
        if mentions h then
          deadHyps := deadHyps.erase h
          changed := true
    for h in deadHyps.toList do
      if let some hd := lctx.find? h then
        let hTy ← instantiateMVars hd.type
        let stillDead := deadConts.toList.any (hTy.containsFVar ·)
        let mentionsRevived := candConts.toList.any fun j =>
          !deadConts.contains j && hTy.containsFVar j
        if !stillDead || mentionsRevived then
          deadHyps := deadHyps.erase h
          changed := true
  if deadConts.isEmpty && deadHyps.isEmpty then
    return (mvarId, #[])
  let mut toClear : Array FVarId := #[]
  for d? in lctx.decls.toArray.reverse do
    let some d := d? | continue
    if deadConts.contains d.fvarId || deadHyps.contains d.fvarId then
      toClear := toClear.push d.fvarId
  let mut cur := mvarId
  let mut cleared : Array FVarId := #[]
  for fid in toClear do
    let next ← cur.tryClear fid
    if next != cur then
      cur := next
      cleared := cleared.push fid
  return (cur, cleared)

/-- Clean up residual `fsteps` / `Ws` unfocus goals: optionally prune dead `Cont` + guard hyps and
fold post-store `pk` chains (skipping automatic `pk` folding on mid-function `wp` targets unless
`foldOnWp := true`), rebuilding the Grind goal at most once when `lctx` changes affect `g`. -/
public def foldPkChains (g : Meta.Grind.Goal) (entryFVars : Std.HashSet FVarId)
    (doFoldPk : Bool := true) (pruneDeadConts : Bool := false) (foldOnWp : Bool := false) :
    GrindTacticM (Option Meta.Grind.Goal) := do
  let mut cur := g.mvarId
  let mut clearedFVars : Array FVarId := #[]
  if pruneDeadConts then
    let (mPruned, cleared) ← Elab.Tactic.Grind.liftGrindM <|
      pruneDeadContsOnGoal cur entryFVars
    cur := mPruned
    clearedFVars := cleared
  let prunedInGrind ← if !clearedFVars.isEmpty then
      Elab.Tactic.Grind.liftGrindM do
        let (hit, _) ← Meta.Grind.GoalM.run g do
          clearedFVars.anyM fun fid => do
            let e ← Meta.Grind.shareCommon (.fvar fid)
            Meta.Grind.alreadyInternalized e
        return hit
    else pure false
  let mut needRebuild := prunedInGrind
  let runFold ← if doFoldPk then
      if foldOnWp then pure true
      else pure (!(← Elab.Tactic.Grind.liftGrindM (isWpExitTarget cur)))
    else pure false
  if runFold then
    let eg? := if !clearedFVars.isEmpty then none else some g
    let (mNew?, foldedLCtx) ← Elab.Tactic.Grind.liftGrindM <|
      FC.foldPkOnGoal cur .wildcard (egoal? := eg?) (entryFVars? := some entryFVars)
    match mNew? with
    | none => return none
    | some mNew =>
      cur := mNew
      needRebuild := needRebuild || foldedLCtx
  if cur == g.mvarId then
    return some g
  else if needRebuild then
    let g' ← Elab.Tactic.Grind.liftGrindM do
      let g0 ← Meta.Grind.mkGoal cur
      let d ← cur.getDecl
      Meta.Grind.GoalM.run' g0 <|
        withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx {})
    return some g'
  else
    return some { g with mvarId := cur }

public def runFstepsImpl (unrollGroup : Bool) (budget : Nat) : GrindTacticM Unit := do
  let mut fuel := 10000
  let mut todo ← Elab.Tactic.Grind.getGoals
  let mut hoistedQ? : Option (FVarId × Expr) := none
  if let [g0] := todo then
    let (g0', hq?) ← hoistWpPostForFsteps? g0
    todo := [g0']
    hoistedQ? := hq?
  let mut done : List Meta.Grind.Goal := []
  let doFoldPk := FC.framecalc.foldPk.get (← getOptions)
  let doPruneDeadConts := FC.framecalc.pruneDeadConts.get (← getOptions)
  let entryFVars ← if doFoldPk || doPruneDeadConts then
    todo.foldlM (init := ({} : Std.HashSet FVarId)) fun acc g => do
      let d ← g.mvarId.getDecl
      return d.lctx.foldl (init := acc) fun s ld => s.insert ld.fvarId
  else
    pure {}
  while !todo.isEmpty && fuel > 0 do
    Core.checkSystem "fsteps"
    fuel := fuel - 1
    let g := todo.head!
    todo := todo.tail!
    if ← g.mvarId.isAssigned then continue
    let kind ← g.mvarId.withContext do
      match ← wpHead? g.mvarId with
      | some (_, e) => addMessageContext m!"{e.getAppFn}"
      | none => addMessageContext m!"{(← instantiateMVars (← g.mvarId.getType)).getAppFn}"
    -- one trace node per step; the session's framecalc and solver traces nest under it
    let mark : Except Exception StepResult → MessageData
      | .ok (.stepped gs) => m!"{kind} ⟶ {gs.length} goal(s)"
      | .ok .notSteppable => m!"{kind}: not steppable"
      | .ok (.stuck _) => m!"{kind}: stuck"
      | .error _ => m!"{kind}: failed"
    let h0 ← IO.getNumHeartbeats
    let r ← withTraceNode `fstep (fun r => return mark r) do
      let r ← g.mvarId.withContext (fstepGoal g (unrollGroup := unrollGroup))
      let used := ((← IO.getNumHeartbeats) - h0) / 1000
      if budget > 0 && used > budget then
        throwError "fsteps: a step on{indentD kind}\nused {used}k heartbeats, over \
          fstep.stepBudget = {budget}k"
      match r with
      | .stepped gs =>
        for g' in gs do trace[fstep] "{MessageData.ofGoal g'.mvarId}"
      | .stuck report =>
        trace[fstep] "{report}"
      | .notSteppable => pure ()
      return r
    match r with
    | .stepped gs => todo := gs ++ todo
    | .notSteppable =>
      let g ← normExitGoal g
      let g ← match hoistedQ? with
        | some (qFv, Q) => unhoistWpPostAtExit g qFv Q
        | none => pure g
      if doFoldPk || doPruneDeadConts then
        if let some g' ← foldPkChains g entryFVars (doFoldPk := doFoldPk)
            (pruneDeadConts := doPruneDeadConts) then
          done := done ++ [g']
      else
        done := done ++ [g]
    | .stuck _ =>
      let g ← normExitGoal g
      let g ← match hoistedQ? with
        | some (qFv, Q) => unhoistWpPostAtExit g qFv Q
        | none => pure g
      if doPruneDeadConts then
        if let some g' ← foldPkChains g entryFVars (doFoldPk := false)
            (pruneDeadConts := true) then
          done := done ++ [g']
      else
        done := done ++ [g]
  if let some (qFv, Q) := hoistedQ? then
    todo ← todo.mapM (unhoistWpPostAtExit · qFv Q)
  Elab.Tactic.Grind.setGoals (done ++ todo)

end FC.C0Stepper

end
