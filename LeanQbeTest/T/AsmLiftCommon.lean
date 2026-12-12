module

public import LeanQbe.T.Flat

/-!
# Arch-Free Assembly-to-`TFlat` SSA Lifter Core (`AsmLiftCommon`)

Shared target-neutral infrastructure for lifting parsed assembly ASTs (`Kraken.X64` or
`Kraken.AArch64`) into verified-typechecked `LeanQbe.T.TFlatFn` functions plus untrusted
`[H1]` `LiftHintsRaw` metadata:

* Level-indexed SSA builder (`LiftBuilder`, `LvlStmt`, `LvlTerm`) that converts de Bruijn
  levels into de Bruijn indices cleanly on finalization (`toTFlat`).
* Constant-folding smart constructors for integer arithmetic, bitwise ops, shifts, and
  width conversions (preventing constant-address and immediate-materialization bloat).
* Single-block straight-line and multi-block `TFlat.group` CFG emitters with built-in
  `TFlatFn.wfCheck && TFlat.noHlt` validation.
* ABI signature specification (`AbiSpec`) and JSON serialization helpers for the
  `tools/roundtrip_audit/` 3-oracle diagnostic driver.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbeTest.T.AsmLift

open LeanQbe.T

/-- Typed bitvector SSA operand tracked by de Bruijn level (`K := fun _ => Nat`). -/
abbrev SsaVal (w : Nat) : Type := Arg K (.bits w)

/-- Typed boolean SSA operand tracked by de Bruijn level. -/
abbrev SsaBool : Type := Arg K .bool

/-- ABI signature specification for lifting a single assembly function. -/
structure AbiSpec where
  fnName : String
  argRegs : List Nat
  argTys : List Ty
  retReg? : Option Nat := none
  retTys : List Ty := []
  deriving Repr, BEq, Inhabited

/-- Untrusted `[H1]` lifter hint metadata captured from the original assembly `A`. -/
structure LiftHintsRaw where
  origRegs : List (Nat × String) := []
  origFlags : List (Nat × String) := []
  origOrder : List Nat := []
  origBlockOrder : List String := []
  peakLiveRegs : Nat := 0
  stackSlotsPromoted : Nat := 0
  deriving Repr, Inhabited

/-- Outcome of lifting one assembly function into `TFlatFn`. -/
structure LiftResult where
  fn : TFlatFn
  hints : LiftHintsRaw
  inInsns : Nat
  liftedInsns : Nat
  blocks : Nat
  wfOk : Bool
  noHltOk : Bool
  warnings : List String := []

/-- Level-indexed statement emitted during SSA construction (before de Bruijn conversion). -/
inductive LvlStmt where
  | let_ {ts : List Ty} (op : Op K ts)
  | load (t : Ty) (a : Arg K i64)
  | store {t : Ty} (v : Arg K t) (a : Arg K i64)
  | call (f : Sym) {as : List Ty} (bs : List Ty) (args : Tup (Arg K) as)

/-- Level-indexed block terminator emitted during SSA construction. -/
inductive LvlTerm (rs : List Ty) where
  | ret (vs : Tup (Arg K) rs)
  | jump {ts : List Ty} (lblLvl : Nat) (args : Tup (Arg K) ts)
  | jnz (c : Arg K .bool) (t e : LvlTerm rs)
  | hlt

/-- Number of SSA values bound by a single `LvlStmt`. -/
def LvlStmt.bindCount : LvlStmt → Nat
  | .let_ (ts := ts) _ => ts.length
  | .load _ _ => 1
  | .store _ _ => 0
  | .call _ bs _ => bs.length

/-- Convert a level-indexed terminator to `TFlat rs` at value depth `nv` and label depth `nl`. -/
def LvlTerm.toTFlat {rs : List Ty} (nv nl : Nat) : LvlTerm rs → TFlat rs
  | .ret vs => .ret (idxArgs nv vs)
  | .jump lblLvl args =>
    .jump (if lblLvl < nl then nl - 1 - lblLvl else nl) (idxArgs nv args)
  | .jnz c t e => .jnz (idxArg nv c) (t.toTFlat nv nl) (e.toTFlat nv nl)
  | .hlt => .hlt

/-- Convert a list of level-indexed statements + terminator into `TFlat rs`. -/
def stmtsToTFlat {rs : List Ty} (nv nl : Nat) : List LvlStmt → LvlTerm rs → TFlat rs
  | [], term => term.toTFlat nv nl
  | .let_ (ts := ts) op :: rest, term =>
    .let_ ⟨op.code, idxArgs nv op.args⟩ (stmtsToTFlat (nv + ts.length) nl rest term)
  | .load t a :: rest, term =>
    .load t (idxArg nv a) (stmtsToTFlat (nv + 1) nl rest term)
  | .store v a :: rest, term =>
    .store (idxArg nv v) (idxArg nv a) (stmtsToTFlat nv nl rest term)
  | .call f bs args :: rest, term =>
    .call f bs (idxArgs nv args) (stmtsToTFlat (nv + bs.length) nl rest term)

/-- Mutable-style functional SSA block builder tracking `nv` and emitted statements. -/
structure BlockBuilder where
  nv : Nat := 0
  stmts : Array LvlStmt := #[]
  origRegs : Array (Nat × String) := #[]
  origFlags : Array (Nat × String) := #[]
  deriving Inhabited

/-- Record an optional physical-register hint for newly bound SSA level `lvl`. -/
def BlockBuilder.addRegHint (b : BlockBuilder) (lvl : Nat) (regName? : Option String) :
    BlockBuilder :=
  match regName? with
  | some nm => { b with origRegs := b.origRegs.push (lvl, nm) }
  | none => b

/-- Record an optional hardware-flag hint for newly bound boolean SSA level `lvl`. -/
def BlockBuilder.addFlagHint (b : BlockBuilder) (lvl : Nat) (flagName? : Option String) :
    BlockBuilder :=
  match flagName? with
  | some nm => { b with origFlags := b.origFlags.push (lvl, nm) }
  | none => b

/-- Emit a single-result `OpCode` and return `(updatedBuilder, Arg.var lvl)`. -/
def BlockBuilder.emit1 {as : List Ty} {t : Ty} (b : BlockBuilder)
    (code : OpCode as [t]) (args : Tup (Arg K) as) (regHint? : Option String := none) :
    BlockBuilder × Arg K t :=
  let lvl := b.nv
  let b' := { b with nv := lvl + 1, stmts := b.stmts.push (.let_ ⟨code, args⟩) }
  (b'.addRegHint lvl regHint?, .var lvl)

/-- Emit a two-result `OpCode` and return `(updatedBuilder, Arg.var lvl0, Arg.var lvl1)`. -/
def BlockBuilder.emit2 {as : List Ty} {t0 t1 : Ty} (b : BlockBuilder)
    (code : OpCode as [t0, t1]) (args : Tup (Arg K) as)
    (hint0? : Option String := none) (flagHint1? : Option String := none) :
    BlockBuilder × Arg K t0 × Arg K t1 :=
  let lvl0 := b.nv
  let lvl1 := lvl0 + 1
  let b' := { b with nv := lvl0 + 2, stmts := b.stmts.push (.let_ ⟨code, args⟩) }
  let b' := (b'.addRegHint lvl0 hint0?).addFlagHint lvl1 flagHint1?
  (b', .var lvl0, .var lvl1)

/-- Emit a typed memory load at `addr : Arg K i64`. -/
def BlockBuilder.emitLoad (b : BlockBuilder) (t : Ty) (addr : Arg K i64)
    (regHint? : Option String := none) : BlockBuilder × Arg K t :=
  let lvl := b.nv
  let b' := { b with nv := lvl + 1, stmts := b.stmts.push (.load t addr) }
  (b'.addRegHint lvl regHint?, .var lvl)

/-- Emit a typed memory store of `val` to `addr`. -/
def BlockBuilder.emitStore {t : Ty} (b : BlockBuilder) (val : Arg K t) (addr : Arg K i64) :
    BlockBuilder :=
  { b with stmts := b.stmts.push (.store val addr) }

/-! ## Constant-Folding Smart Constructors -/

/-- Smart `add` with immediate folding (`x + 0 = x`, `c1 + c2 = c1 + c2`). -/
def BlockBuilder.mkAdd {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 + c2))
  | v, .imm c => if c == 0#w then (b, v) else b.emit1 (.add (.bits w)) (v, .imm c, ()) hint?
  | .imm c, v => if c == 0#w then (b, v) else b.emit1 (.add (.bits w)) (v, .imm c, ()) hint?
  | _, _ => b.emit1 (.add (.bits w)) (x, y, ()) hint?

/-- Smart `sub` with immediate folding (`x - 0 = x`, `x - x = 0`, `c1 - c2 = c1 - c2`). -/
def BlockBuilder.mkSub {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 - c2))
  | v, .imm c => if c == 0#w then (b, v) else b.emit1 (.sub (.bits w)) (v, .imm c, ()) hint?
  | .var i, .var j =>
    if i == j then (b, .imm 0#w) else b.emit1 (.sub (.bits w)) (.var i, .var j, ()) hint?
  | _, _ => b.emit1 (.sub (.bits w)) (x, y, ()) hint?

/-- Smart `mul` with immediate folding (`x * 0 = 0`, `x * 1 = x`). -/
def BlockBuilder.mkMul {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 * c2))
  | _, .imm c =>
    if c == 0#w then (b, .imm 0#w)
    else if c == 1#w then (b, x)
    else b.emit1 (.mul (.bits w)) (x, .imm c, ()) hint?
  | .imm c, _ =>
    if c == 0#w then (b, .imm 0#w)
    else if c == 1#w then (b, y)
    else b.emit1 (.mul (.bits w)) (y, .imm c, ()) hint?
  | _, _ => b.emit1 (.mul (.bits w)) (x, y, ()) hint?

/-- Smart `and` with immediate folding (`x & 0 = 0`, `x & allOnes = x`, `x & x = x`). -/
def BlockBuilder.mkAnd {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 &&& c2))
  | v, .imm c =>
    if c == 0#w then (b, .imm 0#w)
    else if c == BitVec.allOnes w then (b, v)
    else b.emit1 (.and (.bits w)) (v, .imm c, ()) hint?
  | .imm c, v =>
    if c == 0#w then (b, .imm 0#w)
    else if c == BitVec.allOnes w then (b, v)
    else b.emit1 (.and (.bits w)) (v, .imm c, ()) hint?
  | .var i, .var j =>
    if i == j then (b, .var i) else b.emit1 (.and (.bits w)) (.var i, .var j, ()) hint?

/-- Smart `or` with immediate folding (`x | 0 = x`, `x | allOnes = allOnes`). -/
def BlockBuilder.mkOr {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 ||| c2))
  | v, .imm c =>
    if c == 0#w then (b, v)
    else if c == BitVec.allOnes w then (b, .imm (BitVec.allOnes w))
    else b.emit1 (.or (.bits w)) (v, .imm c, ()) hint?
  | .imm c, v =>
    if c == 0#w then (b, v)
    else if c == BitVec.allOnes w then (b, .imm (BitVec.allOnes w))
    else b.emit1 (.or (.bits w)) (v, .imm c, ()) hint?
  | .var i, .var j =>
    if i == j then (b, .var i) else b.emit1 (.or (.bits w)) (.var i, .var j, ()) hint?

/-- Smart `xor` with immediate folding (`x ^ 0 = x`, `x ^ x = 0`). -/
def BlockBuilder.mkXor {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 ^^^ c2))
  | v, .imm c => if c == 0#w then (b, v) else b.emit1 (.xor (.bits w)) (v, .imm c, ()) hint?
  | .imm c, v => if c == 0#w then (b, v) else b.emit1 (.xor (.bits w)) (v, .imm c, ()) hint?
  | .var i, .var j =>
    if i == j then (b, .imm 0#w) else b.emit1 (.xor (.bits w)) (.var i, .var j, ()) hint?

/-- Smart `not` with immediate folding. -/
def BlockBuilder.mkNot {w : Nat} (b : BlockBuilder) (x : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x with
  | .imm c => (b, .imm (~~~c))
  | _ => b.emit1 (.not (.bits w)) (x, ()) hint?

/-- Smart `neg` with immediate folding. -/
def BlockBuilder.mkNeg {w : Nat} (b : BlockBuilder) (x : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x with
  | .imm c => (b, .imm (-c))
  | _ => b.emit1 (.neg (.bits w)) (x, ()) hint?

/-- Smart `shl` with immediate folding (`x <<< 0 = x`). -/
def BlockBuilder.mkShl {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 <<< (c2.toNat % w)))
  | v, .imm c =>
    if c.toNat % w == 0 then (b, v) else b.emit1 (.shl (.bits w)) (v, .imm c, ()) hint?
  | _, _ => b.emit1 (.shl (.bits w)) (x, y, ()) hint?

/-- Smart `lshr` with immediate folding (`x >>> 0 = x`). -/
def BlockBuilder.mkLshr {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 >>> (c2.toNat % w)))
  | v, .imm c =>
    if c.toNat % w == 0 then (b, v) else b.emit1 (.lshr (.bits w)) (v, .imm c, ()) hint?
  | _, _ => b.emit1 (.lshr (.bits w)) (x, y, ()) hint?

/-- Smart `ashr` with immediate folding. -/
def BlockBuilder.mkAshr {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1.sshiftRight (c2.toNat % w)))
  | v, .imm c =>
    if c.toNat % w == 0 then (b, v) else b.emit1 (.ashr (.bits w)) (v, .imm c, ()) hint?
  | _, _ => b.emit1 (.ashr (.bits w)) (x, y, ()) hint?

/-- Smart `rotr` with immediate folding. -/
def BlockBuilder.mkRotr {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1.rotateRight (c2.toNat % w)))
  | v, .imm c =>
    if c.toNat % w == 0 then (b, v) else b.emit1 (.rotr (.bits w)) (v, .imm c, ()) hint?
  | _, _ => b.emit1 (.rotr (.bits w)) (x, y, ()) hint?

/-- Smart `rotl` with immediate folding. -/
def BlockBuilder.mkRotl {w : Nat} (b : BlockBuilder) (x y : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1.rotateLeft (c2.toNat % w)))
  | v, .imm c =>
    if c.toNat % w == 0 then (b, v) else b.emit1 (.rotl (.bits w)) (v, .imm c, ()) hint?
  | _, _ => b.emit1 (.rotl (.bits w)) (x, y, ()) hint?

/-- Smart `zext m n` with immediate folding (`m = n` is identity). -/
def BlockBuilder.mkZext (b : BlockBuilder) (m n : Nat) (x : SsaVal m)
    (hint? : Option String := none) : BlockBuilder × SsaVal n :=
  if h : m = n then (b, h ▸ x)
  else match x with
  | .imm c => (b, .imm (c.setWidth n))
  | _ => b.emit1 (.zext m n) (x, ()) hint?

/-- Smart `sext m n` with immediate folding (`m = n` is identity). -/
def BlockBuilder.mkSext (b : BlockBuilder) (m n : Nat) (x : SsaVal m)
    (hint? : Option String := none) : BlockBuilder × SsaVal n :=
  if h : m = n then (b, h ▸ x)
  else match x with
  | .imm c => (b, .imm (c.signExtend n))
  | _ => b.emit1 (.sext m n) (x, ()) hint?

/-- Smart `trunc m n` with immediate folding (`m = n` is identity). -/
def BlockBuilder.mkTrunc (b : BlockBuilder) (m n : Nat) (x : SsaVal m)
    (hint? : Option String := none) : BlockBuilder × SsaVal n :=
  if h : m = n then (b, h ▸ x)
  else match x with
  | .imm c => (b, .imm (c.setWidth n))
  | _ => b.emit1 (.trunc m n) (x, ()) hint?

/-- Smart `cmp` with immediate folding. -/
def BlockBuilder.mkCmp {w : Nat} (b : BlockBuilder) (o : CmpOp) (x y : SsaVal w)
    (flagHint? : Option String := none) : BlockBuilder × SsaBool :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (o.evalBits c1 c2))
  | _, _ => b.emit1 (.cmp o (.bits w)) (x, y, ()) flagHint?

/-- Smart boolean `not` with immediate folding. -/
def BlockBuilder.mkBoolNot (b : BlockBuilder) (c : SsaBool) : BlockBuilder × SsaBool :=
  match c with
  | .imm v => (b, .imm (!v))
  | _ => b.emit1 (.not .bool) (c, ())

/-- Smart boolean `and` with immediate folding. -/
def BlockBuilder.mkBoolAnd (b : BlockBuilder) (x y : SsaBool) : BlockBuilder × SsaBool :=
  match x, y with
  | .imm false, _ => (b, .imm false)
  | _, .imm false => (b, .imm false)
  | .imm true, v => (b, v)
  | v, .imm true => (b, v)
  | _, _ => b.emit1 (.and .bool) (x, y, ())

/-- Smart boolean `or` with immediate folding. -/
def BlockBuilder.mkBoolOr (b : BlockBuilder) (x y : SsaBool) : BlockBuilder × SsaBool :=
  match x, y with
  | .imm true, _ => (b, .imm true)
  | _, .imm true => (b, .imm true)
  | .imm false, v => (b, v)
  | v, .imm false => (b, v)
  | _, _ => b.emit1 (.or .bool) (x, y, ())

/-- Smart boolean `xor` with immediate folding. -/
def BlockBuilder.mkBoolXor (b : BlockBuilder) (x y : SsaBool) : BlockBuilder × SsaBool :=
  match x, y with
  | .imm c1, .imm c2 => (b, .imm (c1 != c2))
  | v, .imm false => (b, v)
  | .imm false, v => (b, v)
  | v, .imm true => b.mkBoolNot v
  | .imm true, v => b.mkBoolNot v
  | _, _ => b.emit1 (.xor .bool) (x, y, ())

/-- Smart `select` with immediate condition folding. -/
def BlockBuilder.mkSelect {w : Nat} (b : BlockBuilder) (c : SsaBool) (t e : SsaVal w)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match c with
  | .imm true => (b, t)
  | .imm false => (b, e)
  | _ => b.emit1 (.select (.bits w)) (c, t, e, ()) hint?

/-- Smart `ofBool` with immediate folding. -/
def BlockBuilder.mkOfBool (b : BlockBuilder) (w : Nat) (c : SsaBool)
    (hint? : Option String := none) : BlockBuilder × SsaVal w :=
  match c with
  | .imm v => (b, .imm (BitVec.ofNat w v.toNat))
  | _ => b.emit1 (.ofBool w) (c, ()) hint?

/-! ## Multi-Block `TFlat.group` Helpers -/

/-- Build a homogeneous `i64` parameter list of length `n`. -/
def mkI64Tys (n : Nat) : List Ty := List.replicate n i64

/-- Build a `Tup (Arg K) (List.replicate n i64)` from a list of `SsaVal 64` of length `n`. -/
def mkI64Tup : (xs : List (SsaVal 64)) → Tup (Arg K) (List.replicate xs.length i64)
  | [] => ()
  | x :: rest => (x, mkI64Tup rest)

/-- Build a `TBlocks rs sig` from a list of `(paramCount, body)` pairs where every parameter is
`i64`. -/
def mkI64TBlocks {rs : List Ty} :
    (bs : List (Nat × TFlat rs)) → TBlocks rs (bs.map fun p => List.replicate p.1 i64)
  | [] => .nil
  | (_, body) :: rest => .cons body (mkI64TBlocks rest)

/-- Construct a `TFlatFn` for a single straight-line block and validate `wfCheck && noHlt`. -/
def mkStraightLineResult (name : String) (as rs : List Ty) (body : TFlat rs)
    (hints : LiftHintsRaw) (inInsns liftedInsns : Nat) (warnings : List String := []) :
    LiftResult :=
  let ff : TFlatFn := ⟨name, as, rs, body⟩
  { fn := ff
    hints := hints
    inInsns := inInsns
    liftedInsns := liftedInsns
    blocks := 1
    wfOk := ff.wfCheck
    noHltOk := ff.body.noHlt
    warnings := warnings }

/-- Construct a `TFlatFn` for a multi-block `.group` CFG and validate `wfCheck && noHlt`. -/
def mkCfgResult (name : String) (as rs : List Ty)
    (blockDefs : List (Nat × TFlat rs)) (entryBody : TFlat rs)
    (hints : LiftHintsRaw) (inInsns liftedInsns : Nat) (warnings : List String := []) :
    LiftResult :=
  let body : TFlat rs :=
    if blockDefs.isEmpty then entryBody
    else .group (mkI64TBlocks blockDefs) entryBody
  let ff : TFlatFn := ⟨name, as, rs, body⟩
  { fn := ff
    hints := hints
    inInsns := inInsns
    liftedInsns := liftedInsns
    blocks := blockDefs.length + 1
    wfOk := ff.wfCheck
    noHltOk := ff.body.noHlt
    warnings := warnings }

/-! ## Minimal JSON Encoding Helpers -/

/-- Escape a string as a JSON string literal. -/
def jsonStr (s : String) : String :=
  let esc := s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else if c == '\r' then acc ++ "\\r"
    else if c == '\t' then acc ++ "\\t"
    else acc.push c) ""
  "\"" ++ esc ++ "\""

/-- Format a list of JSON strings as a JSON array. -/
def jsonArr (xs : List String) : String :=
  "[" ++ ", ".intercalate xs ++ "]"

/-- Format a list of `(key, rawJsonVal)` pairs as a JSON object. -/
def jsonObj (kvs : List (String × String)) : String :=
  "{" ++ ", ".intercalate (kvs.map fun (k, v) => jsonStr k ++ ": " ++ v) ++ "}"

/-! ## Shared Lazy Flag Tracking, Basic Blocks, Liveness, ABI, & CFG Lifter Core -/

/-- Symbolic boolean flag expression tracked lazily until a consumer reads it. -/
inductive FlagVal where
  | const (b : Bool)
  | var (lvl : Nat)
  | not (f : FlagVal)
  | cmp {w : Nat} (o : CmpOp) (a b : SsaVal w)
  | addOf {w : Nat} (a b res : SsaVal w)
  | subOf {w : Nat} (a b res : SsaVal w)

/-- Negate a symbolic `FlagVal` without double-negation bloat. -/
def FlagVal.neg : FlagVal → FlagVal
  | .const b => .const (!b)
  | .not f => f
  | .cmp o a b => .cmp o.neg a b
  | f => .not f

/-- Convert an `SsaBool` into a `FlagVal`. -/
def FlagVal.ofSsaBool : SsaBool → FlagVal
  | .var l => .var l
  | .imm v => .const v

/-- Convert a negated `SsaBool` into a `FlagVal`. -/
def FlagVal.ofNegSsaBool : SsaBool → FlagVal
  | .var l => .not (.var l)
  | .imm v => .const (!v)

/-- Last arithmetic / comparison flag producer for direct relational condition fusion. -/
inductive CmpInfo where
  | none
  | sub {w : Nat} (a b : SsaVal w)
  | test {w : Nat} (a b : SsaVal w)
  | val {w : Nat} (v : SsaVal w)

/-- Materialize a `FlagVal` into an SSA `SsaBool` (`Arg K .bool`). -/
def evalFlagVal (b : BlockBuilder) : FlagVal → BlockBuilder × SsaBool
  | .const v => (b, .imm v)
  | .var lvl => (b, .var lvl)
  | .not f =>
    let (b, v) := evalFlagVal b f
    b.mkBoolNot v
  | .cmp o a bArg => b.mkCmp o a bArg
  | .addOf (w := w) x y res =>
    let (b, xr) := b.mkXor x res
    let (b, yr) := b.mkXor y res
    let (b, both) := b.mkAnd xr yr
    b.mkCmp .slt both (.imm 0#w)
  | .subOf (w := w) x y res =>
    let (b, xy) := b.mkXor x y
    let (b, xr) := b.mkXor x res
    let (b, both) := b.mkAnd xy xr
    b.mkCmp .slt both (.imm 0#w)

/-- Evaluate zero/non-zero condition (`EQ`/`NE` or `z`/`nz`) with `cmpInfo` fusion. -/
def evalCondZero (b : BlockBuilder) (ci : CmpInfo) (zf : FlagVal) (neg : Bool) :
    BlockBuilder × SsaBool :=
  match ci with
  | .sub x y => b.mkCmp (if neg then .ne else .eq) x y
  | .test (w := w) x y =>
    let op := if neg then CmpOp.ne else .eq
    if x == y then b.mkCmp op x (.imm 0#w)
    else
      let (b, t) := b.mkAnd x y
      b.mkCmp op t (.imm 0#w)
  | .val (w := w) v => b.mkCmp (if neg then .ne else .eq) v (.imm 0#w)
  | .none => evalFlagVal b (if neg then zf.neg else zf)

/-- Evaluate sign condition (`MI`/`PL` or `s`/`ns`) with `cmpInfo` fusion. -/
def evalCondSign (b : BlockBuilder) (ci : CmpInfo) (sf : FlagVal) (neg : Bool) :
    BlockBuilder × SsaBool :=
  let op := if neg then CmpOp.sge else .slt
  match ci with
  | .test (w := w) x y =>
    if x == y then b.mkCmp op x (.imm 0#w)
    else
      let (b, t) := b.mkAnd x y
      b.mkCmp op t (.imm 0#w)
  | .val (w := w) v => b.mkCmp op v (.imm 0#w)
  | _ => evalFlagVal b (if neg then sf.neg else sf)

/-- Evaluate signed comparison (`slt`/`sge`/`sle`/`sgt`) from `(cmpInfo, zf, sf, of)`. -/
def evalCondSigned (b : BlockBuilder) (ci : CmpInfo) (zf sf of : FlagVal) (op : CmpOp) :
    BlockBuilder × SsaBool :=
  match ci with
  | .sub x y => b.mkCmp op x y
  | _ =>
    match op with
    | .slt =>
      let (b, s) := evalFlagVal b sf
      let (b, o) := evalFlagVal b of
      b.mkBoolXor s o
    | .sge =>
      let (b, s) := evalFlagVal b sf
      let (b, o) := evalFlagVal b of
      let (b, x) := b.mkBoolXor s o
      b.mkBoolNot x
    | .sle =>
      let (b, z) := evalFlagVal b zf
      let (b, s) := evalFlagVal b sf
      let (b, o) := evalFlagVal b of
      let (b, x) := b.mkBoolXor s o
      b.mkBoolOr z x
    | _ =>
      let (b, z) := evalFlagVal b zf
      let (b, s) := evalFlagVal b sf
      let (b, o) := evalFlagVal b of
      let (b, x) := b.mkBoolXor s o
      let (b, zo) := b.mkBoolOr z x
      b.mkBoolNot zo

/-- Evaluate unsigned `<=` or `>` from `cmpInfo.sub` or a fallback borrow/zero combination. -/
def evalCondUnsignedOrder (b : BlockBuilder) (ci : CmpInfo) (op : CmpOp)
    (fallback : BlockBuilder → BlockBuilder × SsaBool) : BlockBuilder × SsaBool :=
  match ci with
  | .sub x y => b.mkCmp op x y
  | _ => fallback b

/-- Architecture-neutral basic block extracted from a parsed assembly program. -/
structure BasicBlock (Insn Term : Type) where
  label : String
  body : Array Insn := #[]
  term? : Option Term := none
  fallthrough? : Option Nat := none
  deriving Inhabited

/-- Split a linear instruction/directive list into `BasicBlock`s with wired fallthroughs. -/
def splitBasicBlocks {Item Insn Term : Type} (fnName : String)
    (asLabel? : Item → Option String) (asTerm? : Item → Option Term)
    (asInsn? : Item → Option Insn) (isUncondExit : Term → Bool)
    (items : List Item) : List (BasicBlock Insn Term) :=
  Id.run do
    let mut blocks : Array (BasicBlock Insn Term) := #[]
    let mut curLbl : String := fnName
    let mut curBody : Array Insn := #[]
    let mut started : Bool := false
    for it in items do
      if let some lbl := asLabel? it then
        if !started && curBody.isEmpty then
          curLbl := lbl
          started := true
        else
          blocks := blocks.push { label := curLbl, body := curBody, term? := none }
          curLbl := lbl
          curBody := #[]
          started := true
      else
        started := true
        if let some t := asTerm? it then
          blocks := blocks.push { label := curLbl, body := curBody, term? := some t }
          curLbl := s!"__fall_{blocks.size}"
          curBody := #[]
        else if let some insn := asInsn? it then
          curBody := curBody.push insn
    if !curBody.isEmpty || blocks.isEmpty then
      blocks := blocks.push { label := curLbl, body := curBody, term? := none }
    let n := blocks.size
    let mut wired : Array (BasicBlock Insn Term) := #[]
    for i in [0:n] do
      let blk := blocks[i]!
      let ft :=
        match blk.term? with
        | some t => if isUncondExit t then none else if i + 1 < n then some (i + 1) else none
        | none => if i + 1 < n then some (i + 1) else none
      wired := wired.push { blk with fallthrough? := ft }
    return wired.toList

/-- Backward single-bit liveness scan (`liveAfter[i]` from `(reads, writes)` transfer). -/
def computeLiveAfter {Item : Type} [Inhabited Item] (info : Item → Bool × Bool)
    (items : Array Item) (liveOut : Bool := false) : Array Bool :=
  Id.run do
    let n := items.size
    let mut out := Array.replicate n false
    let mut live := liveOut
    for k in [0:n] do
      let idx := n - 1 - k
      out := out.set! idx live
      let (rd, wr) := info items[idx]!
      live := rd || (live && !wr)
    return out

/-- Build a positional `AbiSpec` from an ABI argument register index list and return register. -/
def mkPositionalAbi (fnName : String) (abiArgRegIdxs : List Nat) (retRegIdx : Nat)
    (nArgs : Nat) (hasRet : Bool) : AbiSpec :=
  let usedArgs := abiArgRegIdxs.take nArgs
  { fnName := fnName
    argRegs := usedArgs
    argTys := usedArgs.map (fun _ => i64)
    retReg? := if hasRet then some retRegIdx else none
    retTys := if hasRet then [i64] else [] }

/-- Infer a positional `AbiSpec` from `liveIn` flags over an ABI argument register list. -/
def inferPositionalAbi (fnName : String) (abiArgRegIdxs : List Nat) (retRegIdx : Nat)
    (liveIn : Array Bool) (hasRet : Bool) : AbiSpec :=
  Id.run do
    let mut argCount : Nat := 0
    for (rIdx, pos) in abiArgRegIdxs.zipIdx do
      if liveIn[rIdx]! then argCount := pos + 1
    return mkPositionalAbi fnName abiArgRegIdxs retRegIdx argCount hasRet

/-- Initialize entry `BlockBuilder` + register slot array with `argRegs` bound at `nv0..`. -/
def initEntryRegSlots {Slot : Type} (numRegs : Nat) (emptySlot : Slot)
    (mkArgSlot : SsaVal 64 → Slot) (regName : Nat → String)
    (argRegs : List Nat) (nv0 : Nat := 0) : BlockBuilder × Array Slot :=
  Id.run do
    let mut regs : Array Slot := Array.replicate numRegs emptySlot
    let mut lvl := nv0
    let mut regHints : Array (Nat × String) := #[]
    for rIdx in argRegs do
      regs := regs.set! rIdx (mkArgSlot (.var lvl))
      regHints := regHints.push (lvl, regName rIdx)
      lvl := lvl + 1
    return ({ nv := lvl, origRegs := regHints }, regs)

/-- Build return terminator for `rs` (`[]` or `[i64]` read via `readRet`). -/
def mkI64RetTerm {σ : Type} (readRet : σ → σ × SsaVal 64) (st : σ) (rs : List Ty) :
    σ × LvlTerm rs :=
  match rs with
  | [] => (st, .ret ())
  | [t] =>
    if h : t = i64 then
      let (st, rv) := readRet st
      (st, h ▸ LvlTerm.ret (rv, ()))
    else (st, .hlt)
  | _ => (st, .hlt)

/-- Materialize an ordered list of registers as `List (SsaVal 64)` for a `TFlat.jump` edge. -/
def snapshotRegList {σ Reg : Type} (readReg : σ → Reg → σ × SsaVal 64)
    (st : σ) (regs : List Reg) : σ × List (SsaVal 64) :=
  regs.foldr (fun r (st, acc) =>
    let (st, v) := readReg st r
    (st, v :: acc)) (st, [])

/-- Backward fixed-point dataflow computing live-in register index lists per basic block. -/
def computeCfgLiveIn {Blk : Type} [Inhabited Blk] (numRegs : Nat) (carriedRegIdxs : List Nat)
    (blkInfo : Blk → Array Bool × Array Bool × List Nat) (blocks : List Blk) :
    Array (List Nat) :=
  Id.run do
    let blkArr := blocks.toArray
    let n := blkArr.size
    let mut uses : Array (Array Bool) := Array.replicate n (Array.replicate numRegs false)
    let mut defs : Array (Array Bool) := Array.replicate n (Array.replicate numRegs false)
    let mut succs : Array (List Nat) := Array.replicate n []
    for i in [0:n] do
      let (u, d, sc) := blkInfo blkArr[i]!
      uses := uses.set! i u
      defs := defs.set! i d
      succs := succs.set! i sc
    let mut liveIn : Array (Array Bool) := uses
    for _ in [0 : n + 1] do
      for k in [0:n] do
        let i := n - 1 - k
        let mut cur := uses[i]!
        let d := defs[i]!
        for sIdx in succs[i]! do
          let sLive := liveIn[sIdx]!
          for ri in carriedRegIdxs do
            if sLive[ri]! && !d[ri]! then
              cur := cur.set! ri true
        liveIn := liveIn.set! i cur
    let mut out : Array (List Nat) := #[]
    for i in [0:n] do
      let li := liveIn[i]!
      out := out.push (carriedRegIdxs.filter fun ri => li[ri]!)
    return out

/-- Lift a single straight-line `BasicBlock` into a validated `LiftResult`. -/
def liftStraightLineCommon {σ Insn Term : Type}
    (initEntry : List Nat → Nat → σ)
    (liftBody : σ → Array Insn → Except String σ)
    (mkRet : σ → (rs : List Ty) → σ × LvlTerm rs)
    (getBuilder : σ → BlockBuilder)
    (getLiftedCount : σ → Nat)
    (getTouchedRegs : σ → Array Bool)
    (getStackPromoted : σ → Nat)
    (getWarnings : σ → List String)
    (abi : AbiSpec) (blk : BasicBlock Insn Term) (inInsns : Nat) (errTag : String) :
    Except String LiftResult := do
  let st0 := initEntry abi.argRegs 0
  let st1 ← liftBody st0 blk.body
  let (stEnd, term) := mkRet st1 abi.retTys
  let b := getBuilder stEnd
  let body := stmtsToTFlat abi.argTys.length 0 b.stmts.toList term
  let peakRegs := (getTouchedRegs stEnd).foldl (fun acc v => if v then acc + 1 else acc) 0
  let liftedCnt := getLiftedCount stEnd
  let hints : LiftHintsRaw :=
    { origRegs := b.origRegs.toList
      origFlags := b.origFlags.toList
      origOrder := List.range liftedCnt
      origBlockOrder := [blk.label]
      peakLiveRegs := peakRegs
      stackSlotsPromoted := getStackPromoted stEnd }
  let res := mkStraightLineResult abi.fnName abi.argTys abi.retTys body hints inInsns
    (liftedCnt + if blk.term?.isSome then 1 else 0) (getWarnings stEnd)
  if !res.wfOk then .error s!"{abi.fnName}: lifted {errTag}TFlat failed wfCheck"
  else if !res.noHltOk then .error s!"{abi.fnName}: lifted {errTag}TFlat contains .hlt"
  else .ok res

/-- Lift a multi-block `BasicBlock` CFG into a validated `TFlat.group` `LiftResult`. -/
def liftCfgCommon {σ Insn Term : Type}
    (abi : AbiSpec)
    (initEntry : List Nat → Nat → σ)
    (readReg64ByIdx : σ → Nat → σ × SsaVal 64)
    (liftBody : σ → Array Insn → Except String σ)
    (liftTerm : BasicBlock Insn Term → σ → Except String (σ × LvlTerm abi.retTys))
    (getBuilder : σ → BlockBuilder)
    (getLiftedCount : σ → Nat)
    (getStackPromoted : σ → Nat)
    (liveRegsPerBlk : Array (List Nat))
    (blocks : List (BasicBlock Insn Term)) (inInsns : Nat)
    (errTag : String) : Except String LiftResult := do
  let nBlocks := blocks.length
  let liftOneBlock (blk : BasicBlock Insn Term) (initRegs : List Nat) (nvBase : Nat) :
      Except String (TFlat abi.retTys × Nat × Nat × List (Nat × String) × List (Nat × String)) :=
    do
      let st0 := initEntry initRegs nvBase
      let st1 ← liftBody st0 blk.body
      let (stEnd, term) ← liftTerm blk st1
      let b := getBuilder stEnd
      let tf := stmtsToTFlat (nvBase + initRegs.length) nBlocks b.stmts.toList term
      .ok (tf, getLiftedCount stEnd + if blk.term?.isSome then 1 else 0, getStackPromoted stEnd,
        b.origRegs.toList, b.origFlags.toList)
  let initEntrySt := initEntry abi.argRegs 0
  let (initEntrySt, entrySnap) := snapshotRegList readReg64ByIdx initEntrySt liveRegsPerBlk[0]!
  let entryTerm : LvlTerm abi.retTys := LvlTerm.jump 0 (mkI64Tup entrySnap)
  let entryBody :=
    stmtsToTFlat abi.argTys.length nBlocks (getBuilder initEntrySt).stmts.toList entryTerm
  let mut blockDefs : List (Nat × TFlat abi.retTys) := []
  let mut totalLifted : Nat := 0
  let mut totalStack : Nat := 0
  let mut maxLive : Nat := abi.argRegs.length
  let mut allRegs : List (Nat × String) := []
  let mut allFlags : List (Nat × String) := []
  for (blk, bIdx) in blocks.zipIdx do
    let blkLive := liveRegsPerBlk[bIdx]!
    if blkLive.length > maxLive then maxLive := blkLive.length
    let (tf, cnt, sp, rh, fh) ← liftOneBlock blk blkLive abi.argTys.length
    blockDefs := blockDefs ++ [(blkLive.length, tf)]
    totalLifted := totalLifted + cnt
    totalStack := totalStack + sp
    allRegs := allRegs ++ rh
    allFlags := allFlags ++ fh
  let hints : LiftHintsRaw :=
    { origRegs := allRegs
      origFlags := allFlags
      origOrder := List.range totalLifted
      origBlockOrder := blocks.map (·.label)
      peakLiveRegs := maxLive
      stackSlotsPromoted := totalStack }
  let res := mkCfgResult abi.fnName abi.argTys abi.retTys blockDefs entryBody hints
    inInsns totalLifted
  if !res.wfOk then .error s!"{abi.fnName}: lifted {errTag}CFG TFlat failed wfCheck"
  else if !res.noHltOk then .error s!"{abi.fnName}: lifted {errTag}CFG TFlat contains .hlt"
  else .ok res

/-- Build a conditional `jnz` jump terminator between resolved target `tIdx` and fallthrough. -/
def mkCondJumpTerm {σ : Type} {rs : List Ty}
    (readReg64ByIdx : σ → Nat → σ × SsaVal 64)
    (mkRet : σ → (rs : List Ty) → σ × LvlTerm rs)
    (liveRegsPerBlk : Array (List Nat))
    (st : σ) (cond : SsaBool) (tIdx : Nat) (ft? : Option Nat) :
    σ × LvlTerm rs :=
  let (st1, takenSnap) := snapshotRegList readReg64ByIdx st liveRegsPerBlk[tIdx]!
  let takenTerm : LvlTerm rs := LvlTerm.jump tIdx (mkI64Tup takenSnap)
  let (stSnap, fallTerm) := match ft? with
    | some fIdx =>
      let (st2, fallSnap) := snapshotRegList readReg64ByIdx st1 liveRegsPerBlk[fIdx]!
      (st2, LvlTerm.jump fIdx (mkI64Tup fallSnap))
    | none => mkRet st1 rs
  (stSnap, LvlTerm.jnz cond takenTerm fallTerm)

/-- Dispatch single-block straight-line vs multi-block CFG lifting. -/
def dispatchLiftBlocks {Insn Term : Type}
    (blocks : List (BasicBlock Insn Term))
    (isStraightTerm : Term → Bool)
    (liftStraight : BasicBlock Insn Term → Except String LiftResult)
    (liftCfg : List (BasicBlock Insn Term) → Except String LiftResult)
    (emptyErr : String) : Except String LiftResult :=
  match blocks with
  | [] => .error emptyErr
  | [blk] =>
    match blk.term? with
    | none => liftStraight blk
    | some t => if isStraightTerm t then liftStraight blk else liftCfg blocks
  | _ => liftCfg blocks

end LeanQbeTest.T.AsmLift
