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

end LeanQbeTest.T.AsmLift
