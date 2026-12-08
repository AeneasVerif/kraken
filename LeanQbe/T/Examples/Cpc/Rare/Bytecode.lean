/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Pat
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes

/-!
# `Cpc.Rare.Bytecode`: 17-Op `cpc_rare_vm` Bytecode ISA, Compiler & Word/Byte Codec

Implements Ruling 4's deterministic 17-opcode RARE bytecode ISA (`0x00`..`0x10`) wired directly
to `Cpc.Wire.Format` (`u32ToBytesLE`, `u32OfBytesLE?`) and `Cpc.Wire.Opcodes` (`RareOp`,
`RareExprOp`, `RareRel`, `RareLitPred`, `RareBvxKind`, `RareSortGuard`):

* **17 Opcodes (`Instr`)**:
  `00 END`, `01 CONCL`, `02 PREM`, `03 VAR` (term reg `< 32` or wildcard `0x80 | w`),
  `04 APP`, `05 APPV`, `06 LIST`, `07 CONST`, `08 NUM`, `09 NUMX`, `0A BVLIT`, `0B BVX`,
  `0C SORT`, `0D NUMV`, `0E WIDTH`, `0F GNUM`, `10 GLIT`.
* **Rule Compiler / Decompiler**: `compileRuleInstrs : Rule → List Instr` and
  `decompileRuleInstrs : List Instr → Option Rule`.
* **Word & `ByteArray` Codec**: `encodeRule : Rule → ByteArray`,
  `decodeRule : ByteArray → Option Rule`, `encodeRewriteRule`, and `decodeRewriteRule`.
  (The round-trip proofs live in `Cpc.Rare.BytecodeLemmas`, and multi-rule `"CPCR"` ROM
  support lives in `Cpc.Rare.Rom`.)
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Rare

/-! ## 1. Exact 17-Opcode `cpc_rare_vm` Bytecode ISA (`0x00`..`0x10`) -/

def opcEnd : Nat := Wire.RareOp.endOp.toUInt8.toNat
def opcConcl : Nat := Wire.RareOp.concl.toUInt8.toNat
def opcPrem : Nat := Wire.RareOp.prem.toUInt8.toNat
def opcVar : Nat := Wire.RareOp.var.toUInt8.toNat
def opcApp : Nat := Wire.RareOp.app.toUInt8.toNat
def opcAppv : Nat := Wire.RareOp.appv.toUInt8.toNat
def opcList : Nat := Wire.RareOp.list.toUInt8.toNat
def opcConst : Nat := Wire.RareOp.const.toUInt8.toNat
def opcNum : Nat := Wire.RareOp.num.toUInt8.toNat
def opcNumx : Nat := Wire.RareOp.numx.toUInt8.toNat
def opcBvlit : Nat := Wire.RareOp.bvlit.toUInt8.toNat
def opcBvx : Nat := Wire.RareOp.bvx.toUInt8.toNat
def opcSort : Nat := Wire.RareOp.sort.toUInt8.toNat
def opcNumv : Nat := Wire.RareOp.numv.toUInt8.toNat
def opcWidth : Nat := Wire.RareOp.width.toUInt8.toNat
def opcGnum : Nat := Wire.RareOp.gnum.toUInt8.toNat
def opcGlit : Nat := Wire.RareOp.glit.toUInt8.toNat

/-- Wildcard bit flag (`0x80`) in the `VAR` (`0x03`) register operand byte. -/
def wildSlotBias : Nat := 128

/-- The exact 17 instructions of `cpc_rare_vm`. -/
inductive Instr where
  | end_
  | concl
  | prem (k : Nat)
  | var (slot : Nat)
  | app (op : UInt16) (n : Nat)
  | appv (op : UInt16) (m : Nat) (se : Bool)
  | list (l : Nat)
  | const (c : UInt16)
  | num (r : Nat)
  | numx (e : List ExprOp)
  | bvlit (rv : Nat) (rw : Nat)
  | bvx (k : BvxKind) (e1 : List ExprOp) (e2 : List ExprOp)
  | sort (r : Nat) (kind : SortGuard)
  | numv (rn : Nat) (r : Nat)
  | width (rn : Nat) (r : Nat)
  | gnum (rel : NumRel) (e1 : List ExprOp) (e2 : List ExprOp)
  | glit (pred : LitPred) (r : Nat) (e : List ExprOp)
  deriving DecidableEq, Repr, Inhabited

/-- Map an `Instr` constructor to its `Wire.RareOp` wire tag. -/
def Instr.toWireOp : Instr → Wire.RareOp
  | .end_ => .endOp
  | .concl => .concl
  | .prem _ => .prem
  | .var _ => .var
  | .app _ _ => .app
  | .appv _ _ _ => .appv
  | .list _ => .list
  | .const _ => .const
  | .num _ => .num
  | .numx _ => .numx
  | .bvlit _ _ => .bvlit
  | .bvx _ _ _ => .bvx
  | .sort _ _ => .sort
  | .numv _ _ => .numv
  | .width _ _ => .width
  | .gnum _ _ _ => .gnum
  | .glit _ _ _ => .glit

/-! ## 2. Rule ↔ 17-Op Instruction Stream Compiler & Decompiler -/

/-- Lower a `Guard` into its single corresponding 17-op `Instr`. -/
def compileGuard : Guard → Instr
  | .sort r kind => .sort r kind
  | .numv rn r => .numv rn r
  | .width rn r => .width rn r
  | .gnum rel e1 e2 => .gnum rel e1 e2
  | .glit pred r e => .glit pred r e

/-- Recover a `Guard` from a guard opcode (`0x0C`..`0x10`), checking `Guard.wf`. -/
def decompileGuard (ins : Instr) : Option Guard :=
  match ins with
  | .sort r kind =>
    let g := Guard.sort r kind
    if g.wf then some g else none
  | .numv rn r =>
    let g := Guard.numv rn r
    if g.wf then some g else none
  | .width rn r =>
    let g := Guard.width rn r
    if g.wf then some g else none
  | .gnum rel e1 e2 =>
    let g := Guard.gnum rel e1 e2
    if g.wf then some g else none
  | .glit pred r e =>
    let g := Guard.glit pred r e
    if g.wf then some g else none
  | _ => none

/-- Compile a `Pat` into pre-order 17-op `Instr`s. -/
def compilePat : Pat → List Instr
  | .var r => [.var r]
  | .wild w => [.var (wildSlotBias + w)]
  | .app op args => .app op args.length :: compilePatList args
  | .appv op se items => .appv op items.length se :: compilePatList items
  | .list l => [.list l]
  | .const c => [.const c]
  | .num r => [.num r]
  | .numx e => [.numx e]
  | .bvlit rv rw => [.bvlit rv rw]
  | .bvx k e1 e2 => [.bvx k e1 e2]
  | .withGuard g body => compileGuard g :: compilePat body
where
  /-- Compile a list of sibling patterns sequentially. -/
  compilePatList : List Pat → List Instr
    | [] => []
    | p :: ps => compilePat p ++ compilePatList ps

/-- Compile premise patterns prefixed by `.prem idx`, `.prem (idx + 1)`, ... -/
def compilePrems : Nat → List Pat → List Instr
  | _, [] => []
  | idx, p :: ps => (.prem idx :: compilePat p) ++ compilePrems (idx + 1) ps

/-- Compile a `Rule` into a complete `[CONCL, ..., PREM 0, ..., guards..., END]` stream. -/
def compileRuleInstrs (r : Rule) : List Instr :=
  (.concl :: compilePat r.concl) ++
    compilePrems 0 r.prems ++
    (r.guards.map compileGuard ++ [.end_])

/-- Repeat a stateful single-item parser `count` times sequentially. -/
def parseMany {α σ : Type} (step : σ → Option (α × σ)) : Nat → σ → Option (List α × σ)
  | 0, s => some ([], s)
  | count + 1, s =>
    match step s with
    | some (x, s1) =>
      match parseMany step count s1 with
      | some (xs, s2) => some (x :: xs, s2)
      | none => none
    | none => none

/-- Fuel-bounded structural decompiler for a single `Pat` from an instruction stream. -/
def decompilePatGo : Nat → Bool → List Instr → Option (Pat × List Instr)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, inAppv, ins :: rest =>
    match ins with
    | .var slot =>
      if slot < maxTermRegs then
        some (.var slot, rest)
      else if wildSlotBias ≤ slot && slot < wildSlotBias + maxWildSlots then
        some (.wild (slot - wildSlotBias), rest)
      else none
    | .app op n =>
      if n < 256 then
        match parseMany (decompilePatGo fuel false) n rest with
        | some (args, rest') => some (.app op args, rest')
        | none => none
      else none
    | .appv op m se =>
      if m < 128 then
        match parseMany (decompilePatGo fuel true) m rest with
        | some (items, rest') => some (.appv op se items, rest')
        | none => none
      else none
    | .list l =>
      if inAppv && l < maxListRegs then some (.list l, rest) else none
    | .const c => some (.const c, rest)
    | .num r =>
      if r < maxTermRegs then some (.num r, rest) else none
    | .numx e =>
      if exprWf e then some (.numx e, rest) else none
    | .bvlit rv rw =>
      if rv < maxTermRegs && rw < maxNumRegs then some (.bvlit rv rw, rest) else none
    | .bvx k e1 e2 =>
      if exprWf e1 && exprWf e2 then some (.bvx k e1 e2, rest) else none
    | .sort _ _ | .numv _ _ | .width _ _ | .gnum _ _ _ | .glit _ _ _ =>
      match decompileGuard ins with
      | some g =>
        match decompilePatGo fuel false rest with
        | some (body, rest') => some (.withGuard g body, rest')
        | none => none
      | none => none
    | .end_ | .concl | .prem _ => none

/-- Decompile sequential `.prem idx` sections starting at `idx`. -/
def decompilePremsGo : Nat → Nat → List Instr → Option (List Pat × List Instr)
  | 0, _, _ => none
  | _ + 1, _, [] => some ([], [])
  | fuel + 1, idx, ins :: rest =>
    match ins with
    | .prem k =>
      if k == idx then
        match decompilePatGo fuel false rest with
        | some (p, rest') =>
          match decompilePremsGo fuel (idx + 1) rest' with
          | some (ps, rest'') => some (p :: ps, rest'')
          | none => none
        | none => none
      else none
    | _ => some ([], ins :: rest)

/-- Decompile trailing `Guard` instructions terminated by a single `[.end_]`. -/
def decompileGuardsEnd : List Instr → Option (List Guard)
  | [] => none
  | .end_ :: rest => if rest.isEmpty then some [] else none
  | ins :: rest =>
    match decompileGuard ins, decompileGuardsEnd rest with
    | some g, some gs => some (g :: gs)
    | _, _ => none

/-- Decompile a full 17-op instruction stream into a verified well-formed `Rule`. -/
def decompileRuleInstrs (code : List Instr) : Option Rule :=
  match code with
  | .concl :: rest =>
    let fuel := code.length + 1
    match decompilePatGo fuel false rest with
    | some (concl, rest1) =>
      match decompilePremsGo fuel 0 rest1 with
      | some (prems, rest2) =>
        match decompileGuardsEnd rest2 with
        | some guards =>
          let r : Rule := { concl := concl, prems := prems, guards := guards }
          if r.wf then some r else none
        | none => none
      | none => none
    | none => none
  | _ => none

/-! ## 3. Binary `UInt32` Word & Little-Endian `ByteArray` Encoding -/

/-- Convert `BvxKind` to its `Wire.RareBvxKind` tag. -/
def bvxKindToWire : BvxKind → Wire.RareBvxKind
  | .val => .val
  | .zero => .zero
  | .ones => .ones
  | .pow2 => .pow2
  | .negpow2 => .negPow2

/-- Convert `Wire.RareBvxKind` to `BvxKind`. -/
def bvxKindOfWire : Wire.RareBvxKind → BvxKind
  | .val => .val
  | .zero => .zero
  | .ones => .ones
  | .pow2 => .pow2
  | .negPow2 => .negpow2

/-- Encode `BvxKind` to its 8-bit tag (`0..4`). -/
def encodeBvxKind (k : BvxKind) : Nat :=
  (bvxKindToWire k).toUInt8.toNat

/-- Decode an 8-bit tag into `BvxKind`. -/
def decodeBvxKind (n : Nat) : Option BvxKind :=
  if n < 256 then (Wire.RareBvxKind.ofUInt8? (UInt8.ofNat n)).map bvxKindOfWire
  else none

/-- Encode `SortGuard` to `(kindTag, argByte)` pinned to `Wire.RareSortGuard`. -/
def encodeSortGuard : SortGuard → Nat × Nat
  | .bool => (Wire.RareSortGuard.bool.toUInt8.toNat, 0)
  | .int => (Wire.RareSortGuard.int.toUInt8.toNat, 0)
  | .real => (Wire.RareSortGuard.real.toUInt8.toNat, 0)
  | .bv rw => (Wire.RareSortGuard.bv.toUInt8.toNat, rw)
  | .same r2 => (Wire.RareSortGuard.same.toUInt8.toNat, r2)
  | .seq => (Wire.RareSortGuard.seq.toUInt8.toNat, 0)

/-- Decode `(kindTag, argByte)` into `SortGuard` (requiring canonical `argByte = 0` when unused). -/
def decodeSortGuard (k arg : Nat) : Option SortGuard :=
  if k < 256 then
    match Wire.RareSortGuard.ofUInt8? (UInt8.ofNat k) with
    | some .bool => if arg == 0 then some .bool else none
    | some .int => if arg == 0 then some .int else none
    | some .real => if arg == 0 then some .real else none
    | some .bv => if arg < maxNumRegs then some (.bv arg) else none
    | some .same => if arg < maxTermRegs then some (.same arg) else none
    | some .seq => if arg == 0 then some .seq else none
    | none => none
  else none

/-- Convert `NumRel` to `Wire.RareRel`. -/
def numRelToWire : NumRel → Wire.RareRel
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le

/-- Convert `Wire.RareRel` to `NumRel`. -/
def numRelOfWire : Wire.RareRel → NumRel
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le

/-- Encode `NumRel` to its 8-bit tag (`0..3`). -/
def encodeNumRel (r : NumRel) : Nat :=
  (numRelToWire r).toUInt8.toNat

/-- Decode an 8-bit tag into `NumRel`. -/
def decodeNumRel (n : Nat) : Option NumRel :=
  if n < 256 then (Wire.RareRel.ofUInt8? (UInt8.ofNat n)).map numRelOfWire
  else none

/-- Convert `LitPred` to `Wire.RareLitPred`. -/
def litPredToWire : LitPred → Wire.RareLitPred
  | .zero => .zero
  | .one => .one
  | .ones => .ones
  | .pow2 => .pow2
  | .pos => .pos
  | .neg => .neg
  | .odd => .odd
  | .eqnum => .eqNum

/-- Convert `Wire.RareLitPred` to `LitPred`. -/
def litPredOfWire : Wire.RareLitPred → LitPred
  | .zero => .zero
  | .one => .one
  | .ones => .ones
  | .pow2 => .pow2
  | .pos => .pos
  | .neg => .neg
  | .odd => .odd
  | .eqNum => .eqnum

/-- Encode `LitPred` to its 8-bit tag (`0..7`). -/
def encodeLitPred (p : LitPred) : Nat :=
  (litPredToWire p).toUInt8.toNat

/-- Decode an 8-bit tag into `LitPred`. -/
def decodeLitPred (n : Nat) : Option LitPred :=
  if n < 256 then (Wire.RareLitPred.ofUInt8? (UInt8.ofNat n)).map litPredOfWire
  else none

/-- Pack four 8-bit fields `(b0, b1, b2, b3)` into one `UInt32` word. -/
def pack4x8 (b0 b1 b2 b3 : Nat) : UInt32 :=
  UInt32.ofNat (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216)

/-- Pack `(b0 : u8, b1 : u8, hi16 : u16)` into one `UInt32` word. -/
def pack2x8u16 (b0 b1 hi16 : Nat) : UInt32 :=
  UInt32.ofNat (b0 + b1 * 256 + hi16 * 65536)

/-- Encode one RPN `ExprOp` into 1 (or 3 for 64-bit `PUSHI`) `UInt32` words. -/
def encodeExprOpWords : ExprOp → List UInt32
  | .pushr rn => [pack4x8 Wire.RareExprOp.pushr.toUInt8.toNat rn 0 0]
  | .pushi imm =>
    let n := imm.toNat
    [pack4x8 Wire.RareExprOp.pushi.toUInt8.toNat 0 0 0,
     UInt32.ofNat (n % 4294967296), UInt32.ofNat (n / 4294967296)]
  | .add => [pack4x8 Wire.RareExprOp.add.toUInt8.toNat 0 0 0]
  | .sub => [pack4x8 Wire.RareExprOp.sub.toUInt8.toNat 0 0 0]
  | .mul => [pack4x8 Wire.RareExprOp.mul.toUInt8.toNat 0 0 0]
  | .pow2 => [pack4x8 Wire.RareExprOp.pow2.toUInt8.toNat 0 0 0]
  | .div => [pack4x8 Wire.RareExprOp.div.toUInt8.toNat 0 0 0]
  | .mod => [pack4x8 Wire.RareExprOp.mod.toUInt8.toNat 0 0 0]

/-- Encode an RPN expression `List ExprOp` into `UInt32` words. -/
def encodeExprWords : List ExprOp → List UInt32
  | [] => []
  | op :: ops => encodeExprOpWords op ++ encodeExprWords ops

/-- Decode one RPN `ExprOp` from pre-unpacked `(tag, b1, hi)` fields and trailing words. -/
def decodeOneExprOpFields (tag b1 hi : Nat) (rest : List UInt32) :
    Option (ExprOp × List UInt32) :=
  if hi != 0 || !(tag < 256) then none
  else
    match Wire.RareExprOp.ofUInt8? (UInt8.ofNat tag) with
    | some .pushr => if b1 < maxNumRegs then some (.pushr b1, rest) else none
    | some .pushi =>
      if b1 == 0 then
        match rest with
        | lo :: hiw :: rest1 =>
          some (.pushi (UInt64.ofNat (lo.toNat + hiw.toNat * 4294967296)), rest1)
        | _ => none
      else none
    | some .add => if b1 == 0 then some (.add, rest) else none
    | some .sub => if b1 == 0 then some (.sub, rest) else none
    | some .mul => if b1 == 0 then some (.mul, rest) else none
    | some .pow2 => if b1 == 0 then some (.pow2, rest) else none
    | some .div => if b1 == 0 then some (.div, rest) else none
    | some .mod => if b1 == 0 then some (.mod, rest) else none
    | none => none

/-- Decode `count` RPN `ExprOp` tokens from the front of `ws`. -/
def decodeExprWords : Nat → List UInt32 → Option (List ExprOp × List UInt32)
  | 0, ws => some ([], ws)
  | _ + 1, [] => none
  | count + 1, w :: rest =>
    let n := w.toNat
    match decodeOneExprOpFields (n % 256) ((n / 256) % 256) (n / 65536) rest with
    | some (op, rest1) =>
      match decodeExprWords count rest1 with
      | some (ops, rest2) => some (op :: ops, rest2)
      | none => none
    | none => none

/-- Well-formedness of an `Instr`'s immediate field widths for `u32` word packing. -/
def Instr.wordWf : Instr → Bool
  | .end_ | .concl => true
  | .prem k => k < 256
  | .var slot => slot < 256
  | .app _ n => n < 256
  | .appv _ m _ => m < 128
  | .list l => l < maxListRegs
  | .const _ => true
  | .num r => r < maxTermRegs
  | .numx e => exprWf e
  | .bvlit rv rw => rv < maxTermRegs && rw < maxNumRegs
  | .bvx _ e1 e2 => exprWf e1 && exprWf e2
  | .sort r kind => r < maxTermRegs && kind.wf
  | .numv rn r => rn < maxNumRegs && r < maxTermRegs
  | .width rn r => rn < maxNumRegs && r < maxTermRegs
  | .gnum _ e1 e2 => exprWf e1 && exprWf e2
  | .glit _ r e => r < maxTermRegs && exprWf e

/-- Encode one 17-op `Instr` into `UInt32` words. -/
def encodeInstrWords : Instr → List UInt32
  | .end_ => [pack4x8 opcEnd 0 0 0]
  | .concl => [pack4x8 opcConcl 0 0 0]
  | .prem k => [pack4x8 opcPrem k 0 0]
  | .var slot => [pack4x8 opcVar slot 0 0]
  | .app op n => [pack2x8u16 opcApp n op.toNat]
  | .appv op m se => [pack2x8u16 opcAppv (m + (if se then 128 else 0)) op.toNat]
  | .list l => [pack4x8 opcList l 0 0]
  | .const c => [pack2x8u16 opcConst 0 c.toNat]
  | .num r => [pack4x8 opcNum r 0 0]
  | .numx e => pack4x8 opcNumx e.length 0 0 :: encodeExprWords e
  | .bvlit rv rw => [pack4x8 opcBvlit rv rw 0]
  | .bvx k e1 e2 =>
    pack4x8 opcBvx (encodeBvxKind k) e1.length e2.length ::
      (encodeExprWords e1 ++ encodeExprWords e2)
  | .sort r kind =>
    let (kt, arg) := encodeSortGuard kind
    [pack4x8 opcSort r kt arg]
  | .numv rn r => [pack4x8 opcNumv rn r 0]
  | .width rn r => [pack4x8 opcWidth rn r 0]
  | .gnum rel e1 e2 =>
    pack4x8 opcGnum (encodeNumRel rel) e1.length e2.length ::
      (encodeExprWords e1 ++ encodeExprWords e2)
  | .glit pred r e =>
    pack4x8 opcGlit (encodeLitPred pred) r e.length :: encodeExprWords e

/-- Encode a list of `Instr`s into `UInt32` words. -/
def encodeInstrsWords : List Instr → List UInt32
  | [] => []
  | ins :: rest => encodeInstrWords ins ++ encodeInstrsWords rest

/-- Decode one 17-op `Instr` from pre-unpacked `(opc, b1, b2, b3, hi16)` fields. -/
def decodeOneInstrFields (opc b1 b2 b3 hi16 : Nat) (rest : List UInt32) :
    Option (Instr × List UInt32) :=
  if !(opc < 256) then none
  else
    match Wire.RareOp.ofUInt8? (UInt8.ofNat opc) with
    | some .endOp => if b1 == 0 && hi16 == 0 then some (.end_, rest) else none
    | some .concl => if b1 == 0 && hi16 == 0 then some (.concl, rest) else none
    | some .prem => if hi16 == 0 then some (.prem b1, rest) else none
    | some .var => if hi16 == 0 then some (.var b1, rest) else none
    | some .app => some (.app (UInt16.ofNat hi16) b1, rest)
    | some .appv =>
      let m := b1 % 128
      let se := decide (128 ≤ b1)
      some (.appv (UInt16.ofNat hi16) m se, rest)
    | some .list => if b1 < maxListRegs && hi16 == 0 then some (.list b1, rest) else none
    | some .const => if b1 == 0 then some (.const (UInt16.ofNat hi16), rest) else none
    | some .num => if b1 < maxTermRegs && hi16 == 0 then some (.num b1, rest) else none
    | some .numx =>
      if hi16 == 0 then
        match decodeExprWords b1 rest with
        | some (e, rest') => some (.numx e, rest')
        | none => none
      else none
    | some .bvlit =>
      if b1 < maxTermRegs && b2 < maxNumRegs && b3 == 0 then
        some (.bvlit b1 b2, rest)
      else none
    | some .bvx =>
      match decodeBvxKind b1, decodeExprWords b2 rest with
      | some k, some (e1, rest1) =>
        match decodeExprWords b3 rest1 with
        | some (e2, rest2) => some (.bvx k e1 e2, rest2)
        | none => none
      | _, _ => none
    | some .sort =>
      if b1 < maxTermRegs then
        match decodeSortGuard b2 b3 with
        | some kind => some (.sort b1 kind, rest)
        | none => none
      else none
    | some .numv =>
      if b1 < maxNumRegs && b2 < maxTermRegs && b3 == 0 then
        some (.numv b1 b2, rest)
      else none
    | some .width =>
      if b1 < maxNumRegs && b2 < maxTermRegs && b3 == 0 then
        some (.width b1 b2, rest)
      else none
    | some .gnum =>
      match decodeNumRel b1, decodeExprWords b2 rest with
      | some rel, some (e1, rest1) =>
        match decodeExprWords b3 rest1 with
        | some (e2, rest2) => some (.gnum rel e1 e2, rest2)
        | none => none
      | _, _ => none
    | some .glit =>
      if b2 < maxTermRegs then
        match decodeLitPred b1, decodeExprWords b3 rest with
        | some pred, some (e, rest1) => some (.glit pred b2 e, rest1)
        | _, _ => none
      else none
    | none => none

/-- Decode one 17-op `Instr` from the front of a `UInt32` word stream. -/
def decodeOneInstrWords (ws : List UInt32) : Option (Instr × List UInt32) :=
  match ws with
  | [] => none
  | w :: rest =>
    let n := w.toNat
    decodeOneInstrFields (n % 256) ((n / 256) % 256) ((n / 65536) % 256)
      (n / 16777216) (n / 65536) rest

/-- Fuel-bounded decoder from `List UInt32` into `List Instr`. -/
def decodeInstrsWordsGo : Nat → List UInt32 → Option (List Instr)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, ws =>
    match decodeOneInstrWords ws with
    | some (ins, rest) =>
      match decodeInstrsWordsGo fuel rest with
      | some inss => some (ins :: inss)
      | none => none
    | none => none

/-- Decode an entire `UInt32` word slice into a `List Instr`. -/
def decodeInstrsWords (ws : List UInt32) : Option (List Instr) :=
  decodeInstrsWordsGo ws.length ws

/-- Flatten `List UInt32` into little-endian `List UInt8` via `Wire.u32ToBytesLE`. -/
def wordsToByteListLE : List UInt32 → List UInt8
  | [] => []
  | w :: ws => Wire.u32ToBytesLE w ++ wordsToByteListLE ws

/-- Parse a little-endian `List UInt8` (length divisible by 4) via `Wire.u32OfBytesLE?`. -/
def byteListToWordsLE : List UInt8 → Option (List UInt32)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest => do
    let w ← Wire.u32OfBytesLE? [b0, b1, b2, b3]
    let ws ← byteListToWordsLE rest
    some (w :: ws)
  | _ => none

/-- Serialize a `List UInt32` into a `ByteArray`. -/
def wordsToBytesLE (ws : List UInt32) : ByteArray :=
  ByteArray.mk (wordsToByteListLE ws).toArray

/-- Deserialize a `ByteArray` into little-endian `List UInt32` without `@[extern]` loops. -/
def bytesToWordsLE (bs : ByteArray) : Option (List UInt32) :=
  byteListToWordsLE bs.data.toList

/-- Encode a `Rule` into its standalone 17-op `ByteArray` representation. -/
def encodeRule (r : Rule) : ByteArray :=
  wordsToBytesLE (encodeInstrsWords (compileRuleInstrs r))

/-- Decode a standalone 17-op `ByteArray` back into a verified well-formed `Rule`. -/
def decodeRule (bs : ByteArray) : Option Rule :=
  match bytesToWordsLE bs with
  | some ws =>
    match decodeInstrsWords ws with
    | some inss => decompileRuleInstrs inss
    | none => none
  | none => none

/-- Encode an equational `RewriteRule` (`lhs => rhs`) at equality opcode `eqOp`. -/
def encodeRewriteRule (rw : RewriteRule) (eqOp : UInt16 := defaultEqOp) : ByteArray :=
  encodeRule (rw.toRule eqOp)

/-- Decode a standalone `ByteArray` into an equational `RewriteRule` at `eqOp`. -/
def decodeRewriteRule (bs : ByteArray) (eqOp : UInt16 := defaultEqOp) : Option RewriteRule :=
  match decodeRule bs with
  | some { concl := .app op [lhs, rhs], prems := prems, guards := guards } =>
    if op == eqOp then
      some { name := "", lhs := lhs, rhs := rhs, prems := prems, guards := guards }
    else none
  | _ => none

end LeanQbe.T.Examples.Cpc.Rare

end
