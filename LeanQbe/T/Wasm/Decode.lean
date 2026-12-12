module

public import Std.Data.HashSet
public import LeanQbe.T.Wasm.Ast

/-!
# Unified WebAssembly 1.0/2.0 Binary Format Decoder (`LeanQbe.T.Wasm.Decode`)

Single kernel-reducible `O(n)` `List UInt8` WebAssembly binary format decoder shared by:
* `decodeWasmBytes : ByteArray → Except String WModule` (verified core sandbox subset),
* `LeanQbe.T.Wasm.Normalize` (`decodeRawWasmBytes` extended normalizer AST via `WInstrOps`), and
* `LeanQbe.T.Wasm.BinaryProv` (compositional sharded kernel binary provenance via `decodeFuncBodyL`,
  `decodeExportSectionL`, and `decodeSectionsLoopLG`).

See `LeanQbe.T.Wasm.Pipeline` for `decodeAndLowerWasm` and `decodeNormalizeAndLowerWasm`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Wasm

open LeanQbe.T

/-! ## Stream Cursor, Header & Strict LEB128 Decoders -/

/-- Immutable byte slice reader cursor. -/
structure Reader where
  bytes : ByteArray
  pos : Nat := 0
  deriving Inhabited

/-- Remaining unread byte count. -/
@[reducible] def Reader.remaining (r : Reader) : Nat :=
  r.bytes.size - r.pos

/-- Remaining unread bytes of a `Reader` as a `List UInt8`. -/
def Reader.toList (r : Reader) : List UInt8 :=
  r.bytes.data.toList.drop r.pos

/-- Advance `r` by the number of bytes consumed between `xs` and `rest`. -/
def Reader.advanceTo (r : Reader) (xs rest : List UInt8) : Reader :=
  { r with pos := r.pos + (xs.length - rest.length) }

/-- Standard 8-byte WebAssembly binary header (`\0asm\x01\x00\x00\x00`). -/
def wasmHeaderBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Tail-recursively split `n` prefix bytes from `xs` (`O(min n |xs|)`, DoS-safe on huge `n`). -/
def takeDrop : Nat → List UInt8 → List UInt8 → Except String (List UInt8 × List UInt8)
  | 0, acc, xs => .ok (acc.reverse, xs)
  | _ + 1, _, [] => .error "unexpected EOF"
  | n + 1, acc, b :: xs => takeDrop n (b :: acc) xs

/-- Validate and strip the 8-byte `\0asm` v1 binary header. -/
def peelWasmHeaderL (xs : List UInt8) : Except String (List UInt8) := do
  let (hdr, rest) ← takeDrop 8 [] xs
  if hdr == wasmHeaderBytes then .ok rest
  else .error "invalid WebAssembly 1.0 binary header"

/-- Ensure no unread bytes remain in `xs`. -/
def ensureEmptyL (what : String) : List UInt8 → Except String Unit
  | [] => .ok ()
  | _ :: _ => .error ("trailing bytes in " ++ what)

/-- Consume an expected `0x00` byte from `xs`. -/
def expectZeroL (what : String) : List UInt8 → Except String (List UInt8)
  | b :: rest => if b == 0 then .ok rest else .error (what ++ ": expected trailing 0x00")
  | [] => .error (what ++ ": unexpected EOF")

/-- `O(1)`-per-byte strict bounded unsigned LEB128 decoder with overlong rejection. -/
def decodeULebL :
    Nat → Nat → Nat → Nat → List UInt8 → Except String (Nat × List UInt8)
  | 0, _, _, _, _ | _ + 1, _, _, _, [] => .error "uleb"
  | rem + 1, lastMask, res, shift, b :: rest =>
    let res' := res ||| ((b.toNat &&& 0x7F) <<< shift)
    if rem == 0 then
      if (b.toNat &&& lastMask) != 0 then .error "uleb overlong"
      else if (b.toNat &&& 0x80) != 0 then .error "uleb exceeds" else .ok (res', rest)
    else if (b.toNat &&& 0x80) == 0 then .ok (res', rest)
    else decodeULebL rem lastMask res' (shift + 7) rest

/-- Strict unsigned 32-bit LEB128 decoder (at most 5 bytes). -/
def decodeU32L (xs : List UInt8) : Except String (UInt32 × List UInt8) :=
  Prod.map UInt32.ofNat id <$> decodeULebL 5 0x70 0 0 xs

/-- Unsigned 32-bit LEB128 decoder returning `Nat`. -/
def decodeU32NatL (xs : List UInt8) : Except String (Nat × List UInt8) :=
  Prod.map UInt32.toNat id <$> decodeU32L xs

/-- `O(1)`-per-byte strict bounded signed LEB128 decoder with sign-padding verification. -/
def decodeSLebL :
    Nat → Nat → Nat → Nat → Nat → List UInt8 → Except String (Int × List UInt8)
  | 0, _, _, _, _, _ | _ + 1, _, _, _, _, [] => .error "sleb"
  | rem + 1, signMask, padMask, res, shift, b :: rest =>
    let res' := res ||| ((b.toNat &&& 0x7F) <<< shift)
    if (b.toNat &&& 0x80) == 0 then
      let val : Int :=
        if (b.toNat &&& 0x40) != 0 then (res' : Int) - ((1 : Int) <<< (shift + 7)) else res'
      if rem == 0 then
        let signBit := (b.toNat &&& signMask) != 0
        let padBits := b.toNat &&& padMask
        if signBit && padBits != padMask then .error "sleb sign pad"
        else if !signBit && padBits != 0 then .error "sleb zero pad" else .ok (val, rest)
      else .ok (val, rest)
    else decodeSLebL rem signMask padMask res' (shift + 7) rest

/-- Strict signed 32-bit LEB128 decoder. -/
def decodeS32L (xs : List UInt8) : Except String (BitVec 32 × List UInt8) :=
  Prod.map (BitVec.ofInt 32) id <$> decodeSLebL 5 0x08 0x70 0 0 xs

/-- Strict signed 64-bit LEB128 decoder. -/
def decodeS64L (xs : List UInt8) : Except String (BitVec 64 × List UInt8) :=
  Prod.map (BitVec.ofInt 64) id <$> decodeSLebL 10 0x01 0x7E 0 0 xs

/-- Signed 33-bit LEB128 decoder for block type indices. -/
def decodeS33L (xs : List UInt8) : Except String (Int × List UInt8) :=
  decodeSLebL 5 0x10 0x60 0 0 xs

/-- `Reader`-cursor wrapper around `decodeS33L`. -/
def decodeS33 (r : Reader) : Except String (Int × Reader) :=
  let xs := r.toList
  (decodeS33L xs).map fun p => (p.1, r.advanceTo xs p.2)

/-- Tail-recursive list decoder reading `cnt` items via `dec`. -/
def decodeListAuxL {α : Type} (dec : List UInt8 → Except String (α × List UInt8)) :
    Nat → List α → List UInt8 → Except String (List α × List UInt8)
  | 0, acc, xs => .ok (acc.reverse, xs)
  | n + 1, acc, xs => do
    let (x, xs1) ← dec xs
    decodeListAuxL dec n (x :: acc) xs1

/-- Decode `cnt` elements from `xs` using element decoder `dec`. -/
def decodeListL {α : Type} (cnt : Nat)
    (dec : List UInt8 → Except String (α × List UInt8)) (xs : List UInt8) :
    Except String (List α × List UInt8) :=
  decodeListAuxL dec cnt [] xs

/-! ## Value, Block, Limits & Memory-Immediate Decoders -/

/-- Decode a scalar value type (`0x7F` -> `i32`, `0x7E` -> `i64`). -/
def decodeValTyL : List UInt8 → Except String (WValTy × List UInt8)
  | b :: rest =>
    if b == 0x7F then .ok (.i32, rest)
    else if b == 0x7E then .ok (.i64, rest)
    else .error "unsupported value type"
  | [] => .error "valty: unexpected EOF"

/-- Decode structured block type (`0x40` empty, `0x7F` i32, `0x7E` i64, or `s33` type index). -/
def decodeBlockTyL (xs : List UInt8) : Except String (WBlockTy × List UInt8) := do
  let (v, xs1) ← decodeS33L xs
  if v == -64 then .ok (.empty, xs1)
  else if v == -1 then .ok (.val .i32, xs1)
  else if v == -2 then .ok (.val .i64, xs1)
  else if v ≥ 0 then .ok (.func v.toNat, xs1)
  else .error "invalid block type"

/-- Decode WebAssembly `limits` (`flag:u8` in `{0x00, 0x01}`, `min:u32`, optional `max:u32`). -/
def decodeLimitsL : List UInt8 → Except String (WMemSpec × List UInt8)
  | [] => .error "limits: unexpected EOF"
  | flag :: xs1 => do
    let (minP, xs2) ← decodeU32L xs1
    if flag == 0x00 then .ok (⟨minP.toNat, none⟩, xs2)
    else if flag == 0x01 then
      let (maxP, xs3) ← decodeU32L xs2
      .ok (⟨minP.toNat, some maxP.toNat⟩, xs3)
    else .error "invalid limits flag"

/-- Decode a static memory immediate operand `align:u32, offset:u32`. -/
def decodeMemArgL (xs : List UInt8) : Except String (WMemArg × List UInt8) := do
  let (align, xs1) ← decodeU32L xs
  let (offset, xs2) ← decodeU32L xs1
  .ok (⟨offset, align.toNat⟩, xs2)

/-! ## Opcode Lookup Tables & Parameterized Instruction Decoder -/

def relOpTable : Array WRelOp :=
  #[.eq, .ne, .lt_s, .lt_u, .gt_s, .gt_u, .le_s, .le_u, .ge_s, .ge_u]

def binOpTable : Array WBinOp :=
  #[.add, .sub, .mul, .div_s, .div_u, .rem_s, .rem_u, .and, .or, .xor,
    .shl, .shr_s, .shr_u, .rotl, .rotr]

def decodeLoadOp? : UInt8 → Option (WValTy × WMemWidth × Bool)
  | 0x28 => some (.i32, .w32, false)
  | 0x29 => some (.i64, .w64, false)
  | 0x2C => some (.i32, .w8, true)
  | 0x2D => some (.i32, .w8, false)
  | 0x2E => some (.i32, .w16, true)
  | 0x2F => some (.i32, .w16, false)
  | 0x30 => some (.i64, .w8, true)
  | 0x31 => some (.i64, .w8, false)
  | 0x32 => some (.i64, .w16, true)
  | 0x33 => some (.i64, .w16, false)
  | 0x34 => some (.i64, .w32, true)
  | 0x35 => some (.i64, .w32, false)
  | _ => none

def decodeStoreOp? : UInt8 → Option (WValTy × WMemWidth)
  | 0x36 => some (.i32, .w32)
  | 0x37 => some (.i64, .w64)
  | 0x3A => some (.i32, .w8)
  | 0x3B => some (.i32, .w16)
  | 0x3C => some (.i64, .w8)
  | 0x3D => some (.i64, .w16)
  | 0x3E => some (.i64, .w32)
  | _ => none

def decodePureOp? (opByte : UInt8) : Option WInstr :=
  let b := opByte.toNat
  if 0x46 ≤ b && b ≤ 0x4F then relOpTable[b - 0x46]?.map (.relop .i32)
  else if 0x51 ≤ b && b ≤ 0x5A then relOpTable[b - 0x51]?.map (.relop .i64)
  else if 0x6A ≤ b && b ≤ 0x78 then binOpTable[b - 0x6A]?.map (.binop .i32)
  else if 0x7C ≤ b && b ≤ 0x8A then binOpTable[b - 0x7C]?.map (.binop .i64)
  else match opByte with
    | 0x00 => some .unreachable
    | 0x01 => some .nop
    | 0x0F => some .return_
    | 0x1A => some .drop
    | 0x1B => some .select
    | 0x45 => some (.eqz .i32)
    | 0x50 => some (.eqz .i64)
    | 0x67 => some (.unop .i32 .clz)
    | 0x68 => some (.unop .i32 .ctz)
    | 0x69 => some (.unop .i32 .popcnt)
    | 0x79 => some (.unop .i64 .clz)
    | 0x7A => some (.unop .i64 .ctz)
    | 0x7B => some (.unop .i64 .popcnt)
    | 0xA7 => some .wrap_i64
    | 0xAC => some .extend_i32_s
    | 0xAD => some .extend_i32_u
    | 0xC0 => some (.unop .i32 .extend8_s)
    | 0xC1 => some (.unop .i32 .extend16_s)
    | 0xC2 => some (.unop .i64 .extend8_s)
    | 0xC3 => some (.unop .i64 .extend16_s)
    | 0xC4 => some (.unop .i64 .extend32_s)
    | _ => none

/-- Non-recursive decoder for all non-block core WebAssembly instructions (hot opcodes first for
fast kernel reduction). -/
def decodeLeafInstrL (opByte : UInt8) (xs : List UInt8) : Except String (WInstr × List UInt8) :=
  match decodePureOp? opByte with
  | some instr => .ok (instr, xs)
  | none =>
    match decodeLoadOp? opByte with
    | some (ty, w, sg) => (decodeMemArgL xs).map fun p => (.load ty w sg p.1, p.2)
    | none =>
      match decodeStoreOp? opByte with
      | some (ty, w) => (decodeMemArgL xs).map fun p => (.store ty w p.1, p.2)
      | none =>
        if opByte == 0x20 then (decodeU32NatL xs).map fun p => (.local_get p.1, p.2)
        else if opByte == 0x21 then (decodeU32NatL xs).map fun p => (.local_set p.1, p.2)
        else if opByte == 0x22 then (decodeU32NatL xs).map fun p => (.local_tee p.1, p.2)
        else if opByte == 0x41 then (decodeS32L xs).map fun p => (.i32_const p.1, p.2)
        else if opByte == 0x42 then (decodeS64L xs).map fun p => (.i64_const p.1, p.2)
        else if opByte == 0x0C then (decodeU32NatL xs).map fun p => (.br p.1, p.2)
        else if opByte == 0x0D then (decodeU32NatL xs).map fun p => (.br_if p.1, p.2)
        else if opByte == 0x10 then (decodeU32NatL xs).map fun p => (.call p.1, p.2)
        else if opByte == 0x0E then do
          let (cnt, xs1) ← decodeU32L xs
          let (ts, xs2) ← decodeListL cnt.toNat decodeU32NatL xs1
          let (defT, xs3) ← decodeU32NatL xs2
          .ok (.br_table ts defT, xs3)
        else if opByte == 0x23 then (decodeU32NatL xs).map fun p => (.global_get p.1, p.2)
        else if opByte == 0x3F then (expectZeroL "memory.size" xs).map (.memory_size, ·)
        else if opByte == 0x40 then (expectZeroL "memory.grow" xs).map (.memory_grow, ·)
        else if opByte == 0xFC then do
          let (subOp, xs1) ← decodeU32L xs
          if subOp.toNat == 0x0A then do
            let xs2 ← expectZeroL "memory.copy[0]" xs1
            let xs3 ← expectZeroL "memory.copy[1]" xs2
            .ok (.memory_copy, xs3)
          else if subOp.toNat == 0x0B then (expectZeroL "memory.fill" xs1).map (.memory_fill, ·)
          else .error "unsupported 0xFC opcode"
        else .error "unsupported WebAssembly opcode"

/-- AST constructor algebra parameterizing structured instruction decoding over core `WInstr`
(`onGlobalSet? = none`) vs extended `RawWInstr` (`onGlobalSet? = some .global_set`). -/
structure WInstrOps (ι : Type) where
  ofLeaf : WInstr → ι
  mkBlock : WBlockTy → List ι → ι
  mkLoop : WBlockTy → List ι → ι
  mkIf : WBlockTy → List ι → List ι → ι
  onGlobalSet? : Option (Nat → ι) := none

/-- Core `WInstr` instruction constructor algebra (`global.set` rejected). -/
def coreInstrOps : WInstrOps WInstr where
  ofLeaf := id
  mkBlock := .block
  mkLoop := .loop
  mkIf := .if_
  onGlobalSet? := none

mutual
/-- Decode a sequence of instructions until `0x0B` (`end`), or `0x05` (`else`) when
`stopOnElse` is true. -/
def decodeInstrSeqLG {ι : Type} (ops : WInstrOps ι) (fuel : Nat) (stopOnElse : Bool)
    (xs : List UInt8) : Except String (List ι × Bool × List UInt8) :=
  match fuel, xs with
  | 0, _ => .error "decodeInstrSeq: fuel exhausted"
  | _ + 1, [] => .error "decodeInstrSeq: unexpected EOF"
  | fuel + 1, opByte :: xs1 =>
    if opByte == 0x0B then .ok ([], false, xs1)
    else if opByte == 0x05 then
      if stopOnElse then .ok ([], true, xs1) else .error "unexpected 'else' opcode 0x05"
    else do
      let (instr, xs2) ← decodeOneInstrLG ops fuel opByte xs1
      let (rest, endedElse, xs3) ← decodeInstrSeqLG ops fuel stopOnElse xs2
      .ok (instr :: rest, endedElse, xs3)

/-- Decode one instruction whose initial opcode byte is `opByte`. -/
def decodeOneInstrLG {ι : Type} (ops : WInstrOps ι) (fuel : Nat) (opByte : UInt8)
    (xs : List UInt8) : Except String (ι × List UInt8) :=
  match fuel with
  | 0 => .error "decodeOneInstr: fuel exhausted"
  | fuel + 1 =>
    if opByte == 0x02 || opByte == 0x03 then do
      let (bt, xs1) ← decodeBlockTyL xs
      let (body, ee, xs2) ← decodeInstrSeqLG ops fuel false xs1
      if ee then .error "structured block closed with 'else'"
      else .ok (if opByte == 0x02 then ops.mkBlock bt body else ops.mkLoop bt body, xs2)
    else if opByte == 0x04 then do
      let (bt, xs1) ← decodeBlockTyL xs
      let (tb, ee, xs2) ← decodeInstrSeqLG ops fuel true xs1
      if ee then
        let (eb, ee2, xs3) ← decodeInstrSeqLG ops fuel false xs2
        if ee2 then .error "nested 'else' inside else-branch"
        else .ok (ops.mkIf bt tb eb, xs3)
      else .ok (ops.mkIf bt tb [], xs2)
    else if opByte == 0x24 then
      match ops.onGlobalSet? with
      | some mk => (decodeU32NatL xs).map fun p => (mk p.1, p.2)
      | none => .error "unsupported global.set (0x24)"
    else
      (decodeLeafInstrL opByte xs).map fun p => (ops.ofLeaf p.1, p.2)
end

/-- `Reader`-cursor wrapper around `decodeOneInstrLG coreInstrOps`. -/
def decodeOneInstr (fuel : Nat) (opByte : UInt8) (r : Reader) :
    Except String (WInstr × Reader) :=
  let xs := r.toList
  (decodeOneInstrLG coreInstrOps fuel opByte xs).map fun p => (p.1, r.advanceTo xs p.2)

/-! ## Pure Kernel-Reducible AVL Set (`OrdSet α`) & Fresh Name Helpers -/

/-- Pure kernel-reducible balanced binary search tree (AVL) over any `[Ord α]` key type
(`O(log n)` lookup and insertion, zero opaque `USize` / `HashSet`). -/
inductive OrdSet (α : Type) where
  | empty
  | node (h : Nat) (k : α) (l r : OrdSet α)
  deriving Inhabited

/-- Height of an `OrdSet` node (`0` for `empty`). -/
def OrdSet.height {α : Type} : OrdSet α → Nat
  | .empty => 0
  | .node h _ _ _ => h

/-- Construct an `OrdSet` node with cached height. -/
def OrdSet.mkNode {α : Type} (k : α) (l r : OrdSet α) : OrdSet α :=
  .node (max l.height r.height + 1) k l r

/-- Rebalance an `OrdSet` node after a single insertion. -/
def OrdSet.balance {α : Type} (k : α) (l r : OrdSet α) : OrdSet α :=
  let hl := l.height
  let hr := r.height
  if hl > hr + 1 then
    match l with
    | .node _ lk ll lr =>
      if ll.height ≥ lr.height then OrdSet.mkNode lk ll (OrdSet.mkNode k lr r)
      else match lr with
        | .node _ lrk lrl lrr =>
          OrdSet.mkNode lrk (OrdSet.mkNode lk ll lrl) (OrdSet.mkNode k lrr r)
        | .empty => OrdSet.mkNode k l r
    | .empty => OrdSet.mkNode k l r
  else if hr > hl + 1 then
    match r with
    | .node _ rk rl rr =>
      if rr.height ≥ rl.height then OrdSet.mkNode rk (OrdSet.mkNode k l rl) rr
      else match rl with
        | .node _ rlk rll rlr =>
          OrdSet.mkNode rlk (OrdSet.mkNode k l rll) (OrdSet.mkNode rk rlr rr)
        | .empty => OrdSet.mkNode k l r
    | .empty => OrdSet.mkNode k l r
  else OrdSet.mkNode k l r

/-- Membership query on an `OrdSet`. -/
def OrdSet.contains {α : Type} [Ord α] (s : OrdSet α) (x : α) : Bool :=
  match s with
  | .empty => false
  | .node _ k l r =>
    match compare x k with
    | .lt => l.contains x
    | .eq => true
    | .gt => r.contains x

/-- Insert `x` into an `OrdSet`, maintaining AVL height balance. -/
def OrdSet.insert {α : Type} [Ord α] (s : OrdSet α) (x : α) : OrdSet α :=
  match s with
  | .empty => .node 1 x .empty .empty
  | .node _ k l r =>
    match compare x k with
    | .lt => OrdSet.balance k (l.insert x) r
    | .eq => s
    | .gt => OrdSet.balance k l (r.insert x)

/-- Count entries in an `OrdSet`. -/
def OrdSet.size {α : Type} : OrdSet α → Nat
  | .empty => 0
  | .node _ _ l r => 1 + l.size + r.size

/-- Kernel-reducible `String` set alias. -/
abbrev StrSet := OrdSet String

/-- Kernel-reducible decimal `Nat` formatter (`≤ 20` digits, avoids opaque `Nat.repr`). -/
def natToDecChars : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := Char.ofNat (48 + n % 10) :: acc
    if n < 10 then acc' else natToDecChars fuel (n / 10) acc'

/-- Kernel-reducible decimal string of a `Nat` (`≤ 20` digits). -/
def natToDecStr (n : Nat) : String :=
  String.ofList (natToDecChars 20 n [])

/-- Pick a fresh function name starting from `base` not already in `used`. -/
def pickFreshFnNameStrSet (used : StrSet) (base : String) : String :=
  if !used.contains base then base
  else
    let rec go (fuel k : Nat) : String :=
      let cand := base ++ "_" ++ natToDecStr k
      if !used.contains cand then cand
      else match fuel with
        | 0 => cand
        | f + 1 => go f (k + 1)
    go (used.size + 1) 0

/-! ## Unified Section Parsers -/

/-- Parse Type section (id 1): list of function signatures `(params -> results)`. -/
def decodeTypeSectionL (xs : List UInt8) : Except String (List WFuncTy) := do
  let (count, xs1) ← decodeU32L xs
  let (types, xs2) ← decodeListL count.toNat (fun c =>
    match c with
    | [] => .error "functype: unexpected EOF"
    | form :: c1 =>
      if form != 0x60 then .error "expected 0x60 for func type"
      else do
        let (pCount, c2) ← decodeU32L c1
        let (params, c3) ← decodeListL pCount.toNat decodeValTyL c2
        let (rCount, c4) ← decodeU32L c3
        let (results, c5) ← decodeListL rCount.toNat decodeValTyL c4
        .ok (⟨params, results⟩, c5)) xs1
  ensureEmptyL "type section" xs2
  .ok types

/-- `Reader` wrapper around `decodeTypeSectionL`. -/
def decodeTypeSection (r : Reader) : Except String (List WFuncTy) :=
  decodeTypeSectionL r.toList

/-- Parse Import section (id 2): only `0` imports allowed in extended normalizer mode. -/
def decodeImportSectionEmptyL (xs : List UInt8) : Except String Unit := do
  let (count, xs1) ← decodeU32L xs
  if count != 0 then .error "imports unsupported"
  else ensureEmptyL "import section" xs1

/-- Parse Function section (id 3): list of type indices corresponding to code entries. -/
def decodeFuncSectionL (xs : List UInt8) : Except String (List Nat) := do
  let (count, xs1) ← decodeU32L xs
  let (typeIndices, xs2) ← decodeListL count.toNat decodeU32NatL xs1
  ensureEmptyL "function section" xs2
  .ok typeIndices

/-- `Reader` wrapper around `decodeFuncSectionL`. -/
def decodeFuncSection (r : Reader) : Except String (List Nat) :=
  decodeFuncSectionL r.toList

/-- Parse Table section (id 4): allow at most 1 unused table (`0x70` funcref / `0x6F` externref). -/
def decodeTableSectionUnusedL (xs : List UInt8) : Except String Nat := do
  let (count, xs1) ← decodeU32L xs
  if count == 0 then
    ensureEmptyL "table section" xs1
    .ok 0
  else if count == 1 then
    match xs1 with
    | [] => .error "table section: unexpected EOF"
    | elemTy :: xs2 =>
      if elemTy != 0x70 && elemTy != 0x6F then .error "unsupported table element type"
      else do
        let (_, xs3) ← decodeLimitsL xs2
        ensureEmptyL "table section" xs3
        .ok 1
  else .error "multiple tables unsupported"

/-- Parse Memory section (id 5): initial and optional maximum page count. -/
def decodeMemorySectionL (xs : List UInt8) : Except String (Option WMemSpec) := do
  let (count, xs1) ← decodeU32L xs
  if count == 0 then
    ensureEmptyL "memory section" xs1
    .ok none
  else if count == 1 then
    let (spec, xs2) ← decodeLimitsL xs1
    ensureEmptyL "memory section" xs2
    .ok (some spec)
  else .error "multiple memories unsupported"

/-- `Reader` wrapper around `decodeMemorySectionL`. -/
def decodeMemorySection (r : Reader) : Except String (Option WMemSpec) :=
  decodeMemorySectionL r.toList

/-- Structurally recursive loop decoding `rem` global declarations. -/
def decodeGlobalEntriesL :
    Nat → List UInt8 → List WGlobalDecl → Except String (List WGlobalDecl × List UInt8)
  | 0, xs, acc => .ok (acc.reverse, xs)
  | rem + 1, xs, acc => do
    let (ty, xs1) ← decodeValTyL xs
    match xs1 with
    | mutByte :: initOp :: xs2 =>
      if mutByte > 1 then .error "invalid global mutability byte"
      else do
        let (initVal, xs3) ←
          if initOp == 0x41 then
            if ty != .i32 then .error "mismatched global i64 with i32.const"
            else Prod.map (BitVec.setWidth 64) id <$> decodeS32L xs2
          else if initOp == 0x42 then
            if ty != .i64 then .error "mismatched global i32 with i64.const"
            else decodeS64L xs2
          else .error "unsupported global init opcode"
        match xs3 with
        | endByte :: xs4 =>
          if endByte != 0x0B then .error "global init expr missing trailing 0x0B"
          else decodeGlobalEntriesL rem xs4 (⟨ty, mutByte == 1, initVal⟩ :: acc)
        | [] => .error "global init: unexpected EOF"
    | _ => .error "global decl: unexpected EOF"

/-- Parse Global section (id 6): declarations with `i32.const`/`i64.const` initializers. -/
def decodeGlobalSectionL (xs : List UInt8) : Except String (List WGlobalDecl) := do
  let (count, xs1) ← decodeU32L xs
  let (globals, xs2) ← decodeGlobalEntriesL count.toNat xs1 []
  ensureEmptyL "global section" xs2
  .ok globals

/-- `O(n)` export-entry loop validating cross-kind name uniqueness and index bounds. -/
def decodeExportEntriesL (numFuncs numTables numMems numGlobals : Nat) :
    Nat → List UInt8 → StrSet → List (Nat × String) →
    Except String (List (Nat × String) × List UInt8)
  | 0, xs, _, rev => .ok (rev.reverse, xs)
  | rem + 1, xs, seen, rev => do
    let (nameLen, xs1) ← decodeU32L xs
    let (nameBytes, xs2) ← takeDrop nameLen.toNat [] xs1
    let some nameStr := String.fromUTF8? ⟨nameBytes.toArray⟩
      | .error "invalid UTF-8 in export name"
    if seen.contains nameStr then .error "duplicate export name"
    else match xs2 with
      | [] => .error "export kind: unexpected EOF"
      | kind :: xs3 =>
        if kind > 0x03 then .error "invalid export kind"
        else do
          let (itemIdx, xs4) ← decodeU32L xs3
          let idx := itemIdx.toNat
          let rev' ←
            if kind == 0x00 then
              if idx ≥ numFuncs then .error "unknown function export index"
              else .ok ((idx, nameStr) :: rev)
            else if kind == 0x01 then
              if idx ≥ numTables then .error "unknown table export index" else .ok rev
            else if kind == 0x02 then
              if idx ≥ numMems then .error "unknown memory export index" else .ok rev
            else
              if idx ≥ numGlobals then .error "unknown global export index" else .ok rev
          decodeExportEntriesL numFuncs numTables numMems numGlobals rem xs4
            (seen.insert nameStr) rev'

/-- Parse Export section (id 7) on `List UInt8`. -/
def decodeExportSectionL (numFuncs numTables numMems numGlobals : Nat)
    (xs : List UInt8) : Except String (List (Nat × String)) := do
  let (count, xs1) ← decodeU32L xs
  let (exps, xs2) ←
    decodeExportEntriesL numFuncs numTables numMems numGlobals count.toNat xs1 .empty []
  ensureEmptyL "export section" xs2
  .ok exps

/-- Parse Element section (id 9): only `0` element segments allowed in normalizer mode. -/
def decodeElemSectionEmptyL (xs : List UInt8) : Except String Unit := do
  let (count, xs1) ← decodeU32L xs
  if count != 0 then .error "non-empty element section unsupported"
  else ensureEmptyL "element section" xs1

/-- Parse `i32.const` constant expression terminated by `0x0B`. -/
def decodeConstI32ExprL : List UInt8 → Except String (BitVec 32 × List UInt8)
  | op :: xs1 =>
    if op != 0x41 then .error "expected i32.const (0x41) in offset expr"
    else do
      let (val, xs2) ← decodeS32L xs1
      match xs2 with
      | endB :: xs3 =>
        if endB != 0x0B then .error "expected 0x0B end in offset expr"
        else .ok (val, xs3)
      | [] => .error "offset expr: unexpected EOF"
  | [] => .error "offset expr: unexpected EOF"

/-- Structurally recursive loop decoding `rem` active memory-0 data segments. -/
def decodeDataEntriesL :
    Nat → List UInt8 → List WDataSeg → Except String (List WDataSeg × List UInt8)
  | 0, xs, acc => .ok (acc.reverse, xs)
  | rem + 1, xs, acc => do
    let (mode, xs1) ← decodeU32NatL xs
    let xsAfterMem ←
      if mode == 0 then .ok xs1
      else if mode == 2 then do
        let (memIdx, xs2) ← decodeU32NatL xs1
        if memIdx != 0 then .error "unsupported non-zero memory index in data segment"
        else .ok xs2
      else .error "unsupported data segment mode"
    let (off, xs3) ← decodeConstI32ExprL xsAfterMem
    let (len, xs4) ← decodeU32NatL xs3
    let (payload, xs5) ← takeDrop len [] xs4
    decodeDataEntriesL rem xs5 (⟨off, ⟨payload.toArray⟩⟩ :: acc)

/-- Parse Data section (id 11): active memory-0 segments with `i32.const` offsets. -/
def decodeDataSectionL (xs : List UInt8) : Except String (List WDataSeg) := do
  let (count, xs1) ← decodeU32L xs
  let (segs, xs2) ← decodeDataEntriesL count.toNat xs1 []
  ensureEmptyL "data section" xs2
  .ok segs

/-- Parse DataCount section (id 12): returns declared segment count. -/
def decodeDataCountSectionL (xs : List UInt8) : Except String Nat := do
  let (count, xs1) ← decodeU32L xs
  ensureEmptyL "datacount section" xs1
  .ok count.toNat

/-- Decode `rem` local declaration groups in a single function body, enforcing the `65536` cap. -/
def decodeLocalDeclsL :
    Nat → Nat → List UInt8 → List WValTy → Except String (List WValTy × List UInt8)
  | 0, _, xs, locs => .ok (locs, xs)
  | rem + 1, totalLocals, xs, locs => do
    let (locCnt, xs1) ← decodeU32L xs
    let (locTy, xs2) ← decodeValTyL xs1
    if totalLocals + locCnt.toNat > 65536 then .error "locals cap"
    else
      decodeLocalDeclsL rem (totalLocals + locCnt.toNat) xs2
        (locs ++ List.replicate locCnt.toNat locTy)

/-- Parameterized `O(n)` single-function body decoder on `List UInt8`. -/
def decodeFuncBodyLG {ι : Type} (ops : WInstrOps ι) (bodyLen : Nat) (xs : List UInt8) :
    Except String (List WValTy × List ι) := do
  let (localDeclsCount, xs1) ← decodeU32L xs
  if localDeclsCount.toNat > 65536 then .error "local decls cap"
  else
    let (locals, xs2) ← decodeLocalDeclsL localDeclsCount.toNat 0 xs1 []
    let (body, endedElse, xs3) ← decodeInstrSeqLG ops (bodyLen + 1) false xs2
    if endedElse then .error "unexpected else"
    else
      ensureEmptyL "function code body" xs3
      .ok (locals, body)

/-- `O(n)` core `WInstr` single-function body decoder on `List UInt8`. -/
def decodeFuncBodyL (bodyLen : Nat) (xs : List UInt8) :
    Except String (List WValTy × List WInstr) :=
  decodeFuncBodyLG coreInstrOps bodyLen xs

/-- Build secondary export forwarding stubs for function `i` with extra export names `rest`. -/
def mkExportAliasesG {ι φ : Type} (ops : WInstrOps ι)
    (mkFn : Sym → Nat → List WValTy → List ι → Bool → φ)
    (i tIdx : Nat) (types : List WFuncTy) (rest : List String) : List φ :=
  let paramsLen := match types[tIdx]? with | some ft => ft.params.length | none => 0
  let fwdBody := (List.range paramsLen).map (fun p => ops.ofLeaf (.local_get p)) ++
    [ops.ofLeaf (.call i)]
  rest.map fun aliasName => mkFn aliasName tIdx [] fwdBody true

/-- Structurally recursive loop decoding `rem` code entries starting at function index `i`. -/
def decodeCodeEntriesLG {ι φ : Type} (ops : WInstrOps ι)
    (mkFn : Sym → Nat → List WValTy → List ι → Bool → φ)
    (types : List WFuncTy) (typeIndices : List Nat) (fnExports : List (Nat × String)) :
    Nat → Nat → List UInt8 → StrSet → List φ → List φ →
    Except String (List φ × List UInt8)
  | 0, _, xs, _, funcsRev, aliasesRev => .ok (funcsRev.reverse ++ aliasesRev.reverse, xs)
  | rem + 1, i, xs, usedNames, funcsRev, aliasesRev => do
    let (bodySize, xs1) ← decodeU32L xs
    let (bodyBytes, xs2) ← takeDrop bodySize.toNat [] xs1
    let (locals, body) ← decodeFuncBodyLG ops bodySize.toNat bodyBytes
    let tIdx := typeIndices[i]?.getD 0
    let exps := (fnExports.filter (·.1 == i)).map (·.2)
    let (fnName, isExp, usedNames', aliasesRev') := match exps with
      | [] =>
        let nm := pickFreshFnNameStrSet usedNames ("wasm_fn_" ++ natToDecStr i)
        (nm, false, usedNames.insert nm, aliasesRev)
      | prim :: rest =>
        let newAliases := mkExportAliasesG ops mkFn i tIdx types rest
        (prim, true, usedNames, newAliases.reverse ++ aliasesRev)
    decodeCodeEntriesLG ops mkFn types typeIndices fnExports rem (i + 1) xs2 usedNames'
      (mkFn fnName tIdx locals body isExp :: funcsRev) aliasesRev'

/-- Parse Code section (id 10): local declarations, instruction trees, collision-free internal
names, and forwarding stubs for secondary export aliases. -/
def decodeCodeSectionLG {ι φ : Type} (ops : WInstrOps ι)
    (mkFn : Sym → Nat → List WValTy → List ι → Bool → φ)
    (fnCount : Nat) (types : List WFuncTy) (typeIndices : List Nat)
    (fnExports : List (Nat × String)) (xs : List UInt8) : Except String (List φ) := do
  let (count, xs1) ← decodeU32L xs
  if count.toNat != fnCount then .error "function section count != code section count"
  else
    let usedNames : StrSet := fnExports.foldl (fun s (_, nm) => s.insert nm) .empty
    let (funcs, xs2) ←
      decodeCodeEntriesLG ops mkFn types typeIndices fnExports fnCount 0 xs1 usedNames [] []
    ensureEmptyL "code section" xs2
    .ok funcs

/-! ## Unified Top-Level Binary Section Loop -/

/-- WebAssembly binary section order rank (`1..9`, `12` DataCount, `10` Code, `11` Data). -/
def wasmSectionRank (secId : UInt8) : Except String Nat :=
  if 1 ≤ secId && secId ≤ 9 then .ok secId.toNat
  else if secId == 12 then .ok 10
  else if secId == 10 then .ok 11
  else if secId == 11 then .ok 12
  else .error "unknown section id"

/-- Unified accumulator for `decodeSectionsLoopLG` over function AST type `φ`. -/
structure SecAcc (φ : Type) where
  lastRank : Nat := 0
  types : List WFuncTy := []
  typeIndices : List Nat := []
  numTables : Nat := 0
  memory : Option WMemSpec := none
  globals : List WGlobalDecl := []
  fnExports : List (Nat × String) := []
  funcs : List φ := []
  dataSegs : List WDataSeg := []
  dataCount? : Option Nat := none
  seenCode : Bool := false

/-- Structurally recursive section-decoding loop shared by core `decodeWasmBytes`
(`allowExt = false`) and normalizing `decodeRawWasmBytes` (`allowExt = true`). -/
def decodeSectionsLoopLG {ι φ : Type} (allowExt : Bool) (ops : WInstrOps ι)
    (mkFn : Sym → Nat → List WValTy → List ι → Bool → φ) :
    Nat → List UInt8 → SecAcc φ → Except String (SecAcc φ)
  | _, [], acc =>
    if !acc.typeIndices.isEmpty && !acc.seenCode then
      .error "function section present without corresponding code section"
    else match acc.dataCount? with
      | some dc =>
        if dc != acc.dataSegs.length then .error "datacount mismatch"
        else .ok acc
      | none => .ok acc
  | 0, _ :: _, _ => .error "section loop fuel exhausted"
  | fuel + 1, secId :: xs1, acc => do
    let (secLen, xs2) ← decodeU32L xs1
    let (secBytes, xsNext) ← takeDrop secLen.toNat [] xs2
    if secId == 0 then
      decodeSectionsLoopLG allowExt ops mkFn fuel xsNext acc
    else
      let rank ← wasmSectionRank secId
      if rank ≤ acc.lastRank then .error "section out of order or duplicated"
      else
        let acc1 := { acc with lastRank := rank }
        let acc2 ←
          if secId == 1 then
            (decodeTypeSectionL secBytes).map fun ts => { acc1 with types := ts }
          else if secId == 2 then
            if allowExt then (decodeImportSectionEmptyL secBytes).map fun _ => acc1
            else .error "import section unsupported in verified sandbox"
          else if secId == 3 then
            (decodeFuncSectionL secBytes).map fun tis => { acc1 with typeIndices := tis }
          else if secId == 4 then
            if allowExt then
              (decodeTableSectionUnusedL secBytes).map fun nt => { acc1 with numTables := nt }
            else .error "table section unsupported in verified sandbox"
          else if secId == 5 then
            (decodeMemorySectionL secBytes).map fun mem => { acc1 with memory := mem }
          else if secId == 6 then
            (decodeGlobalSectionL secBytes).map fun gs => { acc1 with globals := gs }
          else if secId == 7 then
            let numMems := if acc1.memory.isSome then 1 else 0
            (decodeExportSectionL acc1.typeIndices.length acc1.numTables numMems
              acc1.globals.length secBytes).map fun exps => { acc1 with fnExports := exps }
          else if secId == 9 then
            if allowExt then (decodeElemSectionEmptyL secBytes).map fun _ => acc1
            else .error "element section unsupported in verified sandbox"
          else if secId == 12 then
            (decodeDataCountSectionL secBytes).map fun dc => { acc1 with dataCount? := some dc }
          else if secId == 10 then
            (decodeCodeSectionLG ops mkFn acc1.typeIndices.length acc1.types acc1.typeIndices
              acc1.fnExports secBytes).map fun fs => { acc1 with funcs := fs, seenCode := true }
          else if secId == 11 then
            (decodeDataSectionL secBytes).map fun ds => { acc1 with dataSegs := ds }
          else .error "section unsupported in verified sandbox"
        decodeSectionsLoopLG allowExt ops mkFn fuel xsNext acc2

/-- Construct a core `WFunc` ignoring the export flag. -/
def mkCoreWFunc (nm : Sym) (ti : Nat) (locs : List WValTy) (bd : List WInstr) (_ : Bool) :
    WFunc :=
  ⟨nm, ti, locs, bd⟩

/-- Total WebAssembly binary format decoder `decodeWasmBytes : ByteArray → Except String WModule`.
Rejects invalid headers, unknown/unsupported sections, out-of-order sections, overlong integers,
and malformed instruction trees with clean error messages. -/
def decodeWasmBytes (bs : ByteArray) : Except String WModule := do
  let body ← peelWasmHeaderL bs.data.toList
  let st ← decodeSectionsLoopLG false coreInstrOps mkCoreWFunc bs.size body {}
  .ok { types := st.types, funcs := st.funcs, memory := st.memory,
        globals := st.globals, dataSegs := st.dataSegs }

/-- Every module produced by the core decoder uses zero auxiliary runtime bytes. -/
theorem decodeWasmBytes_auxBytes {bs : ByteArray} {m : WModule}
    (h : decodeWasmBytes bs = .ok m) : m.auxBytes = 0 := by
  dsimp only [decodeWasmBytes, Bind.bind, Except.bind] at h
  cases hp : peelWasmHeaderL bs.data.toList <;> simp only [hp] at h
  · cases h
  · rename_i body
    cases hs : decodeSectionsLoopLG false coreInstrOps mkCoreWFunc bs.size body {} <;>
      simp only [hs, Except.ok.injEq] at h
    · cases h
    · subst h; rfl

end LeanQbe.T.Wasm
