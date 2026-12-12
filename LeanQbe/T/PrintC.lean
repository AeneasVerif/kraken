module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.PrintCKit
public import LeanQbe.T.PrintUtil

/-!
# Untrusted C99 & Header Printer for `LeanQbe.T` (`PrintC`)

Renders PHOAS `LeanQbe.T` functions and modules into:
1. Standalone pure C99 translation units (`ppFn`, `ppModule`, `ppTModule`) linked against
   `tqbe_rt.h` using the native C99 ABI (no artificial `Mem&` argument) and strictly wrapping-safe
   unsigned / `memcpy` arithmetic so generated C99 has zero UB under
   `-fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all`
   without `-fwrapv`.
2. Clean, self-contained C99/C++20 `extern "C"` header files (`ppHeader`, `ppTHeader`) depending
   only on `<stdbool.h>`, `<stddef.h>`, and `<stdint.h>`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.PrintC

open LeanQbe.T

export LeanQbe.T.PrintCKit (
  SV SL
  Block Block.mk Block.id Block.label Block.body Block.outJumps
  EmitState EmitState.mk EmitState.nv EmitState.nl EmitState.ns EmitState.nsa
    EmitState.decls EmitState.blocks EmitState.curJumps EmitState.usedTys EmitState.usedRets
  EmitM SymMap allDigits escapeCString ppFmtChar natToHex ppTupVars
  noteTy noteRet freshScratch freshLabel freshStackBuf wrapDo
  recordJump laneFieldPath? reachableBlockIds allocEntryParams
)

/-- ISO C99 / C11 / C++20 keywords, reserved runtime identifiers, and standard C macros. -/
def cKeywords : List String :=
  PrintCKit.commonKeywords ++
  [ "restrict", "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic"
  , "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local", "memcpy", "memset"
  , "sqrt", "sqrtf", "fma", "fmaf", "uint8_t", "uint16_t", "uint32_t", "uint64_t"
  , "int8_t", "int16_t", "int32_t", "int64_t", "size_t", "uintptr_t", "intptr_t"
  ]

/-- Return `true` when `s` matches an emitter-reserved local identifier. -/
def isLocalPattern (s : String) : Bool :=
  PrintCKit.isLocalPatternWith true s

/-- Deterministically mangle a QBE symbol into a safe C99/C++20 identifier base. -/
def baseMangle (s : Sym) : String :=
  PrintCKit.baseMangleWith cKeywords true true s

/-- Build an injective `Sym → String` map from `(sym, prefix)` pairs, rejecting duplicates. -/
def buildSymMapPrefixed (entries : List (Sym × String)) (defaultPfx : String := "") :
    Except String SymMap :=
  PrintCKit.buildSymMapPrefixedWith baseMangle entries defaultPfx

/-- Build an injective `Sym → String` map, rejecting exact duplicate symbols. -/
def buildSymMapNames (syms : List Sym) : Except String SymMap :=
  PrintCKit.buildSymMapNamesWith baseMangle syms

/-- Build an injective `Sym → String` map across a list of `Fn`s. -/
def buildSymMap (fns : List Fn) : Except String SymMap :=
  PrintCKit.buildSymMapWith baseMangle fns

/-- Prefix-free injective identifier encoding of `LeanQbe.T.Ty`. -/
def ppTyEnc : Ty → String
  | .bool => "b"
  | .bits n => s!"u{n}"
  | .float f => s!"f{ppFmtChar f}"
  | .pair a b => s!"P{ppTyEnc a}_{ppTyEnc b}Q"

/-- Render a `LeanQbe.T.Ty` to its C99 ABI / runtime type name. -/
def ppTy : Ty → String
  | .bool => "bool"
  | .bits n =>
    if n == 0 then "tqbe_bits_0_t"
    else if n <= 8 then "uint8_t"
    else if n <= 16 then "uint16_t"
    else if n <= 32 then "uint32_t"
    else if n <= 64 then "uint64_t"
    else s!"tqbe_bits_{n}_t"
  | .float .h => "tqbe_f16_t"
  | .float .s => "float"
  | .float .d => "double"
  | .float .q => "tqbe_f128_t"
  | .pair a b => s!"tqbe_pair_{ppTyEnc a}_{ppTyEnc b}_t"

/-- Render a return type list to a C99 function return type. -/
def ppRetTy : List Ty → String
  | [] => "void"
  | [t] => ppTy t
  | ts => "tqbe_ret_" ++ String.intercalate "_" (ts.map ppTyEnc) ++ "_t"

/-- Brace-exact C99 zero initializer for any `Ty` (clean under `-Wmissing-braces`). -/
def ppZeroInit : Ty → String
  | .bool => "false"
  | .bits n =>
    if n == 0 then "{0}"
    else if n <= 64 then "0"
    else "{{0}}"
  | .float .h => "{0}"
  | .float .s => "0.0f"
  | .float .d => "0.0"
  | .float .q => "{{0}}"
  | .pair a b => "{" ++ ppZeroInit a ++ ", " ++ ppZeroInit b ++ "}"

/-- Brace-exact C99 zero initializer for a return list `ts`. -/
def ppRetZeroInit : List Ty → String
  | [] => ""
  | [t] => ppZeroInit t
  | ts => "{" ++ String.intercalate ", " (ts.map ppZeroInit) ++ "}"

/-- Wrap a C99 type definition in `#ifndef TQBE_TYPE_<name>` header guards. -/
def guardWrap (name decl : String) : String :=
  s!"#ifndef TQBE_TYPE_{name}\n#define TQBE_TYPE_{name}\n{decl}#endif\n"

/-- Recursively append needed typedefs for `t` in topological order (`emitRtPrims` controls
whether built-in runtime structs `tqbe_bits_0_t`, `tqbe_f16_t`, `tqbe_f128_t` are emitted). -/
def collectTyDecls (emitRtPrims : Bool) (t : Ty)
    (acc : Array String × List String) : Array String × List String :=
  let pushUnique (name decl : String) (st : Array String × List String) :=
    if st.2.contains name then st else (st.1.push (guardWrap name decl), name :: st.2)
  match t with
  | .bool => acc
  | .bits n =>
    if n == 0 then
      if !emitRtPrims then acc
      else pushUnique "tqbe_bits_0_t"
        "typedef struct tqbe_bits_0_t {\n  uint8_t _dummy;\n} tqbe_bits_0_t;\n" acc
    else if n <= 64 then acc
    else
      let nw := (n + 63) / 64
      let name := ppTy (.bits n)
      pushUnique name s!"typedef struct {name} \{\n  uint64_t data[{nw}];\n} {name};\n" acc
  | .float .h =>
    if !emitRtPrims then acc
    else pushUnique "tqbe_f16_t"
      "typedef struct tqbe_f16_t {\n  uint16_t raw;\n} tqbe_f16_t;\n" acc
  | .float .q =>
    if !emitRtPrims then acc
    else pushUnique "tqbe_f128_t"
      "typedef struct tqbe_f128_t {\n  uint64_t data[2];\n} tqbe_f128_t;\n" acc
  | .float _ => acc
  | .pair a b =>
    let st1 := collectTyDecls emitRtPrims a acc
    let st2 := collectTyDecls emitRtPrims b st1
    let name := ppTy (.pair a b)
    let decl :=
      s!"typedef struct {name} \{\n  {ppTy a} first;\n  {ppTy b} second;\n} {name};\n"
    pushUnique name decl st2

/-- Collect struct typedefs needed for multi-return signatures (`len >= 2`) and types. -/
def emitTypeDecls (emitRtPrims : Bool) (tys : List Ty) (rets : List (List Ty)) : String :=
  let st0 : Array String × List String := (#[], [])
  let st1 := tys.foldl (fun s t => collectTyDecls emitRtPrims t s) st0
  let st2 := rets.foldl (fun s ts =>
    if ts.length < 2 then s
    else
      let s' := ts.foldl (fun acc t => collectTyDecls emitRtPrims t acc) s
      let name := ppRetTy ts
      if s'.2.contains name then s'
      else
        let fields := ts.zipIdx.map fun (t, i) => s!"  {ppTy t} _{i};"
        let decl := s!"typedef struct {name} \{\n"
          ++ String.intercalate "\n" fields ++ s!"\n} {name};\n"
        (s'.1.push (guardWrap name decl), name :: s'.2)
  ) st1
  if st2.1.isEmpty then "" else String.intercalate "\n" st2.1.toList ++ "\n"

/-- Render a `w`-bit unsigned natural as a C99 scalar literal or compound literal. -/
def ppBitsNat (w n : Nat) : String :=
  if w == 0 then "(tqbe_bits_0_t){0}"
  else if w <= 64 then s!"(({ppTy (.bits w)})0x{natToHex n}ULL)"
  else
    let words := String.intercalate ", " (PrintCKit.bitsLimbsHex w n)
    s!"({ppTy (.bits w)})\{\{{words}}}"

/-- Render a `LeanQbe.T.Val t` constant as a C99 expression. -/
def ppVal : (t : Ty) → Val t → String
  | .bool, b => if b then "true" else "false"
  | .bits n, v => ppBitsNat n v.toNat
  | .float .h, v => s!"tqbe_u16_to_f16((uint16_t)0x{natToHex v.toNat}U)"
  | .float .s, v => s!"tqbe_u32_to_f32(0x{natToHex v.toNat}U)"
  | .float .d, v => s!"tqbe_u64_to_f64(0x{natToHex v.toNat}ULL)"
  | .float .q, v =>
    let words := String.intercalate ", " (PrintCKit.bitsLimbsHex 128 v.toNat)
    s!"(tqbe_f128_t)\{\{{words}}}"
  | .pair a b, (va, vb) => s!"({ppTy (.pair a b)})\{{ppVal a va}, {ppVal b vb}}"

/-- Render an `Arg SV t` operand. -/
def ppArg {t : Ty} (a : Arg SV t) : String :=
  PrintCKit.ppArgWith ppVal a

/-- Flatten a `Tup (Arg SV) ts` into rendered C99 expressions. -/
def ppArgsList {ts : List Ty} (as : Tup (Arg SV) ts) : List String :=
  PrintCKit.ppArgsListWith ppVal as

def declCVar (t : Ty) (name : String) : String :=
  s!"  TQBE_C_UNUSED {ppTy t} {name} = {ppZeroInit t};"

/-- Allocate a fresh function-scoped local variable `v<idx>`. -/
def freshVar (t : Ty) (pfx : String := "v") : EmitM String :=
  PrintCKit.freshVarWith true declCVar t pfx

/-- Allocate fresh local variables for a tuple of output types. -/
def freshTup (ts : List Ty) : EmitM (Tup SV ts) :=
  PrintCKit.freshTupWith (fun t => freshVar t) ts

/-- Allocate labels and hoisted block parameters for a block group signature `sig`. -/
def allocLabels (sig : List (List Ty)) : EmitM (Tup SL sig) :=
  PrintCKit.allocLabelsWith true declCVar sig

/-- Render `CmpOp` to its `TQBE_CMP_*` enum constant. -/
def ppCmpEnum (op : CmpOp) : String :=
  "TQBE_CMP_" ++ (PrintUtil.cmpOpName op).toUpper

/-- Render `FCmpOp` to its `TQBE_FCMP_*` enum constant. -/
def ppFCmpEnum (op : FCmpOp) : String :=
  "TQBE_FCMP_" ++ (PrintCKit.ppFCmpName op).toUpper

/-- True iff `bswap` is valid on `t` (byte-multiple bit vectors and pairs thereof). -/
def bswapOk : Ty → Bool
  | .bool => false
  | .bits n => n % 8 == 0
  | .float _ => false
  | .pair a b => bswapOk a && bswapOk b

/-- Bind `expr` to a fresh block-local variable of type `t` and return `(initDecl, varName)`. -/
def bindLocal (t : Ty) (expr : String) (pfx : String := "_a") : EmitM (String × String) := do
  noteTy t
  let v ← freshScratch pfx
  pure (s!"{ppTy t} {v} = {expr};", v)

def isWideLeaf : Ty → Bool
  | .bits n => n > 64
  | .float .q => true
  | _ => false

def leafToU64 (t : Ty) (e : String) : String :=
  match t with
  | .bool => s!"(({e}) ? 1ULL : 0ULL)"
  | .bits _ => s!"(uint64_t)({e})"
  | .float .h => s!"(uint64_t)({e}).raw"
  | .float .s => s!"(uint64_t)tqbe_f32_to_u32({e})"
  | .float .d => s!"tqbe_f64_to_u64({e})"
  | .float .q | .pair _ _ => "0ULL"

def u64ToLeaf (t : Ty) (e : String) : String :=
  match t with
  | .bool => s!"(({e}) != 0ULL)"
  | .bits _ => s!"({ppTy t}){e}"
  | .float .h => s!"tqbe_u16_to_f16((uint16_t){e})"
  | .float .s => s!"tqbe_u32_to_f32((uint32_t){e})"
  | .float .d => s!"tqbe_u64_to_f64({e})"
  | .float .q | .pair _ _ => ppZeroInit t

/-- Emit recursive leaf-wise pack statements from `expr : t` into packed `uint64_t` buffer `pk`. -/
def emitPackAux (pk : String) (off : Nat) (t : Ty) (expr : String) : EmitM String := do
  noteTy t
  match t with
  | .pair a b =>
    let (d, v) ← bindLocal (.pair a b) expr "_pkp"
    let s1 ← emitPackAux pk off a s!"{v}.first"
    let s2 ← emitPackAux pk (off + a.size) b s!"{v}.second"
    pure s!"{d} {s1} {s2}"
  | .bits 0 => pure s!"(void)({expr});"
  | _ =>
    if isWideLeaf t then
      let (d, v) ← bindLocal t expr "_pkv"
      pure s!"{d} tqbe_pk_insert_bv({pk}, {off}U, {t.size}U, {v}.data);"
    else
      pure s!"tqbe_pk_insert_u64({pk}, {off}U, {t.size}U, {leafToU64 t expr});"

/-- Emit recursive leaf-wise unpack statements from packed `uint64_t` buffer `pk` into `lval`. -/
def emitUnpackAux (pk : String) (off : Nat) (t : Ty) (lval : String) : EmitM String := do
  noteTy t
  match t with
  | .pair a b =>
    let s1 ← emitUnpackAux pk off a s!"{lval}.first"
    let s2 ← emitUnpackAux pk (off + a.size) b s!"{lval}.second"
    pure s!"{s1} {s2}"
  | .bits 0 => pure s!"{lval} = (tqbe_bits_0_t)\{0};"
  | _ =>
    if isWideLeaf t then
      pure s!"tqbe_pk_extract_bv({lval}.data, {t.size}U, {pk}, {off}U);"
    else
      pure s!"{lval} = {u64ToLeaf t s!"tqbe_pk_extract_u64({pk}, {off}U, {t.size}U)"};"

def emitPairwise (t : Ty) (dst : String) (args : List (Ty × String))
    (leaf : Ty → String → List String → EmitM String) : EmitM String := do
  noteTy t
  match t with
  | .pair x y =>
    let bound ← args.zipIdx.mapM fun ((at_, a), i) => bindLocal at_ a s!"_p{i}"
    let decls := String.intercalate " " (bound.map (·.1))
    let splitArgs (isFirst : Bool) :=
      (args.map (·.1)).zip (bound.map (·.2)) |>.map fun (at_, v) =>
        let sub := match at_ with
          | .pair a b => if isFirst then a else b
          | u => u
        (sub, s!"{v}" ++ if isFirst then ".first" else ".second")
    let s1 ← emitPairwise x s!"{dst}.first" (splitArgs true) leaf
    let s2 ← emitPairwise y s!"{dst}.second" (splitArgs false) leaf
    pure s!"{decls} {s1} {s2}"
  | _ => leaf t dst (args.map (·.2))

def emitBitLeaf (kind : String) (extraTail : List String)
    (u : Ty) (dst : String) (args : List String) : EmitM String := do
  if isWideLeaf u then
    let bound ← args.zipIdx.mapM fun (a, i) => bindLocal u a s!"_b{i}"
    let decls := String.intercalate " " (bound.map (·.1))
    let vas := bound.map fun (_, v) => s!"{v}.data"
    let callArgs := String.intercalate ", " (vas ++ extraTail ++ [s!"{u.size}U"])
    pure s!"{decls} tqbe_bv_{kind}({dst}.data, {callArgs});"
  else
    let callArgs := String.intercalate ", " (s!"{u.size}U" :: args.map (leafToU64 u) ++ extraTail)
    pure s!"{dst} = {u64ToLeaf u s!"tqbe_u_{kind}({callArgs})"};"

def emitUnaryBitOp (kind : String) (t : Ty) (dst a : String) : EmitM String :=
  emitPairwise t dst [(t, a)] fun u d xs =>
    let x := xs.headD ""
    match u with
    | .bool => match kind with
      | "neg" | "bswap" => pure s!"{d} = {x};"
      | "not" => pure s!"{d} = !({x});"
      | _ => pure "TQBE_C_UB(\"unary op bool\");"
    | .bits 0 => pure s!"(void)({x}); {d} = (tqbe_bits_0_t)\{0};"
    | .float _ =>
      if kind != "not" && kind != "neg" && kind != "bswap" then
        pure s!"(void)({x}); TQBE_C_UB(\"unary int op on float\");"
      else emitBitLeaf kind [] u d [x]
    | _ => emitBitLeaf kind [] u d [x]

/-- Emit recursive unary integer/bitwise operation assignment `dst = op(a)`. -/
def emitUnIntOp (kind : String) (t : Ty) (dst a : String) : EmitM String :=
  if kind == "bswap" then do
    noteTy t
    match t with
    | .bool => pure "TQBE_C_UB(\"unary op bool\");"
    | .float _ => pure s!"(void)({a}); TQBE_C_UB(\"unary int op on float\");"
    | _ => emitUnaryBitOp kind t dst a
  else emitUnaryBitOp kind t dst a

/-- Emit recursive binary integer/bitwise/shift operation assignment `dst = op(a, b)`. -/
def emitBinIntOp (kind : String) (_allowFloat : Bool) (t : Ty) (dst a b : String) :
    EmitM String :=
  emitPairwise t dst [(t, a), (t, b)] fun u d xs =>
    match u, xs with
    | .bool, [x, y] =>
      let expr := match kind with
        | "add" | "sub" | "xor" => s!"(({x}) != ({y}))"
        | "mul" | "and" => s!"(({x}) && ({y}))"
        | "or" => s!"(({x}) || ({y}))"
        | "shl" | "lshr" | "ashr" | "rotl" | "rotr" => s!"((void)({y}), ({x}))"
        | _ => "false"
      pure s!"{d} = {expr};"
    | .bits 0, [x, y] => pure s!"(void)({x}); (void)({y}); {d} = (tqbe_bits_0_t)\{0};"
    | _, [x, y] => emitBitLeaf kind [] u d [x, y]
    | _, _ => pure ""

/-- Emit recursive `ternlog` assignment `dst = ternlog(a, b, c, imm)`. -/
def emitTernlog (t : Ty) (imm : Nat) (dst a b c : String) : EmitM String :=
  emitPairwise t dst [(t, a), (t, b), (t, c)] fun u d xs =>
    match u, xs with
    | .bool, [x, y, z] => do
      let (dx, vx) ← bindLocal u x "_ta"
      let (dy, vy) ← bindLocal u y "_tb"
      let (dz, vz) ← bindLocal u z "_tc"
      let idx := s!"(({vx} ? 4U : 0U) | ({vy} ? 2U : 0U) | ({vz} ? 1U : 0U))"
      pure s!"{dx} {dy} {dz} {d} = ((({imm}U >> {idx}) & 1U) != 0U);"
    | .bits 0, [x, y, z] =>
      pure s!"(void)({x}); (void)({y}); (void)({z}); {d} = (tqbe_bits_0_t)\{0};"
    | _, [x, y, z] => emitBitLeaf "ternlog" [s!"{imm}U"] u d [x, y, z]
    | _, _ => pure ""

/-- Emit recursive `cmp` assignment `dst = cmp(op, a, b)`. -/
def emitCmpOp (op : CmpOp) (t : Ty) (dst a b : String) : EmitM String :=
  let opE := ppCmpEnum op
  emitPairwise t dst [(t, a), (t, b)] fun u d xs =>
    match u, xs with
    | .bool, [x, y] => pure s!"{d} = tqbe_bool_cmp({opE}, {x}, {y});"
    | .bits 0, [x, y] => pure s!"(void)({x}); (void)({y}); {d} = tqbe_u_cmp({opE}, 0U, 0ULL, 0ULL);"
    | _, [x, y] =>
      if isWideLeaf u then do
        let (dx, vx) ← bindLocal u x "_ca"
        let (dy, vy) ← bindLocal u y "_cb"
        pure s!"{dx} {dy} {d} = tqbe_bv_cmp({opE}, {u.size}U, {vx}.data, {vy}.data);"
      else pure s!"{d} = tqbe_u_cmp({opE}, {u.size}U, {leafToU64 u x}, {leafToU64 u y});"
    | _, _ => pure ""

/-- Emit recursive `blend` assignment `dst = blend(mask, a, b)`. -/
def emitBlendOp (t : Ty) (dst m a b : String) : EmitM String :=
  emitPairwise t dst [(Ty.mask t, m), (t, a), (t, b)] fun _ d xs =>
    match xs with
    | [vm, va, vb] => pure s!"{d} = ({vm}) ? ({va}) : ({vb});"
    | _ => pure ""

/-- Emit recursive `bswap` assignment `dst = bswap(a)`. -/
def emitBswapOp (t : Ty) (dst a : String) : EmitM String :=
  emitUnaryBitOp "bswap" t dst a

/-- Emit recursive floating-point unary/binary/ternary/cmp operation. -/
def emitFloatOp (kind : String) (fcmpOp? : Option FCmpOp) (t : Ty) (dst : String)
    (args : List String) : EmitM String :=
  if args.isEmpty || args.length > 3 then do
    noteTy t
    pure "TQBE_C_UB(\"bad float arity\");"
  else
    emitPairwise t dst (args.map (t, ·)) fun u d xs =>
      match u with
      | .float f =>
        let fc := ppFmtChar f
        match xs, fcmpOp? with
        | [a, b], some op => pure s!"{d} = tqbe_fcmp_{fc}({ppFCmpEnum op}, {a}, {b});"
        | _, none => pure s!"{d} = tqbe_{kind}_{fc}({String.intercalate ", " xs});"
        | _, _ => pure "TQBE_C_UB(\"bad float arity\");"
      | .bool | .bits _ =>
        match xs, fcmpOp? with
        | _, some _ =>
          let voids := String.intercalate " " (xs.map fun x => s!"(void)({x});")
          pure s!"{voids} {d} = false;"
        | a :: rest, none =>
          let voids := String.intercalate " " (rest.map fun x => s!"(void)({x});")
          let sep := if voids.isEmpty then "" else s!" {voids}"
          pure s!"{d} = {a};{sep}"
        | [], _ => pure "TQBE_C_UB(\"bad float arity\");"
      | .pair _ _ => pure ""

/-- Emit `zext`, `sext`, or `trunc` between `.bits m` and `.bits n`. -/
def emitWidthConv (kind : String) (m n : Nat) (dst a : String) : EmitM String := do
  noteTy (.bits m)
  noteTy (.bits n)
  if n == 0 then pure s!"  (void)({a}); {dst} = (tqbe_bits_0_t)\{0};\n"
  else if m == 0 then pure s!"  (void)({a}); {dst} = {ppZeroInit (.bits n)};\n"
  else if m <= 64 && n <= 64 then
    pure s!"  {dst} = ({ppTy (.bits n)})tqbe_u_{kind}({m}U, {n}U, (uint64_t)({a}));\n"
  else if m <= 64 && n > 64 then
    let s ← freshScratch "_wc"
    let decl := s!"uint64_t {s}[1] = \{(uint64_t)({a})};"
    pure (wrapDo s!"{decl} tqbe_bv_{kind}({dst}.data, {n}U, {s}, {m}U);")
  else if m > 64 && n <= 64 then
    let (da, va) ← bindLocal (.bits m) a "_wc"
    let nw := (n + 63) / 64
    let buf ← freshScratch "_wd"
    let stmt :=
      s!"{da} uint64_t {buf}[{nw}] = \{0}; tqbe_bv_{kind}({buf}, {n}U, {va}.data, {m}U); "
      ++ s!"{dst} = ({ppTy (.bits n)}){buf}[0];"
    pure (wrapDo stmt)
  else
    let (da, va) ← bindLocal (.bits m) a "_wc"
    pure (wrapDo s!"{da} tqbe_bv_{kind}({dst}.data, {n}U, {va}.data, {m}U);")

/-- Emit bitcount/rbit/rot/fsh ops (`clz`, `cls`, `ctz`, `rbit`, `popcnt`). -/
def emitBitsUnary (kind : String) (n : Nat) (dst a : String) : EmitM String := do
  noteTy (.bits n)
  if n == 0 then pure s!"  (void)({a}); {dst} = (tqbe_bits_0_t)\{0};\n"
  else if n <= 64 then
    pure s!"  {dst} = ({ppTy (.bits n)})tqbe_u_{kind}({n}U, (uint64_t)({a}));\n"
  else
    let (da, va) ← bindLocal (.bits n) a "_bu"
    pure (wrapDo s!"{da} tqbe_bv_{kind}({dst}.data, {va}.data, {n}U);")

/-- Emit div/rem ops (`udiv`, `sdiv`, `urem`, `srem`, `udiv0`, `sdiv0`). -/
def emitBitsDiv (kind : String) (n : Nat) (dst a b : String) : EmitM String := do
  noteTy (.bits n)
  if n == 0 then
    if kind == "udiv0" || kind == "sdiv0" || kind == "urem0" || kind == "srem0" then
      pure s!"  (void)({a}); (void)({b}); {dst} = (tqbe_bits_0_t)\{0};\n"
    else
      pure s!"  (void)({a}); (void)({b}); TQBE_C_UB(\"{kind} bits<0>\");\n"
  else if n <= 64 then
    pure s!"  {dst} = ({ppTy (.bits n)})tqbe_u_{kind}({n}U, (uint64_t)({a}), (uint64_t)({b}));\n"
  else
    let (da, va) ← bindLocal (.bits n) a "_da"
    let (db, vb) ← bindLocal (.bits n) b "_db"
    pure (wrapDo s!"{da} {db} tqbe_bv_{kind}({dst}.data, {va}.data, {vb}.data, {n}U);")

/-- Emit multi-result `addc` / `subb` / `umulw` / `smulw`. -/
def emitCarryOrMulw (kind : String) (n : Nat) (v1 v2 a b : String) (c? : Option String) :
    EmitM String := do
  noteTy (.bits n)
  if n == 0 then
    let r2 := match c? with | some c => s!"({c})" | none => "(tqbe_bits_0_t){0}"
    pure s!"  (void)({a}); (void)({b}); {v1} = (tqbe_bits_0_t)\{0}; {v2} = {r2};\n"
  else if n <= 64 then
    match c? with
    | some c =>
      let cb ← freshScratch "_cb"
      let rd ← freshScratch "_cr"
      let stmt := s!"bool {cb} = false; uint64_t {rd} = tqbe_u_{kind}({n}U, (uint64_t)({a}), "
        ++ s!"(uint64_t)({b}), ({c}), &{cb}); {v1} = ({ppTy (.bits n)}){rd}; {v2} = {cb};"
      pure (wrapDo stmt)
    | none =>
      let hi ← freshScratch "_hi"
      let lo ← freshScratch "_lo"
      let stmt := s!"uint64_t {hi} = 0ULL; uint64_t {lo} = tqbe_u_{kind}({n}U, "
        ++ s!"(uint64_t)({a}), (uint64_t)({b}), &{hi}); "
        ++ s!"{v1} = ({ppTy (.bits n)}){lo}; {v2} = ({ppTy (.bits n)}){hi};"
      pure (wrapDo stmt)
  else
    let (da, va) ← bindLocal (.bits n) a "_ca"
    let (db, vb) ← bindLocal (.bits n) b "_cbv"
    match c? with
    | some c =>
      let cb ← freshScratch "_cb"
      let stmt := s!"{da} {db} bool {cb} = false; tqbe_bv_{kind}({v1}.data, &{cb}, "
        ++ s!"{va}.data, {vb}.data, ({c}), {n}U); {v2} = {cb};"
      pure (wrapDo stmt)
    | none =>
      pure (wrapDo s!"{da} {db} tqbe_bv_{kind}({v1}.data, {v2}.data, {va}.data, {vb}.data, {n}U);")

/-- Emit `shufd` / `shufb` / `alignr` / `blendw` using bit packing into `uint64_t[]`. -/
def emitSimdOp (kind : String) (t : Ty) (dst a : String) (b? : Option String)
    (imm? : Option Nat) : EmitM String := do
  noteTy t
  let n := t.size
  if n == 0 || n % 128 != 0 then
    let vb := match b? with | some b => s!" (void)({b});" | none => ""
    pure s!"  {dst} = {a};{vb}\n"
  else if b?.isNone && imm?.isNone then pure ""
  else
    let nw := (n + 63) / 64
    let pa ← freshScratch "_sa"
    let pd ← freshScratch "_sd"
    let pka ← emitPackAux pa 0 t a
    let upk ← emitUnpackAux pd 0 t dst
    let (pbDecl, pbPack, pbArg) ← match b? with
      | none => pure ("", "", [])
      | some b => do
        let pb ← freshScratch "_sb"
        let pkb ← emitPackAux pb 0 t b
        pure (s!" uint64_t {pb}[{nw}] = \{0};", s!" {pkb}", [pb])
    let immArg := match imm? with | none => [] | some imm => [s!"{imm}U"]
    let callArgs := String.intercalate ", " ([pd, pa] ++ pbArg ++ immArg ++ [s!"{n}U"])
    let decl := s!"uint64_t {pa}[{nw}] = \{0};{pbDecl} uint64_t {pd}[{nw}] = \{0};"
    pure (wrapDo s!"{decl} {pka}{pbPack} tqbe_bv_{kind}({callArgs}); {upk}")

/-- Emit `sha256rnds2` / `sha256msg1` / `sha256msg2` on `v4i32`. -/
def emitShaOp (fnName : String) (dst : String) (args : List String) : EmitM String := do
  noteTy v4i32
  let mut decls : List String := []
  let mut arrs : List String := []
  for a in args do
    let (dv, vp) ← bindLocal v4i32 a "_shv"
    let arr ← freshScratch "_sha"
    let d := s!"{dv} uint32_t {arr}[4] = \{"
      ++ s!"{vp}.first.first, {vp}.first.second, "
      ++ s!"{vp}.second.first, {vp}.second.second};"
    decls := decls ++ [d]
    arrs := arrs ++ [arr]
  let out ← freshScratch "_sho"
  let outDecl := s!"uint32_t {out}[4] = \{0};"
  let call := s!"{fnName}({out}, {String.intercalate ", " arrs});"
  let assign := s!"{dst}.first.first = {out}[0]; {dst}.first.second = {out}[1]; "
    ++ s!"{dst}.second.first = {out}[2]; {dst}.second.second = {out}[3];"
  pure (wrapDo (String.intercalate " " decls ++ s!" {outDecl} {call} {assign}"))

def cSimdCfg : PrintCKit.SimdCfg EmitM where
  note := noteTy
  bind := fun t expr pfx => bindLocal t expr pfx
  scratch := fun p => freshScratch p
  zeroExpr := fun t => s!"({ppTy t}){ppZeroInit t}"
  u32Type := "uint32_t"
  castIdx := id
  msbCond := fun n expr =>
    if n <= 64 then s!"(((uint64_t)({expr}) >> {n - 1}U) & 1ULL) != 0ULL"
    else
      let limb := (n - 1) / 64
      let bit := (n - 1) % 64
      s!"(({expr}.data[{limb}] >> {bit}U) & 1ULL) != 0ULL"
  isCpp := false

/-- Emit recursive `pcmpMask` assignment `dst = pcmpMask(op, a, b)`. -/
def emitPcmpMaskOp (op : CmpOp) (t : Ty) (dst a b : String) : EmitM String :=
  let opE := ppCmpEnum op
  emitPairwise t dst [(t, a), (t, b)] fun u d xs =>
    match u, xs with
    | .bool, [x, y] | .float _, [x, y] => pure s!"{d} = {x}; (void)({y});"
    | .bits 0, [x, y] => pure s!"(void)({x}); (void)({y}); {d} = (tqbe_bits_0_t)\{0};"
    | .bits n, [x, y] =>
      let ones := ppBitsNat n ((1 <<< n) - 1)
      if n <= 64 then
        pure <| s!"{d} = tqbe_u_cmp({opE}, {n}U, (uint64_t)({x}), (uint64_t)({y})) "
          ++ s!"? {ones} : ({ppTy u})0ULL;"
      else do
        let (dx, vx) ← bindLocal u x "_pma"
        let (dy, vy) ← bindLocal u y "_pmb"
        pure <| s!"{dx} {dy} {d} = tqbe_bv_cmp({opE}, {n}U, {vx}.data, {vy}.data) "
          ++ s!"? {ones} : ({ppTy u}){ppZeroInit u};"
    | _, _ => pure ""

/-- Emit `vmovemask` collecting MSBs of `≤ 64` `.bits` leaves into `uint64_t`. -/
def emitVmovemaskOp (t : Ty) (dst a : String) : EmitM String :=
  PrintCKit.emitVmovemaskWith cSimdCfg t dst a

/-- Emit `splat s v` replicating `a` across all `s`-typed subtrees of `v`. -/
def emitSplatOp (s v : Ty) (dst a : String) : EmitM String :=
  PrintCKit.emitSplatWith cSimdCfg "_spl" s v dst a

/-- Emit `insertLane v e i` replacing the `i`-th `e`-typed subtree of `v`. -/
def emitInsertLaneOp (v e : Ty) (i : Nat) (dst a b : String) : EmitM String :=
  PrintCKit.emitInsertLaneWith cSimdCfg "_insv" "_inse" v e i dst a b

/-- Emit `extractLane v e i` projecting the `i`-th `e`-typed subtree of `v`. -/
def emitExtractLaneOp (v e : Ty) (i : Nat) (dst a : String) : EmitM String :=
  PrintCKit.emitExtractLaneWith cSimdCfg "_extv" v e i dst a

/-- Emit `perm128 t imm` (`vperm2i128` 128-bit half permute with zero-masking). -/
def emitPerm128Op (t : Ty) (imm : BitVec 8) (dst a b : String) : EmitM String :=
  PrintCKit.emitPerm128With cSimdCfg "_p128a" "_p128b" t imm dst a b

/-- Emit `permd idxTy t` (`vpermd` 8-lane `v8i32` variable dword permute). -/
def emitPermdOp (idxTy t : Ty) (dst idx src : String) : EmitM String :=
  PrintCKit.emitPermdWith cSimdCfg "_pmdi" "_pmds" "_pms" "_pmi" idxTy t dst idx src

def emitFunnelShift (kind : String) (n : Nat) (v a b c : String) : EmitM String := do
  noteTy (.bits n)
  if n == 0 then
    pure s!"  (void)({a}); (void)({b}); (void)({c}); {v} = {ppZeroInit (.bits 0)};\n"
  else if n <= 64 then
    let call := s!"tqbe_u_{kind}({n}U, (uint64_t)({a}), (uint64_t)({b}), (uint64_t)({c}))"
    pure s!"  {v} = ({ppTy (.bits n)}){call};\n"
  else
    let (da, va) ← bindLocal (.bits n) a "_fa"
    let (db, vb) ← bindLocal (.bits n) b "_fb"
    let (dc, vc) ← bindLocal (.bits n) c "_fc"
    let call := s!"tqbe_bv_{kind}({v}.data, {va}.data, {vb}.data, {vc}.data, {n}U);"
    pure (wrapDo s!"{da} {db} {dc} {call}")

def emitFptoi (signed : Bool) (f : Fmt) (n : Nat) (v a : String) : EmitM String := do
  noteTy (.bits n)
  noteTy (.float f)
  let fc := s!"f{f.width}"
  let sc := if signed then "s" else "u"
  if n == 0 then
    pure s!"  (void)tqbe_{fc}_to_{sc}64_w({a}, 0U); {v} = (tqbe_bits_0_t)\{0};\n"
  else if n <= 64 then
    pure s!"  {v} = ({ppTy (.bits n)})tqbe_{fc}_to_{sc}64_w({a}, {n}U);\n"
  else
    pure (wrapDo s!"tqbe_{fc}_to_bv_{sc}({a}, {v}.data, {n}U);")

def emitItofp (signed : Bool) (n : Nat) (f : Fmt) (v a : String) : EmitM String := do
  noteTy (.bits n)
  noteTy (.float f)
  let fbits := f.width
  if n == 0 then
    pure s!"  (void)({a}); {v} = {ppZeroInit (.float f)};\n"
  else if n <= 64 then
    let call := if signed then s!"tqbe_s_to_f{fbits}_u64({n}U, (uint64_t)({a}))"
      else s!"tqbe_u_to_f{fbits}_u64((uint64_t)({a}))"
    pure s!"  {v} = {call};\n"
  else
    let (da, va) ← bindLocal (.bits n) a (if signed then "_sf" else "_uf")
    let fn := if signed then s!"tqbe_bv_sto_f{fbits}"
      else if f == .q then "tqbe_bv_to_f128_val"
      else s!"tqbe_bv_to_f{fbits}"
    pure (wrapDo s!"{da} {v} = {fn}({va}.data, {n}U);")

def cOpCfg : PrintCKit.OpCfg EmitM where
  ppVal := ppVal
  simd := cSimdCfg
  copy := fun t v a => do noteTy t; pure s!"  {v} = {a};\n"
  unTy := fun k t v a => wrapDo <$> emitUnaryBitOp k t v a
  binTy := fun k t v a b => wrapDo <$> emitBinIntOp k true t v a b
  ternlog := fun t imm v a b c => wrapDo <$> emitTernlog t imm v a b c
  fsh := emitFunnelShift
  bitsUn := emitBitsUnary
  bitsDiv := emitBitsDiv
  widthConv := emitWidthConv
  carryMulw := emitCarryOrMulw
  cmp := fun op t m v a b => do noteTy m; wrapDo <$> emitCmpOp op t v a b
  select := fun t v c a b => do noteTy t; pure s!"  {v} = ({c}) ? ({a}) : ({b});\n"
  blend := fun t m v mask a b => do noteTy m; wrapDo <$> emitBlendOp t v mask a b
  ofBool := fun n v a => do
    noteTy (.bits n)
    if n == 0 then pure s!"  (void)({a}); {v} = (tqbe_bits_0_t)\{0};\n"
    else if n <= 64 then pure s!"  {v} = ({a}) ? ({ppTy (.bits n)})1ULL : ({ppTy (.bits n)})0ULL;\n"
    else pure (wrapDo s!"tqbe_bv_from_u64({v}.data, ({a}) ? 1ULL : 0ULL, {n}U);")
  mkpair := fun a b v x y => do
    noteTy (.pair a b)
    pure (wrapDo s!"{v}.first = {x}; {v}.second = {y};")
  unpair := fun a b x y p => do
    noteTy (.pair a b)
    let (dp, vp) ← bindLocal (.pair a b) p "_up"
    pure (wrapDo s!"{dp} {x} = {vp}.first; {y} = {vp}.second;")
  bitcast := fun s u v a => do
    noteTy s; noteTy u
    let n := s.size
    if n == 0 then pure s!"  (void)({a}); {v} = {ppZeroInit u};\n"
    else
      let nw := (n + 63) / 64
      let pk ← freshScratch "_bc"
      let pks ← emitPackAux pk 0 s a
      let upks ← emitUnpackAux pk 0 u v
      pure (wrapDo s!"uint64_t {pk}[{nw}] = \{0}; {pks} {upks}")
  simdPack := emitSimdOp
  sha := fun k v args => emitShaOp s!"tqbe_{k}" v args
  pcmpMask := fun op t v a b => wrapDo <$> emitPcmpMaskOp op t v a b
  flt := fun k fcmp? t m? v args => do
    if let some m := m? then noteTy m
    wrapDo <$> emitFloatOp k fcmp? t v args
  fptoi := emitFptoi
  itofp := emitItofp
  fcvt := fun src dst v a => do
    noteTy (.float src); noteTy (.float dst)
    pure s!"  {v} = tqbe_fcvt_{ppFmtChar src}_{ppFmtChar dst}({a});\n"

/-- Render any `OpCode sig rs` statement binding `outs` from `args`. -/
def ppOpCode : {sig rs : List Ty} → OpCode sig rs → Tup SV rs → Tup (Arg SV) sig →
    EmitM String :=
  PrintCKit.ppOpCodeWith cOpCfg

/-- Render a native-ABI C99 call statement (no artificial `Mem&` arg). -/
def ppAssignCall (bs : List Ty) (outs : Tup SV bs) (callee : String)
    (args : List String) : EmitM String :=
  PrintCKit.ppAssignCallWith false noteTy noteRet (fun p => freshScratch p) ppRetTy
    bs outs callee args

/-- Render a native-ABI C99 `callTable` indirect dispatch via a `static const` function-pointer
table with explicit unsigned bounds check (`TQBE_C_UB` on empty or out-of-bounds index). -/
def ppAssignCallTable (tbl : CallTable) (as bs : List Ty) (outs : Tup SV bs)
    (idxExpr : String) (args : List String) (symMap : SymMap) : EmitM String :=
  PrintCKit.ppAssignCallTableWith false noteTy noteRet (fun p => freshScratch p) ppTy ppRetTy
    tbl as bs outs idxExpr args symMap

/-- Render a C99 return statement from a tuple of result arguments. -/
def ppRetStmt (rs : List Ty) (vs : Tup (Arg SV) rs) : EmitM String :=
  PrintCKit.ppRetStmtWith false noteTy noteRet (fun p => freshScratch p) ppVal ppRetTy
    ppRetZeroInit rs vs

/-- Pair block parameter types/names with their rendered jump arguments. -/
def collectJumpPairs (ts : List Ty) (ps : Tup SV ts) (as : Tup (Arg SV) ts) :
    List (Ty × String × String) :=
  PrintCKit.collectJumpPairsWith ppVal ts ps as

/-- Render simultaneous assignments to block parameters before a `goto`. -/
def ppJumpArgs {ts : List Ty} (ps : Tup SV ts) (as : Tup (Arg SV) ts) : EmitM String :=
  PrintCKit.ppJumpArgsWith ppVal (fun _ t a => do
    noteTy t
    let j ← freshScratch "_j"
    pure (j, s!"    {ppTy t} {j} = {a};")) ps as

/-- Emit `load t addr` into `out`. -/
def emitLoad (t : Ty) (out addr : String) : EmitM String := do
  noteTy t
  match t with
  | .bool => pure s!"  {out} = tqbe_load_bool((uint64_t)({addr}));\n"
  | .bits 0 => pure s!"  (void)({addr}); {out} = (tqbe_bits_0_t)\{0};\n"
  | .pair _ _ =>
    let n := t.size
    if n == 0 then pure s!"  (void)({addr}); {out} = {ppZeroInit t};\n"
    else
      let nw := (n + 63) / 64
      let lb ← freshScratch "_lb"
      let upks ← emitUnpackAux lb 0 t out
      let stmt := s!"uint64_t {lb}[{nw}] = \{0}; tqbe_load_bv({lb}, (uint64_t)({addr}), {n}U);"
      pure (wrapDo s!"{stmt} {upks}")
  | _ =>
    if isWideLeaf t then
      pure s!"  tqbe_load_bv({out}.data, (uint64_t)({addr}), {t.size}U);\n"
    else
      pure s!"  {out} = {u64ToLeaf t s!"tqbe_load_u64((uint64_t)({addr}), {t.size}U)"};\n"

/-- Emit `store t val addr`. -/
def emitStore (t : Ty) (val addr : String) : EmitM String := do
  noteTy t
  let n := t.size
  if n == 0 then pure s!"  (void)({val}); (void)({addr});\n"
  else
    match t with
    | .pair _ _ =>
      let nw := (n + 63) / 64
      let sb ← freshScratch "_sb"
      let pks ← emitPackAux sb 0 t val
      let decl := s!"uint64_t {sb}[{nw}] = \{0};"
      pure (wrapDo s!"{decl} {pks} tqbe_store_bv((uint64_t)({addr}), {sb}, {n}U);")
    | _ =>
      if isWideLeaf t then
        let (ds, vs) ← bindLocal t val "_sv"
        pure (wrapDo s!"{ds} tqbe_store_bv((uint64_t)({addr}), {vs}.data, {n}U);")
      else
        pure s!"  tqbe_store_u64((uint64_t)({addr}), {leafToU64 t val}, {n}U);\n"

/-- Emit `exit` call packing arguments into byte arrays cleanly for C99. -/
def emitExit (f : Sym) : (ts : List Ty) → Tup (Arg SV) ts → EmitM String
  | [], _ => pure s!"  TQBE_C_EXIT_CALL(\"{escapeCString f}\", 0U, NULL, NULL);\n"
  | ts, args => do
    let rendered := ppArgsList args
    let mut setup : List String := []
    let mut ptrs : List String := []
    let mut lens : List String := []
    for (t, val) in ts.zip rendered do
      let n := t.size
      let nb := t.bytes
      if nb == 0 then
        setup := setup ++ [s!"(void)({val});"]
        ptrs := ptrs ++ ["NULL"]
        lens := lens ++ ["0U"]
      else
        let nw := (n + 63) / 64
        let pk ← freshScratch "_epk"
        let bs ← freshScratch "_eb"
        let idx ← freshScratch "_ei"
        let pks ← emitPackAux pk 0 t val
        let loop := s!"for (size_t {idx} = 0U; {idx} < {nb}U; ++{idx}) \{ "
          ++ s!"{bs}[{idx}] = (uint8_t)(({pk}[{idx} / 8U] >> (({idx} % 8U) * 8U)) & 0xFFULL); }"
        setup := setup ++ [s!"uint64_t {pk}[{nw}] = \{0}; uint8_t {bs}[{nb}] = \{0}; {pks} {loop}"]
        ptrs := ptrs ++ [bs]
        lens := lens ++ [s!"{nb}U"]
    let pa ← freshScratch "_epa"
    let la ← freshScratch "_ela"
    let arrDecls := s!"const uint8_t *const {pa}[{ts.length}] = \{"
      ++ String.intercalate ", " ptrs ++ s!"}; const size_t {la}[{ts.length}] = \{"
      ++ String.intercalate ", " lens ++ "};"
    let call := s!"TQBE_C_EXIT_CALL(\"{escapeCString f}\", {ts.length}U, {pa}, {la});"
    pure (wrapDo (String.intercalate " " setup ++ s!" {arrDecls} {call}"))

def cEmitCfg : PrintCKit.EmitCfg where
  ppVal := ppVal
  noteUsed := true
  declVar := declCVar
  ppOpCode := fun code outs args => ppOpCode code outs args
  roAddrExpr? := some fun symMap sym => s!"(uint64_t)(uintptr_t)({symMap sym})"
  emitLoad := emitLoad
  emitStore := emitStore
  ppAssignCall := ppAssignCall
  ppAssignCallTable := ppAssignCallTable
  stackallocUb := "  TQBE_C_UB(\"invalid stackalloc\");\n"
  stackallocHeader := fun size align buf pVar =>
    let sz := max 1 size
    s!"  \{\n    TQBE_ALIGNED({align}) uint8_t {buf}[{sz}] = \{0};\n" ++
    s!"    {pVar} = (uint64_t)(uintptr_t){buf};\n"
  ppJumpArgs := ppJumpArgs
  ppRetStmt := fun {rs} vs => ppRetStmt rs vs
  emitExit := emitExit
  hltStmt := "  TQBE_C_HLT();\n"

/-- Directly emit C99 statements from a PHOAS `Expr SV SL rs`. -/
def ppE (symMap : SymMap) {rs : List Ty} : Expr SV SL rs → EmitM String :=
  PrintCKit.ppE cEmitCfg symMap

/-- Emit all blocks of a mutually recursive PHOAS `Blocks SV SL rs sig`. -/
def ppB (symMap : SymMap) {rs : List Ty} :
    {sig : List (List Ty)} → Tup SL sig → Blocks SV SL rs sig → EmitM Unit :=
  PrintCKit.ppB cEmitCfg symMap

/-- Format C99 native-ABI function parameter declarations (empty list emits `void`),
parameter suppression statements, and non-full-width bitvector normalization statements. -/
def ppFnSigParams (as : List Ty) : String × List String × List String :=
  if as.isEmpty then
    ("void", [], [])
  else
    let (decls, voids) := PrintCKit.ppFnSigDecls ppTy as
    let norms := as.zipIdx.foldr (fun (t, i) ns =>
      match t with
      | .bits n =>
        if n > 0 && n < 64 && n != 8 && n != 16 && n != 32 then
          s!"  p{i} = ({ppTy t})tqbe_u_norm({n}U, (uint64_t)p{i});\n" :: ns
        else ns
      | _ => ns
    ) []
    (String.intercalate ", " decls, voids, norms)

/-- Render a forward declaration for a single `Fn` (native C99 ABI). -/
def ppFnDecl (symMap : SymMap := baseMangle) (fn : Fn) : String :=
  PrintCKit.ppDeclWith ppRetTy (fun as => (ppFnSigParams as).1) symMap fn.name fn.as fn.rs

/-- Render a forward declaration for an `Extern` (native C99 ABI). -/
def ppExternDecl (symMap : SymMap := baseMangle) (ex : Extern) : String :=
  PrintCKit.ppDeclWith ppRetTy (fun as => (ppFnSigParams as).1) symMap ex.name ex.as ex.rs

/-- Render a C99 function body together with accumulated `usedTys`/`usedRets`. -/
def ppFnWithTypes (symMap : SymMap := baseMangle) (fn : Fn) :
    String × List Ty × List (List Ty) :=
  let ppSig (as : List Ty) : String × String :=
    let (paramStr, voids, norms) := ppFnSigParams as
    (paramStr, String.join voids ++ String.join norms)
  PrintCKit.ppFnWithCfg cEmitCfg ppRetTy ppSig "TQBE_C_UB" symMap fn

/-- Render a C99 function definition directly from a PHOAS `Fn` (using `tqbe_rt.h`). -/
def ppFn (symMap : SymMap := baseMangle) (fn : Fn) : String :=
  (ppFnWithTypes symMap fn).1

/-- Render a `LeanQbe.T.Module` C99/C++20 `extern "C"` header with optional symbol prefixes. -/
def ppTHeaderPrefixed (fnPfx : String) (extPfx : String := "") (M : Module) :
    Except String String := do
  let entries := M.externs.map (fun e => (e.name, extPfx)) ++ M.fns.map (fun f => (f.name, fnPfx))
  let symMap ← buildSymMapPrefixed entries fnPfx
  let allTys := M.fns.foldl (fun acc f => acc ++ f.as ++ f.rs) []
  let allRets := M.fns.map Fn.rs
  let tyDecls := emitTypeDecls true allTys allRets
  let fnDecls := String.join (M.fns.map (ppFnDecl symMap))
  let hdr := "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n"
    ++ "#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n"
  let ftr := "\n#ifdef __cplusplus\n}\n#endif\n"
  pure (hdr ++ tyDecls ++ fnDecls ++ ftr)

/-- Render a standalone pure C99/C++20 `extern "C"` header with optional symbol prefix `pfx`. -/
def ppHeaderPrefixed (pfx : String) (fns : List Fn) : Except String String :=
  ppTHeaderPrefixed pfx "" { fns := fns }

/-- Render a standalone pure C99/C++20 `extern "C"` header for a list of `Fn`s. -/
def ppHeader (fns : List Fn) : Except String String :=
  ppHeaderPrefixed "" fns

/-- Render a standalone pure C99/C++20 `extern "C"` header for a `LeanQbe.T.Module`. -/
def ppTHeader (M : Module) : Except String String :=
  ppTHeaderPrefixed "" "" M

/-- Format a single byte as a C99 unsigned hex literal (`0x00U`). -/
def ppHexByte (b : UInt8) : String :=
  let digits := "0123456789ABCDEF".toList
  let hi := digits.getD (b.toNat / 16) '0'
  let lo := digits.getD (b.toNat % 16) '0'
  s!"0x{hi}{lo}U"

/-- Chunk a byte list into rows of at most 16 bytes for clean C99 array emission. -/
def chunkBytes16 : List UInt8 → List (List UInt8)
  | [] => []
  | x :: tl =>
    let xs := x :: tl
    let row := xs.take 16
    let rest := xs.drop 16
    row :: chunkBytes16 rest
termination_by xs => xs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- Render a `RodataDef` as a C99 `const uint8_t` array (using `TQBE_C_ALIGNAS` when `align > 1`
and `max 1 N` length to avoid C99 `-Wpedantic` zero-length array warnings). -/
def ppRodataDef (symMap : SymMap) (d : RodataDef) : String :=
  let bs := d.evalBytes
  let bytesToEmit := if bs.isEmpty then [0] else bs
  let n := bytesToEmit.length
  let linkage := if d.isGlobal then "" else "static TQBE_C_UNUSED "
  let alignAttr := if d.align > 1 then s!"TQBE_C_ALIGNAS({d.align}) " else ""
  let rows := chunkBytes16 bytesToEmit
  let body := String.intercalate ",\n  "
    (rows.map fun row => String.intercalate ", " (row.map ppHexByte))
  s!"{linkage}{alignAttr}const uint8_t {symMap d.name}[{n}] = " ++ "{\n  " ++ body ++ "\n};\n"

/-- Fail-closed C99 `.rodata` renderer: rejects relocatable `.fnPtr`/`.roPtr` entries. -/
def ppRodataDefChecked (symMap : SymMap) (d : RodataDef) : Except String String :=
  if d.hasRelocs then
    .error s!"PrintC: relocatable .rodata symbol '{d.name}' (.fnPtr/.roPtr) is not supported"
  else
    .ok (ppRodataDef symMap d)

/-- Render a `LeanQbe.T.Module` wrapping-safe C99 TU with optional `fnPfx` / `extPfx`. -/
def ppTModulePrefixed (fnPfx : String) (extPfx : String := "") (M : Module) :
    Except String String := do
  if M.rodata.any RodataDef.hasRelocs then
    throw "PrintC: relocatable .rodata (.fnPtr/.roPtr) is not supported in C99 emission"
  let entries := M.externs.map (fun e => (e.name, extPfx)) ++
    M.fns.map (fun f => (f.name, fnPfx)) ++
    M.rodata.map (fun d => (d.name, "ro_"))
  let symMap ← buildSymMapPrefixed entries fnPfx
  let rendered := M.fns.map (ppFnWithTypes symMap)
  let defs := rendered.map (·.1)
  let exTys := M.externs.foldl (fun acc e => acc ++ e.as ++ e.rs) []
  let exRets := M.externs.map Extern.rs
  let allTys := rendered.foldl (fun acc (_, ts, _) => acc ++ ts) exTys
  let allRets := rendered.foldl (fun acc (_, _, rs) => acc ++ rs) exRets
  let tyDecls := emitTypeDecls false allTys allRets
  let roDecls ← if M.rodata.isEmpty then pure ""
    else do
      let parts ← M.rodata.mapM (ppRodataDefChecked symMap)
      pure (String.intercalate "\n" parts ++ "\n")
  let extDecls := String.join (M.externs.map (ppExternDecl symMap))
  let fnDecls := String.join (M.fns.map (ppFnDecl symMap))
  pure (PrintCKit.assembleTU "#include \"tqbe_rt.h\"\n\n" tyDecls roDecls extDecls fnDecls defs)

/-- Render a wrapping-safe C99 translation unit with optional symbol prefix `pfx`. -/
def ppModulePrefixed (pfx : String) (fns : List Fn) : Except String String :=
  ppTModulePrefixed pfx "" { fns := fns }

/-- Render a standalone wrapping-safe C99 translation unit for a list of `Fn`s. -/
def ppModule (fns : List Fn) : Except String String :=
  ppModulePrefixed "" fns

/-- Render a standalone wrapping-safe C99 translation unit for a `LeanQbe.T.Module`. -/
def ppTModule (M : Module) : Except String String :=
  ppTModulePrefixed "" "" M

theorem ppTModulePrefixed_rejects_relocs (fnPfx extPfx : String) (M : Module)
    (h : M.rodata.any RodataDef.hasRelocs = true) :
    (ppTModulePrefixed fnPfx extPfx M).isOk = false := by
  unfold ppTModulePrefixed
  simp only [h, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]; rfl

theorem ppTModule_rejects_relocs (M : Module)
    (h : M.rodata.any RodataDef.hasRelocs = true) :
    (ppTModule M).isOk = false :=
  ppTModulePrefixed_rejects_relocs "" "" M h

end LeanQbe.T.PrintC

end
