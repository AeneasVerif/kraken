module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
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

/-- PHOAS variable representation: C99 variable/parameter identifier string. -/
abbrev SV : Ty → Type := fun _ => String

/-- PHOAS label representation: monotonic block ID, label name, and block parameter names. -/
abbrev SL : List Ty → Type := fun ts => Nat × String × Tup SV ts

/-- A rendered basic block to be emitted after the entry body of a C99 function. -/
structure Block where
  /-- Monotonic label allocation index used to sort blocks deterministically. -/
  id : Nat
  /-- C99 label identifier (e.g. `L_0`). -/
  label : String
  /-- Indented statements inside the block. -/
  body : String
  /-- Target block IDs jumped to directly from this block body. -/
  outJumps : Array Nat := #[]
  deriving Repr

/-- Mutable emitter state for emitting a single C99 function. -/
structure EmitState where
  /-- Next fresh local variable index. -/
  nv : Nat := 0
  /-- Next fresh basic block label index. -/
  nl : Nat := 0
  /-- Next fresh internal scratch variable index. -/
  ns : Nat := 0
  /-- Next fresh stack-allocation buffer index. -/
  nsa : Nat := 0
  /-- Top-level local variable and block-parameter declarations. -/
  decls : Array String := #[]
  /-- Accumulated non-entry blocks. -/
  blocks : Array Block := #[]
  /-- Block IDs jumped to during the expression currently being emitted. -/
  curJumps : Array Nat := #[]
  /-- Value types referenced while emitting this function (for struct typedef collection). -/
  usedTys : Array Ty := #[]
  /-- Multi-return signatures referenced while emitting this function. -/
  usedRets : Array (List Ty) := #[]

/-- Emitter monad threading `EmitState`. -/
abbrev EmitM := StateM EmitState

/-- Mapping from QBE function symbols to collision-free C99 identifiers. -/
abbrev SymMap := Sym → String

/-- ISO C99 / C11 / C++20 keywords, reserved runtime identifiers, and standard C macros. -/
def cKeywords : List String :=
  [ "auto", "break", "case", "char", "const", "continue", "default", "do", "double"
  , "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long"
  , "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct"
  , "switch", "typedef", "union", "unsigned", "void", "volatile", "while"
  , "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary"
  , "_Noreturn", "_Static_assert", "_Thread_local"
  , "alignas", "alignof", "and", "and_eq", "asm", "bitand", "bitor", "bool", "catch"
  , "char8_t", "char16_t", "char32_t", "class", "compl", "concept", "consteval"
  , "constexpr", "constinit", "const_cast", "co_await", "co_return", "co_yield"
  , "decltype", "delete", "dynamic_cast", "explicit", "export", "false", "friend"
  , "mutable", "namespace", "new", "noexcept", "not", "not_eq", "nullptr", "operator"
  , "or", "or_eq", "private", "protected", "public", "reinterpret_cast", "requires"
  , "static_assert", "static_cast", "template", "this", "thread_local", "throw"
  , "true", "try", "typeid", "typename", "using", "virtual", "wchar_t", "xor", "xor_eq"
  , "main", "tqbe", "std", "mem", "Mem"
  , "NULL", "EOF", "NAN", "INFINITY", "HUGE_VAL", "stdin", "stdout", "stderr"
  , "errno", "abort", "exit", "memcpy", "memset", "sqrt", "sqrtf", "fma", "fmaf"
  , "uint8_t", "uint16_t", "uint32_t", "uint64_t", "int8_t", "int16_t", "int32_t"
  , "int64_t", "size_t", "uintptr_t", "intptr_t"
  ]

/-- Return `true` if `cs` is a non-empty list of decimal digit characters. -/
def allDigits (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all Char.isDigit

/-- Return `true` when `s` matches an emitter-reserved local identifier. -/
def isLocalPattern (s : String) : Bool :=
  match s.toList with
  | 'v' :: rest => allDigits rest
  | 'p' :: rest => allDigits rest
  | 's' :: rest => allDigits rest
  | 'L' :: '_' :: rest => allDigits rest
  | '_' :: 's' :: 'a' :: '_' :: rest => allDigits rest
  | 'b' :: rest =>
    let lhs := rest.takeWhile Char.isDigit
    let after := rest.dropWhile Char.isDigit
    !lhs.isEmpty && match after with
      | '_' :: 'p' :: rhs => allDigits rhs
      | _ => false
  | _ => false

/-- Deterministically mangle a QBE symbol into a safe C99/C++20 identifier base. -/
def baseMangle (s : Sym) : String :=
  let cleaned := String.ofList <| s.toList.map fun c =>
    if c.isAlphanum || c == '_' then c else '_'
  match cleaned.toList with
  | [] => "fn_empty"
  | c :: _ =>
    if c.isDigit || c == '_' || cKeywords.contains cleaned ||
        cleaned.startsWith "tqbe" || isLocalPattern cleaned then
      "fn_" ++ cleaned
    else
      cleaned

/-- Build an injective `Sym → String` map from `(sym, prefix)` pairs, rejecting duplicates. -/
def buildSymMapPrefixed (entries : List (Sym × String)) (defaultPfx : String := "") :
    Except String SymMap := do
  let mut seen : List Sym := []
  let mut used : List String := []
  let mut pairs : List (Sym × String) := []
  for (name, pfx) in entries do
    if seen.contains name then
      throw s!"duplicate function symbol: {name}"
    seen := name :: seen
    let base := baseMangle (pfx ++ name)
    let mut cand := base
    let mut k : Nat := 2
    while used.contains cand do
      cand := s!"{base}_{k}"
      k := k + 1
    used := cand :: used
    pairs := (name, cand) :: pairs
  pure fun s =>
    match pairs.find? (fun p => p.1 == s) with
    | some (_, id) => id
    | none => baseMangle (defaultPfx ++ s)

/-- Build an injective `Sym → String` map, rejecting exact duplicate symbols. -/
def buildSymMapNames (syms : List Sym) : Except String SymMap :=
  buildSymMapPrefixed (syms.map (·, "")) ""

/-- Build an injective `Sym → String` map across a list of `Fn`s. -/
def buildSymMap (fns : List Fn) : Except String SymMap :=
  buildSymMapNames (fns.map Fn.name)

/-- Escape UTF-8 bytes into a valid C99 string literal body (3-digit octal escapes). -/
def escapeCString (s : String) : String :=
  let octDigit (n : Nat) : Char := Char.ofNat ('0'.toNat + n)
  String.ofList <| s.toUTF8.toList.foldr (fun b acc =>
    let n := b.toNat
    if n == '\\'.toNat then '\\' :: '\\' :: acc
    else if n == '"'.toNat then '\\' :: '"' :: acc
    else if n == '\n'.toNat then '\\' :: 'n' :: acc
    else if n == '\r'.toNat then '\\' :: 'r' :: acc
    else if n == '\t'.toNat then '\\' :: 't' :: acc
    else if n < 32 || n >= 127 then
      '\\' :: octDigit (n / 64) :: octDigit ((n / 8) % 8) :: octDigit (n % 8) :: acc
    else
      Char.ofNat n :: acc
  ) []

/-- Render `Fmt` to single-char suffix `h`/`s`/`d`/`q`. -/
def ppFmtChar : Fmt → String
  | .h => "h"
  | .s => "s"
  | .d => "d"
  | .q => "q"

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
    let decl := s!"typedef struct {name} \{\n  {ppTy a} first;\n  {ppTy b} second;\n} {name};\n"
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

/-- Render a natural number in base-16 without prefix. -/
def natToHex (n : Nat) : String :=
  if n == 0 then "0"
  else String.ofList (Nat.toDigits 16 n)

/-- Render a `w`-bit unsigned natural as a C99 scalar literal or compound literal. -/
def ppBitsNat (w n : Nat) : String :=
  if w == 0 then
    "(tqbe_bits_0_t){0}"
  else if w <= 64 then
    s!"(({ppTy (.bits w)})0x{natToHex n}ULL)"
  else
    let nw := (w + 63) / 64
    let mask64 := 1 <<< 64
    let words := (List.range nw).map fun i =>
      let limb := (n >>> (64 * i)) % mask64
      s!"0x{natToHex limb}ULL"
    s!"({ppTy (.bits w)})\{\{" ++ String.intercalate ", " words ++ "}}"

/-- Render a `LeanQbe.T.Val t` constant as a C99 expression. -/
def ppVal : (t : Ty) → Val t → String
  | .bool, b => if b then "true" else "false"
  | .bits n, v => ppBitsNat n v.toNat
  | .float .h, v => s!"tqbe_u16_to_f16((uint16_t)0x{natToHex v.toNat}U)"
  | .float .s, v => s!"tqbe_u32_to_f32(0x{natToHex v.toNat}U)"
  | .float .d, v => s!"tqbe_u64_to_f64(0x{natToHex v.toNat}ULL)"
  | .float .q, v =>
    let mask64 := 1 <<< 64
    let lo := v.toNat % mask64
    let hi := v.toNat / mask64
    s!"(tqbe_f128_t)\{\{0x{natToHex lo}ULL, 0x{natToHex hi}ULL}}"
  | .pair a b, (va, vb) =>
    s!"({ppTy (.pair a b)})\{{ppVal a va}, {ppVal b vb}}"

/-- Render an `Arg SV t` operand. -/
def ppArg : {t : Ty} → Arg SV t → String
  | _, .var s => s
  | t, .imm v => ppVal t v

/-- Flatten a `Tup (Arg SV) ts` into rendered C99 expressions. -/
def ppArgsList : {ts : List Ty} → Tup (Arg SV) ts → List String
  | [], _ => []
  | _ :: _, (a, as) => ppArg a :: ppArgsList as

/-- Flatten a `Tup SV ts` into variable names. -/
def ppTupVars : {ts : List Ty} → Tup SV ts → List String
  | [], _ => []
  | _ :: _, (v, vs) => v :: ppTupVars vs

/-- Register a `Ty` as used during emission. -/
def noteTy (t : Ty) : EmitM Unit :=
  modify fun st =>
    if st.usedTys.contains t then st else { st with usedTys := st.usedTys.push t }

/-- Register a return signature list as used during emission. -/
def noteRet (ts : List Ty) : EmitM Unit := do
  for t in ts do noteTy t
  modify fun st =>
    if ts.length < 2 || st.usedRets.contains ts then st
    else { st with usedRets := st.usedRets.push ts }

/-- Allocate a fresh function-scoped local variable `v<idx>`. -/
def freshVar (t : Ty) (pfx : String := "v") : EmitM String := do
  noteTy t
  let st ← get
  let name := s!"{pfx}{st.nv}"
  let decl := s!"  TQBE_C_UNUSED {ppTy t} {name} = {ppZeroInit t};"
  set { st with nv := st.nv + 1, decls := st.decls.push decl }
  pure name

/-- Allocate fresh scratch variable name inside a local `do { ... } while (0);` scope. -/
def freshScratch (pfx : String := "_s") : EmitM String :=
  modifyGet fun st => (s!"{pfx}{st.ns}", { st with ns := st.ns + 1 })

/-- Allocate fresh local variables for a tuple of output types. -/
def freshTup : (ts : List Ty) → EmitM (Tup SV ts)
  | [] => pure PUnit.unit
  | t :: ts => do
    let v ← freshVar t
    let vs ← freshTup ts
    pure (v, vs)

/-- Allocate a fresh C99 label `(lid, L_{lid})`. -/
def freshLabel : EmitM (Nat × String) :=
  modifyGet fun st => ((st.nl, s!"L_{st.nl}"), { st with nl := st.nl + 1 })

/-- Allocate a fresh stack-allocation buffer name `_sa_{n}`. -/
def freshStackBuf : EmitM String :=
  modifyGet fun st => (s!"_sa_{st.nsa}", { st with nsa := st.nsa + 1 })

/-- Allocate labels and hoisted block parameters for a block group signature `sig`. -/
def allocLabels : (sig : List (List Ty)) → EmitM (Tup SL sig) :=
  PrintUtil.allocLabelsWith
    (modifyGet fun st => (st.nl, { st with nl := st.nl + 1 }))
    (fun lid idx t => do
      noteTy t
      let name := s!"b{lid}_p{idx}"
      let decl := s!"  TQBE_C_UNUSED {ppTy t} {name} = {ppZeroInit t};"
      modify fun st => { st with decls := st.decls.push decl }
      pure name)
    (fun lid ps => (lid, s!"L_{lid}", ps))

/-- Render `CmpOp` to its `TQBE_CMP_*` enum constant. -/
def ppCmpEnum (op : CmpOp) : String :=
  "TQBE_CMP_" ++ (PrintUtil.cmpOpName op).toUpper

/-- Render `FCmpOp` to its `TQBE_FCMP_*` enum constant. -/
def ppFCmpEnum : FCmpOp → String
  | .eq  => "TQBE_FCMP_EQ"
  | .ne  => "TQBE_FCMP_NE"
  | .lt  => "TQBE_FCMP_LT"
  | .le  => "TQBE_FCMP_LE"
  | .gt  => "TQBE_FCMP_GT"
  | .ge  => "TQBE_FCMP_GE"
  | .ord => "TQBE_FCMP_ORD"
  | .uno => "TQBE_FCMP_UNO"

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

/-- Emit recursive leaf-wise pack statements from `expr : t` into packed `uint64_t` buffer `pk`. -/
def emitPackAux (pk : String) (off : Nat) (t : Ty) (expr : String) : EmitM String := do
  noteTy t
  match t with
  | .bool => pure s!"tqbe_pk_insert_u64({pk}, {off}U, 1U, ({expr}) ? 1ULL : 0ULL);"
  | .bits n =>
    if n == 0 then pure s!"(void)({expr});"
    else if n <= 64 then pure s!"tqbe_pk_insert_u64({pk}, {off}U, {n}U, (uint64_t)({expr}));"
    else
      let (d, v) ← bindLocal t expr "_pkv"
      pure s!"{d} tqbe_pk_insert_bv({pk}, {off}U, {n}U, {v}.data);"
  | .float .h => pure s!"tqbe_pk_insert_u64({pk}, {off}U, 16U, (uint64_t)({expr}).raw);"
  | .float .s =>
    pure s!"tqbe_pk_insert_u64({pk}, {off}U, 32U, (uint64_t)tqbe_f32_to_u32({expr}));"
  | .float .d => pure s!"tqbe_pk_insert_u64({pk}, {off}U, 64U, tqbe_f64_to_u64({expr}));"
  | .float .q =>
    let (d, v) ← bindLocal t expr "_pkv"
    pure s!"{d} tqbe_pk_insert_bv({pk}, {off}U, 128U, {v}.data);"
  | .pair a b =>
    let (d, v) ← bindLocal (.pair a b) expr "_pkp"
    let s1 ← emitPackAux pk off a s!"{v}.first"
    let s2 ← emitPackAux pk (off + a.size) b s!"{v}.second"
    pure s!"{d} {s1} {s2}"

/-- Emit recursive leaf-wise unpack statements from packed `uint64_t` buffer `pk` into `lval`. -/
def emitUnpackAux (pk : String) (off : Nat) (t : Ty) (lval : String) : EmitM String := do
  noteTy t
  match t with
  | .bool => pure s!"{lval} = (tqbe_pk_extract_u64({pk}, {off}U, 1U) != 0ULL);"
  | .bits n =>
    if n == 0 then pure s!"{lval} = (tqbe_bits_0_t)\{0};"
    else if n <= 64 then
      pure s!"{lval} = ({ppTy (.bits n)})tqbe_pk_extract_u64({pk}, {off}U, {n}U);"
    else pure s!"tqbe_pk_extract_bv({lval}.data, {n}U, {pk}, {off}U);"
  | .float .h =>
    pure s!"{lval} = tqbe_u16_to_f16((uint16_t)tqbe_pk_extract_u64({pk}, {off}U, 16U));"
  | .float .s =>
    pure s!"{lval} = tqbe_u32_to_f32((uint32_t)tqbe_pk_extract_u64({pk}, {off}U, 32U));"
  | .float .d =>
    pure s!"{lval} = tqbe_u64_to_f64(tqbe_pk_extract_u64({pk}, {off}U, 64U));"
  | .float .q => pure s!"tqbe_pk_extract_bv({lval}.data, 128U, {pk}, {off}U);"
  | .pair a b =>
    let s1 ← emitUnpackAux pk off a s!"{lval}.first"
    let s2 ← emitUnpackAux pk (off + a.size) b s!"{lval}.second"
    pure s!"{s1} {s2}"

def wrapDo (stmts : String) : String :=
  "  do { " ++ stmts ++ " } while (0);\n"

/-- Emit recursive unary integer/bitwise operation assignment `dst = op(a)`. -/
def emitUnIntOp (kind : String) (t : Ty) (dst a : String) : EmitM String := do
  noteTy t
  match t with
  | .bool =>
    match kind with
    | "neg" => pure s!"{dst} = {a};"
    | "not" => pure s!"{dst} = !({a});"
    | _ => pure s!"TQBE_C_UB(\"unary op bool\");"
  | .bits n =>
    if n == 0 then pure s!"(void)({a}); {dst} = (tqbe_bits_0_t)\{0};"
    else if n <= 64 then
      pure s!"{dst} = ({ppTy t})tqbe_u_{kind}({n}U, (uint64_t)({a}));"
    else
      let (d, va) ← bindLocal t a "_ua"
      pure s!"{d} tqbe_bv_{kind}({dst}.data, {va}.data, {n}U);"
  | .float f =>
    if kind == "not" || kind == "neg" then
      match f with
      | .h => pure s!"{dst} = tqbe_u16_to_f16((uint16_t)tqbe_u_{kind}(16U, ({a}).raw));"
      | .s =>
        pure s!"{dst} = tqbe_u32_to_f32((uint32_t)tqbe_u_{kind}(32U, tqbe_f32_to_u32({a})));"
      | .d => pure s!"{dst} = tqbe_u64_to_f64(tqbe_u_{kind}(64U, tqbe_f64_to_u64({a})));"
      | .q =>
        let (d, va) ← bindLocal t a "_ua"
        pure s!"{d} tqbe_bv_{kind}({dst}.data, {va}.data, 128U);"
    else
      pure s!"(void)({a}); TQBE_C_UB(\"unary int op on float\");"
  | .pair x y =>
    let (d, va) ← bindLocal t a "_up"
    let s1 ← emitUnIntOp kind x s!"{dst}.first" s!"{va}.first"
    let s2 ← emitUnIntOp kind y s!"{dst}.second" s!"{va}.second"
    pure s!"{d} {s1} {s2}"

/-- Emit recursive binary integer/bitwise/shift operation assignment `dst = op(a, b)`. -/
def emitBinIntOp (kind : String) (_allowFloat : Bool) (t : Ty) (dst a b : String) :
    EmitM String := do
  noteTy t
  match t with
  | .bool =>
    let expr ← match kind with
      | "add" | "sub" | "xor" => pure s!"(({a}) != ({b}))"
      | "mul" | "and" => pure s!"(({a}) && ({b}))"
      | "or" => pure s!"(({a}) || ({b}))"
      | "shl" | "lshr" | "ashr" | "rotl" | "rotr" => pure s!"((void)({b}), ({a}))"
      | _ => pure "false"
    pure s!"{dst} = {expr};"
  | .bits n =>
    if n == 0 then pure s!"(void)({a}); (void)({b}); {dst} = (tqbe_bits_0_t)\{0};"
    else if n <= 64 then
      pure s!"{dst} = ({ppTy t})tqbe_u_{kind}({n}U, (uint64_t)({a}), (uint64_t)({b}));"
    else
      let (da, va) ← bindLocal t a "_ba"
      let (db, vb) ← bindLocal t b "_bb"
      pure s!"{da} {db} tqbe_bv_{kind}({dst}.data, {va}.data, {vb}.data, {n}U);"
  | .float f =>
    match f with
    | .h =>
      pure s!"{dst} = tqbe_u16_to_f16((uint16_t)tqbe_u_{kind}(16U, ({a}).raw, ({b}).raw));"
    | .s =>
      let e := s!"tqbe_u_{kind}(32U, tqbe_f32_to_u32({a}), tqbe_f32_to_u32({b}))"
      pure s!"{dst} = tqbe_u32_to_f32((uint32_t){e});"
    | .d =>
      let e := s!"tqbe_u_{kind}(64U, tqbe_f64_to_u64({a}), tqbe_f64_to_u64({b}))"
      pure s!"{dst} = tqbe_u64_to_f64({e});"
    | .q =>
      let (da, va) ← bindLocal t a "_ba"
      let (db, vb) ← bindLocal t b "_bb"
      pure s!"{da} {db} tqbe_bv_{kind}({dst}.data, {va}.data, {vb}.data, 128U);"
  | .pair x y =>
    let (da, va) ← bindLocal t a "_bpa"
    let (db, vb) ← bindLocal t b "_bpb"
    let s1 ← emitBinIntOp kind true x s!"{dst}.first" s!"{va}.first" s!"{vb}.first"
    let s2 ← emitBinIntOp kind true y s!"{dst}.second" s!"{va}.second" s!"{vb}.second"
    pure s!"{da} {db} {s1} {s2}"

/-- Emit recursive `ternlog` assignment `dst = ternlog(a, b, c, imm)`. -/
def emitTernlog (t : Ty) (imm : Nat) (dst a b c : String) : EmitM String := do
  noteTy t
  match t with
  | .bool =>
    let (da, va) ← bindLocal t a "_ta"
    let (db, vb) ← bindLocal t b "_tb"
    let (dc, vc) ← bindLocal t c "_tc"
    let idx := s!"(({va} ? 4U : 0U) | ({vb} ? 2U : 0U) | ({vc} ? 1U : 0U))"
    pure s!"{da} {db} {dc} {dst} = ((({imm}U >> {idx}) & 1U) != 0U);"
  | .bits n =>
    if n == 0 then pure s!"(void)({a}); (void)({b}); (void)({c}); {dst} = (tqbe_bits_0_t)\{0};"
    else if n <= 64 then
      let e := s!"tqbe_u_ternlog({n}U, (uint64_t)({a}), (uint64_t)({b}), (uint64_t)({c}), {imm}U)"
      pure s!"{dst} = ({ppTy t}){e};"
    else
      let (da, va) ← bindLocal t a "_ta"
      let (db, vb) ← bindLocal t b "_tb"
      let (dc, vc) ← bindLocal t c "_tc"
      let call := s!"tqbe_bv_ternlog({dst}.data, {va}.data, {vb}.data, {vc}.data, {imm}U, {n}U);"
      pure s!"{da} {db} {dc} {call}"
  | .float .h =>
    let e := s!"tqbe_u_ternlog(16U, ({a}).raw, ({b}).raw, ({c}).raw, {imm}U)"
    pure s!"{dst} = tqbe_u16_to_f16((uint16_t){e});"
  | .float .s =>
    let ua := s!"tqbe_f32_to_u32({a})"
    let ub := s!"tqbe_f32_to_u32({b})"
    let uc := s!"tqbe_f32_to_u32({c})"
    pure s!"{dst} = tqbe_u32_to_f32((uint32_t)tqbe_u_ternlog(32U, {ua}, {ub}, {uc}, {imm}U));"
  | .float .d =>
    let ua := s!"tqbe_f64_to_u64({a})"
    let ub := s!"tqbe_f64_to_u64({b})"
    let uc := s!"tqbe_f64_to_u64({c})"
    pure s!"{dst} = tqbe_u64_to_f64(tqbe_u_ternlog(64U, {ua}, {ub}, {uc}, {imm}U));"
  | .float .q =>
    let (da, va) ← bindLocal t a "_ta"
    let (db, vb) ← bindLocal t b "_tb"
    let (dc, vc) ← bindLocal t c "_tc"
    let call := s!"tqbe_bv_ternlog({dst}.data, {va}.data, {vb}.data, {vc}.data, {imm}U, 128U);"
    pure s!"{da} {db} {dc} {call}"
  | .pair x y =>
    let (da, va) ← bindLocal t a "_tpa"
    let (db, vb) ← bindLocal t b "_tpb"
    let (dc, vc) ← bindLocal t c "_tpc"
    let s1 ← emitTernlog x imm s!"{dst}.first" s!"{va}.first" s!"{vb}.first" s!"{vc}.first"
    let s2 ← emitTernlog y imm s!"{dst}.second" s!"{va}.second" s!"{vb}.second" s!"{vc}.second"
    pure s!"{da} {db} {dc} {s1} {s2}"

/-- Emit recursive `cmp` assignment `dst = cmp(op, a, b)`. -/
def emitCmpOp (op : CmpOp) (t : Ty) (dst a b : String) : EmitM String := do
  noteTy t
  let opE := ppCmpEnum op
  match t with
  | .bool => pure s!"{dst} = tqbe_bool_cmp({opE}, {a}, {b});"
  | .bits n =>
    if n == 0 then pure s!"(void)({a}); (void)({b}); {dst} = tqbe_u_cmp({opE}, 0U, 0ULL, 0ULL);"
    else if n <= 64 then
      pure s!"{dst} = tqbe_u_cmp({opE}, {n}U, (uint64_t)({a}), (uint64_t)({b}));"
    else
      let (da, va) ← bindLocal t a "_ca"
      let (db, vb) ← bindLocal t b "_cb"
      pure s!"{da} {db} {dst} = tqbe_bv_cmp({opE}, {n}U, {va}.data, {vb}.data);"
  | .float f =>
    match f with
    | .h => pure s!"{dst} = tqbe_u_cmp({opE}, 16U, (uint64_t)({a}).raw, (uint64_t)({b}).raw);"
    | .s =>
      pure <| s!"{dst} = tqbe_u_cmp({opE}, 32U, " ++
        s!"(uint64_t)tqbe_f32_to_u32({a}), (uint64_t)tqbe_f32_to_u32({b}));"
    | .d =>
      pure s!"{dst} = tqbe_u_cmp({opE}, 64U, tqbe_f64_to_u64({a}), tqbe_f64_to_u64({b}));"
    | .q =>
      let (da, va) ← bindLocal t a "_ca"
      let (db, vb) ← bindLocal t b "_cb"
      pure s!"{da} {db} {dst} = tqbe_bv_cmp({opE}, 128U, {va}.data, {vb}.data);"
  | .pair x y =>
    let (da, va) ← bindLocal t a "_cpa"
    let (db, vb) ← bindLocal t b "_cpb"
    let s1 ← emitCmpOp op x s!"{dst}.first" s!"{va}.first" s!"{vb}.first"
    let s2 ← emitCmpOp op y s!"{dst}.second" s!"{va}.second" s!"{vb}.second"
    pure s!"{da} {db} {s1} {s2}"

/-- Emit recursive `blend` assignment `dst = blend(mask, a, b)`. -/
def emitBlendOp (t : Ty) (dst m a b : String) : EmitM String := do
  noteTy t
  match t with
  | .pair x y =>
    let mt := Ty.mask (.pair x y)
    let (dm, vm) ← bindLocal mt m "_bm"
    let (da, va) ← bindLocal t a "_ba"
    let (db, vb) ← bindLocal t b "_bb"
    let s1 ← emitBlendOp x s!"{dst}.first" s!"{vm}.first" s!"{va}.first" s!"{vb}.first"
    let s2 ← emitBlendOp y s!"{dst}.second" s!"{vm}.second" s!"{va}.second" s!"{vb}.second"
    pure s!"{dm} {da} {db} {s1} {s2}"
  | _ => pure s!"{dst} = ({m}) ? ({a}) : ({b});"

/-- Emit recursive `bswap` assignment `dst = bswap(a)`. -/
def emitBswapOp (t : Ty) (dst a : String) : EmitM String := do
  noteTy t
  match t with
  | .bool => pure s!"{dst} = {a};"
  | .bits n =>
    if n == 0 then pure s!"(void)({a}); {dst} = (tqbe_bits_0_t)\{0};"
    else if n <= 64 then pure s!"{dst} = ({ppTy t})tqbe_u_bswap({n}U, (uint64_t)({a}));"
    else
      let (da, va) ← bindLocal t a "_bsw"
      pure s!"{da} tqbe_bv_bswap({dst}.data, {va}.data, {n}U);"
  | .float f =>
    match f with
    | .h => pure s!"{dst} = tqbe_u16_to_f16((uint16_t)tqbe_u_bswap(16U, ({a}).raw));"
    | .s =>
      pure s!"{dst} = tqbe_u32_to_f32((uint32_t)tqbe_u_bswap(32U, tqbe_f32_to_u32({a})));"
    | .d => pure s!"{dst} = tqbe_u64_to_f64(tqbe_u_bswap(64U, tqbe_f64_to_u64({a})));"
    | .q =>
      let (da, va) ← bindLocal t a "_bsw"
      pure s!"{da} tqbe_bv_bswap({dst}.data, {va}.data, 128U);"
  | .pair x y =>
    let (da, va) ← bindLocal t a "_bsp"
    let s1 ← emitBswapOp x s!"{dst}.first" s!"{va}.first"
    let s2 ← emitBswapOp y s!"{dst}.second" s!"{va}.second"
    pure s!"{da} {s1} {s2}"

/-- Emit recursive floating-point unary/binary/ternary/cmp operation. -/
def emitFloatOp (kind : String) (fcmpOp? : Option FCmpOp) (t : Ty) (dst : String)
    (args : List String) : EmitM String := do
  noteTy t
  match t, args with
  | .float f, [a] =>
    let fc := ppFmtChar f
    pure s!"{dst} = tqbe_{kind}_{fc}({a});"
  | .float f, [a, b] =>
    let fc := ppFmtChar f
    match fcmpOp? with
    | some op => pure s!"{dst} = tqbe_fcmp_{fc}({ppFCmpEnum op}, {a}, {b});"
    | none => pure s!"{dst} = tqbe_{kind}_{fc}({a}, {b});"
  | .float f, [a, b, c] =>
    let fc := ppFmtChar f
    pure s!"{dst} = tqbe_{kind}_{fc}({a}, {b}, {c});"
  | .bool, a :: rest | .bits _, a :: rest =>
    match fcmpOp? with
    | some _ =>
      let voids := String.intercalate " " ((a :: rest).map fun x => s!"(void)({x});")
      pure s!"{voids} {dst} = false;"
    | none =>
      let voids := String.intercalate " " (rest.map fun x => s!"(void)({x});")
      let sep := if voids.isEmpty then "" else s!" {voids}"
      pure s!"{dst} = {a};{sep}"
  | .pair x y, [a] =>
    let (da, va) ← bindLocal t a "_fa"
    let s1 ← emitFloatOp kind fcmpOp? x s!"{dst}.first" [s!"{va}.first"]
    let s2 ← emitFloatOp kind fcmpOp? y s!"{dst}.second" [s!"{va}.second"]
    pure s!"{da} {s1} {s2}"
  | .pair x y, [a, b] =>
    let (da, va) ← bindLocal t a "_fa"
    let (db, vb) ← bindLocal t b "_fb"
    let s1 ← emitFloatOp kind fcmpOp? x s!"{dst}.first" [s!"{va}.first", s!"{vb}.first"]
    let s2 ← emitFloatOp kind fcmpOp? y s!"{dst}.second" [s!"{va}.second", s!"{vb}.second"]
    pure s!"{da} {db} {s1} {s2}"
  | .pair x y, [a, b, c] =>
    let (da, va) ← bindLocal t a "_fa"
    let (db, vb) ← bindLocal t b "_fb"
    let (dc, vc) ← bindLocal t c "_fc"
    let as1 := [s!"{va}.first", s!"{vb}.first", s!"{vc}.first"]
    let as2 := [s!"{va}.second", s!"{vb}.second", s!"{vc}.second"]
    let s1 ← emitFloatOp kind fcmpOp? x s!"{dst}.first" as1
    let s2 ← emitFloatOp kind fcmpOp? y s!"{dst}.second" as2
    pure s!"{da} {db} {dc} {s1} {s2}"
  | _, _ => pure "TQBE_C_UB(\"bad float arity\");"

/-- Emit `zext`, `sext`, or `trunc` between `.bits m` and `.bits n`. -/
def emitWidthConv (kind : String) (m n : Nat) (dst a : String) : EmitM String := do
  noteTy (.bits m)
  noteTy (.bits n)
  if n == 0 then
    pure s!"  (void)({a}); {dst} = (tqbe_bits_0_t)\{0};\n"
  else if m == 0 then
    pure s!"  (void)({a}); {dst} = {ppZeroInit (.bits n)};\n"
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
  match c? with
  | some c =>
    if n == 0 then
      pure s!"  (void)({a}); (void)({b}); {v1} = (tqbe_bits_0_t)\{0}; {v2} = ({c});\n"
    else if n <= 64 then
      let cb ← freshScratch "_cb"
      let rd ← freshScratch "_cr"
      let stmt := s!"bool {cb} = false; uint64_t {rd} = tqbe_u_{kind}({n}U, (uint64_t)({a}), "
        ++ s!"(uint64_t)({b}), ({c}), &{cb}); {v1} = ({ppTy (.bits n)}){rd}; {v2} = {cb};"
      pure (wrapDo stmt)
    else
      let (da, va) ← bindLocal (.bits n) a "_ca"
      let (db, vb) ← bindLocal (.bits n) b "_cbv"
      let cb ← freshScratch "_cb"
      let stmt := s!"{da} {db} bool {cb} = false; tqbe_bv_{kind}({v1}.data, &{cb}, "
        ++ s!"{va}.data, {vb}.data, ({c}), {n}U); {v2} = {cb};"
      pure (wrapDo stmt)
  | none =>
    if n == 0 then
      pure (s!"  (void)({a}); (void)({b}); {v1} = (tqbe_bits_0_t)\{0}; "
        ++ s!"{v2} = (tqbe_bits_0_t)\{0};\n")
    else if n <= 64 then
      let hi ← freshScratch "_hi"
      let lo ← freshScratch "_lo"
      let stmt := s!"uint64_t {hi} = 0ULL; uint64_t {lo} = tqbe_u_{kind}({n}U, "
        ++ s!"(uint64_t)({a}), (uint64_t)({b}), &{hi}); "
        ++ s!"{v1} = ({ppTy (.bits n)}){lo}; {v2} = ({ppTy (.bits n)}){hi};"
      pure (wrapDo stmt)
    else
      let (da, va) ← bindLocal (.bits n) a "_ma"
      let (db, vb) ← bindLocal (.bits n) b "_mb"
      pure (wrapDo s!"{da} {db} tqbe_bv_{kind}({v1}.data, {v2}.data, {va}.data, {vb}.data, {n}U);")

/-- Emit `shufd` / `shufb` / `alignr` / `blendw` using bit packing into `uint64_t[]`. -/
def emitSimdOp (kind : String) (t : Ty) (dst a : String) (b? : Option String)
    (imm? : Option Nat) : EmitM String := do
  noteTy t
  let n := t.size
  if n == 0 || n % 128 != 0 then
    let vb := match b? with | some b => s!" (void)({b});" | none => ""
    pure s!"  {dst} = {a};{vb}\n"
  else
    let nw := (n + 63) / 64
    let pa ← freshScratch "_sa"
    let pd ← freshScratch "_sd"
    let pka ← emitPackAux pa 0 t a
    let upk ← emitUnpackAux pd 0 t dst
    match b?, imm? with
    | none, some imm =>
      let decl := s!"uint64_t {pa}[{nw}] = \{0}; uint64_t {pd}[{nw}] = \{0};"
      let call := s!"tqbe_bv_{kind}({pd}, {pa}, {imm}U, {n}U);"
      pure (wrapDo s!"{decl} {pka} {call} {upk}")
    | some b, none =>
      let pb ← freshScratch "_sb"
      let pkb ← emitPackAux pb 0 t b
      let decl := s!"uint64_t {pa}[{nw}] = \{0}; uint64_t {pb}[{nw}] = \{0}; "
        ++ s!"uint64_t {pd}[{nw}] = \{0};"
      let call := s!"tqbe_bv_{kind}({pd}, {pa}, {pb}, {n}U);"
      pure (wrapDo s!"{decl} {pka} {pkb} {call} {upk}")
    | some b, some imm =>
      let pb ← freshScratch "_sb"
      let pkb ← emitPackAux pb 0 t b
      let decl := s!"uint64_t {pa}[{nw}] = \{0}; uint64_t {pb}[{nw}] = \{0}; "
        ++ s!"uint64_t {pd}[{nw}] = \{0};"
      let call := s!"tqbe_bv_{kind}({pd}, {pa}, {pb}, {imm}U, {n}U);"
      pure (wrapDo s!"{decl} {pka} {pkb} {call} {upk}")
    | none, none => pure ""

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

/-- C99/C++ `.first`/`.second` field path to the `i`-th `e`-typed subtree of `v`. -/
def laneFieldPath? (e : Ty) : Ty → Nat → Option String
  | .bool, i => if e.beq .bool && i == 0 then some "" else none
  | .bits n, i => if e.beq (.bits n) && i == 0 then some "" else none
  | .float f, i => if e.beq (.float f) && i == 0 then some "" else none
  | .pair a b, i =>
    if e.beq (.pair a b) then
      if i == 0 then some "" else none
    else match factorLanes e a, factorLanes e b with
      | some na, some nb =>
        if i < na then (laneFieldPath? e a i).map (".first" ++ ·)
        else if i < na + nb then (laneFieldPath? e b (i - na)).map (".second" ++ ·)
        else none
      | _, _ => none

/-- Emit recursive `pcmpMask` assignment `dst = pcmpMask(op, a, b)`. -/
def emitPcmpMaskOp (op : CmpOp) (t : Ty) (dst a b : String) : EmitM String := do
  noteTy t
  let opE := ppCmpEnum op
  match t with
  | .bool | .float _ => pure s!"{dst} = {a}; (void)({b});"
  | .bits n =>
    if n == 0 then pure s!"(void)({a}); (void)({b}); {dst} = (tqbe_bits_0_t)\{0};"
    else if n <= 64 then
      let ones := ppBitsNat n ((1 <<< n) - 1)
      pure <| s!"{dst} = tqbe_u_cmp({opE}, {n}U, (uint64_t)({a}), (uint64_t)({b})) "
        ++ s!"? {ones} : ({ppTy t})0ULL;"
    else
      let (da, va) ← bindLocal t a "_pma"
      let (db, vb) ← bindLocal t b "_pmb"
      let ones := ppBitsNat n ((1 <<< n) - 1)
      pure <| s!"{da} {db} {dst} = tqbe_bv_cmp({opE}, {n}U, {va}.data, {vb}.data) "
        ++ s!"? {ones} : ({ppTy t}){ppZeroInit t};"
  | .pair x y =>
    let (da, va) ← bindLocal t a "_pmpa"
    let (db, vb) ← bindLocal t b "_pmpb"
    let s1 ← emitPcmpMaskOp op x s!"{dst}.first" s!"{va}.first" s!"{vb}.first"
    let s2 ← emitPcmpMaskOp op y s!"{dst}.second" s!"{va}.second" s!"{vb}.second"
    pure s!"{da} {db} {s1} {s2}"

/-- Emit `vmovemask` collecting MSBs of `≤ 64` `.bits` leaves into `uint64_t`. -/
def emitVmovemaskOp (t : Ty) (dst a : String) : EmitM String := do
  noteTy t
  noteTy i64
  if !(isPosBitsTree t && leafCount t ≤ 64) then
    pure (wrapDo s!"(void)({a}); {dst} = 0ULL;")
  else
    let (da, va) ← bindLocal t a "_vmm"
    let rec go (u : Ty) (expr : String) (idx : Nat) : String × Nat :=
      match u with
      | .bits n =>
        if n <= 64 then
          let st := s!"if ((((uint64_t)({expr}) >> {n - 1}U) & 1ULL) != 0ULL) "
            ++ s!"\{ {dst} |= (1ULL << {idx}U); }"
          (st, idx + 1)
        else
          let limb := (n - 1) / 64
          let bit := (n - 1) % 64
          let st := s!"if ((({expr}.data[{limb}] >> {bit}U) & 1ULL) != 0ULL) "
            ++ s!"\{ {dst} |= (1ULL << {idx}U); }"
          (st, idx + 1)
      | .pair x y =>
        let (s1, idx1) := go x s!"{expr}.first" idx
        let (s2, idx2) := go y s!"{expr}.second" idx1
        (s!"{s1} {s2}", idx2)
      | _ => ("", idx + 1)
    pure (wrapDo s!"{da} {dst} = 0ULL; {(go t va 0).1}")

/-- Emit `splat s v` replicating `a` across all `s`-typed subtrees of `v`. -/
def emitSplatOp (s v : Ty) (dst a : String) : EmitM String := do
  noteTy s
  noteTy v
  match factorLanes s v with
  | none =>
    pure (wrapDo s!"(void)({a}); {dst} = ({ppTy v}){ppZeroInit v};")
  | some n =>
    let (da, va) ← bindLocal s a "_spl"
    let assigns := (List.range n).filterMap fun i =>
      (laneFieldPath? s v i).map fun p => s!"{dst}{p} = {va};"
    pure (wrapDo (s!"{da} " ++ String.intercalate " " assigns))

/-- Emit `insertLane v e i` replacing the `i`-th `e`-typed subtree of `v`. -/
def emitInsertLaneOp (v e : Ty) (i : Nat) (dst a b : String) : EmitM String := do
  noteTy v
  noteTy e
  match laneFieldPath? e v i with
  | some p =>
    let (da, va) ← bindLocal v a "_insv"
    let (db, vb) ← bindLocal e b "_inse"
    pure (wrapDo s!"{da} {db} {dst} = {va}; {dst}{p} = {vb};")
  | none =>
    pure (wrapDo s!"{dst} = {a}; (void)({b});")

/-- Emit `extractLane v e i` projecting the `i`-th `e`-typed subtree of `v`. -/
def emitExtractLaneOp (v e : Ty) (i : Nat) (dst a : String) : EmitM String := do
  noteTy v
  noteTy e
  match laneFieldPath? e v i with
  | some p =>
    let (da, va) ← bindLocal v a "_extv"
    pure (wrapDo s!"{da} {dst} = {va}{p};")
  | none =>
    pure (wrapDo s!"(void)({a}); {dst} = ({ppTy e}){ppZeroInit e};")

/-- Emit `perm128 t imm` (`vperm2i128` 128-bit half permute with zero-masking). -/
def emitPerm128Op (t : Ty) (imm : BitVec 8) (dst a b : String) : EmitM String := do
  noteTy t
  match t with
  | .pair h1 h2 =>
    if h1.beq h2 && h1.size == 128 then
      let (da, va) ← bindLocal t a "_p128a"
      let (db, vb) ← bindLocal t b "_p128b"
      let pick (ctl : Nat) (z : Bool) : String :=
        if z then s!"({ppTy h1}){ppZeroInit h1}"
        else match ctl % 4 with
          | 0 => s!"{va}.first"
          | 1 => s!"{va}.second"
          | 2 => s!"{vb}.first"
          | _ => s!"{vb}.second"
      let lo := pick (imm.toNat % 4) (imm.getLsbD 3)
      let hi := pick ((imm.toNat / 16) % 4) (imm.getLsbD 7)
      pure (wrapDo s!"{da} {db} {dst}.first = {lo}; {dst}.second = {hi};")
    else
      pure (wrapDo s!"{dst} = {a}; (void)({b});")
  | _ =>
    pure (wrapDo s!"{dst} = {a}; (void)({b});")

/-- Emit `permd idxTy t` (`vpermd` 8-lane `v8i32` variable dword permute). -/
def emitPermdOp (idxTy t : Ty) (dst idx src : String) : EmitM String := do
  noteTy idxTy
  noteTy t
  if idxTy.beq v8i32 && t.beq v8i32 then
    let (di, vi) ← bindLocal v8i32 idx "_pmdi"
    let (ds, vs) ← bindLocal v8i32 src "_pmds"
    let arrS ← freshScratch "_pms"
    let arrI ← freshScratch "_pmi"
    let paths := (List.range 8).map fun k => (laneFieldPath? i32 v8i32 k).getD ""
    let sElems := String.intercalate ", " (paths.map fun p => s!"{vs}{p}")
    let iElems := String.intercalate ", " (paths.map fun p => s!"{vi}{p}")
    let assigns := String.intercalate " " <| (List.range 8).map fun k =>
      let p := (laneFieldPath? i32 v8i32 k).getD ""
      s!"{dst}{p} = {arrS}[{arrI}[{k}U] & 7U];"
    pure (wrapDo <| s!"{di} {ds} uint32_t {arrS}[8] = \{{sElems}}; "
      ++ s!"uint32_t {arrI}[8] = \{{iElems}}; {assigns}")
  else
    pure (wrapDo s!"(void)({idx}); {dst} = {src};")

/-- Render any `OpCode sig rs` statement binding `outs` from `args`. -/
def ppOpCode : {sig rs : List Ty} → OpCode sig rs → Tup SV rs → Tup (Arg SV) sig →
    EmitM String
  | _, _, .copy t, (v, _), (a, _) | _, _, .declassify t, (v, _), (a, _) => do
    noteTy t
    pure s!"  {v} = {ppArg a};\n"
  | _, _, .add t, (v, _), (a, b, _) =>
    wrapDo <$> emitBinIntOp "add" false t v (ppArg a) (ppArg b)
  | _, _, .sub t, (v, _), (a, b, _) =>
    wrapDo <$> emitBinIntOp "sub" false t v (ppArg a) (ppArg b)
  | _, _, .mul t, (v, _), (a, b, _) =>
    wrapDo <$> emitBinIntOp "mul" false t v (ppArg a) (ppArg b)
  | _, _, .neg t, (v, _), (a, _) =>
    wrapDo <$> emitUnIntOp "neg" t v (ppArg a)
  | _, _, .and t, (v, _), (a, b, _) =>
    wrapDo <$> emitBinIntOp "and" true t v (ppArg a) (ppArg b)
  | _, _, .or t, (v, _), (a, b, _) =>
    wrapDo <$> emitBinIntOp "or" true t v (ppArg a) (ppArg b)
  | _, _, .xor t, (v, _), (a, b, _) =>
    wrapDo <$> emitBinIntOp "xor" true t v (ppArg a) (ppArg b)
  | _, _, .not t, (v, _), (a, _) =>
    wrapDo <$> emitUnIntOp "not" t v (ppArg a)
  | _, _, .ternlog t imm, (v, _), (a, b, c, _) =>
    wrapDo <$> emitTernlog t imm.toNat v (ppArg a) (ppArg b) (ppArg c)
  | _, _, .shl t, (v, _), (a, s, _) =>
    wrapDo <$> emitBinIntOp "shl" false t v (ppArg a) (ppArg s)
  | _, _, .lshr t, (v, _), (a, s, _) =>
    wrapDo <$> emitBinIntOp "lshr" false t v (ppArg a) (ppArg s)
  | _, _, .ashr t, (v, _), (a, s, _) =>
    wrapDo <$> emitBinIntOp "ashr" false t v (ppArg a) (ppArg s)
  | _, _, .rotl t, (v, _), (a, s, _) =>
    wrapDo <$> emitBinIntOp "rotl" false t v (ppArg a) (ppArg s)
  | _, _, .rotr t, (v, _), (a, s, _) =>
    wrapDo <$> emitBinIntOp "rotr" false t v (ppArg a) (ppArg s)
  | _, _, .fshl n, (v, _), (a, b, c, _) => do
    noteTy (.bits n)
    if n == 0 then
      let vs := s!"(void)({ppArg a}); (void)({ppArg b}); (void)({ppArg c});"
      pure s!"  {vs} {v} = {ppZeroInit (.bits 0)};\n"
    else if n <= 64 then
      let call :=
        s!"tqbe_u_fshl({n}U, (uint64_t)({ppArg a}), (uint64_t)({ppArg b}), (uint64_t)({ppArg c}))"
      pure s!"  {v} = ({ppTy (.bits n)}){call};\n"
    else
      let (da, va) ← bindLocal (.bits n) (ppArg a) "_fa"
      let (db, vb) ← bindLocal (.bits n) (ppArg b) "_fb"
      let (dc, vc) ← bindLocal (.bits n) (ppArg c) "_fc"
      let call := s!"tqbe_bv_fshl({v}.data, {va}.data, {vb}.data, {vc}.data, {n}U);"
      pure (wrapDo s!"{da} {db} {dc} {call}")
  | _, _, .fshr n, (v, _), (a, b, c, _) => do
    noteTy (.bits n)
    if n == 0 then
      let vs := s!"(void)({ppArg a}); (void)({ppArg b}); (void)({ppArg c});"
      pure s!"  {vs} {v} = {ppZeroInit (.bits 0)};\n"
    else if n <= 64 then
      let call :=
        s!"tqbe_u_fshr({n}U, (uint64_t)({ppArg a}), (uint64_t)({ppArg b}), (uint64_t)({ppArg c}))"
      pure s!"  {v} = ({ppTy (.bits n)}){call};\n"
    else
      let (da, va) ← bindLocal (.bits n) (ppArg a) "_fa"
      let (db, vb) ← bindLocal (.bits n) (ppArg b) "_fb"
      let (dc, vc) ← bindLocal (.bits n) (ppArg c) "_fc"
      let call := s!"tqbe_bv_fshr({v}.data, {va}.data, {vb}.data, {vc}.data, {n}U);"
      pure (wrapDo s!"{da} {db} {dc} {call}")
  | _, _, .bswap t, (v, _), (a, _) =>
    wrapDo <$> emitBswapOp t v (ppArg a)
  | _, _, .clz n, (v, _), (a, _) => emitBitsUnary "clz" n v (ppArg a)
  | _, _, .cls n, (v, _), (a, _) => emitBitsUnary "cls" n v (ppArg a)
  | _, _, .rbit n, (v, _), (a, _) => emitBitsUnary "rbit" n v (ppArg a)
  | _, _, .ctz n, (v, _), (a, _) => emitBitsUnary "ctz" n v (ppArg a)
  | _, _, .popcnt n, (v, _), (a, _) => emitBitsUnary "popcnt" n v (ppArg a)
  | _, _, .cmp op t m _, (v, _), (a, b, _) => do
    noteTy m
    wrapDo <$> emitCmpOp op t v (ppArg a) (ppArg b)
  | _, _, .select t, (v, _), (c, a, b, _) => do
    noteTy t
    pure s!"  {v} = ({ppArg c}) ? ({ppArg a}) : ({ppArg b});\n"
  | _, _, .blend t m _, (v, _), (mask, a, b, _) => do
    noteTy m
    wrapDo <$> emitBlendOp t v (ppArg mask) (ppArg a) (ppArg b)
  | _, _, .zext m n, (v, _), (a, _) => emitWidthConv "zext" m n v (ppArg a)
  | _, _, .sext m n, (v, _), (a, _) => emitWidthConv "sext" m n v (ppArg a)
  | _, _, .trunc m n, (v, _), (a, _) => emitWidthConv "trunc" m n v (ppArg a)
  | _, _, .ofBool n, (v, _), (a, _) => do
    noteTy (.bits n)
    if n == 0 then pure s!"  (void)({ppArg a}); {v} = (tqbe_bits_0_t)\{0};\n"
    else if n <= 64 then
      let t := ppTy (.bits n)
      pure s!"  {v} = ({ppArg a}) ? ({t})1ULL : ({t})0ULL;\n"
    else pure (wrapDo s!"tqbe_bv_from_u64({v}.data, ({ppArg a}) ? 1ULL : 0ULL, {n}U);")
  | _, _, .addc n, (s, c, _), (a, b, cin, _) =>
    emitCarryOrMulw "addc" n s c (ppArg a) (ppArg b) (some (ppArg cin))
  | _, _, .subb n, (d, b, _), (x, y, bin, _) =>
    emitCarryOrMulw "subb" n d b (ppArg x) (ppArg y) (some (ppArg bin))
  | _, _, .umulw n, (lo, hi, _), (a, b, _) =>
    emitCarryOrMulw "umulw" n lo hi (ppArg a) (ppArg b) none
  | _, _, .smulw n, (lo, hi, _), (a, b, _) =>
    emitCarryOrMulw "smulw" n lo hi (ppArg a) (ppArg b) none
  | _, _, .udiv n, (v, _), (a, b, _) => emitBitsDiv "udiv" n v (ppArg a) (ppArg b)
  | _, _, .sdiv n, (v, _), (a, b, _) => emitBitsDiv "sdiv" n v (ppArg a) (ppArg b)
  | _, _, .urem n, (v, _), (a, b, _) => emitBitsDiv "urem" n v (ppArg a) (ppArg b)
  | _, _, .srem n, (v, _), (a, b, _) => emitBitsDiv "srem" n v (ppArg a) (ppArg b)
  | _, _, .udiv0 n, (v, _), (a, b, _) => emitBitsDiv "udiv0" n v (ppArg a) (ppArg b)
  | _, _, .sdiv0 n, (v, _), (a, b, _) => emitBitsDiv "sdiv0" n v (ppArg a) (ppArg b)
  | _, _, .urem0 n, (v, _), (a, b, _) => emitBitsDiv "urem0" n v (ppArg a) (ppArg b)
  | _, _, .srem0 n, (v, _), (a, b, _) => emitBitsDiv "srem0" n v (ppArg a) (ppArg b)
  | _, _, .mkpair a b, (v, _), (x, y, _) => do
    noteTy (.pair a b)
    pure (wrapDo s!"{v}.first = {ppArg x}; {v}.second = {ppArg y};")
  | _, _, .unpair a b, (x, y, _), (p, _) => do
    noteTy (.pair a b)
    let (dp, vp) ← bindLocal (.pair a b) (ppArg p) "_up"
    pure (wrapDo s!"{dp} {x} = {vp}.first; {y} = {vp}.second;")
  | _, _, .bitcast s u _, (v, _), (a, _) => do
    noteTy s
    noteTy u
    let n := s.size
    if n == 0 then
      pure s!"  (void)({ppArg a}); {v} = {ppZeroInit u};\n"
    else
      let nw := (n + 63) / 64
      let pk ← freshScratch "_bc"
      let pks ← emitPackAux pk 0 s (ppArg a)
      let upks ← emitUnpackAux pk 0 u v
      pure (wrapDo s!"uint64_t {pk}[{nw}] = \{0}; {pks} {upks}")
  | _, _, .shufd t imm, (v, _), (a, _) => emitSimdOp "shufd" t v (ppArg a) none (some imm.toNat)
  | _, _, .shufb t, (v, _), (a, b, _) => emitSimdOp "shufb" t v (ppArg a) (some (ppArg b)) none
  | _, _, .alignr t imm, (v, _), (hi, lo, _) =>
    emitSimdOp "alignr" t v (ppArg hi) (some (ppArg lo)) (some imm.toNat)
  | _, _, .blendw t imm, (v, _), (a, b, _) =>
    emitSimdOp "blendw" t v (ppArg a) (some (ppArg b)) (some imm.toNat)
  | _, _, .sha256rnds2, (v, _), (cdgh, abef, wk, _) =>
    emitShaOp "tqbe_sha256rnds2" v [ppArg cdgh, ppArg abef, ppArg wk]
  | _, _, .sha256msg1, (v, _), (w0123, w4, _) =>
    emitShaOp "tqbe_sha256msg1" v [ppArg w0123, ppArg w4]
  | _, _, .sha256msg2, (v, _), (sums, w, _) =>
    emitShaOp "tqbe_sha256msg2" v [ppArg sums, ppArg w]
  | _, _, .pcmpMask op t, (v, _), (a, b, _) =>
    wrapDo <$> emitPcmpMaskOp op t v (ppArg a) (ppArg b)
  | _, _, .vmovemask t, (v, _), (a, _) =>
    emitVmovemaskOp t v (ppArg a)
  | _, _, .splat s dstTy, (v, _), (a, _) =>
    emitSplatOp s dstTy v (ppArg a)
  | _, _, .insertLane vecTy elemTy i, (v, _), (a, b, _) =>
    emitInsertLaneOp vecTy elemTy i v (ppArg a) (ppArg b)
  | _, _, .extractLane vecTy elemTy i, (v, _), (a, _) =>
    emitExtractLaneOp vecTy elemTy i v (ppArg a)
  | _, _, .perm128 t imm, (v, _), (a, b, _) =>
    emitPerm128Op t imm v (ppArg a) (ppArg b)
  | _, _, .permd idxTy t, (v, _), (idx, src, _) =>
    emitPermdOp idxTy t v (ppArg idx) (ppArg src)
  | _, _, .fadd t, (v, _), (a, b, _) =>
    wrapDo <$> emitFloatOp "fadd" none t v [ppArg a, ppArg b]
  | _, _, .fsub t, (v, _), (a, b, _) =>
    wrapDo <$> emitFloatOp "fsub" none t v [ppArg a, ppArg b]
  | _, _, .fmul t, (v, _), (a, b, _) =>
    wrapDo <$> emitFloatOp "fmul" none t v [ppArg a, ppArg b]
  | _, _, .fdiv t, (v, _), (a, b, _) =>
    wrapDo <$> emitFloatOp "fdiv" none t v [ppArg a, ppArg b]
  | _, _, .ffma t, (v, _), (a, b, c, _) =>
    wrapDo <$> emitFloatOp "ffma" none t v [ppArg a, ppArg b, ppArg c]
  | _, _, .fsqrt t, (v, _), (a, _) =>
    wrapDo <$> emitFloatOp "fsqrt" none t v [ppArg a]
  | _, _, .fneg t, (v, _), (a, _) =>
    wrapDo <$> emitFloatOp "fneg" none t v [ppArg a]
  | _, _, .fabs t, (v, _), (a, _) =>
    wrapDo <$> emitFloatOp "fabs" none t v [ppArg a]
  | _, _, .fcmp op t m _, (v, _), (a, b, _) => do
    noteTy m
    wrapDo <$> emitFloatOp "fcmp" (some op) t v [ppArg a, ppArg b]
  | _, _, .fptoui f n, (v, _), (a, _) => do
    noteTy (.bits n)
    noteTy (.float f)
    let fc := match f with | .h => "f16" | .s => "f32" | .d => "f64" | .q => "f128"
    if n == 0 then
      pure s!"  (void)tqbe_{fc}_to_u64_w({ppArg a}, 0U); {v} = (tqbe_bits_0_t)\{0};\n"
    else if n <= 64 then
      pure s!"  {v} = ({ppTy (.bits n)})tqbe_{fc}_to_u64_w({ppArg a}, {n}U);\n"
    else
      pure (wrapDo s!"tqbe_{fc}_to_bv_u({ppArg a}, {v}.data, {n}U);")
  | _, _, .fptosi f n, (v, _), (a, _) => do
    noteTy (.bits n)
    noteTy (.float f)
    let fc := match f with | .h => "f16" | .s => "f32" | .d => "f64" | .q => "f128"
    if n == 0 then
      pure s!"  (void)tqbe_{fc}_to_s64_w({ppArg a}, 0U); {v} = (tqbe_bits_0_t)\{0};\n"
    else if n <= 64 then
      pure s!"  {v} = ({ppTy (.bits n)})tqbe_{fc}_to_s64_w({ppArg a}, {n}U);\n"
    else
      pure (wrapDo s!"tqbe_{fc}_to_bv_s({ppArg a}, {v}.data, {n}U);")
  | _, _, .uitofp n f, (v, _), (a, _) => do
    noteTy (.bits n)
    noteTy (.float f)
    let fbits := f.width
    if n == 0 then
      pure s!"  (void)({ppArg a}); {v} = {ppZeroInit (.float f)};\n"
    else if n <= 64 then
      pure s!"  {v} = tqbe_u_to_f{fbits}_u64((uint64_t)({ppArg a}));\n"
    else
      let (da, va) ← bindLocal (.bits n) (ppArg a) "_uf"
      let fn := if f == .q then "tqbe_bv_to_f128_val" else s!"tqbe_bv_to_f{fbits}"
      pure (wrapDo s!"{da} {v} = {fn}({va}.data, {n}U);")
  | _, _, .sitofp n f, (v, _), (a, _) => do
    noteTy (.bits n)
    noteTy (.float f)
    let fbits := f.width
    if n == 0 then
      pure s!"  (void)({ppArg a}); {v} = {ppZeroInit (.float f)};\n"
    else if n <= 64 then
      pure s!"  {v} = tqbe_s_to_f{fbits}_u64({n}U, (uint64_t)({ppArg a}));\n"
    else
      let (da, va) ← bindLocal (.bits n) (ppArg a) "_sf"
      pure (wrapDo s!"{da} {v} = tqbe_bv_sto_f{fbits}({va}.data, {n}U);")
  | _, _, .fcvt src dst, (v, _), (a, _) => do
    noteTy (.float src)
    noteTy (.float dst)
    pure s!"  {v} = tqbe_fcvt_{ppFmtChar src}_{ppFmtChar dst}({ppArg a});\n"
  | _, _, .prefetch _, _, (a, _) => pure s!"  (void)({ppArg a});\n"

/-- Render a native-ABI C99 call statement (no artificial `Mem&` arg). -/
def ppAssignCall : (bs : List Ty) → Tup SV bs → String → List String → EmitM String
  | [], _, callee, args => do
    let argStr := String.intercalate ", " args
    pure s!"  (void){callee}({argStr});\n"
  | [b], (v, _), callee, args => do
    noteTy b
    let argStr := String.intercalate ", " args
    pure s!"  {v} = {callee}({argStr});\n"
  | bs, outs, callee, args => do
    noteRet bs
    let argStr := String.intercalate ", " args
    let rvar ← freshScratch "_cr"
    let assigns := (ppTupVars outs).zipIdx.map fun (v, i) => s!"{v} = {rvar}._{i};"
    let stmt := s!"{ppRetTy bs} {rvar} = {callee}({argStr}); " ++ String.intercalate " " assigns
    pure (wrapDo stmt)

/-- Render a native-ABI C99 `callTable` indirect dispatch via a `static const` function-pointer
table with explicit unsigned bounds check (`TQBE_C_UB` on empty or out-of-bounds index). -/
def ppAssignCallTable (tbl : CallTable) (as bs : List Ty) (outs : Tup SV bs)
    (idxExpr : String) (args : List String) (symMap : SymMap) : EmitM String := do
  for t in as do noteTy t
  for t in bs do noteTy t
  if bs.length >= 2 then noteRet bs
  if tbl.targets.isEmpty then
    let voids := s!"(void)({idxExpr});" :: args.map (fun a => s!"(void)({a});")
    pure (wrapDo (String.intercalate " " voids ++ " TQBE_C_UB(\"callTable out of bounds\");"))
  else
    let fnTy ← freshScratch "_ctf"
    let tblVar ← freshScratch "_ct"
    let idxVar ← freshScratch "_cti"
    let paramTys := if as.isEmpty then "void" else String.intercalate ", " (as.map ppTy)
    let retTy := ppRetTy bs
    let entries := String.intercalate ", " (tbl.targets.map symMap)
    let n := tbl.targets.length
    let argStr := String.intercalate ", " args
    let callExpr := s!"{tblVar}[{idxVar}]({argStr})"
    let callStmt ← match bs, outs with
      | [], _ => pure s!"(void){callExpr};"
      | [_], (v, _) => pure s!"{v} = {callExpr};"
      | _, _ =>
        let rvar ← freshScratch "_cr"
        let assigns := (ppTupVars outs).zipIdx.map fun (v, i) => s!"{v} = {rvar}._{i};"
        pure (s!"{retTy} {rvar} = {callExpr}; " ++ String.intercalate " " assigns)
    let body :=
      s!"typedef {retTy} (*{fnTy})({paramTys}); " ++
      s!"static const {fnTy} {tblVar}[{n}] = \{{entries}}; " ++
      s!"uint32_t {idxVar} = (uint32_t)({idxExpr}); " ++
      s!"if ({idxVar} >= {n}U) \{ TQBE_C_UB(\"callTable out of bounds\"); } " ++
      callStmt
    pure (wrapDo body)

/-- Render a C99 return statement from a tuple of result arguments. -/
def ppRetStmt : (rs : List Ty) → Tup (Arg SV) rs → EmitM String
  | [], _ => pure "  return;\n"
  | [r], (a, _) => do
    noteTy r
    pure s!"  return {ppArg a};\n"
  | rs, vs => do
    noteRet rs
    let rv ← freshScratch "_rv"
    let assigns := (ppArgsList vs).zipIdx.map fun (a, i) => s!"{rv}._{i} = {a};"
    let stmt := s!"{ppRetTy rs} {rv} = {ppRetZeroInit rs}; "
      ++ String.intercalate " " assigns ++ s!" return {rv};"
    pure (wrapDo stmt)

/-- Record a jump target ID in the active expression's jump set. -/
def recordJump (lid : Nat) : EmitM Unit :=
  modify fun st =>
    if st.curJumps.contains lid then st else { st with curJumps := st.curJumps.push lid }

/-- Pair block parameter types/names with their rendered jump arguments. -/
def collectJumpPairs : (ts : List Ty) → Tup SV ts → Tup (Arg SV) ts →
    List (Ty × String × String)
  | [], _, _ => []
  | t :: ts, (p, ps), (a, as) => (t, p, ppArg a) :: collectJumpPairs ts ps as

/-- Render simultaneous assignments to block parameters before a `goto`. -/
def ppJumpArgs {ts : List Ty} (ps : Tup SV ts) (as : Tup (Arg SV) ts) : EmitM String := do
  let pairs := (collectJumpPairs ts ps as).filter fun (_, p, a) => p != a
  match pairs with
  | [] => pure ""
  | [(_, p, a)] => pure s!"  {p} = {a};\n"
  | _ =>
    for (t, _, _) in pairs do noteTy t
    let mut tmps : List String := []
    let mut assigns : List String := []
    for (t, p, a) in pairs do
      let j ← freshScratch "_j"
      tmps := tmps ++ [s!"    {ppTy t} {j} = {a};"]
      assigns := assigns ++ [s!"    {p} = {j};"]
    pure ("  do {\n" ++ String.intercalate "\n" tmps ++ "\n"
      ++ String.intercalate "\n" assigns ++ "\n  } while (0);\n")

/-- Emit `load t addr` into `out`. -/
def emitLoad (t : Ty) (out addr : String) : EmitM String := do
  noteTy t
  match t with
  | .bool => pure s!"  {out} = tqbe_load_bool((uint64_t)({addr}));\n"
  | .bits n =>
    if n == 0 then pure s!"  (void)({addr}); {out} = (tqbe_bits_0_t)\{0};\n"
    else if n <= 64 then
      pure s!"  {out} = ({ppTy t})tqbe_load_u64((uint64_t)({addr}), {n}U);\n"
    else pure s!"  tqbe_load_bv({out}.data, (uint64_t)({addr}), {n}U);\n"
  | .float .h =>
    pure s!"  {out} = tqbe_u16_to_f16((uint16_t)tqbe_load_u64((uint64_t)({addr}), 16U));\n"
  | .float .s =>
    pure s!"  {out} = tqbe_u32_to_f32((uint32_t)tqbe_load_u64((uint64_t)({addr}), 32U));\n"
  | .float .d => pure s!"  {out} = tqbe_u64_to_f64(tqbe_load_u64((uint64_t)({addr}), 64U));\n"
  | .float .q => pure s!"  tqbe_load_bv({out}.data, (uint64_t)({addr}), 128U);\n"
  | .pair _ _ =>
    let n := t.size
    if n == 0 then pure s!"  (void)({addr}); {out} = {ppZeroInit t};\n"
    else
      let nw := (n + 63) / 64
      let lb ← freshScratch "_lb"
      let upks ← emitUnpackAux lb 0 t out
      let stmt := s!"uint64_t {lb}[{nw}] = \{0}; tqbe_load_bv({lb}, (uint64_t)({addr}), {n}U);"
      pure (wrapDo s!"{stmt} {upks}")

/-- Emit `store t val addr`. -/
def emitStore (t : Ty) (val addr : String) : EmitM String := do
  noteTy t
  let n := t.size
  if n == 0 then pure s!"  (void)({val}); (void)({addr});\n"
  else
    match t with
    | .bool => pure s!"  tqbe_store_u64((uint64_t)({addr}), ({val}) ? 1ULL : 0ULL, 1U);\n"
    | .bits _ =>
      if n <= 64 then pure s!"  tqbe_store_u64((uint64_t)({addr}), (uint64_t)({val}), {n}U);\n"
      else
        let (ds, vs) ← bindLocal t val "_sv"
        pure (wrapDo s!"{ds} tqbe_store_bv((uint64_t)({addr}), {vs}.data, {n}U);")
    | .float .h =>
      pure s!"  tqbe_store_u64((uint64_t)({addr}), (uint64_t)({val}).raw, 16U);\n"
    | .float .s =>
      pure s!"  tqbe_store_u64((uint64_t)({addr}), (uint64_t)tqbe_f32_to_u32({val}), 32U);\n"
    | .float .d => pure s!"  tqbe_store_u64((uint64_t)({addr}), tqbe_f64_to_u64({val}), 64U);\n"
    | .float .q =>
      let (ds, vs) ← bindLocal t val "_sv"
      pure (wrapDo s!"{ds} tqbe_store_bv((uint64_t)({addr}), {vs}.data, 128U);")
    | .pair _ _ =>
      let nw := (n + 63) / 64
      let sb ← freshScratch "_sb"
      let pks ← emitPackAux sb 0 t val
      let decl := s!"uint64_t {sb}[{nw}] = \{0};"
      pure (wrapDo s!"{decl} {pks} tqbe_store_bv((uint64_t)({addr}), {sb}, {n}U);")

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

mutual
  /-- Directly emit C99 statements from a PHOAS `Expr SV SL rs`. -/
  def ppE (symMap : SymMap) {rs : List Ty} : Expr SV SL rs → EmitM String
    | .let_ (ts := ts) op k => do
      let outs ← freshTup ts
      let s ← ppOpCode op.code outs op.args
      let rest ← ppE symMap (k outs)
      pure (s ++ rest)
    | .roAddr sym k => do
      let out ← freshVar i64
      let s := s!"  {out} = (uint64_t)(uintptr_t)({symMap sym});\n"
      let rest ← ppE symMap (k out)
      pure (s ++ rest)
    | .load t a k => do
      let out ← freshVar t
      let s ← emitLoad t out (ppArg a)
      let rest ← ppE symMap (k out)
      pure (s ++ rest)
    | .store (t := t) v a k => do
      let s ← emitStore t (ppArg v) (ppArg a)
      let rest ← ppE symMap k
      pure (s ++ rest)
    | .call f (bs := bs) args k _ => do
      let outs ← freshTup bs
      let s ← ppAssignCall bs outs (symMap f) (ppArgsList args)
      let rest ← ppE symMap (k outs)
      pure (s ++ rest)
    | .callTable tbl (as := as) (bs := bs) idx args k => do
      let outs ← freshTup bs
      let s ← ppAssignCallTable tbl as bs outs (ppArg idx) (ppArgsList args) symMap
      let rest ← ppE symMap (k outs)
      pure (s ++ rest)
    | .stackalloc size align (ts := ts) body k => do
      if !checkStackAllocOk size align then
        pure "  TQBE_C_UB(\"invalid stackalloc\");\n"
      else
        let outs ← freshTup ts
        let (exitId, exitLbl) ← freshLabel
        let done : SL ts := (exitId, exitLbl, outs)
        let pVar ← freshVar i64
        let buf ← freshStackBuf
        let sz := max 1 size
        let savedBlocks := (← get).blocks
        let savedJumps := (← get).curJumps
        modify fun st => { st with blocks := #[], curJumps := #[] }
        let bodyEntry ← ppE symMap (body pVar done)
        let stBody ← get
        let liveBodyBlocks :=
          PrintUtil.liveSortedBlocks Block.id Block.outJumps stBody.blocks stBody.curJumps
        set { stBody with blocks := savedBlocks, curJumps := savedJumps }
        let bodyBlocksStr := String.join <| liveBodyBlocks.map fun blk =>
          s!"{blk.label}:\n{blk.body}"
        let header :=
          s!"  \{\n    TQBE_ALIGNED({align}) uint8_t {buf}[{sz}] = \{0};\n" ++
          s!"    {pVar} = (uint64_t)(uintptr_t){buf};\n"
        let blockStr := header ++ bodyEntry ++ bodyBlocksStr ++ "  }\n"
        let exitUsed := stBody.curJumps.contains exitId ||
          liveBodyBlocks.any fun b => b.outJumps.contains exitId
        if exitUsed then
          let rest ← ppE symMap (k outs)
          pure (blockStr ++ s!"  {exitLbl}: ;\n" ++ rest)
        else
          pure blockStr
    | .jnz c t e => do
      let st ← ppE symMap t
      let se ← ppE symMap e
      pure (s!"  if ({ppArg c}) " ++ "{\n" ++ st ++ "  } else {\n" ++ se ++ "  }\n")
    | .jump j args => do
      recordJump j.1
      let ja ← ppJumpArgs j.2.2 args
      pure (ja ++ s!"  goto {j.2.1};\n")
    | .ret vs => ppRetStmt rs vs
    | .exit (as := as) f args => emitExit f as args
    | .hlt => pure "  TQBE_C_HLT();\n"
    | .group (sig := sig) bodies k => do
      let ls ← allocLabels sig
      ppB symMap ls (bodies ls)
      ppE symMap (k ls)

  /-- Emit all blocks of a mutually recursive PHOAS `Blocks SV SL rs sig`. -/
  def ppB (symMap : SymMap) {rs : List Ty} :
      {sig : List (List Ty)} → Tup SL sig → Blocks SV SL rs sig → EmitM Unit
    | [], _, .nil => pure ()
    | _ :: _, (l, ls), .cons b bs => do
      let savedJumps := (← get).curJumps
      modify fun st => { st with curJumps := #[] }
      let bodyStr ← ppE symMap (b l.2.2)
      let blkJumps := (← get).curJumps
      modify fun st =>
        { st with
          curJumps := savedJumps
          blocks := st.blocks.push
            { id := l.1, label := l.2.1, body := bodyStr, outJumps := blkJumps } }
      ppB symMap ls bs
end

/-- Compute block IDs reachable from entry jumps to avoid `-Wunused-label`. -/
def reachableBlockIds (blocks : Array Block) (seeds : Array Nat) : Array Nat :=
  (PrintUtil.liveBlockSet Block.id Block.outJumps blocks seeds).toArray

/-- Format C99 native-ABI function parameter declarations (empty list emits `void`),
parameter suppression statements, and non-full-width bitvector normalization statements. -/
def ppFnSigParams (as : List Ty) : String × List String × List String :=
  if as.isEmpty then
    ("void", [], [])
  else
    let (decls, voids, norms) := as.zipIdx.foldr (fun (t, i) (ds, vs, ns) =>
      let p := s!"p{i}"
      let norm := match t with
        | .bits n =>
          if n > 0 && n < 64 && n != 8 && n != 16 && n != 32 then
            [s!"  {p} = ({ppTy t})tqbe_u_norm({n}U, (uint64_t){p});\n"]
          else []
        | _ => []
      (s!"{ppTy t} {p}" :: ds, s!"  (void){p};\n" :: vs, norm ++ ns)
    ) ([], [], [])
    (String.intercalate ", " decls, voids, norms)

/-- Construct initial parameter names `p0, p1, ...`. -/
def allocEntryParams : (idx : Nat) → (ts : List Ty) → Tup SV ts
  | _, [] => PUnit.unit
  | idx, _ :: ts => (s!"p{idx}", allocEntryParams (idx + 1) ts)

/-- Render a forward declaration for a single `Fn` (native C99 ABI). -/
def ppFnDecl (symMap : SymMap := baseMangle) (fn : Fn) : String :=
  let (paramStr, _, _) := ppFnSigParams fn.as
  s!"{ppRetTy fn.rs} {symMap fn.name}({paramStr});\n"

/-- Render a forward declaration for an `Extern` (native C99 ABI). -/
def ppExternDecl (symMap : SymMap := baseMangle) (ex : Extern) : String :=
  let (paramStr, _, _) := ppFnSigParams ex.as
  s!"{ppRetTy ex.rs} {symMap ex.name}({paramStr});\n"

/-- Render a C99 function body together with accumulated `usedTys`/`usedRets`. -/
def ppFnWithTypes (symMap : SymMap := baseMangle) (fn : Fn) :
    String × List Ty × List (List Ty) :=
  let (paramStr, paramVoids, paramNorms) := ppFnSigParams fn.as
  let initParams := allocEntryParams 0 fn.as
  let initSt : EmitState := {
    usedTys := (fn.as ++ fn.rs).toArray
    usedRets := if fn.rs.length < 2 then #[] else #[fn.rs]
  }
  let (entryBody, st) := (ppE symMap (fn.body SV SL initParams)).run initSt
  let declsStr := String.intercalate "\n" st.decls.toList
  let declBlock := if st.decls.isEmpty then "" else declsStr ++ "\n"
  let sortedBlocks := PrintUtil.liveSortedBlocks Block.id Block.outJumps st.blocks st.curJumps
  let blocksStr := String.join <| sortedBlocks.map fun blk => s!"{blk.label}:\n{blk.body}"
  let preStr := String.join paramVoids ++ String.join paramNorms
  let defStr := s!"{ppRetTy fn.rs} {symMap fn.name}({paramStr}) " ++ "{\n"
    ++ preStr ++ declBlock ++ entryBody ++ blocksStr ++ "  TQBE_C_UB(\"fallthrough\");\n}\n"
  (defStr, st.usedTys.toList, st.usedRets.toList)

/-- Render a C99 function definition directly from a PHOAS `Fn` (using `tqbe_rt.h`). -/
def ppFn (symMap : SymMap := baseMangle) (fn : Fn) : String :=
  (ppFnWithTypes symMap fn).1

/-- Render a standalone pure C99/C++20 `extern "C"` header with optional symbol prefix `pfx`. -/
def ppHeaderPrefixed (pfx : String) (fns : List Fn) : Except String String := do
  let symMap ← buildSymMapPrefixed (fns.map (fun f => (f.name, pfx))) pfx
  let allTys := fns.foldl (fun acc f => acc ++ f.as ++ f.rs) []
  let allRets := fns.map Fn.rs
  let tyDecls := emitTypeDecls true allTys allRets
  let fnDecls := String.join (fns.map (ppFnDecl symMap))
  let hdr := "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n\n"
    ++ "#ifdef __cplusplus\nextern \"C\" {\n#endif\n\n"
  let ftr := "\n#ifdef __cplusplus\n}\n#endif\n"
  pure (hdr ++ tyDecls ++ fnDecls ++ ftr)

/-- Render a standalone pure C99/C++20 `extern "C"` header for a list of `Fn`s. -/
def ppHeader (fns : List Fn) : Except String String :=
  ppHeaderPrefixed "" fns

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

/-- Render a standalone pure C99/C++20 `extern "C"` header for a `LeanQbe.T.Module`. -/
def ppTHeader (M : Module) : Except String String :=
  ppTHeaderPrefixed "" "" M

/-- Render a wrapping-safe C99 translation unit with optional symbol prefix `pfx`. -/
def ppModulePrefixed (pfx : String) (fns : List Fn) : Except String String := do
  let symMap ← buildSymMapPrefixed (fns.map (fun f => (f.name, pfx))) pfx
  let rendered := fns.map (ppFnWithTypes symMap)
  let defs := rendered.map (·.1)
  let allTys := rendered.foldl (fun acc (_, ts, _) => acc ++ ts) []
  let allRets := rendered.foldl (fun acc (_, _, rs) => acc ++ rs) []
  let tyDecls := emitTypeDecls false allTys allRets
  let fnDecls := String.join (fns.map (ppFnDecl symMap))
  let hdr := "#include \"tqbe_rt.h\"\n\n"
  let sep := if fns.isEmpty then "" else "\n"
  pure (hdr ++ tyDecls ++ fnDecls ++ sep ++ String.intercalate "\n" defs)

/-- Render a standalone wrapping-safe C99 translation unit for a list of `Fn`s. -/
def ppModule (fns : List Fn) : Except String String :=
  ppModulePrefixed "" fns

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

/-- Render a `LeanQbe.T.Module` wrapping-safe C99 TU with optional `fnPfx` / `extPfx`. -/
def ppTModulePrefixed (fnPfx : String) (extPfx : String := "") (M : Module) :
    Except String String := do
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
  let roDecls := if M.rodata.isEmpty then ""
    else String.intercalate "\n" (M.rodata.map (ppRodataDef symMap)) ++ "\n"
  let extDecls := String.join (M.externs.map (ppExternDecl symMap))
  let fnDecls := String.join (M.fns.map (ppFnDecl symMap))
  let decls := extDecls ++ fnDecls
  let hdr := "#include \"tqbe_rt.h\"\n\n"
  let sep := if decls.isEmpty || M.fns.isEmpty then "" else "\n"
  pure (hdr ++ tyDecls ++ roDecls ++ decls ++ sep ++ String.intercalate "\n" defs)

/-- Render a standalone wrapping-safe C99 translation unit for a `LeanQbe.T.Module`. -/
def ppTModule (M : Module) : Except String String :=
  ppTModulePrefixed "" "" M

end LeanQbe.T.PrintC

end
