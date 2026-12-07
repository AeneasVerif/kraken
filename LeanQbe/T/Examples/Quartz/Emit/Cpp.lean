/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Emit.Sv

/-!
# Quartz C++ Emitters (`Quartz.Emit.Cpp`)

Pure C++ code generators over the Quartz AST (ported from `mit-plv/quartz`
`lang/cpp.v`), supporting two dialects through one unified emitter:
- `CppDialect.upstreamBitInt` (`ppUpstream`, `ppUpstreamRaw`,
  `ppUpstreamTestDriver`): exact `cpp.v` mirror using C++23
  `unsigned _BitInt(N)`, `[[no_unique_address]]`, `std::variant`,
  `std::array`, and `at0`/`slu`/`sru`/`srs` (forbidding `$` in identifiers and
  allowing `Array Unit` / `Struct` with `Unit` fields / top-level `Unit`).
- `CppDialect.cpp17Portable` (`ppCpp17`, `ppCpp17Raw`, `ppCpp17TestDriver`,
  `ppSeqCpp17Driver`): ISO C++17 portable emitter compiling cleanly with
  `g++ -std=c++17 -Wall -Wextra -Werror` using arbitrary-width `QBits<N>` and
  `QUnit`, supporting arbitrary bitwidths and cycle-by-cycle `QSeqModule`
  simulation parity.

Also proves (`<= std3`, plain `public section`) that `wrapPack` preserves both
`QFns.interp` (`QType.pack`) and `QFns.Wf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Emit

@[expose] public section

namespace EmitCpp

open Pp

/-- Target C++ emitter dialect. -/
inductive CppDialect where
  | upstreamBitInt
  | cpp17Portable
  deriving DecidableEq, Repr, BEq

/-- C++23 reserved keywords (matching `cpp.v` L31-38). -/
def cppReservedWords : List String := [
  "alignas", "alignof", "auto", "bool", "break", "case", "char", "const", "constexpr",
  "continue", "default", "do", "double", "else", "enum", "extern", "false", "float", "for",
  "goto", "if", "inline", "int", "long", "nullptr", "register", "restrict", "return", "short",
  "signed", "sizeof", "static", "static_assert", "struct", "switch", "thread_local", "true",
  "typedef", "typeof", "typeof_unqual", "union", "unsigned", "void", "volatile", "while",
  "asm", "fortran", "catch", "char8_t", "char16_t", "char32_t", "class", "concept",
  "consteval", "constinit", "const_cast", "decltype", "delete", "dynamic_cast", "explicit",
  "export", "friend", "mutable", "namespace", "new", "noexcept", "operator", "private",
  "protected", "public", "reinterpret_cast", "requires", "static_cast", "template", "this",
  "throw", "try", "typeid", "typename", "using", "virtual", "wchar_t"
]

/-- Fast C++ reserved-word lookup partitioned by first character. -/
def isCppReserved (s : String) : Bool :=
  match s.toList with
  | 'a' :: _ => ["alignas", "alignof", "auto", "asm"].any (· == s)
  | 'b' :: _ => ["bool", "break"].any (· == s)
  | 'c' :: _ => [
      "case", "char", "const", "constexpr", "continue", "catch", "char8_t",
      "char16_t", "char32_t", "class", "concept", "consteval", "constinit",
      "const_cast"
    ].any (· == s)
  | 'd' :: _ => [
      "default", "do", "double", "decltype", "delete", "dynamic_cast"
    ].any (· == s)
  | 'e' :: _ => ["else", "enum", "extern", "explicit", "export"].any (· == s)
  | 'f' :: _ => ["false", "float", "for", "fortran", "friend"].any (· == s)
  | 'g' :: _ => s == "goto"
  | 'i' :: _ => ["if", "inline", "int"].any (· == s)
  | 'l' :: _ => s == "long"
  | 'm' :: _ => s == "mutable"
  | 'n' :: _ => ["nullptr", "namespace", "new", "noexcept"].any (· == s)
  | 'o' :: _ => s == "operator"
  | 'p' :: _ => ["private", "protected", "public"].any (· == s)
  | 'r' :: _ => [
      "register", "restrict", "return", "reinterpret_cast", "requires"
    ].any (· == s)
  | 's' :: _ => [
      "short", "signed", "sizeof", "static", "static_assert", "struct", "switch",
      "static_cast"
    ].any (· == s)
  | 't' :: _ => [
      "thread_local", "true", "typedef", "typeof", "typeof_unqual", "template",
      "this", "throw", "try", "typeid", "typename"
    ].any (· == s)
  | 'u' :: _ => ["union", "unsigned", "using"].any (· == s)
  | 'v' :: _ => ["void", "volatile", "virtual"].any (· == s)
  | 'w' :: _ => ["while", "wchar_t"].any (· == s)
  | _ => false

/-- Emit a compile-time error marker for the selected C++ dialect. -/
def errDirective (d : CppDialect) (msg : String) : String :=
  match d with
  | .upstreamBitInt => "`error \"" ++ msg ++ "\" "
  | .cpp17Portable => "static_assert(false, \"" ++ msg ++ "\"); "

/-- C++ identifier tail character check (`[A-Za-z0-9_]*`, forbidding `$`). -/
def validIdentTail : List Char → Bool
  | [] => true
  | c :: cs => (isAsciiAlpha c || isAsciiDigit c || c == '_') && validIdentTail cs

/-- Validate a C++ identifier (`cpp.v` L26-42). -/
def validIdent (d : CppDialect) (s : String) : String :=
  match s.toList with
  | [] => errDirective d "empty name"
  | c :: cs =>
      if isCppReserved s then
        errDirective d ("reserved name: " ++ s)
      else if (isAsciiAlpha c || c == '_') && validIdentTail cs then
        ""
      else
        errDirective d ("invalid name: " ++ s)

/-- Shallow C++ type well-formedness check (`cpp.v` L46-56). -/
def validTypeShallow (d : CppDialect) : QType → String
  | .bits _ => ""
  | .pair a b =>
      if a.size == 0 || b.size == 0 then
        errDirective d "pair component must have positive size"
      else ""
  | .either a b =>
      if a.size == 0 && b.size == 0 then
        errDirective d "one Either side must have positive size"
      else ""
  | .struct name nts => validIdent d (mangleStructName name nts)
  | .array _ _ => ""

/-- Render a C++ type for `d`. -/
def ppType (d : CppDialect) (t : QType) : String :=
  validTypeShallow d t ++
  match d, t with
  | .upstreamBitInt, .bits 0 => "unit"
  | .upstreamBitInt, .bits sz => s!"unsigned _BitInt({sz})"
  | .cpp17Portable, .bits 0 => "QUnit"
  | .cpp17Portable, .bits sz => s!"QBits<{sz}>"
  | _, .pair a b => s!"std::pair<{ppType d a}, {ppType d b}>"
  | _, .either a b => s!"std::variant<{ppType d a}, {ppType d b}>"
  | _, .struct name nts => mangleStructName name nts
  | _, .array t' sz => s!"std::array<{ppType d t'}, {sz}>"

/-- Render a C++ `struct { ... }` body. -/
def ppStruct (d : CppDialect) (nts : QStruct) : String :=
  let dupErr :=
    if QStruct.fieldNamesDistinct nts then ""
    else errDirective d "duplicate struct field"
  let attr := match d with
    | .upstreamBitInt => "[[no_unique_address]] "
    | .cpp17Portable => ""
  let body := nts.foldr
    (fun (n, t') acc =>
      validIdent d n ++ attr ++ ppType d t' ++ " " ++ n ++ "; " ++ acc)
    ""
  dupErr ++ "struct { " ++ body ++ "}"

/-- Render a C++ `typedef` for a struct type. -/
def ppTypedef (d : CppDialect) (name : String) (nts : QStruct) : String :=
  "typedef " ++ ppStruct d nts ++ " " ++ name ++ ";\n"

/-- Render `typedef`s for all topologically sorted struct types in `ts`. -/
def ppTypedefs (d : CppDialect) : List QType → String
  | [] => ""
  | .struct n nts :: ts => ppTypedef d (mangleStructName n nts) nts ++ ppTypedefs d ts
  | _ :: ts => ppTypedefs d ts

/-- Render a `QVec` literal in C++ element-`0`-first order. -/
def ppArrayConstWith {t' : QType} (ppElem : t'.interp → String) :
    {n : Nat} → QVec t'.interp n → String
  | 0, .nil => ""
  | 1, .cons hd .nil => ppElem hd
  | _ + 2, .cons hd tl => ppElem hd ++ ", " ++ ppArrayConstWith ppElem tl

mutual
  /-- Render a Quartz constant in C++ syntax for `d`. -/
  def ppConst (d : CppDialect) : (t : QType) → t.interp → String
    | .bits 0, _ =>
        match d with
        | .upstreamBitInt => "unit{}"
        | .cpp17Portable => "QUnit{}"
    | .bits sz, v =>
        match d with
        | .upstreamBitInt =>
            if v.toNat == 0 then s!"(unsigned _BitInt({sz}))0ULL"
            else if sz ≤ 64 then s!"(unsigned _BitInt({sz})){v.toNat}ULL"
            else s!"bitint_from_hex<{sz}>(\"{natToHex v.toNat}\")"
        | .cpp17Portable =>
            if v.toNat == 0 then s!"QBits<{sz}>\{}"
            else if sz ≤ 64 then s!"QBits<{sz}>(0x{natToHex v.toNat}ULL)"
            else s!"QBits<{sz}>::fromHex(\"{natToHex v.toNat}\")"
    | .pair a b, (x, y) =>
        s!"std::make_pair({ppConst d a x}, {ppConst d b y})"
    | .either a b, Sum.inl v =>
        s!"std::variant<{ppType d a}, {ppType d b}>(std::in_place_index<0>, {ppConst d a v})"
    | .either a b, Sum.inr v =>
        s!"std::variant<{ppType d a}, {ppType d b}>(std::in_place_index<1>, {ppConst d b v})"
    | .struct name nts, s =>
        mangleStructName name nts ++ "{ " ++ ppStructVal d nts s ++ " }"
    | .array t' n, v =>
        match d, n with
        | .cpp17Portable, 0 => ppType d (.array t' 0) ++ "{}"
        | .cpp17Portable, _ => ppType d (.array t' n) ++ "{{ " ++
            ppArrayConstWith (ppConst d t') v ++ " }}"
        | .upstreamBitInt, _ => ppType d (.array t' n) ++ "{ " ++
            ppArrayConstWith (ppConst d t') v ++ " }"

  /-- Render C++ struct literal fields (designated for C++23, positional for C++17). -/
  def ppStructVal (d : CppDialect) : (fs : QStruct) → QType.interpStruct fs → String
    | [], _ => ""
    | [(n, t')], (v, _) =>
        match d with
        | .upstreamBitInt => s!".{n}={ppConst d t' v}"
        | .cpp17Portable => ppConst d t' v
    | (n, t') :: rest, (v, vs) =>
        let item := match d with
          | .upstreamBitInt => s!".{n}={ppConst d t' v}"
          | .cpp17Portable => ppConst d t' v
        s!"{item}, {ppStructVal d rest vs}"
end

/-- Render a C++ field/array projection or lvalue update path. -/
def ppHole (d : CppDialect) (C : QPath) (base idx : String) : String :=
  match C with
  | .hole => base
  | .pairL t1 _ => ppHole d t1 (base ++ ".first") idx
  | .pairR _ t2 => ppHole d t2 (base ++ ".second") idx
  | .struct _ _ n t _ => ppHole d t (base ++ "." ++ n) idx
  | .array _ t _ =>
      let idxExpr := match d with
        | .upstreamBitInt => s!"{idx}.first"
        | .cpp17Portable => s!"qToSizeT(({idx}).first)"
      let nextIdx := match d with
        | .upstreamBitInt => s!"{idx}.second"
        | .cpp17Portable => s!"({idx}).second"
      ppHole d t s!"at0({base}, {idxExpr})" nextIdx

/-- Render a unary operator in C++. -/
def ppUnop (d : CppDialect) {t1 t2 : QType} (op : QUnop t1 t2) (e1Str : String) : String :=
  match d with
  | .upstreamBitInt =>
      match op with
      | .isZero (n := 0) => s!"((void)({e1Str}), (unsigned _BitInt(1))1ULL)"
      | .isZero => s!"((unsigned _BitInt(1))(! ({e1Str})))"
      | .not (n := 0) | .opp (n := 0) => s!"((void)({e1Str}), unit\{})"
      | .not (n := n + 1) => s!"((unsigned _BitInt({n + 1}))(~ ({e1Str})))"
      | .opp (n := n + 1) => s!"((unsigned _BitInt({n + 1}))(- ({e1Str})))"
      | .resize _ (n := 0) (m := 0) => s!"((void)({e1Str}), unit\{})"
      | .resize _ (n := 0) (m := m + 1) =>
          s!"((void)({e1Str}), (unsigned _BitInt({m + 1}))0ULL)"
      | .resize _ (n := _ + 1) (m := 0) => s!"((void)({e1Str}), unit\{})"
      | .resize false (n := _ + 1) (m := m + 1) =>
          s!"((unsigned _BitInt({m + 1}))({e1Str}))"
      | .resize true (n := 1) (m := m + 1) =>
          s!"bitint_sext1<{m + 1}>({e1Str})"
      | .resize true (n := n + 2) (m := m + 1) =>
          s!"((unsigned _BitInt({m + 1}))((signed _BitInt({n + 2}))({e1Str})))"
      | .left (l := l) (r := r) =>
          s!"std::variant<{ppType d l}, {ppType d r}>(std::in_place_index<0>, {e1Str})"
      | .right (l := l) (r := r) =>
          s!"std::variant<{ppType d l}, {ppType d r}>(std::in_place_index<1>, {e1Str})"
      | .slice _ 0 => s!"((void)({e1Str}), unit\{})"
      | .slice (n := 0) _ (l + 1) =>
          s!"((void)({e1Str}), (unsigned _BitInt({l + 1}))0ULL)"
      | .slice (n := n + 1) s (l + 1) =>
          s!"bitint_slice<{n + 1}, {s}, {l + 1}>({e1Str})"
  | .cpp17Portable =>
      match op with
      | .isZero (n := 0) => s!"((void)({e1Str}), QBits<1>(1))"
      | .isZero => s!"({e1Str}).isZero()"
      | .not (n := 0) | .opp (n := 0) => s!"((void)({e1Str}), QUnit\{})"
      | .not => s!"(~({e1Str}))"
      | .opp => s!"(-({e1Str}))"
      | .resize _ (n := 0) (m := 0) => s!"((void)({e1Str}), QUnit\{})"
      | .resize _ (n := 0) (m := m + 1) => s!"((void)({e1Str}), QBits<{m + 1}>\{})"
      | .resize _ (n := _ + 1) (m := 0) => s!"((void)({e1Str}), QUnit\{})"
      | .resize s (n := _ + 1) (m := m + 1) =>
          s!"({e1Str}).resize<{if s then "true" else "false"}, {m + 1}>()"
      | .left (l := l) (r := r) =>
          s!"std::variant<{ppType d l}, {ppType d r}>(std::in_place_index<0>, {e1Str})"
      | .right (l := l) (r := r) =>
          s!"std::variant<{ppType d l}, {ppType d r}>(std::in_place_index<1>, {e1Str})"
      | .slice _ 0 => s!"((void)({e1Str}), QUnit\{})"
      | .slice (n := 0) _ (l + 1) => s!"((void)({e1Str}), QBits<{l + 1}>\{})"
      | .slice (n := _ + 1) s (l + 1) => s!"({e1Str}).slice<{s}, {l + 1}>()"

/-- Render a binary operator in C++. -/
def ppBinop (d : CppDialect) {t1 t2 t3 : QType}
    (op : QBinop t1 t2 t3) (e1Str e2Str : String) : String :=
  match d with
  | .upstreamBitInt =>
      match op with
      | .add (n := 0) | .sub (n := 0) | .and (n := 0) | .or (n := 0) | .xor (n := 0)
      | .slu (n := 0) | .sru (n := 0) | .srs (n := 0) =>
          s!"((void)({e1Str}), (void)({e2Str}), unit\{})"
      | .add (n := n + 1) => s!"((unsigned _BitInt({n + 1}))(({e1Str}) + ({e2Str})))"
      | .sub (n := n + 1) => s!"((unsigned _BitInt({n + 1}))(({e1Str}) - ({e2Str})))"
      | .and (n := n + 1) => s!"((unsigned _BitInt({n + 1}))(({e1Str}) & ({e2Str})))"
      | .or (n := n + 1) => s!"((unsigned _BitInt({n + 1}))(({e1Str}) | ({e2Str})))"
      | .xor (n := n + 1) => s!"((unsigned _BitInt({n + 1}))(({e1Str}) ^ ({e2Str})))"
      | .slu (n := n + 1) => s!"slu<{n + 1}>({e1Str}, {e2Str})"
      | .sru (n := n + 1) => s!"sru<{n + 1}>({e1Str}, {e2Str})"
      | .srs (n := 1) => s!"srs1({e1Str}, {e2Str})"
      | .srs (n := n + 2) => s!"srs<{n + 2}>({e1Str}, {e2Str})"
      | .mul (z := 0) => s!"((void)({e1Str}), (void)({e2Str}), unit\{})"
      | .mul (n := 0) (z := z + 1) | .mul (m := 0) (z := z + 1) =>
          s!"((void)({e1Str}), (void)({e2Str}), (unsigned _BitInt({z + 1}))0ULL)"
      | .mul (n := _ + 1) (m := _ + 1) (z := z + 1) =>
          s!"((unsigned _BitInt({z + 1}))((unsigned _BitInt({z + 1}))({e1Str}) * " ++
          s!"(unsigned _BitInt({z + 1}))({e2Str})))"
      | .eqBits (n := 0) =>
          s!"((void)({e1Str}), (void)({e2Str}), (unsigned _BitInt(1))1ULL)"
      | .eqBits (n := _ + 1) => s!"((unsigned _BitInt(1))(({e1Str}) == ({e2Str})))"
      | .compare _ c (n := 0) =>
          let b := match c with | .le | .ge => 1 | .lt | .gt => 0
          s!"((void)({e1Str}), (void)({e2Str}), (unsigned _BitInt(1)){b}ULL)"
      | .compare true c (n := 1) =>
          let opStr := match c with
            | .lt => ">" | .gt => "<" | .le => ">=" | .ge => "<="
          s!"((unsigned _BitInt(1))(({e1Str}) {opStr} ({e2Str})))"
      | .compare false c (n := _ + 1) =>
          let opStr := match c with
            | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
          s!"((unsigned _BitInt(1))(({e1Str}) {opStr} ({e2Str})))"
      | .compare true c (n := n + 2) =>
          let opStr := match c with
            | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
          let e1S := s!"((signed _BitInt({n + 2}))({e1Str}))"
          let e2S := s!"((signed _BitInt({n + 2}))({e2Str}))"
          s!"((unsigned _BitInt(1))({e1S} {opStr} {e2S}))"
      | .mkPair => s!"std::make_pair({e1Str}, {e2Str})"
      | .app (n := 0) (m := 0) => s!"((void)({e1Str}), (void)({e2Str}), unit\{})"
      | .app (n := 0) (m := _ + 1) => s!"((void)({e1Str}), ({e2Str}))"
      | .app (n := _ + 1) (m := 0) => s!"((void)({e2Str}), ({e1Str}))"
      | .app (n := n + 1) (m := m + 1) =>
          let tot := n + 1 + (m + 1)
          s!"((unsigned _BitInt({tot}))((((unsigned _BitInt({tot}))({e2Str})) << " ++
          s!"{n + 1}) | (unsigned _BitInt({tot}))({e1Str})))"
  | .cpp17Portable =>
      match op with
      | .add (n := 0) | .sub (n := 0) | .and (n := 0) | .or (n := 0) | .xor (n := 0)
      | .slu (n := 0) | .sru (n := 0) | .srs (n := 0) =>
          s!"((void)({e1Str}), (void)({e2Str}), QUnit\{})"
      | .add => s!"(({e1Str}) + ({e2Str}))"
      | .sub => s!"(({e1Str}) - ({e2Str}))"
      | .and => s!"(({e1Str}) & ({e2Str}))"
      | .or => s!"(({e1Str}) | ({e2Str}))"
      | .xor => s!"(({e1Str}) ^ ({e2Str}))"
      | .slu => s!"({e1Str}).slu({e2Str})"
      | .sru => s!"({e1Str}).sru({e2Str})"
      | .srs => s!"({e1Str}).srs({e2Str})"
      | .mul (z := 0) => s!"((void)({e1Str}), (void)({e2Str}), QUnit\{})"
      | .mul (n := 0) (z := z + 1) | .mul (m := 0) (z := z + 1) =>
          s!"((void)({e1Str}), (void)({e2Str}), QBits<{z + 1}>\{})"
      | .mul (n := _ + 1) (m := m + 1) (z := z + 1) =>
          s!"({e1Str}).mul<{m + 1}, {z + 1}>({e2Str})"
      | .eqBits (n := 0) => s!"((void)({e1Str}), (void)({e2Str}), QBits<1>(1))"
      | .eqBits => s!"({e1Str}).eqBits({e2Str})"
      | .compare _ c (n := 0) =>
          let b := match c with | .le | .ge => 1 | .lt | .gt => 0
          s!"((void)({e1Str}), (void)({e2Str}), QBits<1>({b}))"
      | .compare signed c (n := _ + 1) =>
          let cStr := match c with
            | .lt => "QCmp::Lt" | .gt => "QCmp::Gt" | .le => "QCmp::Le" | .ge => "QCmp::Ge"
          s!"({e1Str}).cmp<{if signed then "true" else "false"}, {cStr}>({e2Str})"
      | .mkPair => s!"std::make_pair({e1Str}, {e2Str})"
      | .app (n := 0) (m := 0) => s!"((void)({e1Str}), (void)({e2Str}), QUnit\{})"
      | .app (n := 0) (m := _ + 1) => s!"((void)({e1Str}), {e2Str})"
      | .app (n := _ + 1) (m := 0) => s!"((void)({e2Str}), {e1Str})"
      | .app (n := _ + 1) (m := m + 1) => s!"({e1Str}).app<{m + 1}>({e2Str})"

/-- Render a combinational `QExpr` in C++. -/
def ppExpr (d : CppDialect) : {t : QType} → QExpr QVar QFnName t → String
  | t, .const c => ppConst d t c
  | _, .var x => x
  | _, .get p r i => ppHole d p (ppExpr d r) (ppExpr d i)
  | _, .unop op e1 => ppUnop d op (ppExpr d e1)
  | _, .binop op e1 e2 => ppBinop d op (ppExpr d e1) (ppExpr d e2)
  | _, .ite cond a b => s!"({ppExpr d cond} ? {ppExpr d a} : {ppExpr d b})"
  | _, .call f e1 => s!"{f}({ppExpr d e1})"

/-- Render an extended `QEExpr` statement block in C++. -/
def ppEExpr (d : CppDialect) (ind : String) :
    {t : QType} → QEExpr QVar QFnName t → String → Nat → String × Nat
  | _, .ret exp, outVar, id => (s!"{ind}{outVar} = {ppExpr d exp};", id)
  | _, .letE nameHint a body, outVar, id =>
      let vname := s!"{nameHint}_{id}"
      let stmt1 :=
        s!"{ind}{validIdent d nameHint}const auto {vname} = {ppExpr d a}; (void){vname};"
      let (stmt2, id') := ppEExpr d ind (body vname) outVar (id + 1)
      (stmt1 ++ "\n" ++ stmt2, id')
  | _, .bind nameHint (tx := tx) a body, outVar, id =>
      let vname := s!"{nameHint}_{id}"
      let initDecl :=
        s!"{ind}{validIdent d nameHint}\{ {ppType d tx} {vname}\{}; (void){vname};"
      let (stmt1, id1) := ppEExpr d ind a vname (id + 1)
      let (stmt2, id2) := ppEExpr d ind (body vname) outVar id1
      (initDecl ++ "\n" ++ stmt1 ++ "\n" ++ stmt2 ++ " }", id2)
  | _, .ite cond a b, outVar, id =>
      let indNested := ind ++ "  "
      let (stmtA, id1) := ppEExpr d indNested a outVar id
      let (stmtB, id2) := ppEExpr d indNested b outVar id1
      (s!"{ind}if ({ppExpr d cond}) \{\n{stmtA}\n{ind}} else \{\n{stmtB}\n{ind}}", id2)
  | _, .case scrut onL onR, outVar, id =>
      let cVar := s!"cond_{id}"
      let lVar := s!"left_{id}"
      let rVar := s!"right_{id}"
      let indCase := ind ++ "  "
      let unusedL := s!"{indCase}(void){lVar};\n"
      let unusedR := s!"{indCase}(void){rVar};\n"
      let (stmtL, id1) := ppEExpr d indCase (onL s!"(*{lVar})") outVar (id + 1)
      let (stmtR, id2) := ppEExpr d indCase (onR s!"(*{rVar})") outVar id1
      let bodyStr := String.intercalate "\n" [
        s!"{ind}\{ const auto {cVar} = {ppExpr d scrut};",
        s!"{ind}if (const auto {lVar} = std::get_if<0>(&{cVar})) \{",
        unusedL ++ stmtL,
        s!"{ind}} else if (const auto {rVar} = std::get_if<1>(&{cVar})) \{",
        unusedR ++ stmtR,
        s!"{ind}} }"
      ]
      (bodyStr, id2)
  | _, .upd p i es v, outVar, id =>
      let lhs := ppHole d p outVar (ppExpr d i)
      (s!"{ind}{outVar} = {ppExpr d es};\n{ind}{lhs} = {ppExpr d v};", id)

/-- Render one C++ function. -/
def ppFn (d : CppDialect) {a b : QType} (fname argname : String)
    (fnBody : QVar a → QEExpr QVar QFnName b) : String :=
  let (body, _) := ppEExpr d "  " (fnBody argname) (fname ++ "_out") 0
  let unusedArg := s!"  (void){argname};\n"
  let outInit := s!"  {ppType d b} {fname}_out\{};"
  s!"{ppType d b} {fname} (const {ppType d a}& {argname}) \{\n" ++
  unusedArg ++ outInit ++ "\n" ++ body ++ s!"\n  return {fname}_out;\n}\n"

/-- Render an entire `QFns` telescope in C++. -/
def ppFns (d : CppDialect) {a b : QType} : QFns QVar QFnName a b → String
  | .letFn fname argname fnBody cont =>
      "static " ++ ppFn d fname argname fnBody ++ "\n" ++ ppFns d (cont fname)
  | .retFn fname argname fnBody =>
      ppFn d fname argname fnBody

/-- Upstream C++23 `_BitInt` prelude matching `cpp.v` L234-275 with UB-free `slice`/1-bit/`>64`-bit
helpers. -/
def cppUpstreamPrelude : String :=
  String.intercalate "\n" [
    "// Generated from LeanQbe Quartz (upstream cpp.v parity mode)",
    "#include <variant>",
    "#include <utility>",
    "#include <array>",
    "#include <cstddef>",
    "#include <cstdint>",
    "",
    "struct unit {",
    "    unit() = default;",
    "    template <std::size_t N> operator unsigned _BitInt(N)() const { return 0; }",
    "    template <std::size_t N> unit(unsigned _BitInt(N)) {}",
    "    operator std::size_t() const { return 0; }",
    "};",
    "",
    "template <std::size_t N>",
    "constexpr unsigned _BitInt(N) bitint_from_hex(const char* s) {",
    "    unsigned _BitInt(N) r = 0;",
    "    for (std::size_t i = 0; s[i] != '\\0'; ++i) {",
    "        char c = s[i];",
    "        unsigned int nib = 0;",
    "        if (c >= '0' && c <= '9') nib = static_cast<unsigned int>(c - '0');",
    "        else if (c >= 'a' && c <= 'f') nib = static_cast<unsigned int>(c - 'a' + 10);",
    "        else if (c >= 'A' && c <= 'F') nib = static_cast<unsigned int>(c - 'A' + 10);",
    "        if constexpr (N > 4) {",
    "            r = (unsigned _BitInt(N))((r << 4) | (unsigned _BitInt(N))nib);",
    "        } else {",
    "            r = (unsigned _BitInt(N))nib;",
    "        }",
    "    }",
    "    return r;",
    "}",
    "",
    "template <std::size_t N, std::size_t S, std::size_t L>",
    "unsigned _BitInt(L) bitint_slice(unsigned _BitInt(N) a) {",
    "    if constexpr (S >= N) {",
    "        (void)a;",
    "        return (unsigned _BitInt(L))0ULL;",
    "    } else {",
    "        return (unsigned _BitInt(L))(a >> S);",
    "    }",
    "}",
    "",
    "template <std::size_t M>",
    "unsigned _BitInt(M) bitint_sext1(unsigned _BitInt(1) a) {",
    "    return a ? (unsigned _BitInt(M))(~(unsigned _BitInt(M))0ULL) : (unsigned _BitInt(M))0ULL;",
    "}",
    "",
    "template <typename T, std::size_t N>",
    "T& at0(std::array<T, N>& arr, std::size_t idx) {",
    "    if constexpr (N > 0) { if (idx < N) { return arr[idx]; } }",
    "    static thread_local T zero;",
    "    zero = T{};",
    "    return zero;",
    "}",
    "",
    "template <typename T, std::size_t N>",
    "const T& at0(const std::array<T, N>& arr, std::size_t idx) {",
    "    if constexpr (N > 0) { if (idx < N) { return arr[idx]; } }",
    "    static const T zero{};",
    "    return zero;",
    "}",
    "",
    "template <std::size_t N>",
    "unsigned _BitInt(N) slu(unsigned _BitInt(N) a, unsigned _BitInt(N) b) {",
    "    return b < N ? (unsigned _BitInt(N))(a << b) : (unsigned _BitInt(N))0ULL;",
    "}",
    "",
    "template <std::size_t N>",
    "unsigned _BitInt(N) sru(unsigned _BitInt(N) a, unsigned _BitInt(N) b) {",
    "    return b < N ? (unsigned _BitInt(N))(a >> b) : (unsigned _BitInt(N))0ULL;",
    "}",
    "",
    "inline unsigned _BitInt(1) srs1(unsigned _BitInt(1) a, unsigned _BitInt(1) b) {",
    "    (void)b;",
    "    return a;",
    "}",
    "",
    "template <std::size_t N>",
    "unsigned _BitInt(N) srs(unsigned _BitInt(N) a, unsigned _BitInt(N) b) {",
    "    signed _BitInt(N) sa = (signed _BitInt(N))a;",
    "    return (unsigned _BitInt(N))(b < N ? sa >> b : sa >> (N - 1));",
    "}",
    ""
  ]

/-- Portable ISO C++17 arbitrary-width `QBits<N>` & `QUnit` runtime prelude. -/
def cpp17Prelude : String :=
  String.intercalate "\n" [
    "// Generated from LeanQbe Quartz (ISO C++17 portable mode)",
    "#include <array>",
    "#include <cstddef>",
    "#include <cstdint>",
    "#include <limits>",
    "#include <utility>",
    "#include <variant>",
    "",
    "struct QUnit {",
    "  bool operator==(const QUnit&) const { return true; }",
    "};",
    "",
    "enum class QCmp { Lt, Gt, Le, Ge };",
    "",
    "template <std::size_t N>",
    "struct QBits {",
    "  static_assert(N > 0, \"QBits requires positive width\");",
    "  static constexpr std::size_t kWords = (N + 63) / 64;",
    "  std::array<uint64_t, kWords> w{};",
    "  static constexpr uint64_t topMask() {",
    "    return (N % 64 == 0) ? ~uint64_t(0) : ((uint64_t(1) << (N % 64)) - 1);",
    "  }",
    "  void maskTop() { w[kWords - 1] &= topMask(); }",
    "  QBits() = default;",
    "  explicit QBits(uint64_t v) : w{} { w[0] = v; maskTop(); }",
    "  static QBits fromHex(const char* s) {",
    "    QBits r; std::size_t len = 0; while (s[len] != '\\0') ++len;",
    "    std::size_t bp = 0;",
    "    for (std::size_t i = len; i > 0 && bp < N; --i) {",
    "      char c = s[i - 1]; uint64_t nib = 0;",
    "      if (c >= '0' && c <= '9') nib = static_cast<uint64_t>(c - '0');",
    "      else if (c >= 'a' && c <= 'f') nib = static_cast<uint64_t>(c - 'a' + 10);",
    "      else if (c >= 'A' && c <= 'F') nib = static_cast<uint64_t>(c - 'A' + 10);",
    "      r.w[bp / 64] |= (nib << (bp % 64)); bp += 4;",
    "    }",
    "    r.maskTop(); return r;",
    "  }",
    "  bool isZeroBool() const {",
    "    for (std::size_t i = 0; i < kWords; ++i) if (w[i] != 0) return false;",
    "    return true;",
    "  }",
    "  explicit operator bool() const { return !isZeroBool(); }",
    "  bool operator==(const QBits& o) const { return w == o.w; }",
    "  bool signBit() const { return ((w[kWords - 1] >> ((N - 1) % 64)) & 1) != 0; }",
    "  QBits<1> isZero() const { return QBits<1>(isZeroBool() ? 1 : 0); }",
    "  QBits operator~() const {",
    "    QBits r; for (std::size_t i = 0; i < kWords; ++i) r.w[i] = ~w[i];",
    "    r.maskTop(); return r;",
    "  }",
    "  QBits operator+(const QBits& o) const {",
    "    QBits r; uint64_t carry = 0;",
    "    for (std::size_t i = 0; i < kWords; ++i) {",
    "      uint64_t s1 = w[i] + o.w[i]; uint64_t c1 = (s1 < w[i]) ? 1 : 0;",
    "      uint64_t s2 = s1 + carry; uint64_t c2 = (s2 < s1) ? 1 : 0;",
    "      r.w[i] = s2; carry = c1 + c2;",
    "    }",
    "    r.maskTop(); return r;",
    "  }",
    "  QBits operator-() const { return (~(*this)) + QBits(1); }",
    "  QBits operator-(const QBits& o) const { return (*this) + (-o); }",
    "  QBits operator&(const QBits& o) const {",
    "    QBits r; for (std::size_t i = 0; i < kWords; ++i) r.w[i] = w[i] & o.w[i]; return r;",
    "  }",
    "  QBits operator|(const QBits& o) const {",
    "    QBits r; for (std::size_t i = 0; i < kWords; ++i) r.w[i] = w[i] | o.w[i]; return r;",
    "  }",
    "  QBits operator^(const QBits& o) const {",
    "    QBits r; for (std::size_t i = 0; i < kWords; ++i) r.w[i] = w[i] ^ o.w[i]; return r;",
    "  }",
    "  std::size_t toSizeT() const {",
    "    for (std::size_t i = 1; i < kWords; ++i) {",
    "      if (w[i] != 0) return std::numeric_limits<std::size_t>::max();",
    "    }",
    "    return static_cast<std::size_t>(w[0]);",
    "  }",
    "  bool geWidth(std::size_t b) const {",
    "    for (std::size_t i = 1; i < kWords; ++i) if (w[i] != 0) return true;",
    "    return w[0] >= b;",
    "  }",
    "  QBits slu(const QBits& shB) const {",
    "    if (shB.geWidth(N)) return QBits{};",
    "    std::size_t sh = static_cast<std::size_t>(shB.w[0]); if (sh == 0) return *this;",
    "    std::size_t ws = sh / 64, bs = sh % 64; QBits r;",
    "    for (std::size_t i = ws; i < kWords; ++i) {",
    "      uint64_t lo = w[i - ws] << bs;",
    "      uint64_t hi = (bs != 0 && i > ws) ? (w[i - ws - 1] >> (64 - bs)) : 0;",
    "      r.w[i] = lo | hi;",
    "    }",
    "    r.maskTop(); return r;",
    "  }",
    "  QBits sru(const QBits& shB) const {",
    "    if (shB.geWidth(N)) return QBits{};",
    "    std::size_t sh = static_cast<std::size_t>(shB.w[0]); if (sh == 0) return *this;",
    "    std::size_t ws = sh / 64, bs = sh % 64; QBits r;",
    "    for (std::size_t i = 0; i + ws < kWords; ++i) {",
    "      uint64_t lo = w[i + ws] >> bs;",
    "      uint64_t hi = (bs != 0 && i + ws + 1 < kWords) ? (w[i + ws + 1] << (64 - bs)) : 0;",
    "      r.w[i] = lo | hi;",
    "    }",
    "    r.maskTop(); return r;",
    "  }",
    "  QBits srs(const QBits& shB) const {",
    "    if (!signBit()) return sru(shB);",
    "    if (shB.geWidth(N)) return ~QBits{};",
    "    std::size_t sh = static_cast<std::size_t>(shB.w[0]); if (sh == 0) return *this;",
    "    QBits r = sru(shB); std::size_t ff = N - sh;",
    "    std::size_t fw = ff / 64, fb = ff % 64;",
    "    r.w[fw] |= (~uint64_t(0)) << fb;",
    "    for (std::size_t i = fw + 1; i < kWords; ++i) r.w[i] = ~uint64_t(0);",
    "    r.maskTop(); return r;",
    "  }",
    "  template <bool Signed, std::size_t M> QBits<M> resize() const {",
    "    QBits<M> r;",
    "    std::size_t cw = (kWords < QBits<M>::kWords) ? kWords : QBits<M>::kWords;",
    "    for (std::size_t i = 0; i < cw; ++i) r.w[i] = w[i];",
    "    if constexpr (Signed && M > N) {",
    "      if (signBit()) {",
    "        std::size_t tb = N % 64;",
    "        if (tb != 0 && kWords <= QBits<M>::kWords) r.w[kWords - 1] |= (~uint64_t(0)) << tb;",
    "        for (std::size_t i = kWords; i < QBits<M>::kWords; ++i) r.w[i] = ~uint64_t(0);",
    "      }",
    "    }",
    "    r.maskTop(); return r;",
    "  }",
    "  template <std::size_t S, std::size_t L> QBits<L> slice() const {",
    "    QBits<L> r; if (S >= N) return r;",
    "    std::size_t av = (L < N - S) ? L : (N - S);",
    "    std::size_t ws = S / 64, bs = S % 64, ow = (av + 63) / 64;",
    "    for (std::size_t i = 0; i < ow && i + ws < kWords; ++i) {",
    "      uint64_t lo = w[i + ws] >> bs;",
    "      uint64_t hi = (bs != 0 && i + ws + 1 < kWords) ? (w[i + ws + 1] << (64 - bs)) : 0;",
    "      r.w[i] = lo | hi;",
    "    }",
    "    r.maskTop(); return r;",
    "  }",
    "  template <std::size_t M, std::size_t Z> QBits<Z> mul(const QBits<M>& o) const {",
    "    QBits<Z> r;",
    "    constexpr std::size_t aL = kWords * 2, bL = QBits<M>::kWords * 2;",
    "    constexpr std::size_t zL = QBits<Z>::kWords * 2;",
    "    std::array<uint64_t, zL> acc{};",
    "    for (std::size_t i = 0; i < aL; ++i) {",
    "      uint64_t av = (w[i / 2] >> ((i % 2) * 32)) & 0xffffffffULL;",
    "      if (av == 0) continue;",
    "      uint64_t carry = 0;",
    "      for (std::size_t j = 0; j < bL && i + j < zL; ++j) {",
    "        uint64_t bv = (o.w[j / 2] >> ((j % 2) * 32)) & 0xffffffffULL;",
    "        uint64_t cur = acc[i + j] + av * bv + carry;",
    "        acc[i + j] = cur & 0xffffffffULL; carry = cur >> 32;",
    "      }",
    "      for (std::size_t k = i + bL; carry != 0 && k < zL; ++k) {",
    "        uint64_t cur = acc[k] + carry;",
    "        acc[k] = cur & 0xffffffffULL; carry = cur >> 32;",
    "      }",
    "    }",
    "    for (std::size_t k = 0; k < QBits<Z>::kWords; ++k) {",
    "      uint64_t lo = acc[2 * k], hi = (2 * k + 1 < zL) ? acc[2 * k + 1] : 0;",
    "      r.w[k] = lo | (hi << 32);",
    "    }",
    "    r.maskTop(); return r;",
    "  }",
    "  QBits<1> eqBits(const QBits& o) const { return QBits<1>(*this == o ? 1 : 0); }",
    "  bool ult(const QBits& o) const {",
    "    for (std::size_t i = kWords; i > 0; --i) {",
    "      if (w[i - 1] != o.w[i - 1]) return w[i - 1] < o.w[i - 1];",
    "    }",
    "    return false;",
    "  }",
    "  bool slt(const QBits& o) const {",
    "    bool sa = signBit(), sb = o.signBit();",
    "    if (sa != sb) return sa;",
    "    return ult(o);",
    "  }",
    "  template <bool Signed, QCmp Cmp> QBits<1> cmp(const QBits& o) const {",
    "    auto lt = [](const QBits& x, const QBits& y) { return Signed ? x.slt(y) : x.ult(y); };",
    "    bool res = false;",
    "    if constexpr (Cmp == QCmp::Lt) res = lt(*this, o);",
    "    else if constexpr (Cmp == QCmp::Gt) res = lt(o, *this);",
    "    else if constexpr (Cmp == QCmp::Le) res = !lt(o, *this);",
    "    else res = !lt(*this, o);",
    "    return QBits<1>(res ? 1 : 0);",
    "  }",
    "  template <std::size_t M> QBits<N + M> app(const QBits<M>& hi) const {",
    "    QBits<N + M> r; for (std::size_t i = 0; i < kWords; ++i) r.w[i] = w[i];",
    "    std::size_t ws = N / 64, bs = N % 64;",
    "    for (std::size_t j = 0; j < QBits<M>::kWords; ++j) {",
    "      r.w[ws + j] |= (hi.w[j] << bs);",
    "      if (bs != 0 && ws + j + 1 < QBits<N + M>::kWords)",
    "        r.w[ws + j + 1] |= (hi.w[j] >> (64 - bs));",
    "    }",
    "    r.maskTop(); return r;",
    "  }",
    "};",
    "",
    "inline std::size_t qToSizeT(QUnit) { return 0; }",
    "template <std::size_t N>",
    "inline std::size_t qToSizeT(const QBits<N>& x) { return x.toSizeT(); }",
    "",
    "template <typename T, std::size_t N>",
    "T& at0(std::array<T, N>& arr, std::size_t idx) {",
    "  if constexpr (N > 0) { if (idx < N) return arr[idx]; }",
    "  static thread_local T zero{}; zero = T{}; return zero;",
    "}",
    "",
    "template <typename T, std::size_t N>",
    "const T& at0(const std::array<T, N>& arr, std::size_t idx) {",
    "  if constexpr (N > 0) { if (idx < N) return arr[idx]; }",
    "  static const T zero{}; return zero;",
    "}",
    ""
  ]

/-- Emit prelude + sorted struct typedefs + `QFns` definitions for `d`. -/
def ppRaw (d : CppDialect) {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  let prelude := match d with
    | .upstreamBitInt => cppUpstreamPrelude
    | .cpp17Portable => cpp17Prelude
  let typedefs := ppTypedefs d (topsort (typeannotsFns fs []))
  prelude ++ "\n" ++ typedefs ++ "\n" ++ ppFns d fs

/-- Simplify via `QFns.simplifyForEmit` and emit C++ for `d`. -/
def ppDialect (d : CppDialect) {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  ppRaw d (QFns.simplifyForEmit fs)

/-- Upstream-faithful `cpp.pp` (using `unsigned _BitInt(N)`). -/
abbrev ppUpstream {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  ppDialect .upstreamBitInt fs

/-- Raw upstream emitter without `QFns.simplifyForEmit`. -/
abbrev ppUpstreamRaw {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  ppRaw .upstreamBitInt fs

/-- Portable ISO C++17 emitter (`g++ -std=c++17 -Wall -Wextra -Werror` compatible). -/
abbrev ppCpp17 {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  ppDialect .cpp17Portable fs

/-- Wrap the final `QFns.retFn` output in `QEExpr.pack` (`cpp.wrap_pack`). -/
def wrapPack {var : QType → Type} {fn : QType → QType → Type} {a b : QType} :
    QFns var fn a b → QFns var fn a (.bits b.size)
  | .letFn fh ah f cont => .letFn fh ah f (fun fVal => wrapPack (cont fVal))
  | .retFn fh ah f =>
      .retFn fh ah (fun va => .bind "res" (f va) (fun vb => QEExpr.pack b (.var vb)))

def upstreamHexPrinter : String :=
  String.intercalate "\n" [
    "#include <cstdint>",
    "#include <iostream>",
    "void print_hex(unit x) { (void)x; std::cout << \"0'h0\\n\"; return; }",
    "template <std::size_t N>",
    "void print_hex(unsigned _BitInt(N) x) {",
    "    std::cout << N << \"'h\";",
    "    if (!x) { std::cout << \"0\\n\"; return; }",
    "    int32_t i = (int32_t)((N + 3) / 4) - 1;",
    "    for (; i >= 0; --i) {",
    "        if ((x >> (i * 4)) & 0xF) break;",
    "    }",
    "    for (; i >= 0; --i) {",
    "        std::cout << \"0123456789abcdef\"[(x >> (i * 4)) & 0xF];",
    "    }",
    "    std::cout << \"\\n\";",
    "}"
  ]

def cpp17HexPrinter : String :=
  String.intercalate "\n" [
    "#include <iostream>",
    "inline void print_hex(QUnit x) { (void)x; std::cout << \"0'h0\\n\"; }",
    "template <std::size_t N>",
    "void print_hex(const QBits<N>& x) {",
    "  std::cout << N << \"'h\";",
    "  if (x.isZeroBool()) { std::cout << \"0\\n\"; return; }",
    "  std::size_t nNibbles = (N + 3) / 4;",
    "  bool started = false;",
    "  for (std::size_t idx = nNibbles; idx > 0; --idx) {",
    "    std::size_t bp = (idx - 1) * 4;",
    "    uint64_t v = (x.w[bp / 64] >> (bp % 64)) & 0xFULL;",
    "    if (v != 0 || started) {",
    "      std::cout << \"0123456789abcdef\"[v];",
    "      started = true;",
    "    }",
    "  }",
    "  std::cout << \"\\n\";",
    "}"
  ]

/-- Upstream `cpp.pp_test_driver`: packs output and prints `<width>'h<hex>`. -/
def ppUpstreamTestDriver {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  let fname := getRetFname fs
  ppUpstream (wrapPack fs) ++ "\n" ++ upstreamHexPrinter ++ "\n" ++
  "int main() {\n  auto res = " ++ fname ++ "({});\n  print_hex(res);\n  return 0;\n}\n"

/-- Portable ISO C++17 combinational test driver printing `<width>'h<hex>`. -/
def ppCpp17TestDriver {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  let fname := getRetFname fs
  let argExpr := ppConst .cpp17Portable a a.default
  ppCpp17 (wrapPack fs) ++ "\n" ++ cpp17HexPrinter ++ "\n" ++
  "int main() {\n  auto res = " ++ fname ++ "(" ++ argExpr ++
  ");\n  print_hex(res);\n  return 0;\n}\n"

/-- Portable ISO C++17 cycle-by-cycle simulator driver for a `QSeqModule`.
Emits `m.step` alongside `wrapPack`-style `pack_state`/`pack_out` helpers and
prints `<State.size>'h<state_hex> <Out.size>'h<out_hex>` per input cycle. -/
def ppSeqCpp17Driver {In State Out : QType} (m : QSeqModule In State Out)
    (inputs : List In.interp) : String :=
  let stepFns := QFns.simplifyForEmit (m.step QVar QFnName)
  let stepName := getRetFname stepFns
  let packStateFns : QFns QVar QFnName State (.bits State.size) :=
    QFns.simplifyForEmit (.retFn "quartz_pack_state" "s" fun s => QEExpr.pack State (.var s))
  let packOutFns : QFns QVar QFnName Out (.bits Out.size) :=
    QFns.simplifyForEmit (.retFn "quartz_pack_out" "o" fun o => QEExpr.pack Out (.var o))
  let extraTypedefs := ppTypedefs .cpp17Portable
    (topsort (typeannotsFns stepFns (typeannotsFns packStateFns (typeannotsFns packOutFns []))))
  let stepDefs := ppFns .cpp17Portable stepFns
  let packDefs := ppFns .cpp17Portable packStateFns ++ "\n" ++ ppFns .cpp17Portable packOutFns
  let initExpr := ppConst .cpp17Portable State m.initState.defaultState
  let cycleStmts := inputs.map fun inp =>
    let inpExpr := ppConst .cpp17Portable In inp
    "  {\n" ++
    s!"    auto step_res = {stepName}(std::make_pair(st, {inpExpr}));\n" ++
    "    st = step_res.first;\n" ++
    "    print_hex(quartz_pack_state(st));\n" ++
    "    print_hex(quartz_pack_out(step_res.second));\n" ++
    "  }"
  String.intercalate "\n" [
    cpp17Prelude,
    extraTypedefs,
    stepDefs,
    packDefs,
    cpp17HexPrinter,
    "int main() {",
    s!"  {ppType .cpp17Portable State} st = {initExpr};",
    String.intercalate "\n" cycleStmts,
    "  return 0;",
    "}"
  ] ++ "\n"

end EmitCpp

end

/-! ## Soundness of `wrapPack` (`<= std3`) -/

public section

namespace EmitCpp

theorem validIdent_dollar_rejected (d : CppDialect) : validIdent d "a$b" ≠ "" := by
  cases d <;> decide

theorem wrapPack_interp {a b : QType} :
    (fs : QFns QType.interp QType.interpFn a b) → (x : a.interp) →
    (wrapPack fs).interp x = b.pack (fs.interp x)
  | .letFn _ _ body cont, x =>
      wrapPack_interp (cont (fun v => (body v).interp)) x
  | .retFn _ _ body, x => by
      simp only [wrapPack, QFns.interp, QEExpr.interp]
      exact interp_eexpr_pack b (.var (body x).interp)

theorem wrapPack_simplifyForEmit_interp {a b : QType}
    (fs : QFns QType.interp QType.interpFn a b) (x : a.interp) :
    (QFns.simplifyForEmit (wrapPack fs)).interp x = b.pack (fs.interp x) := by
  rw [QFns.interp_simplifyForEmit, wrapPack_interp]

private theorem wrapPack_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {a b : QType} :
    {Γf : QFnCtx fn1 fn2} →
    {fs1 : QFns var1 fn1 a b} → {fs2 : QFns var2 fn2 a b} →
    QFnsRel Γf fs1 fs2 → QFnsRel Γf (wrapPack fs1) (wrapPack fs2)
  | _, _, _, .letFn fnH argH hbody hcont =>
      .letFn fnH argH hbody (fun f1 f2 => wrapPack_rel (hcont f1 f2))
  | _, _, _, .retFn fnH argH hbody =>
      .retFn fnH argH fun x1 x2 =>
        .bind "res" (hbody x1 x2) fun _ _ =>
          QEExprRel.pack b (.var (.head _))

theorem wrapPack_wf {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (hwf : QFns.Wf fs) :
    QFns.Wf (fun var fn => wrapPack (fs var fn)) := by
  intro var1 var2 fn1 fn2
  exact wrapPack_rel (hwf var1 var2 fn1 fn2)

end EmitCpp

end

end LeanQbe.T.Examples.Quartz.Emit
