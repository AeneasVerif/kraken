/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform

/-!
# Quartz Pretty-Print Helpers & Upstream SystemVerilog Emitter (`Quartz.Emit.Sv`)

Pure pretty-printer over the Quartz AST (ported from `mit-plv/quartz`
`lang/{pp,sv}.v`), with **ZERO** behavioral Verilog/SystemVerilog RTL semantics
formalized in Lean (`DESIGN_DECISIONS.md`).

Provides:
- `Emit.Pp`: shared type collection (`typeannots*`), topological typedef sorting
  (`topsort`), canonical struct mangling (`mangleType`, `mangleStructName`),
  and Verilog-style hex formatting (`ppBitsHex`).
- `EmitSv`: exact `sv.v` SystemVerilog pretty-printer (`ppUpstreamRaw`,
  `ppUpstream`, `ppUpstreamTestDriver`) preserving IEEE 1800-2017 context-width
  barriers (`$unsigned`, `$signed`, `z'($unsigned(e1) * $unsigned(e2))`,
  `l'($unsigned(e1) >> s)`, `{e2, e1}`), SV reserved-word
  and `$`-identifier rules, and zero-size type rejection (`Array`/`Struct`/
  `Pair`/`Either`/top-level `Unit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Emit

@[expose] public section

/-! ## 1. Shared Pretty-Print Utilities (`Pp`) -/

namespace Pp

/-- Variable instantiation mapping every `QType` to a target identifier string. -/
abbrev QVar : QType → Type := fun _ => String

/-- Function instantiation mapping every `(a, b)` signature to a function name. -/
abbrev QFnName : QType → QType → Type := fun _ _ => String

/-- ASCII alphabetic predicate matching `pp.v` (`'A'..'Z'` or `'a'..'z'`). -/
def isAsciiAlpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- ASCII decimal digit predicate matching `pp.v` (`'0'..'9'`). -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def hexDigitChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + (d - 10))

def natToHexFuel : Nat → Nat → String → String
  | 0, _, acc => acc
  | _, 0, acc => acc
  | fuel + 1, n, acc =>
      natToHexFuel fuel (n / 16) (String.singleton (hexDigitChar (n % 16)) ++ acc)

/-- Lowercase hexadecimal rendering of a natural number (no `0x` prefix). -/
def natToHex (n : Nat) : String :=
  if n == 0 then "0" else natToHexFuel 4096 n ""

/-- Upstream `pp.bits` format: `<width>'h<lowercase-hex>` (no leading zeros). -/
def ppBitsHex {n : Nat} (v : BitVec n) : String :=
  s!"{n}'h{natToHex v.toNat}"

/-- Insert `t` into an accumulator list if not already present (via `BEq`). -/
def typeSetAdd (t : QType) (acc : List QType) : List QType :=
  if acc.any (· == t) then acc else t :: acc

mutual
  /-- Collect all `QType`s occurring in `t` (recursing into children). -/
  def typeannotsType (t : QType) (acc : List QType) : List QType :=
    let acc' := typeSetAdd t acc
    match t with
    | .bits _ => acc'
    | .pair a b => typeannotsType b (typeannotsType a acc')
    | .either a b => typeannotsType b (typeannotsType a acc')
    | .struct _ nts => typeannotsStruct nts acc'
    | .array t' _ => typeannotsType t' acc'

  /-- Collect all `QType`s occurring in a struct field list. -/
  def typeannotsStruct : QStruct → List QType → List QType
    | [], acc => acc
    | (_, t') :: rest, acc => typeannotsType t' (typeannotsStruct rest acc)
end

/-- Collect all `QType`s referenced inside a `QExpr`. -/
def typeannotsExpr : {t : QType} → QExpr QVar QFnName t → List QType → List QType
  | t, .const _ => fun acc => typeannotsType t acc
  | _, .var _ => fun acc => acc
  | t, .get p r i => fun acc =>
      typeannotsType (p.plug t) (typeannotsExpr i (typeannotsExpr r acc))
  | _, .unop op e1 => fun acc =>
      let acc' :=
        match op with
        | .left (l := l) (r := r) | .right (l := l) (r := r) =>
            typeannotsType r (typeannotsType l acc)
        | _ => acc
      typeannotsExpr e1 acc'
  | _, .binop op e1 e2 => fun acc =>
      let acc' :=
        match op with
        | .mkPair (a := a) (b := b) => typeannotsType b (typeannotsType a acc)
        | _ => acc
      typeannotsExpr e2 (typeannotsExpr e1 acc')
  | _, .ite cond a b => fun acc =>
      typeannotsExpr b (typeannotsExpr a (typeannotsExpr cond acc))
  | _, .call _ e1 => fun acc => typeannotsExpr e1 acc

/-- Collect all `QType`s referenced inside a `QEExpr`. -/
def typeannotsEExpr : {t : QType} → QEExpr QVar QFnName t → List QType → List QType
  | _, .ret exp => fun acc => typeannotsExpr exp acc
  | _, .letE _ (tx := tx) a body => fun acc =>
      typeannotsEExpr (body "") (typeannotsExpr a (typeannotsType tx acc))
  | _, .bind _ (tx := tx) a body => fun acc =>
      typeannotsEExpr (body "") (typeannotsEExpr a (typeannotsType tx acc))
  | _, .ite cond a b => fun acc =>
      typeannotsEExpr b (typeannotsEExpr a (typeannotsExpr cond acc))
  | _, .case scrut onL onR => fun acc =>
      typeannotsEExpr (onR "") (typeannotsEExpr (onL "") (typeannotsExpr scrut acc))
  | _, .upd _ i s v => fun acc =>
      typeannotsExpr v (typeannotsExpr s (typeannotsExpr i acc))

/-- Collect all `QType`s referenced across a `QFns` package. -/
def typeannotsFns {a b : QType} (fs : QFns QVar QFnName a b) (acc : List QType) : List QType :=
  let acc' := typeannotsType b (typeannotsType a acc)
  match fs with
  | .letFn (fa := a') (fb := b') _ _ fnBody cont =>
      let acc'' := typeannotsType b' (typeannotsType a' acc')
      typeannotsFns (cont "") (typeannotsEExpr (fnBody "") acc'')
  | .retFn _ _ fnBody =>
      typeannotsEExpr (fnBody "") acc'

mutual
  /-- True if `s` appears structurally inside `t` (or equals `t`). -/
  def isSubterm (s t : QType) : Bool :=
    (s == t) ||
    match t with
    | .bits _ => false
    | .pair a b => isSubterm s a || isSubterm s b
    | .either a b => isSubterm s a || isSubterm s b
    | .struct _ nts => isSubtermStruct s nts
    | .array t' _ => isSubterm s t'

  /-- Struct-field helper for `isSubterm`. -/
  def isSubtermStruct (s : QType) : QStruct → Bool
    | [] => false
    | (_, t') :: rest => isSubtermStruct s rest || isSubterm s t'
end

/-- Insert `t` before the first type `h` in `l` that contains `t` as a subterm. -/
def insertType (t : QType) : List QType → List QType
  | [] => [t]
  | h :: tail =>
      if isSubterm t h then t :: h :: tail else h :: insertType t tail

/-- Topological dependency sort for struct typedef emission (matching `pp.topsort`). -/
def topsort (ts : List QType) : List QType :=
  ts.foldr insertType []

mutual
  /-- Canonical type mangling matching `pp.mangle_type` (`.bits 0` = `"U"`). -/
  def mangleType : QType → String
    | .bits 0 => "U"
    | .bits sz => s!"{sz}B"
    | .pair a b => s!"{mangleType a}_{mangleType b}_P"
    | .either a b => s!"{mangleType a}_{mangleType b}_E"
    | .struct name fields =>
        let fieldsStr := mangleFields fields
        let pfx := if fieldsStr.isEmpty then "" else fieldsStr ++ "_"
        s!"{pfx}{name}{name.length}_{fields.length}S"
    | .array t' sz => s!"{mangleType t'}_{sz}A"

  /-- Canonical field-list mangling matching `pp.mangle_fields`. -/
  def mangleFields : QStruct → String
    | [] => ""
    | [(_, ftype)] => mangleType ftype
    | (_, ftype) :: rest => s!"{mangleType ftype}_{mangleFields rest}"
end

/-- Canonical struct name mangling matching `pp.mangle_struct_name`. -/
def mangleStructName (name : String) (fields : QStruct) : String :=
  let fieldsStr := mangleFields fields
  let pfx := if fieldsStr.isEmpty then "" else fieldsStr ++ "_"
  s!"{name}__{pfx}{fields.length}S"

/-- Extract the entry-point (`retFn`) function name from a `QFns` package. -/
def getRetFname {a b : QType} : QFns QVar QFnName a b → String
  | .letFn _ _ _ cont => getRetFname (cont "")
  | .retFn fname _ _ => fname

end Pp

/-! ## 2. Upstream SystemVerilog Emitter (`EmitSv`) -/

namespace EmitSv

open Pp

/-- SystemVerilog IEEE 1800-2017 reserved keywords (matching `sv.v` L31-55). -/
def svReservedWords : List String := [
  "always", "and", "assign", "begin", "buf", "bufif0", "bufif1", "case", "casex", "casez",
  "cmos", "deassign", "default", "defparam", "disable", "edge", "else", "end", "endcase",
  "endfunction", "endmodule", "endprimitive", "endspecify", "endtable", "endtask", "event",
  "for", "force", "forever", "fork", "function", "highz0", "highz1", "if", "ifnone",
  "initial", "inout", "input", "integer", "join", "large", "macromodule", "medium", "module",
  "nand", "negedge", "nmos", "nor", "not", "notif0", "notif1", "or", "output", "parameter",
  "pmos", "posedge", "primitive", "pull0", "pull1", "pulldown", "pullup", "rcmos", "real",
  "realtime", "reg", "release", "repeat", "rnmos", "rpmos", "rtran", "rtranif0", "rtranif1",
  "scalared", "small", "specify", "specparam", "strong0", "strong1", "supply0", "supply1",
  "table", "task", "time", "tran", "tranif0", "tranif1", "tri", "tri0", "tri1", "triand",
  "trior", "trireg", "vectored", "wait", "wand", "weak0", "weak1", "while", "wire", "wor",
  "xnor", "xor", "automatic", "cell", "config", "design", "endconfig", "endgenerate",
  "generate", "genvar", "incdir", "include", "instance", "liblist", "library", "localparam",
  "noshowcancelled", "pulsestyle_ondetect", "pulsestyle_onevent", "showcancelled", "signed",
  "unsigned", "use", "uwire", "alias", "always_comb", "always_ff", "always_latch", "assert",
  "assume", "before", "bind", "bins", "binsof", "bit", "break", "byte", "chandle", "class",
  "clocking", "const", "constraint", "context", "continue", "cover", "covergroup",
  "coverpoint", "cross", "dist", "do", "endclass", "endclocking", "endgroup",
  "endinterface", "endpackage", "endprogram", "endproperty", "endsequence", "enum", "expect",
  "export", "extends", "extern", "final", "first_match", "foreach", "forkjoin", "iff",
  "ignore_bins", "illegal_bins", "import", "inside", "int", "interface", "intersect",
  "join_any", "join_none", "local", "logic", "longint", "matches", "modport", "new", "null",
  "package", "packed", "priority", "program", "property", "protected", "pure", "rand",
  "randc", "randcase", "randsequence", "ref", "return", "sequence", "shortint",
  "shortreal", "solve", "static", "string", "struct", "super", "tagged", "this",
  "throughout", "timeprecision", "timeunit", "type", "typedef", "union", "unique", "var",
  "virtual", "void", "wait_order", "wildcard", "with", "within", "accept_on", "checker",
  "endchecker", "eventually", "global", "implies", "let", "nexttime", "reject_on",
  "restrict", "s_always", "s_eventually", "s_nexttime", "s_until", "s_until_with", "strong",
  "sync_accept_on", "sync_reject_on", "unique0", "until", "until_with", "untyped", "weak",
  "implements", "interconnect", "nettype", "sof"
]

/-- Check identifier tail characters for SystemVerilog (`[A-Za-z0-9_$]*`). -/
def validIdentTail : List Char → Bool
  | [] => true
  | c :: cs =>
      (isAsciiAlpha c || isAsciiDigit c || c == '_' || c == '$') && validIdentTail cs

/-- Fast reserved-word lookup partitioned by first character (matches `svReservedWords`). -/
def isSvReserved (s : String) : Bool :=
  match s.toList with
  | 'a' :: _ => [
      "always", "and", "assign", "automatic", "alias", "always_comb", "always_ff",
      "always_latch", "assert", "assume", "accept_on"
    ].any (· == s)
  | 'b' :: _ => [
      "begin", "buf", "bufif0", "bufif1", "before", "bind", "bins", "binsof",
      "bit", "break", "byte"
    ].any (· == s)
  | 'c' :: _ => [
      "case", "casex", "casez", "cmos", "cell", "config", "chandle", "class",
      "clocking", "const", "constraint", "context", "continue", "cover",
      "covergroup", "coverpoint", "cross", "checker"
    ].any (· == s)
  | 'd' :: _ => [
      "deassign", "default", "defparam", "disable", "design", "dist", "do"
    ].any (· == s)
  | 'e' :: _ => [
      "edge", "else", "end", "endcase", "endfunction", "endmodule", "endprimitive",
      "endspecify", "endtable", "endtask", "event", "endconfig", "endgenerate",
      "endclass", "endclocking", "endgroup", "endinterface", "endpackage",
      "endprogram", "endproperty", "endsequence", "enum", "expect", "export",
      "extends", "extern", "endchecker", "eventually"
    ].any (· == s)
  | 'f' :: _ => [
      "for", "force", "forever", "fork", "function", "final", "first_match",
      "foreach", "forkjoin"
    ].any (· == s)
  | 'g' :: _ => ["generate", "genvar", "global"].any (· == s)
  | 'h' :: _ => ["highz0", "highz1"].any (· == s)
  | 'i' :: _ => [
      "if", "ifnone", "initial", "inout", "input", "integer", "incdir", "include",
      "instance", "iff", "ignore_bins", "illegal_bins", "import", "inside", "int",
      "interface", "intersect", "implies", "implements", "interconnect"
    ].any (· == s)
  | 'j' :: _ => ["join", "join_any", "join_none"].any (· == s)
  | 'l' :: _ => [
      "large", "liblist", "library", "localparam", "local", "logic", "longint", "let"
    ].any (· == s)
  | 'm' :: _ => ["macromodule", "medium", "module", "matches", "modport"].any (· == s)
  | 'n' :: _ => [
      "nand", "negedge", "nmos", "nor", "not", "notif0", "notif1",
      "noshowcancelled", "new", "null", "nexttime", "nettype"
    ].any (· == s)
  | 'o' :: _ => ["or", "output"].any (· == s)
  | 'p' :: _ => [
      "parameter", "pmos", "posedge", "primitive", "pull0", "pull1", "pulldown",
      "pullup", "pulsestyle_ondetect", "pulsestyle_onevent", "package", "packed",
      "priority", "program", "property", "protected", "pure"
    ].any (· == s)
  | 'r' :: _ => [
      "rcmos", "real", "realtime", "reg", "release", "repeat", "rnmos", "rpmos",
      "rtran", "rtranif0", "rtranif1", "rand", "randc", "randcase", "randsequence",
      "ref", "return", "reject_on", "restrict"
    ].any (· == s)
  | 's' :: _ => [
      "scalared", "small", "specify", "specparam", "strong0", "strong1", "supply0",
      "supply1", "showcancelled", "signed", "sequence", "shortint", "shortreal",
      "solve", "static", "string", "struct", "super", "s_always", "s_eventually",
      "s_nexttime", "s_until", "s_until_with", "strong", "sync_accept_on",
      "sync_reject_on", "sof"
    ].any (· == s)
  | 't' :: _ => [
      "table", "task", "time", "tran", "tranif0", "tranif1", "tri", "tri0", "tri1",
      "triand", "trior", "trireg", "tagged", "this", "throughout", "timeprecision",
      "timeunit", "type", "typedef"
    ].any (· == s)
  | 'u' :: _ => [
      "unsigned", "use", "uwire", "union", "unique", "unique0", "until",
      "until_with", "untyped"
    ].any (· == s)
  | 'v' :: _ => ["vectored", "var", "virtual", "void"].any (· == s)
  | 'w' :: _ => [
      "wait", "wand", "weak0", "weak1", "while", "wire", "wor", "wait_order",
      "wildcard", "with", "within", "weak"
    ].any (· == s)
  | 'x' :: _ => ["xnor", "xor"].any (· == s)
  | _ => false

/-- Validate a SystemVerilog identifier, returning `""` or a `` `error `` directive. -/
def validIdent (s : String) : String :=
  match s.toList with
  | [] => "`error \"empty name\" "
  | c :: cs =>
      if isSvReserved s then
        "`error \"reserved name: " ++ s ++ "\" "
      else if (isAsciiAlpha c || c == '_') && validIdentTail cs then
        ""
      else
        "`error \"invalid name: " ++ s ++ "\" "

/-- Reject zero-sized SystemVerilog array elements (`test_array_unit`). -/
def validArray (t' : QType) : String :=
  if t'.size == 0 then "`error \"array element must have positive size\" " else ""

/-- Shallow SystemVerilog type well-formedness check (`sv.v` L64-74). -/
def validTypeShallow : QType → String
  | .bits _ => ""
  | .pair a b =>
      if a.size == 0 || b.size == 0 then
        "`error \"pair component must have positive size\" "
      else ""
  | .either a b =>
      if a.size == 0 && b.size == 0 then
        "`error \"either components cannot be both zero-sized\" "
      else ""
  | .struct name _ => validIdent name
  | .array t' _ => validArray t'

/-- Reject zero-sized SystemVerilog struct fields (`test_struct_unit`). -/
def validField (n : String) (t' : QType) : String :=
  if t'.size == 0 then "`error \"field " ++ n ++ " must have positive size\" " else ""

/-- Render a SystemVerilog type with accumulated packed array dimensions `dims`. -/
def ppType' (t : QType) (dims : String) : String :=
  validTypeShallow t ++
  match t with
  | .bits 0 => "unit" ++ dims
  | .bits sz => s!"bit{dims}[{sz - 1}:0]"
  | .pair a b => s!"Pair#({ppType' a ""}, {ppType' b ""})::t{dims}"
  | .either a b => s!"Either#({ppType' a ""}, {ppType' b ""})::t{dims}"
  | .struct name nts => mangleStructName name nts ++ dims
  | .array t' sz => ppType' t' s!"{dims}[{sz}-1:0]"

/-- Render a SystemVerilog type (`dims = ""`). -/
def ppType (t : QType) : String :=
  ppType' t ""

/-- Render a SystemVerilog `struct packed { ... }` declaration body. -/
def ppStruct (nts : QStruct) : String :=
  let dupErr :=
    if QStruct.fieldNamesDistinct nts then ""
    else "`error \"duplicate struct field\" "
  let body := nts.foldr
    (fun (n, t') acc =>
      validField n t' ++ validIdent n ++ ppType t' ++ " " ++ n ++ "; " ++ acc)
    ""
  dupErr ++ "struct packed { " ++ body ++ "}"

/-- Render a SystemVerilog `typedef` for a struct type. -/
def ppTypedef (name : String) (nts : QStruct) : String :=
  let errs := nts.foldr (fun (n, t') acc => validField n t' ++ acc) ""
  errs ++ "typedef " ++ ppStruct nts ++ " " ++ name ++ ";\n"

/-- Render `typedef`s for all topologically sorted struct types in `ts`. -/
def ppTypedefs : List QType → String
  | [] => ""
  | .struct n nts :: ts => ppTypedef (mangleStructName n nts) nts ++ ppTypedefs ts
  | _ :: ts => ppTypedefs ts

/-- Render a constant `QVec` literal in SystemVerilog `'{e_{n-1}, ..., e_0}` order. -/
def ppArrayConstWith {t' : QType} (ppElem : t'.interp → String) :
    {n : Nat} → QVec t'.interp n → String
  | 0, .nil => ""
  | 1, .cons hd .nil => ppElem hd
  | _ + 2, .cons hd tl => ppArrayConstWith ppElem tl ++ ", " ++ ppElem hd

mutual
  /-- Render a Quartz constant value in SystemVerilog syntax. -/
  def ppConst : (t : QType) → t.interp → String
    | .bits 0, _ => "tt"
    | .bits sz, v => s!"{sz}'d{v.toNat}"
    | .pair a b, (x, y) =>
        s!"Pair#({ppType a}, {ppType b})::mk({ppConst a x}, {ppConst b y})"
    | .either a b, Sum.inl v =>
        s!"Either#({ppType a}, {ppType b})::left({ppConst a v})"
    | .either a b, Sum.inr v =>
        s!"Either#({ppType a}, {ppType b})::right({ppConst b v})"
    | .struct name nts, s =>
        mangleStructName name nts ++ "'{ " ++ ppStructVal nts s ++ " }"
    | .array t' _, v =>
        "'{" ++ ppArrayConstWith (ppConst t') v ++ "}"

  /-- Render SystemVerilog struct literal fields. -/
  def ppStructVal : (fs : QStruct) → QType.interpStruct fs → String
    | [], _ => ""
    | [(n, t')], (v, _) => s!"{n}: {ppConst t' v}"
    | (n, t') :: rest, (v, vs) => s!"{n}: {ppConst t' v}, {ppStructVal rest vs}"
end

/-- Render an lvalue field/element update path in SystemVerilog. -/
def ppHoleUpd (C : QPath) (base idx : String) : String :=
  match C with
  | .hole => base
  | .pairL t1 _ => ppHoleUpd t1 (base ++ ".fst") idx
  | .pairR _ t2 => ppHoleUpd t2 (base ++ ".snd") idx
  | .struct _ _ n t _ => ppHoleUpd t (base ++ "." ++ n) idx
  | .array _ t _ => ppHoleUpd t s!"{base}[{idx}.fst]" (idx ++ ".snd")

/-- Render an rvalue field/element projection path in SystemVerilog. -/
def ppHoleGet (tHole : QType) (C : QPath) (base idx : String) : String :=
  match C with
  | .hole => base
  | .pairL t1 t2 =>
      let T1 := t1.plug tHole
      ppHoleGet tHole t1 s!"Pair#({ppType T1}, {ppType t2})::fst({base})" idx
  | .pairR t1 t2 =>
      let T2 := t2.plug tHole
      ppHoleGet tHole t2 s!"Pair#({ppType t1}, {ppType T2})::snd({base})" idx
  | .struct _ _ n t _ => ppHoleGet tHole t (base ++ "." ++ n) idx
  | .array _ t _ => ppHoleGet tHole t s!"{base}[{idx}.fst]" (idx ++ ".snd")

/-- Render a unary operator in SystemVerilog with IEEE 1800-2017 context-width barriers. -/
def ppUnop {t1 t2 : QType} (op : QUnop t1 t2) (e1Str : String) : String :=
  match op with
  | .isZero => s!"(!{e1Str})"
  | .not => s!"(~{e1Str})"
  | .opp => s!"(-{e1Str})"
  | .resize false (m := m) => s!"{m}'($unsigned({e1Str}))"
  | .resize true (m := m) => s!"$unsigned({m}'($signed({e1Str})))"
  | .left (l := l) (r := r) => s!"Either#({ppType l}, {ppType r})::left({e1Str})"
  | .right (l := l) (r := r) => s!"Either#({ppType l}, {ppType r})::right({e1Str})"
  | .slice s l => s!"{l}'($unsigned({e1Str}) >> {s})"

/-- Render a binary operator in SystemVerilog with IEEE 1800-2017 width rules. -/
def ppBinop {t1 t2 t3 : QType} (op : QBinop t1 t2 t3) (e1Str e2Str : String) : String :=
  match op with
  | .add => s!"({e1Str} + {e2Str})"
  | .sub => s!"({e1Str} - {e2Str})"
  | .and => s!"({e1Str} & {e2Str})"
  | .or => s!"({e1Str} | {e2Str})"
  | .xor => s!"({e1Str} ^ {e2Str})"
  | .slu => s!"({e1Str} << {e2Str})"
  | .sru => s!"({e1Str} >> {e2Str})"
  | .srs => s!"$unsigned(($signed({e1Str}) >>> {e2Str}))"
  | .mul (z := z) => s!"{z}'($unsigned({e1Str}) * $unsigned({e2Str}))"
  | .eqBits => s!"({e1Str} == {e2Str})"
  | .compare signed c =>
      let opStr := match c with
        | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
      let e1S := if signed then s!"$signed({e1Str})" else e1Str
      let e2S := if signed then s!"$signed({e2Str})" else e2Str
      s!"({e1S} {opStr} {e2S})"
  | .mkPair (a := a) (b := b) =>
      s!"Pair#({ppType a}, {ppType b})::mk({e1Str}, {e2Str})"
  | .app => "{" ++ e2Str ++ ", " ++ e1Str ++ "}"

/-- Render a combinational `QExpr` in SystemVerilog. -/
def ppExpr : {t : QType} → QExpr QVar QFnName t → String
  | t, .const c => ppConst t c
  | _, .var x => x
  | t, .get p r i => ppHoleGet t p (ppExpr r) (ppExpr i)
  | _, .unop op e1 => ppUnop op (ppExpr e1)
  | _, .binop op e1 e2 => ppBinop op (ppExpr e1) (ppExpr e2)
  | _, .ite cond a b => s!"({ppExpr cond} ? {ppExpr a} : {ppExpr b})"
  | _, .call f e1 => s!"{f}({ppExpr e1})"

/-- Render an extended `QEExpr` statement block in SystemVerilog. -/
def ppEExpr (ind : String) :
    {t : QType} → QEExpr QVar QFnName t → String → Nat → String × Nat
  | _, .ret exp, outVar, id => (s!"{ind}{outVar} = {ppExpr exp};", id)
  | _, .letE nameHint (tx := tx) a body, outVar, id =>
      let vname := s!"{nameHint}_{id}"
      let stmt1 :=
        s!"{ind}{validIdent nameHint}begin {ppType tx} {vname} = {ppExpr a};"
      let (stmt2, id') := ppEExpr ind (body vname) outVar (id + 1)
      (stmt1 ++ "\n" ++ stmt2 ++ " end", id')
  | _, .bind nameHint (tx := tx) a body, outVar, id =>
      let vname := s!"{nameHint}_{id}"
      let stmtDecl := s!"{ind}{validIdent nameHint}begin {ppType tx} {vname};"
      let (stmt1, id1) := ppEExpr ind a vname (id + 1)
      let (stmt2, id2) := ppEExpr ind (body vname) outVar id1
      (stmtDecl ++ "\n" ++ stmt1 ++ "\n" ++ stmt2 ++ " end", id2)
  | _, .ite cond a b, outVar, id =>
      let indNested := ind ++ "  "
      let (stmtA, id1) := ppEExpr indNested a outVar id
      let (stmtB, id2) := ppEExpr indNested b outVar id1
      (s!"{ind}if ({ppExpr cond}) begin\n{stmtA}\n{ind}end else begin\n{stmtB}\n{ind}end",
        id2)
  | _, .case scrut onL onR, outVar, id =>
      let lVar := s!"left_{id}"
      let rVar := s!"right_{id}"
      let indCase := ind ++ "  "
      let indNested := indCase ++ "  "
      let (stmtL, id1) := ppEExpr indNested (onL lVar) outVar (id + 1)
      let (stmtR, id2) := ppEExpr indNested (onR rVar) outVar id1
      let bodyStr := String.intercalate "\n" [
        s!"{ind}case ({ppExpr scrut}) matches",
        s!"{indCase}tagged left .{lVar} : begin",
        stmtL,
        s!"{indCase}end",
        s!"{indCase}tagged right .{rVar} : begin",
        stmtR,
        s!"{indCase}end",
        s!"{ind}endcase"
      ]
      (bodyStr, id2)
  | _, .upd p i es v, outVar, id =>
      let lhs := ppHoleUpd p outVar (ppExpr i)
      (s!"{ind}{outVar} = {ppExpr es};\n{ind}{lhs} = {ppExpr v};", id)

/-- Render one `function automatic` in SystemVerilog. -/
def ppFn {a b : QType} (fname argname : String)
    (fnBody : QVar a → QEExpr QVar QFnName b) : String :=
  let (body, _) := ppEExpr "  " (fnBody argname) fname 0
  s!"function automatic {ppType b} {fname} (\n  input {ppType a} {argname});\n" ++
  body ++ "\nendfunction\n"

/-- Render an entire `QFns` telescope as SystemVerilog automatic functions. -/
def ppFns {a b : QType} : QFns QVar QFnName a b → String
  | .letFn fname argname fnBody cont =>
      ppFn fname argname fnBody ++ "\n" ++ ppFns (cont fname)
  | .retFn fname argname fnBody =>
      ppFn fname argname fnBody

/-- SystemVerilog `unit`/`Pair`/`Either` class prelude matching `sv.v` L274-288. -/
def svPrelude : String :=
  String.intercalate "\n" [
    "// Generated from LeanQbe Quartz (upstream sv.v parity mode)",
    "typedef enum bit { tt } unit; // no zero-size types in SystemVerilog :/",
    "",
    "class Pair #(parameter type A, parameter type B);",
    "  typedef struct packed { A fst; B snd; } t;",
    "  static function A fst (t p); return p.fst; endfunction",
    "  static function B snd (t p); return p.snd; endfunction",
    "  static function t mk (A a, B b); return t'{a, b}; endfunction",
    "endclass",
    "",
    "class Either #(parameter type A, parameter type B);",
    "  typedef union tagged packed { A left; B right; } t;",
    "  static function t left(A a); return tagged left a; endfunction",
    "  static function t right(B b); return tagged right b; endfunction",
    "endclass"
  ]

/-- Raw SystemVerilog printer without pre-emission simplification or unit-return guard. -/
def ppUpstreamRaw {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  let typedefs := ppTypedefs (topsort (typeannotsFns fs []))
  svPrelude ++ "\n\n" ++ typedefs ++ "\n" ++ ppFns fs

/-- Upstream `sv.pp`: rejects top-level `Unit` return and applies `QFns.simplifyForEmit`. -/
def ppUpstream {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  let errPfx :=
    if b == .unit then "`error \"top-level return type cannot be unit\" \n" else ""
  errPfx ++ ppUpstreamRaw (QFns.simplifyForEmit fs)

/-- Alias for `ppUpstream`. -/
abbrev pp {a b : QType} (fs : QFns QVar QFnName a b) : String := ppUpstream fs

/-- Upstream `sv.pp_test_driver`: wraps `ppUpstream` with `$info` testbench module. -/
def ppUpstreamTestDriver {a b : QType} (fs : QFns QVar QFnName a b) : String :=
  let argStr := ppConst a a.default
  let f := s!"{getRetFname fs}({argStr})"
  ppUpstream fs ++
  s!"\nmodule __quartz_test; $info(\"%0d'h%0h\", $bits({f}), {f}); endmodule\n"

end EmitSv

end

/-! ## 3. Structural & Semantics-Preservation Properties (`<= std3`) -/

public section

namespace Pp

theorem mangleType_bits_zero : mangleType (.bits 0) = "U" := rfl

theorem natToHex_zero : natToHex 0 = "0" := rfl

theorem ppBitsHex_zero (n : Nat) : ppBitsHex (0#n) = toString n ++ "'h0" := by
  simp only [ppBitsHex, BitVec.toNat_zero, natToHex_zero, String.append_assoc]
  rfl

mutual
  private theorem qtype_beq_refl : (t : QType) → QType.beq t t = true
    | .bits _ => by simp [QType.beq]
    | .pair a b => by simp [QType.beq, qtype_beq_refl a, qtype_beq_refl b]
    | .either a b => by simp [QType.beq, qtype_beq_refl a, qtype_beq_refl b]
    | .struct _ fs => by simp [QType.beq, qstruct_beq_refl fs]
    | .array t _ => by simp [QType.beq, qtype_beq_refl t]

  private theorem qstruct_beq_refl : (fs : QStruct) → QType.beqStruct fs fs = true
    | [] => rfl
    | (_, t) :: rest => by simp [QType.beqStruct, qtype_beq_refl t, qstruct_beq_refl rest]
end

theorem isSubterm_refl (t : QType) : isSubterm t t = true := by
  have h : (t == t) = true := qtype_beq_refl t
  cases t <;> simp [isSubterm, h]

end Pp

namespace EmitSv

theorem validIdent_dollar_allowed : validIdent "a$b" = "" := rfl

theorem validIdent_empty_rejected : validIdent "" = "`error \"empty name\" " := rfl

theorem ppUpstream_simplify_sound {a b : QType}
    (fs : QFns QType.interp QType.interpFn a b) (x : a.interp) :
    (QFns.simplifyForEmit fs).interp x = fs.interp x :=
  QFns.interp_simplifyForEmit fs x

end EmitSv

end

end LeanQbe.T.Examples.Quartz.Emit
