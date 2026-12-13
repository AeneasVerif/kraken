module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.PrintUtil

/-!
# Shared C99 / C++20 Emitter Kit (`PrintCKit`)

Common pure emitter infrastructure shared by `LeanQbe.T.PrintC` and `LeanQbe.T.PrintCpp`:
- PHOAS variable/label representations (`SV`, `SL`), basic blocks (`Block`), mutable emitter
  state (`EmitState`, `EmitM`), and symbol tables (`SymMap`).
- Identifier mangling (`commonKeywords`, `isLocalPatternWith`, `baseMangleWith`,
  `buildSymMapPrefixedWith`, `buildSymMapNamesWith`, `buildSymMapWith`), string/hex formatting
  (`escapeCString`, `natToHex`, `bitsLimbsHex`, `ppFmtChar`, `ppFCmpName`),
  and `do { ... } while (0)`.
- Variable, label, jump-argument, and call/callTable formatting helpers.
- Shared SIMD lane-path and vector-lane helpers (`laneFieldPath?`, `emitSplatWith`,
  `emitInsertLaneWith`, `emitExtractLaneWith`, `emitPerm128With`, `emitPermdWith`,
  `emitVmovemaskWith`, `emitPcmpMaskWith`).
- Shared PHOAS `Expr` / `Blocks` traversal (`ppE`, `ppB`), block reachability
  (`reachableBlockIds`), function rendering (`ppDeclWith`, `ppFnWithCfg`), and TU rendering
  (`ppTModuleWith`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.PrintCKit

open LeanQbe.T

/-- PHOAS variable representation: C99/C++20 variable/parameter identifier string. -/
abbrev SV : Ty → Type := fun _ => String

/-- PHOAS label representation: monotonic block ID, label name, and block parameter names. -/
abbrev SL : List Ty → Type := fun ts => Nat × String × Tup SV ts

/-- A rendered basic block to be emitted after the entry body of a C/C++ function. -/
structure Block where
  /-- Monotonic label allocation index used to sort blocks deterministically. -/
  id : Nat
  /-- Target label identifier (e.g. `L_0`). -/
  label : String
  /-- Indented statements inside the block. -/
  body : String
  /-- Target block IDs jumped to directly from this block body. -/
  outJumps : Array Nat := #[]
  deriving Repr

/-- Mutable emitter state for emitting a single C/C++ function. -/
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
  /-- Value types referenced while emitting this function (used by C99 typedef collection). -/
  usedTys : Array Ty := #[]
  /-- Multi-return signatures referenced while emitting this function (C99). -/
  usedRets : Array (List Ty) := #[]

/-- Emitter monad threading `EmitState`. -/
abbrev EmitM := StateM EmitState

/-- Mapping from QBE function symbols to collision-free C/C++ identifiers. -/
abbrev SymMap := Sym → String

/-- Keywords, runtime identifiers, and standard C macros shared by C99 and C++20 emitters. -/
def commonKeywords : List String :=
  [ "auto", "break", "case", "char", "const", "continue", "default", "do", "double"
  , "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long"
  , "register", "return", "short", "signed", "sizeof", "static", "struct"
  , "switch", "typedef", "union", "unsigned", "void", "volatile", "while"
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
  , "errno", "abort", "exit"
  ]

/-- Return `true` if `cs` is a non-empty list of decimal digit characters. -/
def allDigits (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all Char.isDigit

/-- Return `true` when `s` matches an emitter-reserved local identifier. -/
def isLocalPatternWith (reserveS : Bool) (s : String) : Bool :=
  match s.toList with
  | 'v' :: rest => allDigits rest
  | 'p' :: rest => allDigits rest
  | 's' :: rest => reserveS && allDigits rest
  | 'L' :: '_' :: rest => allDigits rest
  | '_' :: 's' :: 'a' :: '_' :: rest => allDigits rest
  | 'b' :: rest =>
    let lhs := rest.takeWhile Char.isDigit
    let after := rest.dropWhile Char.isDigit
    !lhs.isEmpty && match after with
      | '_' :: 'p' :: rhs => allDigits rhs
      | _ => false
  | _ => false

/-- Deterministically mangle a QBE symbol into a safe C/C++ identifier base. -/
def baseMangleWith (keywords : List String) (reserveTqbePfx reserveS : Bool)
    (s : Sym) : String :=
  let cleaned := String.ofList <| s.toList.map fun c =>
    if c.isAlphanum || c == '_' then c else '_'
  match cleaned.toList with
  | [] => "fn_empty"
  | c :: _ =>
    if c.isDigit || c == '_' || keywords.contains cleaned ||
        (reserveTqbePfx && cleaned.startsWith "tqbe") ||
        isLocalPatternWith reserveS cleaned then
      "fn_" ++ cleaned
    else
      cleaned

/-- Build an injective `Sym → String` map from `(sym, prefix)` pairs, rejecting duplicates. -/
def buildSymMapPrefixedWith (mangle : Sym → String) (entries : List (Sym × String))
    (defaultPfx : String := "") : Except String SymMap := do
  let mut seen : List Sym := []
  let mut used : List String := []
  let mut pairs : List (Sym × String) := []
  for (name, pfx) in entries do
    if seen.contains name then
      throw s!"duplicate function symbol: {name}"
    seen := name :: seen
    let base := mangle (pfx ++ name)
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
    | none => mangle (defaultPfx ++ s)

/-- Build an injective `Sym → String` map, rejecting exact duplicate symbols. -/
def buildSymMapNamesWith (mangle : Sym → String) (syms : List Sym) : Except String SymMap :=
  buildSymMapPrefixedWith mangle (syms.map (·, "")) ""

/-- Build an injective `Sym → String` map across a list of `Fn`s. -/
def buildSymMapWith (mangle : Sym → String) (fns : List Fn) : Except String SymMap :=
  buildSymMapNamesWith mangle (fns.map Fn.name)

/-- Escape UTF-8 bytes into a valid C/C++ string literal body (3-digit octal escapes). -/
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

/-- Render `Fmt` to single-char tag `h`/`s`/`d`/`q`. -/
def ppFmtChar : Fmt → String
  | .h => "h"
  | .s => "s"
  | .d => "d"
  | .q => "q"

/-- Render `FCmpOp` to its lowercase mnemonic (`eq`, `ne`, ..., `uno`). -/
def ppFCmpName : FCmpOp → String
  | .eq  => "eq"
  | .ne  => "ne"
  | .lt  => "lt"
  | .le  => "le"
  | .gt  => "gt"
  | .ge  => "ge"
  | .ord => "ord"
  | .uno => "uno"

/-- Render a natural number in base-16 without prefix. -/
def natToHex (n : Nat) : String :=
  if n == 0 then "0"
  else String.ofList (Nat.toDigits 16 n)

/-- Split a `w`-bit unsigned natural into little-endian 64-bit `0x...ULL` literals. -/
def bitsLimbsHex (w n : Nat) : List String :=
  let nw := (w + 63) / 64
  let mask64 := 1 <<< 64
  (List.range nw).map fun i =>
    let limb := (n >>> (64 * i)) % mask64
    s!"0x{natToHex limb}ULL"

/-- Wrap `stmts` inside an indented `do { ... } while (0);` statement block. -/
def wrapDo (stmts : String) : String :=
  "  do { " ++ stmts ++ " } while (0);\n"

/-- Render an `Arg SV t` operand using `ppVal`. -/
def ppArgWith (ppVal : (t : Ty) → Val t → String) : {t : Ty} → Arg SV t → String
  | _, .var s => s
  | t, .imm v => ppVal t v

/-- Flatten a `Tup (Arg SV) ts` into rendered expressions using `ppVal`. -/
def ppArgsListWith (ppVal : (t : Ty) → Val t → String) :
    {ts : List Ty} → Tup (Arg SV) ts → List String
  | [], _ => []
  | _ :: _, (a, as) => ppArgWith ppVal a :: ppArgsListWith ppVal as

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

/-- Allocate a fresh function-scoped local variable using `noteUsed` and `mkDecl`. -/
def freshVarWith (noteUsed : Bool) (mkDecl : Ty → String → String)
    (t : Ty) (pfx : String := "v") : EmitM String := do
  if noteUsed then noteTy t
  let st ← get
  let name := s!"{pfx}{st.nv}"
  set { st with nv := st.nv + 1, decls := st.decls.push (mkDecl t name) }
  pure name

/-- Allocate fresh scratch variable name inside a local `do { ... } while (0);` scope. -/
def freshScratch (pfx : String := "_s") : EmitM String :=
  modifyGet fun st => (s!"{pfx}{st.ns}", { st with ns := st.ns + 1 })

/-- Allocate fresh local variables for a tuple of output types. -/
def freshTupWith (freshVarFn : Ty → EmitM String) : (ts : List Ty) → EmitM (Tup SV ts)
  | [] => pure PUnit.unit
  | t :: ts => do
    let v ← freshVarFn t
    let vs ← freshTupWith freshVarFn ts
    pure (v, vs)

/-- Allocate a fresh label `(lid, L_{lid})`. -/
def freshLabel : EmitM (Nat × String) :=
  modifyGet fun st => ((st.nl, s!"L_{st.nl}"), { st with nl := st.nl + 1 })

/-- Allocate a fresh stack-allocation buffer name `_sa_{n}`. -/
def freshStackBuf : EmitM String :=
  modifyGet fun st => (s!"_sa_{st.nsa}", { st with nsa := st.nsa + 1 })

/-- Allocate labels and hoisted block parameters for a block group signature `sig`. -/
def allocLabelsWith (noteUsed : Bool) (mkDecl : Ty → String → String) :
    (sig : List (List Ty)) → EmitM (Tup SL sig) :=
  PrintUtil.allocLabelsWith
    (modifyGet fun st => (st.nl, { st with nl := st.nl + 1 }))
    (fun lid idx t => do
      if noteUsed then noteTy t
      let name := s!"b{lid}_p{idx}"
      modify fun st => { st with decls := st.decls.push (mkDecl t name) }
      pure name)
    (fun lid ps => (lid, s!"L_{lid}", ps))

/-- Record a jump target ID in the active expression's jump set. -/
def recordJump (lid : Nat) : EmitM Unit :=
  modify fun st =>
    if st.curJumps.contains lid then st else { st with curJumps := st.curJumps.push lid }

/-- Pair block parameter types/names with their rendered jump arguments. -/
def collectJumpPairsWith (ppVal : (t : Ty) → Val t → String) :
    (ts : List Ty) → Tup SV ts → Tup (Arg SV) ts → List (Ty × String × String)
  | [], _, _ => []
  | t :: ts, (p, ps), (a, as) =>
    (t, p, ppArgWith ppVal a) :: collectJumpPairsWith ppVal ts ps as

/-- Render simultaneous assignments to block parameters before a `goto`. -/
def ppJumpArgsWith {m : Type → Type} [Monad m]
    (ppVal : (t : Ty) → Val t → String)
    (mkTmp : Nat → Ty → String → m (String × String))
    {ts : List Ty} (ps : Tup SV ts) (as : Tup (Arg SV) ts) : m String := do
  let pairs := (collectJumpPairsWith ppVal ts ps as).filter fun (_, p, a) => p != a
  match pairs with
  | [] => pure ""
  | [(_, p, a)] => pure s!"  {p} = {a};\n"
  | _ =>
    let mut tmps : List String := []
    let mut assigns : List String := []
    let mut idx : Nat := 0
    for (t, p, a) in pairs do
      let (j, decl) ← mkTmp idx t a
      tmps := tmps ++ [decl]
      assigns := assigns ++ [s!"    {p} = {j};"]
      idx := idx + 1
    pure ("  do {\n" ++ String.intercalate "\n" tmps ++ "\n"
      ++ String.intercalate "\n" assigns ++ "\n  } while (0);\n")

/-- Compute block IDs reachable from entry jumps to avoid `-Wunused-label`. -/
def reachableBlockIds (blocks : Array Block) (seeds : Array Nat) : Array Nat :=
  (PrintUtil.liveBlockSet Block.id Block.outJumps blocks seeds).toArray

/-- Construct initial parameter names `p0, p1, ...`. -/
def allocEntryParams : (idx : Nat) → (ts : List Ty) → Tup SV ts
  | _, [] => PUnit.unit
  | idx, _ :: ts => (s!"p{idx}", allocEntryParams (idx + 1) ts)

/-- Format parameter declaration strings and `(void)` suppression lines for `as`. -/
def ppFnSigDecls (ppTyFn : Ty → String) (as : List Ty) : List String × List String :=
  as.zipIdx.foldr (fun (t, i) (ds, vs) =>
    let p := s!"p{i}"
    (s!"{ppTyFn t} {p}" :: ds, s!"  (void){p};\n" :: vs)
  ) ([], [])

/-- Render call-result binding statement(s) for `callExpr`. -/
def ppCallBindWith {m : Type → Type} [Monad m]
    (isCpp : Bool) (scratch : String → m String) (ppRetTyFn : List Ty → String)
    (bs : List Ty) (outs : Tup SV bs) (callExpr : String) : m String :=
  match bs, outs with
  | [], _ => pure s!"(void){callExpr};"
  | [_], (v, _) => pure s!"{v} = {callExpr};"
  | _, _ =>
    if isCpp then
      let vs := String.intercalate ", " (ppTupVars outs)
      pure s!"::std::tie({vs}) = {callExpr};"
    else do
      let rvar ← scratch "_cr"
      let assigns := (ppTupVars outs).zipIdx.map fun (v, i) => s!"{v} = {rvar}._{i};"
      pure (s!"{ppRetTyFn bs} {rvar} = {callExpr}; " ++ String.intercalate " " assigns)

/-- Render a call statement binding result tuple `outs`. -/
def ppAssignCallWith {m : Type → Type} [Monad m]
    (isCpp : Bool) (noteTyFn : Ty → m Unit) (noteRetFn : List Ty → m Unit)
    (scratch : String → m String) (ppRetTyFn : List Ty → String)
    (bs : List Ty) (outs : Tup SV bs) (callee : String) (args : List String) : m String := do
  let effArgs := if isCpp then "mem" :: args else args
  let callExpr := s!"{callee}({String.intercalate ", " effArgs})"
  match bs with
  | [] => pure s!"  (void){callExpr};\n"
  | [b] =>
    noteTyFn b
    let stmt ← ppCallBindWith isCpp scratch ppRetTyFn bs outs callExpr
    pure s!"  {stmt}\n"
  | _ =>
    noteRetFn bs
    let stmt ← ppCallBindWith isCpp scratch ppRetTyFn bs outs callExpr
    pure (if isCpp then s!"  {stmt}\n" else wrapDo stmt)

/-- Render an indirect `callTable` dispatch via a `static const` function-pointer table. -/
def ppAssignCallTableWith {m : Type → Type} [Monad m]
    (isCpp : Bool) (noteTyFn : Ty → m Unit) (noteRetFn : List Ty → m Unit)
    (scratch : String → m String) (ppTyFn : Ty → String) (ppRetTyFn : List Ty → String)
    (tbl : CallTable) (as bs : List Ty) (outs : Tup SV bs)
    (idxExpr : String) (args : List String) (symMap : SymMap) : m String := do
  for t in as do noteTyFn t
  for t in bs do noteTyFn t
  if bs.length >= 2 then noteRetFn bs
  let ubMacro := if isCpp then "TQBE_UB" else "TQBE_C_UB"
  if tbl.targets.isEmpty then
    let voids := s!"(void)({idxExpr});" :: args.map (fun a => s!"(void)({a});")
    pure (wrapDo (String.intercalate " " voids ++ s!" {ubMacro}(\"callTable out of bounds\");"))
  else
    let fnTy ← if isCpp then pure "_ct_fn" else scratch "_ctf"
    let tblVar ← if isCpp then pure "_ct" else scratch "_ct"
    let idxVar ← if isCpp then pure "_cti" else scratch "_cti"
    let paramTys :=
      if isCpp then String.intercalate ", " ("::tqbe::Mem&" :: as.map ppTyFn)
      else if as.isEmpty then "void"
      else String.intercalate ", " (as.map ppTyFn)
    let retTy := ppRetTyFn bs
    let entries := String.intercalate ", " <|
      tbl.targets.map fun f => if isCpp then s!"&{symMap f}" else symMap f
    let n := tbl.targets.length
    let effArgs := if isCpp then "mem" :: args else args
    let callStmt ← ppCallBindWith isCpp scratch ppRetTyFn bs outs
      s!"{tblVar}[{idxVar}]({String.intercalate ", " effArgs})"
    let tyAlias := if isCpp then s!"using {fnTy} = {retTy}(*)({paramTys});"
      else s!"typedef {retTy} (*{fnTy})({paramTys});"
    let idxInit := if isCpp then s!"static_cast<uint32_t>(({idxExpr}).word(0))"
      else s!"(uint32_t)({idxExpr})"
    let lines :=
      [ tyAlias
      , s!"static const {fnTy} {tblVar}[{n}] = \{{entries}};"
      , s!"uint32_t {idxVar} = {idxInit};"
      , s!"if ({idxVar} >= {n}U) \{ {ubMacro}(\"callTable out of bounds\"); }"
      , callStmt ]
    pure <|
      if isCpp then "  do {\n    " ++ String.intercalate "\n    " lines ++ "\n  } while (0);\n"
      else wrapDo (String.intercalate " " lines)

/-- Render an indirect 64-bit function-pointer `callInd` dispatch with explicit null guard
and strict-aliasing-safe `memcpy` pointer reconstitution. -/
def ppAssignCallIndWith {m : Type → Type} [Monad m]
    (isCpp : Bool) (noteTyFn : Ty → m Unit) (noteRetFn : List Ty → m Unit)
    (scratch : String → m String) (ppTyFn : Ty → String) (ppRetTyFn : List Ty → String)
    (as bs : List Ty) (outs : Tup SV bs) (fnExpr : String) (args : List String) : m String := do
  for t in as do noteTyFn t
  for t in bs do noteTyFn t
  if bs.length >= 2 then noteRetFn bs
  let ubMacro := if isCpp then "TQBE_UB" else "TQBE_C_UB"
  let fnTy ← if isCpp then pure "_ci_fn" else scratch "_cif"
  let ptrVar ← if isCpp then pure "_cip" else scratch "_cip"
  let fnVar ← if isCpp then pure "_ci" else scratch "_ci"
  let paramTys :=
    if isCpp then String.intercalate ", " ("::tqbe::Mem&" :: as.map ppTyFn)
    else if as.isEmpty then "void"
    else String.intercalate ", " (as.map ppTyFn)
  let retTy := ppRetTyFn bs
  let effArgs := if isCpp then "mem" :: args else args
  let callStmt ← ppCallBindWith isCpp scratch ppRetTyFn bs outs
    s!"{fnVar}({String.intercalate ", " effArgs})"
  let tyAlias := if isCpp then s!"using {fnTy} = {retTy}(*)({paramTys});"
    else s!"typedef {retTy} (*{fnTy})({paramTys});"
  let ptrInit := if isCpp then s!"({fnExpr}).word(0)"
    else s!"(uint64_t)({fnExpr})"
  let nullInit := if isCpp then "nullptr" else "0"
  let memcpyFn := if isCpp then "::std::memcpy" else "memcpy"
  let lines :=
    [ tyAlias
    , s!"uint64_t {ptrVar} = {ptrInit};"
    , s!"if ({ptrVar} == 0ULL) \{ {ubMacro}(\"null callInd\"); }"
    , s!"{fnTy} {fnVar} = {nullInit};"
    , s!"{memcpyFn}(&{fnVar}, &{ptrVar}, sizeof({fnVar}));"
    , callStmt ]
  pure <|
    if isCpp then "  do {\n    " ++ String.intercalate "\n    " lines ++ "\n  } while (0);\n"
    else wrapDo (String.intercalate " " lines)

/-- Format a single byte as a C99/C++20 unsigned hex literal (`0x00U`). -/
def ppHexByte (b : UInt8) : String :=
  let digits := "0123456789ABCDEF".toList
  let hi := digits.getD (b.toNat / 16) '0'
  let lo := digits.getD (b.toNat % 16) '0'
  s!"0x{hi}{lo}U"

/-- Chunk a byte list into rows of at most 16 bytes for clean C99/C++20 array emission. -/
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

/-- Coalesced item list for emitting a relocatable `.data.rel.ro` struct definition. -/
inductive CoalescedRoItem where
  | bytes (bs : List UInt8)
  | fnPtr (sym : Sym)
  | roPtr (sym : Sym) (addend : Int64)

def coalesceRodataItemsAux (pending : List UInt8) :
    List RodataItem → List CoalescedRoItem
  | [] => if pending.isEmpty then [] else [.bytes pending]
  | .bytes d :: rest => coalesceRodataItemsAux (pending ++ d.data.toList) rest
  | .zero n :: rest => coalesceRodataItemsAux (pending ++ List.replicate n 0) rest
  | .fnPtr sym :: rest =>
    let pfx := if pending.isEmpty then [] else [.bytes pending]
    pfx ++ [.fnPtr sym] ++ coalesceRodataItemsAux [] rest
  | .roPtr sym add :: rest =>
    let pfx := if pending.isEmpty then [] else [.bytes pending]
    pfx ++ [.roPtr sym add] ++ coalesceRodataItemsAux [] rest

/-- Collect all `.roPtr` target symbols referenced by `d`. -/
def roPtrDeps (d : RodataDef) : List Sym :=
  d.items.filterMap fun
    | .roPtr sym _ => some sym
    | _ => none

/-- Iteratively order relocatable `RodataDef`s so `.roPtr` targets precede referrers. -/
def topoOrderRelocRodata : Nat → List Sym → List RodataDef → List RodataDef
  | 0, _, rem => rem
  | _ + 1, _, [] => []
  | fuel + 1, emitted, rem =>
    let remNames := rem.map (·.name)
    let ready := rem.filter fun d =>
      (roPtrDeps d).all fun dep => emitted.contains dep || !remNames.contains dep
    if ready.isEmpty then rem
    else
      let readyNames := ready.map (·.name)
      let nextRem := rem.filter fun d => !readyNames.contains d.name
      ready ++ topoOrderRelocRodata fuel (emitted ++ readyNames) nextRem

/-- Partition `ds` so relocation-free `.rodata` definitions precede relocatable `.data.rel.ro`
definitions (ensuring `.roPtr` initializers see their targets in scope). -/
def orderRodataForEmit (ds : List RodataDef) : List RodataDef :=
  let pureRo := ds.filter (!·.hasRelocs)
  let relRo := ds.filter (·.hasRelocs)
  pureRo ++ topoOrderRelocRodata relRo.length (pureRo.map (·.name)) relRo

/-- Render a `RodataDef` as a C99 (`isCpp = false`) or C++20 (`isCpp = true`) constant object.
Relocation-free objects emit `const uint8_t sym[N]`; objects containing `.fnPtr`/`.roPtr` emit a
layout-exact `const struct { ... } sym` initialized with function/rodata pointers. -/
def ppRodataDefWith (isCpp : Bool) (symMap : SymMap) (d : RodataDef) : String :=
  if !d.hasRelocs then
    let bs := d.evalBytes
    let bytesToEmit := if bs.isEmpty then [0] else bs
    let n := bytesToEmit.length
    let prefixDecl :=
      if isCpp then
        let unusedAttr := if d.isGlobal then "" else "[[maybe_unused]] "
        let alignAttr := if d.align > 1 then s!"alignas({d.align}) " else ""
        let storage := if d.isGlobal then "" else "static "
        s!"{unusedAttr}{alignAttr}{storage}"
      else
        let linkage := if d.isGlobal then "" else "static TQBE_C_UNUSED "
        let alignAttr := if d.align > 1 then s!"TQBE_C_ALIGNAS({d.align}) " else ""
        s!"{linkage}{alignAttr}"
    let rows := chunkBytes16 bytesToEmit
    let body := String.intercalate ",\n  "
      (rows.map fun row => String.intercalate ", " (row.map ppHexByte))
    s!"{prefixDecl}const uint8_t {symMap d.name}[{n}] = " ++ "{\n  " ++ body ++ "\n};\n"
  else
    let items := coalesceRodataItemsAux [] d.items
    let (needsPacked, _) := items.foldl (fun (pk, off) it =>
      match it with
      | .bytes bs => (pk, off + bs.length)
      | .fnPtr _ | .roPtr _ _ => (pk || (off % 8 != 0), off + 8)) (false, 0)
    let effAlign := if needsPacked then max 1 d.align else max 8 d.align
    let prefixDecl :=
      if isCpp then
        let unusedAttr := if d.isGlobal then "" else "[[maybe_unused]] "
        let alignAttr := if effAlign > 1 then s!"alignas({effAlign}) " else ""
        let storage := if d.isGlobal then "" else "static "
        s!"{unusedAttr}{alignAttr}{storage}"
      else
        let linkage := if d.isGlobal then "" else "static TQBE_C_UNUSED "
        let alignAttr := if effAlign > 1 then s!"TQBE_C_ALIGNAS({effAlign}) " else ""
        s!"{linkage}{alignAttr}"
    let packAttr :=
      if needsPacked then
        if isCpp then "TQBE_CPP_PACKED " else "TQBE_C_PACKED "
      else ""
    let fldsAndInits := items.zipIdx.map fun (it, idx) =>
      match it with
      | .bytes bs =>
        let fld := s!"  uint8_t _b{idx}[{bs.length}];"
        let vals := String.intercalate ", " (bs.map ppHexByte)
        let ini := "  { " ++ vals ++ " }"
        (fld, ini)
      | .fnPtr sym =>
        let fld := s!"  void (*_p{idx})(void);"
        let ini :=
          if isCpp then s!"  reinterpret_cast<void (*)(void)>(&{symMap sym})"
          else s!"  (void (*)(void))(&{symMap sym})"
        (fld, ini)
      | .roPtr sym add =>
        let fld := s!"  const uint8_t *_r{idx};"
        let basePtr :=
          if isCpp then s!"reinterpret_cast<const uint8_t *>(&{symMap sym})"
          else s!"(const uint8_t *)(&{symMap sym})"
        let ini :=
          if add.toInt == 0 then s!"  {basePtr}"
          else if isCpp then s!"  {basePtr} + static_cast<ptrdiff_t>({add.toInt}LL)"
          else s!"  {basePtr} + ((ptrdiff_t)({add.toInt}LL))"
        (fld, ini)
    let fldsStr := String.intercalate "\n" (fldsAndInits.map (·.1))
    let initsStr := String.intercalate ",\n" (fldsAndInits.map (·.2))
    let diagPush := if isCpp then "TQBE_CPP_DIAG_PUSH\nTQBE_CPP_IGNORE_FNCAST\n"
      else "TQBE_C_DIAG_PUSH\nTQBE_C_IGNORE_FNCAST\n"
    let diagPop := if isCpp then "TQBE_CPP_DIAG_POP\n" else "TQBE_C_DIAG_POP\n"
    diagPush ++
      s!"{prefixDecl}const struct {packAttr}\{\n{fldsStr}\n} {symMap d.name} = \{\n" ++
      s!"{initsStr}\n};\n" ++ diagPop

/-- Render a return statement from a tuple of result arguments. -/
def ppRetStmtWith {m : Type → Type} [Monad m]
    (isCpp : Bool) (noteTyFn : Ty → m Unit) (noteRetFn : List Ty → m Unit)
    (scratch : String → m String) (ppValFn : (t : Ty) → Val t → String)
    (ppRetTyFn : List Ty → String) (ppRetZeroFn : List Ty → String) :
    (rs : List Ty) → Tup (Arg SV) rs → m String
  | [], _ => pure (if isCpp then "  return {};\n" else "  return;\n")
  | [r], (a, _) => do
    noteTyFn r
    pure s!"  return {ppArgWith ppValFn a};\n"
  | rs, vs =>
    if isCpp then
      let xs := String.intercalate ", " (ppArgsListWith ppValFn vs)
      pure s!"  return ::std::make_tuple({xs});\n"
    else do
      noteRetFn rs
      let rv ← scratch "_rv"
      let assigns := (ppArgsListWith ppValFn vs).zipIdx.map fun (a, i) => s!"{rv}._{i} = {a};"
      let stmt := s!"{ppRetTyFn rs} {rv} = {ppRetZeroFn rs}; "
        ++ String.intercalate " " assigns ++ s!" return {rv};"
      pure (wrapDo stmt)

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

/-- Language hooks for shared SIMD lane operations (`splat`, `insertLane`, `permd`, etc.). -/
structure SimdCfg (m : Type → Type) where
  note : Ty → m Unit
  bind : Ty → String → String → m (String × String)
  scratch : String → m String
  zeroExpr : Ty → String
  u32Type : String
  castIdx : String → String
  msbCond : Nat → String → String
  isCpp : Bool

/-- Emit `splat s v` replicating `a` across all `s`-typed subtrees of `v`. -/
def emitSplatWith {m : Type → Type} [Monad m] (cfg : SimdCfg m) (pfx : String)
    (s v : Ty) (dst a : String) : m String := do
  cfg.note s
  cfg.note v
  match factorLanes s v with
  | none => pure (wrapDo s!"(void)({a}); {dst} = {cfg.zeroExpr v};")
  | some n =>
    let (da, va) ← cfg.bind s a pfx
    let assigns := (List.range n).filterMap fun i =>
      (laneFieldPath? s v i).map fun p => s!"{dst}{p} = {va};"
    pure (wrapDo (s!"{da} " ++ String.intercalate " " assigns))

/-- Emit `insertLane v e i` replacing the `i`-th `e`-typed subtree of `v`. -/
def emitInsertLaneWith {m : Type → Type} [Monad m] (cfg : SimdCfg m)
    (pfxV pfxE : String) (v e : Ty) (i : Nat) (dst a b : String) : m String := do
  cfg.note v
  cfg.note e
  match laneFieldPath? e v i with
  | some p =>
    let (da, va) ← cfg.bind v a pfxV
    let (db, vb) ← cfg.bind e b pfxE
    pure (wrapDo s!"{da} {db} {dst} = {va}; {dst}{p} = {vb};")
  | none => pure (wrapDo s!"{dst} = {a}; (void)({b});")

/-- Emit `extractLane v e i` projecting the `i`-th `e`-typed subtree of `v`. -/
def emitExtractLaneWith {m : Type → Type} [Monad m] (cfg : SimdCfg m) (pfx : String)
    (v e : Ty) (i : Nat) (dst a : String) : m String := do
  cfg.note v
  cfg.note e
  match laneFieldPath? e v i with
  | some p =>
    let (da, va) ← cfg.bind v a pfx
    pure (wrapDo s!"{da} {dst} = {va}{p};")
  | none => pure (wrapDo s!"(void)({a}); {dst} = {cfg.zeroExpr e};")

/-- Emit `perm128 t imm` (`vperm2i128` 128-bit half permute with zero-masking). -/
def emitPerm128With {m : Type → Type} [Monad m] (cfg : SimdCfg m) (pfxA pfxB : String)
    (t : Ty) (imm : BitVec 8) (dst a b : String) : m String := do
  cfg.note t
  match t with
  | .pair h1 h2 =>
    if h1.beq h2 && h1.size == 128 then
      let (da, va) ← cfg.bind t a pfxA
      let (db, vb) ← cfg.bind t b pfxB
      let pick (ctl : Nat) (z : Bool) : String :=
        if z then cfg.zeroExpr h1
        else match ctl % 4 with
          | 0 => s!"{va}.first"
          | 1 => s!"{va}.second"
          | 2 => s!"{vb}.first"
          | _ => s!"{vb}.second"
      let lo := pick (imm.toNat % 4) (imm.getLsbD 3)
      let hi := pick ((imm.toNat / 16) % 4) (imm.getLsbD 7)
      let voids := if cfg.isCpp then s!" (void){va}; (void){vb};" else ""
      pure (wrapDo s!"{da} {db}{voids} {dst}.first = {lo}; {dst}.second = {hi};")
    else pure (wrapDo s!"{dst} = {a}; (void)({b});")
  | _ => pure (wrapDo s!"{dst} = {a}; (void)({b});")

/-- Emit `permd idxTy t` (`vpermd` 8-lane `v8i32` variable dword permute). -/
def emitPermdWith {m : Type → Type} [Monad m] (cfg : SimdCfg m)
    (pfxI pfxS arrSPfx arrIPfx : String)
    (idxTy t : Ty) (dst idx src : String) : m String := do
  cfg.note idxTy
  cfg.note t
  if idxTy.beq v8i32 && t.beq v8i32 then
    let (di, vi) ← cfg.bind v8i32 idx pfxI
    let (ds, vs) ← cfg.bind v8i32 src pfxS
    let arrS ← cfg.scratch arrSPfx
    let arrI ← cfg.scratch arrIPfx
    let paths := (List.range 8).map fun k => (laneFieldPath? i32 v8i32 k).getD ""
    let sElems := String.intercalate ", " (paths.map fun p => s!"{vs}{p}")
    let iElems := String.intercalate ", " (paths.map fun p => cfg.castIdx s!"{vi}{p}")
    let assigns := String.intercalate " " <| paths.zipIdx.map fun (p, k) =>
      s!"{dst}{p} = {arrS}[{arrI}[{k}U] & 7U];"
    pure (wrapDo <| s!"{di} {ds} {cfg.u32Type} {arrS}[8] = \{{sElems}}; "
      ++ s!"uint32_t {arrI}[8] = \{{iElems}}; {assigns}")
  else pure (wrapDo s!"(void)({idx}); {dst} = {src};")

/-- Walk a positive-bitvector `Ty` collecting MSB-bit-test statements into `acc`. -/
def vmovemaskTree (msbCond : Nat → String → String) (acc : String) :
    Ty → String → Nat → String × Nat
  | .bits n, expr, idx =>
    (s!"if ({msbCond n expr}) \{ {acc} |= (1ULL << {idx}U); }", idx + 1)
  | .pair x y, expr, idx =>
    let (s1, i1) := vmovemaskTree msbCond acc x s!"{expr}.first" idx
    let (s2, i2) := vmovemaskTree msbCond acc y s!"{expr}.second" i1
    (s!"{s1} {s2}", i2)
  | _, _, idx => ("", idx + 1)

/-- Emit `vmovemask` collecting MSBs of `≤ 64` `.bits` leaves into a 64-bit word. -/
def emitVmovemaskWith {m : Type → Type} [Monad m] (cfg : SimdCfg m)
    (t : Ty) (dst a : String) : m String := do
  cfg.note t
  cfg.note i64
  if !(isPosBitsTree t && leafCount t ≤ 64) then
    let z := if cfg.isCpp then "::tqbe::bits<64>(0ULL)" else "0ULL"
    pure (wrapDo s!"(void)({a}); {dst} = {z};")
  else
    let (da, va) ← cfg.bind t a (if cfg.isCpp then "_va" else "_vmm")
    let acc := if cfg.isCpp then "_m" else dst
    let stmts := (vmovemaskTree cfg.msbCond acc t va 0).1
    if cfg.isCpp then
      pure (wrapDo s!"{da} uint64_t _m = 0ULL; {stmts} {dst} = ::tqbe::bits<64>(_m);")
    else
      pure (wrapDo s!"{da} {dst} = 0ULL; {stmts}")

/-- Language hooks for shared `OpCode` dispatch (`ppOpCodeWith`). -/
structure OpCfg (m : Type → Type) where
  ppVal : (t : Ty) → Val t → String
  simd : SimdCfg m
  copy : Ty → String → String → m String
  unTy : String → Ty → String → String → m String
  binTy : String → Ty → String → String → String → m String
  ternlog : Ty → Nat → String → String → String → String → m String
  fsh : String → Nat → String → String → String → String → m String
  bitsUn : String → Nat → String → String → m String
  bitsDiv : String → Nat → String → String → String → m String
  widthConv : String → Nat → Nat → String → String → m String
  carryMulw : String → Nat → String → String → String → String → Option String → m String
  cmp : CmpOp → Ty → Ty → String → String → String → m String
  select : Ty → String → String → String → String → m String
  blend : Ty → Ty → String → String → String → String → m String
  ofBool : Nat → String → String → m String
  mkpair : Ty → Ty → String → String → String → m String
  unpair : Ty → Ty → String → String → String → m String
  bitcast : Ty → Ty → String → String → m String
  simdPack : String → Ty → String → String → Option String → Option Nat → m String
  sha : String → String → List String → m String
  pcmpMask : CmpOp → Ty → String → String → String → m String
  flt : String → Option FCmpOp → Ty → Option Ty → String → List String → m String
  fptoi : Bool → Fmt → Nat → String → String → m String
  itofp : Bool → Nat → Fmt → String → String → m String
  fcvt : Fmt → Fmt → String → String → m String
  vfcvt : Ty → Ty → String → String → m String

/-- Render any `OpCode sig rs` statement binding `outs` from `args` via `cfg`. -/
def ppOpCodeWith {m : Type → Type} [Monad m] (cfg : OpCfg m) :
    {sig rs : List Ty} → OpCode sig rs → Tup SV rs → Tup (Arg SV) sig → m String
  | _, _, .copy t, (v, _), (a, _) | _, _, .declassify t, (v, _), (a, _) =>
    cfg.copy t v (ppArgWith cfg.ppVal a)
  | _, _, .add t, (v, _), (a, b, _) =>
    cfg.binTy "add" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .sub t, (v, _), (a, b, _) =>
    cfg.binTy "sub" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .mul t, (v, _), (a, b, _) =>
    cfg.binTy "mul" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .neg t, (v, _), (a, _) => cfg.unTy "neg" t v (ppArgWith cfg.ppVal a)
  | _, _, .and t, (v, _), (a, b, _) =>
    cfg.binTy "and" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .or t, (v, _), (a, b, _) =>
    cfg.binTy "or" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .xor t, (v, _), (a, b, _) =>
    cfg.binTy "xor" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .not t, (v, _), (a, _) => cfg.unTy "not" t v (ppArgWith cfg.ppVal a)
  | _, _, .ternlog t imm, (v, _), (a, b, c, _) =>
    cfg.ternlog t imm.toNat v (ppArgWith cfg.ppVal a)
      (ppArgWith cfg.ppVal b) (ppArgWith cfg.ppVal c)
  | _, _, .shl t, (v, _), (a, s, _) =>
    cfg.binTy "shl" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal s)
  | _, _, .lshr t, (v, _), (a, s, _) =>
    cfg.binTy "lshr" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal s)
  | _, _, .ashr t, (v, _), (a, s, _) =>
    cfg.binTy "ashr" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal s)
  | _, _, .rotl t, (v, _), (a, s, _) =>
    cfg.binTy "rotl" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal s)
  | _, _, .rotr t, (v, _), (a, s, _) =>
    cfg.binTy "rotr" t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal s)
  | _, _, .fshl n, (v, _), (a, b, c, _) =>
    cfg.fsh "fshl" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b) (ppArgWith cfg.ppVal c)
  | _, _, .fshr n, (v, _), (a, b, c, _) =>
    cfg.fsh "fshr" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b) (ppArgWith cfg.ppVal c)
  | _, _, .bswap t, (v, _), (a, _) => cfg.unTy "bswap" t v (ppArgWith cfg.ppVal a)
  | _, _, .clz n, (v, _), (a, _) => cfg.bitsUn "clz" n v (ppArgWith cfg.ppVal a)
  | _, _, .cls n, (v, _), (a, _) => cfg.bitsUn "cls" n v (ppArgWith cfg.ppVal a)
  | _, _, .rbit n, (v, _), (a, _) => cfg.bitsUn "rbit" n v (ppArgWith cfg.ppVal a)
  | _, _, .ctz n, (v, _), (a, _) => cfg.bitsUn "ctz" n v (ppArgWith cfg.ppVal a)
  | _, _, .popcnt n, (v, _), (a, _) => cfg.bitsUn "popcnt" n v (ppArgWith cfg.ppVal a)
  | _, _, .cmp op t m _, (v, _), (a, b, _) =>
    cfg.cmp op t m v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .select t, (v, _), (c, a, b, _) =>
    cfg.select t v (ppArgWith cfg.ppVal c) (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .blend t m _, (v, _), (mask, a, b, _) =>
    cfg.blend t m v (ppArgWith cfg.ppVal mask) (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .zext m n, (v, _), (a, _) => cfg.widthConv "zext" m n v (ppArgWith cfg.ppVal a)
  | _, _, .sext m n, (v, _), (a, _) => cfg.widthConv "sext" m n v (ppArgWith cfg.ppVal a)
  | _, _, .trunc m n, (v, _), (a, _) => cfg.widthConv "trunc" m n v (ppArgWith cfg.ppVal a)
  | _, _, .ofBool n, (v, _), (a, _) => cfg.ofBool n v (ppArgWith cfg.ppVal a)
  | _, _, .addc n, (s, c, _), (a, b, cin, _) =>
    cfg.carryMulw "addc" n s c (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
      (some (ppArgWith cfg.ppVal cin))
  | _, _, .subb n, (d, b, _), (x, y, bin, _) =>
    cfg.carryMulw "subb" n d b (ppArgWith cfg.ppVal x) (ppArgWith cfg.ppVal y)
      (some (ppArgWith cfg.ppVal bin))
  | _, _, .umulw n, (lo, hi, _), (a, b, _) =>
    cfg.carryMulw "umulw" n lo hi (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b) none
  | _, _, .smulw n, (lo, hi, _), (a, b, _) =>
    cfg.carryMulw "smulw" n lo hi (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b) none
  | _, _, .udiv n, (v, _), (a, b, _) =>
    cfg.bitsDiv "udiv" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .sdiv n, (v, _), (a, b, _) =>
    cfg.bitsDiv "sdiv" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .urem n, (v, _), (a, b, _) =>
    cfg.bitsDiv "urem" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .srem n, (v, _), (a, b, _) =>
    cfg.bitsDiv "srem" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .udiv0 n, (v, _), (a, b, _) =>
    cfg.bitsDiv "udiv0" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .sdiv0 n, (v, _), (a, b, _) =>
    cfg.bitsDiv "sdiv0" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .urem0 n, (v, _), (a, b, _) =>
    cfg.bitsDiv "urem0" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .srem0 n, (v, _), (a, b, _) =>
    cfg.bitsDiv "srem0" n v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .mkpair a b, (v, _), (x, y, _) =>
    cfg.mkpair a b v (ppArgWith cfg.ppVal x) (ppArgWith cfg.ppVal y)
  | _, _, .unpair a b, (x, y, _), (p, _) => cfg.unpair a b x y (ppArgWith cfg.ppVal p)
  | _, _, .bitcast s u _, (v, _), (a, _) => cfg.bitcast s u v (ppArgWith cfg.ppVal a)
  | _, _, .shufd t imm, (v, _), (a, _) =>
    cfg.simdPack "shufd" t v (ppArgWith cfg.ppVal a) none (some imm.toNat)
  | _, _, .shufb t, (v, _), (a, b, _) =>
    cfg.simdPack "shufb" t v (ppArgWith cfg.ppVal a) (some (ppArgWith cfg.ppVal b)) none
  | _, _, .alignr t imm, (v, _), (hi, lo, _) =>
    cfg.simdPack "alignr" t v (ppArgWith cfg.ppVal hi)
      (some (ppArgWith cfg.ppVal lo)) (some imm.toNat)
  | _, _, .blendw t imm, (v, _), (a, b, _) =>
    cfg.simdPack "blendw" t v (ppArgWith cfg.ppVal a)
      (some (ppArgWith cfg.ppVal b)) (some imm.toNat)
  | _, _, .sha256rnds2, (v, _), (cdgh, abef, wk, _) =>
    cfg.sha "sha256rnds2" v
      [ppArgWith cfg.ppVal cdgh, ppArgWith cfg.ppVal abef, ppArgWith cfg.ppVal wk]
  | _, _, .sha256msg1, (v, _), (w0123, w4, _) =>
    cfg.sha "sha256msg1" v [ppArgWith cfg.ppVal w0123, ppArgWith cfg.ppVal w4]
  | _, _, .sha256msg2, (v, _), (sums, w, _) =>
    cfg.sha "sha256msg2" v [ppArgWith cfg.ppVal sums, ppArgWith cfg.ppVal w]
  | _, _, .pcmpMask op t, (v, _), (a, b, _) =>
    cfg.pcmpMask op t v (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .vmovemask t, (v, _), (a, _) =>
    emitVmovemaskWith cfg.simd t v (ppArgWith cfg.ppVal a)
  | _, _, .splat s dstTy, (v, _), (a, _) =>
    emitSplatWith cfg.simd (if cfg.simd.isCpp then "_sa" else "_spl") s dstTy v
      (ppArgWith cfg.ppVal a)
  | _, _, .insertLane vecTy elemTy i, (v, _), (a, b, _) =>
    emitInsertLaneWith cfg.simd (if cfg.simd.isCpp then "_va" else "_insv")
      (if cfg.simd.isCpp then "_ve" else "_inse") vecTy elemTy i v
      (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .extractLane vecTy elemTy i, (v, _), (a, _) =>
    emitExtractLaneWith cfg.simd (if cfg.simd.isCpp then "_va" else "_extv")
      vecTy elemTy i v (ppArgWith cfg.ppVal a)
  | _, _, .perm128 t imm, (v, _), (a, b, _) =>
    emitPerm128With cfg.simd (if cfg.simd.isCpp then "_pa" else "_p128a")
      (if cfg.simd.isCpp then "_pb" else "_p128b") t imm v
      (ppArgWith cfg.ppVal a) (ppArgWith cfg.ppVal b)
  | _, _, .permd idxTy t, (v, _), (idx, src, _) =>
    emitPermdWith cfg.simd (if cfg.simd.isCpp then "_pi" else "_pmdi")
      (if cfg.simd.isCpp then "_ps" else "_pmds")
      (if cfg.simd.isCpp then "_arrS" else "_pms")
      (if cfg.simd.isCpp then "_arrI" else "_pmi")
      idxTy t v (ppArgWith cfg.ppVal idx) (ppArgWith cfg.ppVal src)
  | _, _, .fadd t, (v, _), (a, b, _) =>
    cfg.flt "fadd" none t none v [ppArgWith cfg.ppVal a, ppArgWith cfg.ppVal b]
  | _, _, .fsub t, (v, _), (a, b, _) =>
    cfg.flt "fsub" none t none v [ppArgWith cfg.ppVal a, ppArgWith cfg.ppVal b]
  | _, _, .fmul t, (v, _), (a, b, _) =>
    cfg.flt "fmul" none t none v [ppArgWith cfg.ppVal a, ppArgWith cfg.ppVal b]
  | _, _, .fdiv t, (v, _), (a, b, _) =>
    cfg.flt "fdiv" none t none v [ppArgWith cfg.ppVal a, ppArgWith cfg.ppVal b]
  | _, _, .ffma t, (v, _), (a, b, c, _) =>
    cfg.flt "ffma" none t none v
      [ppArgWith cfg.ppVal a, ppArgWith cfg.ppVal b, ppArgWith cfg.ppVal c]
  | _, _, .fsqrt t, (v, _), (a, _) =>
    cfg.flt "fsqrt" none t none v [ppArgWith cfg.ppVal a]
  | _, _, .fneg t, (v, _), (a, _) =>
    cfg.flt "fneg" none t none v [ppArgWith cfg.ppVal a]
  | _, _, .fabs t, (v, _), (a, _) =>
    cfg.flt "fabs" none t none v [ppArgWith cfg.ppVal a]
  | _, _, .fcmp op t m _, (v, _), (a, b, _) =>
    cfg.flt "fcmp" (some op) t (some m) v [ppArgWith cfg.ppVal a, ppArgWith cfg.ppVal b]
  | _, _, .fptoui f n, (v, _), (a, _) => cfg.fptoi false f n v (ppArgWith cfg.ppVal a)
  | _, _, .fptosi f n, (v, _), (a, _) => cfg.fptoi true f n v (ppArgWith cfg.ppVal a)
  | _, _, .uitofp n f, (v, _), (a, _) => cfg.itofp false n f v (ppArgWith cfg.ppVal a)
  | _, _, .sitofp n f, (v, _), (a, _) => cfg.itofp true n f v (ppArgWith cfg.ppVal a)
  | _, _, .fcvt src dst, (v, _), (a, _) => cfg.fcvt src dst v (ppArgWith cfg.ppVal a)
  | _, _, .vfcvt src dst, (v, _), (a, _) => cfg.vfcvt src dst v (ppArgWith cfg.ppVal a)
  | _, _, .prefetch _, _, (a, _) => pure s!"  (void)({ppArgWith cfg.ppVal a});\n"

/-- Language configuration for shared PHOAS `Expr` / `Blocks` traversal (`ppE`, `ppB`). -/
structure EmitCfg where
  ppVal : (t : Ty) → Val t → String
  noteUsed : Bool
  declVar : Ty → String → String
  ppOpCode : {sig rs : List Ty} → OpCode sig rs → Tup SV rs → Tup (Arg SV) sig → EmitM String
  roAddrExpr? : Option (SymMap → Sym → String)
  emitFnAddr : SymMap → String → Sym → EmitM String
  emitLoad : Ty → String → String → EmitM String
  emitStore : Ty → String → String → EmitM String
  ppAssignCall : (bs : List Ty) → Tup SV bs → String → List String → EmitM String
  ppAssignCallTable : CallTable → (as bs : List Ty) → Tup SV bs → String → List String →
    SymMap → EmitM String
  ppAssignCallInd : (as bs : List Ty) → Tup SV bs → String → List String → EmitM String
  stackallocUb : String
  stackallocHeader : Nat → Nat → String → String → String
  ppJumpArgs : {ts : List Ty} → Tup SV ts → Tup (Arg SV) ts → EmitM String
  ppRetStmt : {rs : List Ty} → Tup (Arg SV) rs → EmitM String
  emitExit : Sym → (ts : List Ty) → Tup (Arg SV) ts → EmitM String
  hltStmt : String

mutual
  /-- Directly emit C/C++ statements from a PHOAS `Expr SV SL rs`. -/
  def ppE (cfg : EmitCfg) (symMap : SymMap) {rs : List Ty} : Expr SV SL rs → EmitM String
    | .let_ (ts := ts) op k => do
      let outs ← freshTupWith (freshVarWith cfg.noteUsed cfg.declVar) ts
      let s ← cfg.ppOpCode op.code outs op.args
      let rest ← ppE cfg symMap (k outs)
      pure (s ++ rest)
    | .roAddr sym k =>
      match cfg.roAddrExpr? with
      | some mkExpr => do
        let out ← freshVarWith cfg.noteUsed cfg.declVar i64
        let s := s!"  {out} = {mkExpr symMap sym};\n"
        let rest ← ppE cfg symMap (k out)
        pure (s ++ rest)
      | none => pure cfg.hltStmt
    | .fnAddr sym k => do
      let out ← freshVarWith cfg.noteUsed cfg.declVar i64
      let s ← cfg.emitFnAddr symMap out sym
      let rest ← ppE cfg symMap (k out)
      pure (s ++ rest)
    | .load t a k => do
      let out ← freshVarWith cfg.noteUsed cfg.declVar t
      let s ← cfg.emitLoad t out (ppArgWith cfg.ppVal a)
      let rest ← ppE cfg symMap (k out)
      pure (s ++ rest)
    | .store (t := t) v a k => do
      let s ← cfg.emitStore t (ppArgWith cfg.ppVal v) (ppArgWith cfg.ppVal a)
      let rest ← ppE cfg symMap k
      pure (s ++ rest)
    | .call f (bs := bs) args k _ => do
      let outs ← freshTupWith (freshVarWith cfg.noteUsed cfg.declVar) bs
      let s ← cfg.ppAssignCall bs outs (symMap f) (ppArgsListWith cfg.ppVal args)
      let rest ← ppE cfg symMap (k outs)
      pure (s ++ rest)
    | .callTable tbl (as := as) (bs := bs) idx args k => do
      let outs ← freshTupWith (freshVarWith cfg.noteUsed cfg.declVar) bs
      let s ← cfg.ppAssignCallTable tbl as bs outs
        (ppArgWith cfg.ppVal idx) (ppArgsListWith cfg.ppVal args) symMap
      let rest ← ppE cfg symMap (k outs)
      pure (s ++ rest)
    | .callInd fn (as := as) (bs := bs) args k => do
      let outs ← freshTupWith (freshVarWith cfg.noteUsed cfg.declVar) bs
      let s ← cfg.ppAssignCallInd as bs outs
        (ppArgWith cfg.ppVal fn) (ppArgsListWith cfg.ppVal args)
      let rest ← ppE cfg symMap (k outs)
      pure (s ++ rest)
    | .stackalloc size align (ts := ts) body k => do
      if !checkStackAllocOk size align then
        pure cfg.stackallocUb
      else
        let outs ← freshTupWith (freshVarWith cfg.noteUsed cfg.declVar) ts
        let (exitId, exitLbl) ← freshLabel
        let done : SL ts := (exitId, exitLbl, outs)
        let pVar ← freshVarWith cfg.noteUsed cfg.declVar i64
        let buf ← freshStackBuf
        let savedBlocks := (← get).blocks
        let savedJumps := (← get).curJumps
        modify fun st => { st with blocks := #[], curJumps := #[] }
        let bodyEntry ← ppE cfg symMap (body pVar done)
        let stBody ← get
        let liveBodyBlocks :=
          PrintUtil.liveSortedBlocks Block.id Block.outJumps stBody.blocks stBody.curJumps
        set { stBody with blocks := savedBlocks, curJumps := savedJumps }
        let bodyBlocksStr := String.join <| liveBodyBlocks.map fun blk =>
          s!"{blk.label}:\n{blk.body}"
        let header := cfg.stackallocHeader size align buf pVar
        let blockStr := header ++ bodyEntry ++ bodyBlocksStr ++ "  }\n"
        let exitUsed := stBody.curJumps.contains exitId ||
          liveBodyBlocks.any fun b => b.outJumps.contains exitId
        if exitUsed then
          let rest ← ppE cfg symMap (k outs)
          pure (blockStr ++ s!"  {exitLbl}: ;\n" ++ rest)
        else
          pure blockStr
    | .jnz c t e => do
      let st ← ppE cfg symMap t
      let se ← ppE cfg symMap e
      pure (s!"  if ({ppArgWith cfg.ppVal c}) " ++ "{\n" ++ st ++ "  } else {\n" ++ se ++ "  }\n")
    | .jump j args => do
      recordJump j.1
      let ja ← cfg.ppJumpArgs j.2.2 args
      pure (ja ++ s!"  goto {j.2.1};\n")
    | .ret vs => cfg.ppRetStmt vs
    | .exit (as := as) f args => cfg.emitExit f as args
    | .hlt => pure cfg.hltStmt
    | .group (sig := sig) bodies k => do
      let ls ← allocLabelsWith cfg.noteUsed cfg.declVar sig
      ppB cfg symMap ls (bodies ls)
      ppE cfg symMap (k ls)

  /-- Emit all blocks of a mutually recursive PHOAS `Blocks SV SL rs sig`. -/
  def ppB (cfg : EmitCfg) (symMap : SymMap) {rs : List Ty} :
      {sig : List (List Ty)} → Tup SL sig → Blocks SV SL rs sig → EmitM Unit
    | [], _, .nil => pure ()
    | _ :: _, (l, ls), .cons b bs => do
      let savedJumps := (← get).curJumps
      modify fun st => { st with curJumps := #[] }
      let bodyStr ← ppE cfg symMap (b l.2.2)
      let blkJumps := (← get).curJumps
      modify fun st =>
        { st with
          curJumps := savedJumps
          blocks := st.blocks.push
            { id := l.1, label := l.2.1, body := bodyStr, outJumps := blkJumps } }
      ppB cfg symMap ls bs
end

/-- Render a forward declaration for a function or extern signature. -/
def ppDeclWith (ppRetTyFn : List Ty → String) (ppParams : List Ty → String)
    (symMap : SymMap) (name : Sym) (as rs : List Ty) : String :=
  s!"{ppRetTyFn rs} {symMap name}({ppParams as});\n"

/-- Render a C/C++ function body together with accumulated `usedTys`/`usedRets`. -/
def ppFnWithCfg (cfg : EmitCfg) (ppRetTyFn : List Ty → String)
    (ppSig : List Ty → String × String) (ubMacro : String)
    (symMap : SymMap) (fn : Fn) : String × List Ty × List (List Ty) :=
  let (paramStr, preStr) := ppSig fn.as
  let initParams := allocEntryParams 0 fn.as
  let initSt : EmitState :=
    if cfg.noteUsed then
      { usedTys := (fn.as ++ fn.rs).toArray
        usedRets := if fn.rs.length < 2 then #[] else #[fn.rs] }
    else {}
  let (entryBody, st) := (ppE cfg symMap (fn.body SV SL initParams)).run initSt
  let declsStr := String.intercalate "\n" st.decls.toList
  let declBlock := if st.decls.isEmpty then "" else declsStr ++ "\n"
  let sortedBlocks := PrintUtil.liveSortedBlocks Block.id Block.outJumps st.blocks st.curJumps
  let blocksStr := String.join <| sortedBlocks.map fun blk => s!"{blk.label}:\n{blk.body}"
  let defStr := s!"{ppRetTyFn fn.rs} {symMap fn.name}({paramStr}) " ++ "{\n"
    ++ preStr ++ declBlock ++ entryBody ++ blocksStr ++ s!"  {ubMacro}(\"fallthrough\");\n}\n"
  (defStr, st.usedTys.toList, st.usedRets.toList)

/-- Assemble a C99 or C++20 translation unit from rendered function definitions and decls.
Emits `extDecls ++ fnDecls` BEFORE `roDecls` so `.data.rel.ro` structs referencing `&fn_sym`
always have forward prototypes in scope. -/
def assembleTU (hdr tyDecls roDecls extDecls fnDecls : String) (defs : List String) : String :=
  let decls := extDecls ++ fnDecls
  let sep1 := if decls.isEmpty || (roDecls.isEmpty && defs.isEmpty) then "" else "\n"
  let sep2 := if roDecls.isEmpty || defs.isEmpty then "" else "\n"
  hdr ++ tyDecls ++ decls ++ sep1 ++ roDecls ++ sep2 ++ String.intercalate "\n" defs

end LeanQbe.T.PrintCKit

end
