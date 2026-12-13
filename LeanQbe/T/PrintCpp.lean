module

public import LeanQbe.T.IL
public import LeanQbe.T.Module
public import LeanQbe.T.PrintCKit
public import LeanQbe.T.PrintUtil

/-!
# Untrusted C++20 Printer for `LeanQbe.T` (`PrintCpp`)

Renders PHOAS `LeanQbe.T` functions and modules directly into standalone C++20 translation units
linked against `tqbe_rt.hpp` (`ppFn`, `ppModule`, `ppTModule`), for differential testing and
ASan/UBSan checking outside the verification TCB.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.PrintCpp

open LeanQbe.T

export LeanQbe.T.PrintCKit (
  SV SL
  Block Block.mk Block.id Block.label Block.body Block.outJumps
  EmitState EmitState.mk EmitState.nv EmitState.nl EmitState.ns EmitState.nsa
    EmitState.decls EmitState.blocks EmitState.curJumps EmitState.usedTys EmitState.usedRets
  EmitM SymMap allDigits escapeCString natToHex ppTupVars
  freshScratch freshLabel freshStackBuf recordJump reachableBlockIds allocEntryParams
)

/-- C++20 keywords, alternative operator tokens, reserved runtime names, and C macros. -/
def cppKeywords : List String :=
  PrintCKit.commonKeywords ++
  ["atomic_cancel", "atomic_commit", "atomic_noexcept", "reflexpr", "synchronized"]

/-- Return `true` when `s` matches an emitter-reserved local identifier
(`v0`, `p0`, `b0_p0`, `L_0`). -/
def isLocalPattern (s : String) : Bool :=
  PrintCKit.isLocalPatternWith false s

/-- Deterministically mangle a QBE symbol into a safe C++ identifier base. -/
def baseMangle (s : Sym) : String :=
  PrintCKit.baseMangleWith cppKeywords false false s

/-- Build an injective `Sym → String` map across symbols, rejecting duplicates. -/
def buildSymMapNames (syms : List Sym) : Except String SymMap :=
  PrintCKit.buildSymMapNamesWith baseMangle syms

/-- Build an injective `Sym → String` map across `Fn`s, rejecting duplicates. -/
def buildSymMap (fns : List Fn) : Except String SymMap :=
  PrintCKit.buildSymMapWith baseMangle fns

/-- Render a floating-point format tag to its `::tqbe::Fmt` enumerator name. -/
def ppFmt : Fmt → String := PrintCKit.ppFmtChar

/-- Render a `LeanQbe.T.Ty` to its C++ value type in `tqbe_rt.hpp`. -/
def ppTy : Ty → String
  | .bool => "bool"
  | .bits n => s!"::tqbe::bits<{n}>"
  | .float f => s!"::tqbe::fval<::tqbe::Fmt::{ppFmt f}>"
  | .pair a b => s!"::tqbe::pair<{ppTy a}, {ppTy b}>"

/-- Render a list of return types to a C++ function return type. -/
def ppRetTy : List Ty → String
  | [] => "::std::tuple<>"
  | [t] => ppTy t
  | ts => "::std::tuple<" ++ String.intercalate ", " (ts.map ppTy) ++ ">"

/-- Render a `w`-bit unsigned natural value as a `::tqbe::bits<w>` C++ expression. -/
def ppBitsNat (w n : Nat) : String :=
  if w == 0 then
    "::tqbe::bits<0>{}"
  else if w <= 64 then
    s!"::tqbe::bits<{w}>(0x{natToHex n}ULL)"
  else
    let words := String.intercalate ", " (PrintCKit.bitsLimbsHex w n)
    s!"::tqbe::bits<{w}>::from_words(" ++ "{" ++ words ++ "})"

/-- Render a `LeanQbe.T.Val t` constant to a C++ expression. -/
def ppVal : (t : Ty) → Val t → String
  | .bool, b => if b then "true" else "false"
  | .bits n, v => ppBitsNat n v.toNat
  | .float f, v =>
    s!"::tqbe::fval<::tqbe::Fmt::{ppFmt f}>::from_bits({ppBitsNat f.width v.toNat})"
  | .pair a b, (va, vb) =>
    s!"::tqbe::pair<{ppTy a}, {ppTy b}>" ++ "{" ++ ppVal a va ++ ", " ++ ppVal b vb ++ "}"

/-- Render an `Arg SV t` operand (variable name or constant literal). -/
def ppArg {t : Ty} (a : Arg SV t) : String :=
  PrintCKit.ppArgWith ppVal a

/-- Flatten a `Tup (Arg SV) ts` into a list of rendered C++ argument expressions. -/
def ppArgsList {ts : List Ty} (as : Tup (Arg SV) ts) : List String :=
  PrintCKit.ppArgsListWith ppVal as

def declCppVar (t : Ty) (name : String) : String :=
  s!"  [[maybe_unused]] {ppTy t} {name}" ++ "{};"

/-- Allocate a fresh local variable `v<idx>` and record its zero-initialized declaration. -/
def freshVar (t : Ty) (pfx : String := "v") : EmitM String :=
  PrintCKit.freshVarWith false declCppVar t pfx

/-- Allocate fresh local variables for a tuple of output types. -/
def freshTup (ts : List Ty) : EmitM (Tup SV ts) :=
  PrintCKit.freshTupWith (fun t => freshVar t) ts

/-- Allocate labels and hoisted block parameters for a block group signature `sig`. -/
def allocLabels (sig : List (List Ty)) : EmitM (Tup SL sig) :=
  PrintCKit.allocLabelsWith false declCppVar sig

/-- Render an `FCmpOp` to its `::tqbe::FCmpOp` enumerator name. -/
def ppFCmpOp : FCmpOp → String := PrintCKit.ppFCmpName

/-- `.first`/`.second` field path to the `i`-th `e`-typed subtree of `v`. -/
def cppLanePath? (e : Ty) : Ty → Nat → Option String :=
  PrintCKit.laneFieldPath? e

/-- Wrap `body` inside an indented C++ `do { ... } while (0);` statement block. -/
def wrapCppDo (body : String) : String :=
  PrintCKit.wrapDo body

/-- Emit recursive `pcmpMask` leaf/pair assignments using bound locals `a` and `b`. -/
def ppCppPcmpMaskAux (op : CmpOp) : Ty → String → String → String → String
  | .bool, dst, a, _ | .float _, dst, a, _ => s!"{dst} = {a};"
  | .bits n, dst, a, b =>
    let co := s!"::tqbe::op_cmp<::tqbe::CmpOp::{PrintUtil.cmpOpName op}>({a}, {b})"
    s!"{dst} = ({co} ? ::tqbe::op_not(::tqbe::bits<{n}>(0ULL)) : ::tqbe::bits<{n}>(0ULL));"
  | .pair x y, dst, a, b =>
    let s1 := ppCppPcmpMaskAux op x s!"{dst}.first" s!"{a}.first" s!"{b}.first"
    let s2 := ppCppPcmpMaskAux op y s!"{dst}.second" s!"{a}.second" s!"{b}.second"
    s!"{s1} {s2}"

def ppCppVfcvtAux : Ty → Ty → String → String → String
  | .float f, .float g, dst, a =>
    s!"{dst} = ::tqbe::op_fcvt<::tqbe::Fmt::{ppFmt f}, ::tqbe::Fmt::{ppFmt g}>({a});"
  | .pair s1 s2, .pair d1 d2, dst, a =>
    let r1 := ppCppVfcvtAux s1 d1 s!"{dst}.first" s!"{a}.first"
    let r2 := ppCppVfcvtAux s2 d2 s!"{dst}.second" s!"{a}.second"
    s!"{r1} {r2}"
  | _, d, dst, a => s!"(void)({a}); {dst} = {ppTy d}" ++ "{};"

def ppCppVfcvt (s d : Ty) (dst a : String) : String :=
  wrapCppDo s!"auto _vfa = {a}; {ppCppVfcvtAux s d dst "_vfa"}"

/-- Emit C++20 `pcmpMask` assignment inside a scoped `do { ... } while (0);` block. -/
def ppCppPcmpMask (op : CmpOp) (t : Ty) (dst a b : String) : String :=
  wrapCppDo
    s!"auto _pa = {a}; auto _pb = {b}; (void)_pb; {ppCppPcmpMaskAux op t dst "_pa" "_pb"}"

def cppSimdCfg : PrintCKit.SimdCfg Id where
  note := fun _ => pure ()
  bind := fun _ expr pfx => pure (s!"auto {pfx} = {expr};", pfx)
  scratch := fun pfx => pure pfx
  zeroExpr := fun t => s!"{ppTy t}" ++ "{}"
  u32Type := "::tqbe::bits<32>"
  castIdx := fun x => s!"static_cast<uint32_t>({x}.data)"
  msbCond := fun n expr =>
    let sh := s!"::tqbe::bits<{n}>({n - 1}ULL)"
    let one := s!"::tqbe::bits<{n}>(1ULL)"
    let zr := s!"::tqbe::bits<{n}>(0ULL)"
    let bit := s!"::tqbe::op_and(::tqbe::op_lshr({expr}, {sh}), {one})"
    s!"::tqbe::op_cmp<::tqbe::CmpOp::ne>({bit}, {zr})"
  isCpp := true

/-- Emit C++20 `vmovemask` collecting MSBs of `≤ 64` `.bits` leaves into `bits<64>`. -/
def ppCppVmovemask (t : Ty) (dst a : String) : String :=
  PrintCKit.emitVmovemaskWith cppSimdCfg t dst a

/-- Emit C++20 `splat s v` replicating `a` across all `s`-typed subtrees of `v`. -/
def ppCppSplat (s v : Ty) (dst a : String) : String :=
  PrintCKit.emitSplatWith cppSimdCfg "_sa" s v dst a

/-- Emit C++20 `insertLane v e i` replacing the `i`-th `e`-typed subtree of `v`. -/
def ppCppInsertLane (v e : Ty) (i : Nat) (dst a b : String) : String :=
  PrintCKit.emitInsertLaneWith cppSimdCfg "_va" "_ve" v e i dst a b

/-- Emit C++20 `extractLane v e i` projecting the `i`-th `e`-typed subtree of `v`. -/
def ppCppExtractLane (v e : Ty) (i : Nat) (dst a : String) : String :=
  PrintCKit.emitExtractLaneWith cppSimdCfg "_va" v e i dst a

/-- Emit C++20 `perm128 t imm` (`vperm2i128` 128-bit half permute with zero-masking). -/
def ppCppPerm128 (t : Ty) (imm : BitVec 8) (dst a b : String) : String :=
  PrintCKit.emitPerm128With cppSimdCfg "_pa" "_pb" t imm dst a b

/-- Emit C++20 `permd idxTy t` (`vpermd` 8-lane `v8i32` variable dword permute). -/
def ppCppPermd (idxTy t : Ty) (dst idx src : String) : String :=
  PrintCKit.emitPermdWith cppSimdCfg "_pi" "_ps" "_arrS" "_arrI" idxTy t dst idx src

def cppOpCfg : PrintCKit.OpCfg Id where
  ppVal := ppVal
  simd := cppSimdCfg
  copy := fun _ v a => s!"  {v} = ::tqbe::op_copy({a});\n"
  unTy := fun k _ v a => s!"  {v} = ::tqbe::op_{k}({a});\n"
  binTy := fun k _ v a b => s!"  {v} = ::tqbe::op_{k}({a}, {b});\n"
  ternlog := fun _ imm v a b c => s!"  {v} = ::tqbe::op_ternlog({a}, {b}, {c}, {imm}U);\n"
  fsh := fun k n v a b c => s!"  {v} = ::tqbe::op_{k}<{n}>({a}, {b}, {c});\n"
  bitsUn := fun k n v a => s!"  {v} = ::tqbe::op_{k}<{n}>({a});\n"
  bitsDiv := fun k n v a b => s!"  {v} = ::tqbe::op_{k}<{n}>({a}, {b});\n"
  widthConv := fun k m n v a => s!"  {v} = ::tqbe::op_{k}<{m}, {n}>({a});\n"
  carryMulw := fun k n v1 v2 a b c? =>
    let args := match c? with | some c => s!"{a}, {b}, {c}" | none => s!"{a}, {b}"
    wrapCppDo s!"auto _r = ::tqbe::op_{k}<{n}>({args}); {v1} = _r.first; {v2} = _r.second;"
  cmp := fun op _ _ v a b =>
    s!"  {v} = ::tqbe::op_cmp<::tqbe::CmpOp::{PrintUtil.cmpOpName op}>({a}, {b});\n"
  select := fun _ v c a b => s!"  {v} = ::tqbe::op_select({c}, {a}, {b});\n"
  blend := fun _ _ v m a b => s!"  {v} = ::tqbe::op_blend({m}, {a}, {b});\n"
  ofBool := fun n v a => s!"  {v} = ({a} ? ::tqbe::bits<{n}>(1ULL) : ::tqbe::bits<{n}>(0ULL));\n"
  mkpair := fun _ _ v a b => s!"  {v} = " ++ "{" ++ s!"{a}, {b}" ++ "};\n"
  unpair := fun _ _ x y p => wrapCppDo s!"auto _p = {p}; {x} = _p.first; {y} = _p.second;"
  bitcast := fun _ u v a => s!"  {v} = ::tqbe::op_bitcast<{ppTy u}>({a});\n"
  simdPack := fun k _ v a b? imm? =>
    let xs := [a] ++ b?.toList ++ imm?.toList.map (s!"{·}U")
    s!"  {v} = ::tqbe::op_{k}({String.intercalate ", " xs});\n"
  sha := fun k v args => s!"  {v} = ::tqbe::op_{k}({String.intercalate ", " args});\n"
  pcmpMask := ppCppPcmpMask
  flt := fun k fcmp? _ _ v args => match fcmp? with
    | some op =>
      let ab := String.intercalate ", " args
      s!"  {v} = ::tqbe::op_fcmp<::tqbe::FCmpOp::{ppFCmpOp op}>({ab});\n"
    | none => s!"  {v} = ::tqbe::op_{k}({String.intercalate ", " args});\n"
  fptoi := fun s f n v a =>
    s!"  {v} = ::tqbe::op_fpto{if s then "s" else "u"}i<::tqbe::Fmt::{ppFmt f}, {n}>({a});\n"
  itofp := fun s n f v a =>
    s!"  {v} = ::tqbe::op_{if s then "s" else "u"}itofp<{n}, ::tqbe::Fmt::{ppFmt f}>({a});\n"
  fcvt := fun src dst v a =>
    s!"  {v} = ::tqbe::op_fcvt<::tqbe::Fmt::{ppFmt src}, ::tqbe::Fmt::{ppFmt dst}>({a});\n"
  vfcvt := ppCppVfcvt

/-- Totally render any `OpCode sig rs` statement binding `outs` from `args`. -/
def ppOpCode : {sig rs : List Ty} → OpCode sig rs → Tup SV rs → Tup (Arg SV) sig → String :=
  PrintCKit.ppOpCodeWith cppOpCfg

/-- Render a call statement binding result tuple `outs`. -/
def ppAssignCall {bs : List Ty} (outs : Tup SV bs) (callee : String)
    (args : List String) : String :=
  PrintCKit.ppAssignCallWith (m := Id) true (fun _ => pure ()) (fun _ => pure ())
    (fun p => pure p) ppRetTy bs outs callee args

/-- Render a C++20 `callTable` indirect dispatch via a `static const` function-pointer table
with explicit unsigned bounds check (`TQBE_UB` on empty or out-of-bounds index). -/
def ppAssignCallTable (tbl : CallTable) (as bs : List Ty) (outs : Tup SV bs)
    (idxExpr : String) (args : List String) (symMap : SymMap) : String :=
  PrintCKit.ppAssignCallTableWith (m := Id) true (fun _ => pure ()) (fun _ => pure ())
    (fun p => pure p) ppTy ppRetTy tbl as bs outs idxExpr args symMap

/-- Render a C++20 `callInd` indirect dispatch over a 64-bit function pointer (passing hidden
`::tqbe::Mem&`). -/
def ppAssignCallInd (as bs : List Ty) (outs : Tup SV bs) (fnExpr : String)
    (args : List String) : String :=
  PrintCKit.ppAssignCallIndWith (m := Id) true (fun _ => pure ()) (fun _ => pure ())
    (fun p => pure p) ppTy ppRetTy as bs outs fnExpr args

/-- Render a return statement from a tuple of result arguments. -/
def ppRetStmt {rs : List Ty} (vs : Tup (Arg SV) rs) : String :=
  PrintCKit.ppRetStmtWith (m := Id) true (fun _ => pure ()) (fun _ => pure ())
    (fun p => pure p) ppVal ppRetTy (fun _ => "") rs vs

/-- Pair block parameter variable names with their rendered jump argument expressions. -/
def collectJumpPairs {ts : List Ty} (ps : Tup SV ts) (as : Tup (Arg SV) ts) :
    List (String × String) :=
  (PrintCKit.collectJumpPairsWith ppVal ts ps as).map fun (_, p, a) => (p, a)

/-- Render assignments to block parameters before a `goto` (eliding `p = p` self-copies). -/
def ppJumpArgs {ts : List Ty} (ps : Tup SV ts) (as : Tup (Arg SV) ts) : String :=
  PrintCKit.ppJumpArgsWith (m := Id) ppVal (fun i _ a =>
    let j := s!"_j{i}"
    pure (j, s!"    auto {j} = {a};")) ps as

def cppEmitCfg : PrintCKit.EmitCfg where
  ppVal := ppVal
  noteUsed := false
  declVar := declCppVar
  ppOpCode := fun code outs args => pure (ppOpCode code outs args)
  roAddrExpr? := some fun symMap sym =>
    s!"::tqbe::bits<64>(static_cast<uint64_t>(reinterpret_cast<uintptr_t>(&({symMap sym}))))"
  emitFnAddr := fun symMap out sym =>
    pure ("  TQBE_CPP_DIAG_PUSH\n  TQBE_CPP_IGNORE_FNCAST\n" ++
      s!"  {out} = ::tqbe::bits<64>(::tqbe::fnptr_to_u64(" ++
      s!"reinterpret_cast<void (*)(void)>(&{symMap sym})));\n  TQBE_CPP_DIAG_POP\n")
  emitLoad := fun t out addr => pure s!"  {out} = ::tqbe::load<{ppTy t}>(mem, {addr});\n"
  emitStore := fun t val addr => pure s!"  ::tqbe::store<{ppTy t}>(mem, {addr}, {val});\n"
  ppAssignCall := fun _ outs callee args => pure (ppAssignCall outs callee args)
  ppAssignCallTable := fun tbl as bs outs idx args symMap =>
    pure (ppAssignCallTable tbl as bs outs idx args symMap)
  ppAssignCallInd := fun as bs outs fnExpr args =>
    pure (ppAssignCallInd as bs outs fnExpr args)
  stackallocUb := "  TQBE_UB(\"invalid stackalloc\");\n"
  stackallocHeader := fun size align buf pVar =>
    let sz := max 1 size
    s!"  \{\n    alignas({align}) uint8_t {buf}[{sz}] = \{0};\n" ++
    s!"    {pVar} = ::tqbe::bits<64>(static_cast<uint64_t>(" ++
    s!"reinterpret_cast<uintptr_t>({buf})));\n" ++
    s!"    mem.alloc({pVar}.word(0), {size}ULL, 0);\n"
  ppJumpArgs := fun ps as => pure (ppJumpArgs ps as)
  ppRetStmt := fun vs => pure (ppRetStmt vs)
  emitExit := fun f _ args =>
    let argStr := String.intercalate ", " (s!"\"{escapeCString f}\"" :: ppArgsList args)
    pure s!"  ::tqbe::exit_call({argStr});\n"
  hltStmt := "  TQBE_HLT();\n"

/-- Directly emit C++ statements from a PHOAS `Expr SV SL rs`. -/
def ppE (symMap : SymMap) {rs : List Ty} : Expr SV SL rs → EmitM String :=
  PrintCKit.ppE cppEmitCfg symMap

/-- Emit all blocks of a mutually recursive PHOAS `Blocks SV SL rs sig`. -/
def ppB (symMap : SymMap) {rs : List Ty} :
    {sig : List (List Ty)} → Tup SL sig → Blocks SV SL rs sig → EmitM Unit :=
  PrintCKit.ppB cppEmitCfg symMap

/-- Format C++ function parameter declarations and `(void)`-suppression lines. -/
def ppFnSigParams (as : List Ty) : String × List String :=
  let (decls, voids) := PrintCKit.ppFnSigDecls ppTy as
  (String.intercalate ", " ("::tqbe::Mem& mem" :: decls), voids)

/-- Render a forward declaration for a single `Fn`. -/
def ppFnDecl (symMap : SymMap := baseMangle) (fn : Fn) : String :=
  PrintCKit.ppDeclWith ppRetTy (fun as => (ppFnSigParams as).1) symMap fn.name fn.as fn.rs

/-- Render a forward declaration for an external function `Extern`. -/
def ppExternDecl (symMap : SymMap := baseMangle) (ex : Extern) : String :=
  PrintCKit.ppDeclWith ppRetTy (fun as => (ppFnSigParams as).1) symMap ex.name ex.as ex.rs

/-- Render a C++20 function definition directly from a PHOAS `Fn`, optionally registering
module `.rodata` ranges in `mem` at function entry. -/
def ppFnWithRo (initRodata : Bool) (symMap : SymMap := baseMangle) (fn : Fn) : String :=
  let roInit := if initRodata then "  tqbe_register_rodata_(mem);\n" else ""
  let ppSig (as : List Ty) : String × String :=
    let (paramStr, voids) := ppFnSigParams as
    (paramStr, "  (void)mem;\n" ++ roInit ++ String.join voids)
  (PrintCKit.ppFnWithCfg cppEmitCfg ppRetTy ppSig "TQBE_UB" symMap fn).1

/-- Render a C++20 function definition directly from a PHOAS `Fn`. -/
def ppFn (symMap : SymMap := baseMangle) (fn : Fn) : String :=
  ppFnWithRo false symMap fn

/-- Render a `RodataDef` as a C++20 `const uint8_t` array or relocatable `const struct`. -/
def ppRodataDef (symMap : SymMap) (d : RodataDef) : String :=
  PrintCKit.ppRodataDefWith true symMap d

/-- Render a standalone C++20 translation unit for a `LeanQbe.T.Module`
(checking symbol uniqueness across `M.externs`, `M.fns`, and `M.rodata`). -/
def ppTModule (M : Module) : Except String String := do
  let entries := M.externs.map (fun e => (e.name, "")) ++
    M.fns.map (fun f => (f.name, "")) ++
    M.rodata.map (fun d => (d.name, "ro_"))
  let symMap ← PrintCKit.buildSymMapPrefixedWith baseMangle entries ""
  let extDecls := String.join (M.externs.map (ppExternDecl symMap))
  let fnDecls := String.join (M.fns.map (ppFnDecl symMap))
  let orderedRo := PrintCKit.orderRodataForEmit M.rodata
  let roDecls :=
    if orderedRo.isEmpty then ""
    else
      let defsStr := String.intercalate "\n" (orderedRo.map (ppRodataDef symMap)) ++ "\n"
      let regLines := orderedRo.map fun d =>
        let nm := symMap d.name
        s!"  mem.map_rodata(static_cast<uint64_t>(reinterpret_cast<uintptr_t>(&{nm})), " ++
        s!"&{nm}, {d.byteSize}ULL);"
      let regFn := "static inline void tqbe_register_rodata_(::tqbe::Mem& mem) {\n" ++
        String.intercalate "\n" regLines ++ "\n}\n"
      defsStr ++ "\n" ++ regFn
  let defs := M.fns.map (ppFnWithRo (!orderedRo.isEmpty) symMap)
  pure (PrintCKit.assembleTU "#include \"tqbe_rt.hpp\"\n\n" "" roDecls extDecls fnDecls defs)

/-- Render a standalone C++20 translation unit for a list of `Fn`s. -/
def ppModule (fns : List Fn) : Except String String :=
  ppTModule { fns := fns }

end LeanQbe.T.PrintCpp

end
