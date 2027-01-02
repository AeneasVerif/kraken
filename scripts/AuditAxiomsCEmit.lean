/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Lean
/-!
# Exact `IR.Decl` → C Re-Emission & Equality Verifier (`AuditAxiomsCEmit`)

Compiled 1:1 mirror of `LeanQbe.T.Native.Std3GuardCEmit` for `audit_axioms`. Re-emits expected
C statements directly from `Lean.IR.Decl` following `Lean/Compiler/LCNF/EmitC.lean` and
`SimpleGroundExpr.lean` and enforces exact alpha-normalized token/statement equality against
disk `.c` files across EVERY IR-backed function and static ground object.
-/
set_option autoImplicit false
namespace AuditAxiomsCEmit
public section
open Lean Std
private def idByteE (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95
private def punctTokE : UInt8 → Option String
  | 40 => some "(" | 41 => some ")" | 44 => some "," | 59 => some ";" | 61 => some "="
  | 123 => some "{" | 125 => some "}" | 42 => some "*" | 38 => some "&" | 33 => some "!"
  | 58 => some ":" | 91 => some "[" | 93 => some "]" | 60 => some "<" | 62 => some ">"
  | 43 => some "+" | 45 => some "-" | 46 => some "." | 47 => some "/" | _ => none
def tokCEmit (s : String) : Array String := Id.run do
  let n := s.rawEndPos.byteIdx; let mut (out, i) : Array String × Nat := (#[], 0)
  while h : i < n do
    let b := s.getUTF8Byte ⟨i⟩ h; let st := i; i := i + 1
    if b == 32 || b == 9 || b == 10 || b == 13 || b == 12 || b == 11 then continue
    else if b == 34 || b == 39 then
      while h2 : i < n do
        let d := s.getUTF8Byte ⟨i⟩ h2; i := i + 1
        if d == 92 && i < n then i := i + 1 else if d == b then break
      out := out.push (String.Pos.Raw.extract s ⟨st⟩ ⟨i⟩)
    else if idByteE b then
      while h2 : i < n do if idByteE (s.getUTF8Byte ⟨i⟩ h2) then i := i + 1 else break
      out := out.push (String.Pos.Raw.extract s ⟨st⟩ ⟨i⟩)
    else if b >= 128 then
      while h2 : i < n do if (s.getUTF8Byte ⟨i⟩ h2 &&& 0xc0) == 0x80 then i := i + 1 else break
      out := out.push (String.Pos.Raw.extract s ⟨st⟩ ⟨i⟩)
    else out := out.push ((punctTokE b).getD (String.Pos.Raw.extract s ⟨st⟩ ⟨i⟩))
  return out
def isEmitHeaderE (ls : Array String) : Bool :=
  let noSp (s : String) := !s.any fun c => c == '\\' || c == '\r' || c == '\x00'
  let (p, u) := ("#pragma ", " diagnostic ignored \"-Wunused-")
  ls.size >= 18 && ls[0]! == "// Lean compiler output" && ls[1]!.startsWith "// Module: " &&
  noSp ls[1]! && ls[2]!.startsWith "// Imports:" && noSp ls[2]! &&
  ls.extract (ls.size - 3) ls.size == #["#ifdef __cplusplus", "}", "#endif"] &&
  ls.extract 3 15 == #["#include <lean/lean.h>", "#if defined(__clang__)",
    p ++ "clang" ++ u ++ "parameter\"", p ++ "clang" ++ u ++ "label\"",
    "#elif defined(__GNUC__) && !defined(__CLANG__)", p ++ "GCC" ++ u ++ "parameter\"",
    p ++ "GCC" ++ u ++ "label\"", p ++ "GCC" ++ u ++ "but-set-variable\"", "#endif",
    "#ifdef __cplusplus", "extern \"C\" {", "#endif"]
private def isScopedAddOkE (m : Name) (pkg? : Option String) : Bool := pkg? == some "LeanQbe" &&
  let s := m.toString; s.startsWith "LeanQbe.T." && #["Frontend.C0.Cpp.CoreElab",
    "Frontend.C0.RecordBytesElab", "Amd64.Base", "Arm64.Base", "LeanLCNF.LcnfC0Rt",
    "LeanLCNF.LcnfC0Strings", "LeanLCNF.LcnfC0Ffi", "LeanLCNF.LcnfC0BigNum",
    "LeanLCNF.LcnfC0Containers"].contains (s.drop 10).toString
private def isEvExpOkE (m : Name) (pkg? : Option String) : Bool := pkg? == some "LeanQbe" &&
  let s := m.toString; #["Kraken.Eval", "Kraken.Tactics", "Kraken.AArch64.Parser.Elab",
    "Kraken.RISCV.Parser.Elab", "Kraken.X64.Parser.Elab"].contains s || (s.startsWith "LeanQbe.T."
    && #["BinaryLayoutElab", "Frontend.C0.BlobElab", "LeanLCNF.C0ExternElab", "MainCertInline",
      "MainCertInlineMeta", "MainCertMeta", "MainCertScc", "MainCertSegElab", "MainLinkReuseElab",
      "MainLinkSplice", "MainSplice"].contains (s.drop 10).toString)
private def isCompDeclOkE (m : Name) (pkg? : Option String) : Bool := pkg? == some "LeanQbe" &&
  let s := m.toString; s.startsWith "LeanQbe.T." && #["AsmV2.ImageCheckElabCore",
    "BinaryLayoutElab", "Examples.GrindCheckers.WasmHost.WasmElab",
    "Examples.Quartz.Elab.PackageElab", "Examples.Quartz.Elab.StructElab", "Frontend.C0.BlobElab",
    "Frontend.C0.ConstTableElab", "Frontend.C0.Elab", "Frontend.C0.RodataStructElab",
    "Frontend.Hare.Surface.Elab", "LeanLCNF.BasicElab", "LeanLCNF.Demo",
    "LeanLCNF.Mono.ExtractElab", "LeanLCNF.Splice", "Logic.FrameCalcExt.SubExprTactics",
    "MainCertMeta"].contains (s.drop 10).toString
def hasBannedCompExtCStr (m : Name) (pkg? : Option String) (allowInitExt : Bool)
    (src : String) : Bool :=
  if pkg? == some "LeanQbe" && #[`LeanQbe.T.Native.Std3GuardElab, `LeanQbe.T.Native.Std3GuardC,
      `LeanQbe.T.Native.Std3GuardCEmit, `LeanQbe.T.Native.Std3GuardCInit].contains m then false
  else
    let (scopedAddOk, evExpOk, compDeclOk, addCompOk, jitOk) := (allowInitExt ||
      isScopedAddOkE m pkg?, isEvExpOkE m pkg?, isCompDeclOkE m pkg?,
      pkg? == some "LeanQbe" && m == `LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoTactics,
      pkg? == some "tier1" && m == `Bao1xNetlist.JitCecCore)
    let has (xs : Array String) := xs.any fun s => (src.splitOn s).length > 1
    let hasW (xs : List String) := has ((String.intercalate " " xs).splitOn " " |>.toArray)
    hasW [
      "saveImpureDeclCore saveBaseDeclCore saveMonoDeclCore Decl_saveBase Decl_saveMono",
      "Decl_saveImpure IR_compile markNoConfusion markSparseCasesOn markAuxRecursor auxRecExt",
      "addProjectionFnInfo projectionFnInfoExt persistentEnvExtensionsRef",
      "Lean_Environment_evalConst Lean_evalConst compileDeclsRef Lean_compileDecls",
      "LCNF_Pass_saveBase LCNF_Pass_saveMono LCNF_Pass_saveImpure LCNF_Pass_init",
      "LCNF_CompilerM_run LCNF_PassManager_run LCNF_main LCNF_saveSpecEntries",
      "LCNF_Specialize_cacheSpec PersistentEnvExtension_setState derivingHandlersRef",
      "builtinPassManager LCNF_Pass_run LCNF_PassInstaller_run Meta_evalExprCore",
      "Elab_Term_evalTerm lintersRef moduleLintersRef statefulLintersRef attributeMapRef",
      "automationAttrsRef attributeImplBuilderTableRef LCNF_addPass ConstantFold_registerFolder",
      "LCNF_resumeCompilation Lean_Compiler_compile builtinSimprocsRef simprocExtensionMapRef",
      "getEqnsFnsRef getUnfoldEqnFnsRef checkDeprecatedAtRef ctorLayoutExt trivialStructureInfoExt",
      "impureTrivialStructureInfoExt monoTypeExt impureTypeExt registerAutomationAttr",
      "builtinPropagatorsRef registerBuiltinUpwardPropagator registerBuiltinDownwardPropagator",
      "registerBuiltinSimpPropagator registerBuiltinPropagator addLinter addModuleLinter",
      "registerStatefulLinter registerAttributeImplBuilder registerGetEqnsFn",
      "registerGetUnfoldEqnFn registerBuiltinSimprocCore registerBuiltinCbvSimproc",
      "builtinCbvSimprocDeclsRef LCNF_getPassManager LCNF_PassManager Lean_Elab_runFrontend",
      "Lean_Elab_process Lean_Elab_IO_processCommands Lean_Elab_Frontend_processCommands",
      "EnvExtension_envExtensionsRef LCNF_Specialize_specCacheExt registerParserAttributeHook",
      "parserAttributeHooks Postponed_addBuiltinHandler DeferredCheck_addBuiltinHandler",
      "DeferredCheck_builtinHandlers DeferredCheck_handlerExt MissingDocs_addBuiltinHandler",
      "builtinHandlersRef builtinUnusedVariablesIgnoreFnsRef scopedEnvExtensionsRef",
      "registerReservedNameAction reservedNameActionsRef registerBuiltinSimproc",
      "registerBuiltinDSimproc builtinSimprocDeclsRef builtinSEvalprocsRef builtinCbvSimprocsRef",
      "categoryParserFnRef ppFnsRef simpExtensionMapRef symSimpExtensionMapRef",
      "labelExtensionMapRef Grind_extensionMapRef Elab_compileDecl Lean_withImporting",
      "Lean_ImportingFlag Lean_importingRef Lean_runInitializersRef Doc_builtinDoc Doc_builtinCode",
      "builtinParserCategoriesRef parserAliasesRef registerReservedNamePredicate",
      "reservedNamePredsRef interpretedModInits Lean_registerInitAttr registerSolverExtension",
      "SolverExtension_setMethods solverExtensionsRef registerSymExtension symExtensionsRef",
      "CollectAxioms_resolvedRef builtinRIntroEntries builtinFmtProvidersRef",
      "builtinCommentCollectorsRef builtinStickyTermFnsRef Server_requestHandlers",
      "statefulRequestHandlers registerLspRequestHandler registerCompleteStatefulLspRequestHandler",
      "registerPartialStatefulLspRequestHandler registerBuiltinRpcProcedure builtinRpcProcedures",
      "loadPlugin loadDynlib lean_load_plugin lean_load_dynlib lean_dynlib_load lean_dynlib_get",
      "lean_dynlib_symbol_run_as_init Lean_Dynlib_ addSimprocBuiltinAttr addSEvalprocBuiltinAttr",
      "addCbvSimprocBuiltinAttr Doc_addBuiltin addBuiltinUnusedVariablesIgnoreFn Parser_addBuiltin",
      "Parser_registerAlias Formatter_registerAlias Parenthesizer_registerAlias Fmt_addBuiltin",
      "addBuiltinCodeActionProvider chainLspRequestHandler registerParserCompiler",
      "registerPersistentEnvExtensionUnsafe registerScopedEnvExtensionUnsafe builtinCmdCodeActions",
      "CodeAction_insertBuiltin builtinInlineMdRenderers builtinBlockMdRenderers",
      "builtinLinterSetsRef addBuiltinLinterSet metaRestrictedRef oleanRootCacheRef"] ||
    (!jitOk && has #["functionSummariesExt", "declMapExt"]) ||
    (!(jitOk || (pkg? == some "LeanQbe" && m == `LeanQbe.T.Native.QbePhoasJitBridgeElab)) &&
      has #["Lean_searchPathRef"]) || (!(jitOk || (pkg? == some "LeanQbe" &&
      #[`LeanQbe.T.Native.QbePhoasJitBridgeElab, `Kraken.ForLean].contains m)) &&
      has #["initSearchPath"]) || (!(pkg? == some "LeanQbe" && m == `Kraken.ForLean) &&
      has #["enableInitializersExecution"]) ||
    (!evExpOk && has #["Meta_evalExpr"]) || (!addCompOk && has #["Lean_addAndCompile"]) ||
    (!compDeclOk && has #["Lean_compileDecl"]) || (!scopedAddOk && has #["ScopedEnvExtension_add"])
    || (!allowInitExt && hasW [
      "SimplePersistentEnvExtension_addEntry SimplePersistentEnvExtension_setState",
      "SimplePersistentEnvExtension_modifyState ScopedEnvExtension_modifyState",
      "ScopedEnvExtension_setState l_Lean_EnvExtension_modifyState registerDerivingHandler",
      "registerBuiltinAttribute KeyedDeclsAttribute_addBuiltin registerSimprocAttr",
      "registerParametricAttribute registerEnumAttributes registerTagAttribute"])
private def irTyToC : IR.IRType → String
  | .float => "double" | .float32 => "float" | .uint8 => "uint8_t" | .uint16 => "uint16_t"
  | .uint32 => "uint32_t" | .uint64 => "uint64_t" | .usize => "size_t" | _ => "lean_object*"
private def irTyToks (t : IR.IRType) : Array String :=
  let s := irTyToC t; if s == "lean_object*" then #["lean_object", "*"] else #[s]
private def boxSfx : IR.IRType → String
  | .usize => "_usize" | .uint32 => "_uint32" | .uint64 => "_uint64"
  | .float => "_float" | .float32 => "_float32" | _ => ""
private def boxOpOf (t : IR.IRType) : String := "lean_box" ++ boxSfx t
private def unboxOpOf (t : IR.IRType) : String := "lean_unbox" ++ boxSfx t
private def ctorScOp (p : String) : IR.IRType → String
  | .float => p ++ "float" | .float32 => p ++ "float32" | .uint8 => p ++ "uint8"
  | .uint16 => p ++ "uint16" | .uint32 => p ++ "uint32" | .uint64 => p ++ "uint64" | _ => ""
private def sprojOpOf := ctorScOp "lean_ctor_get_"
private def ssetOpOf := ctorScOp "lean_ctor_set_"
private def onceOpOf : IR.IRType → String
  | .float => "lean_float_once" | .float32 => "lean_float32_once" | .uint8 => "lean_uint8_once"
  | .uint16 => "lean_uint16_once" | .uint32 => "lean_uint32_once" | .uint64 => "lean_uint64_once"
  | .usize => "lean_usize_once" | _ => "lean_obj_once"
private def quoteStringE (s : String) : String :=
  let d (n : Nat) := String.singleton n.digitChar
  let q := s.foldl (init := "\"") fun q c => q ++
    if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
    else if c == '\\' then "\\\\" else if c == '\"' then "\\\"" else if c == '?' then "\\?"
    else if c.toNat <= 31 then
      let n := c.toNat; "\\" ++ d (n / 64) ++ d ((n / 8) % 8) ++ d (n % 8)
    else String.singleton c
  q ++ "\""
private def scSizeToks (usize ssize : Nat) : Array String :=
  if usize == 0 then #[toString ssize]
  else if ssize == 0 then #["sizeof", "(", "size_t", ")", "*", toString usize]
  else #["sizeof", "(", "size_t", ")", "*", toString usize, "+", toString ssize]
private def offExprToks (i off : Nat) : Array String :=
  if i > 0 then
    if off > 0 then #["sizeof", "(", "void", "*", ")", "*", toString i, "+", toString off]
    else #["sizeof", "(", "void", "*", ")", "*", toString i]
  else #[toString off]
private inductive ExpTok where
  | lit (s : String) | bindV (idx : Nat) (ty : IR.IRType) | useV (idx : Nat) | box0
  | jpLbl (j : Nat) | decKnown (idx : Nat) (sz : Nat)
  | fap0 (sym : String) (ty : IR.IRType) (isLocal : Bool) (localPtr : Bool) (isOnce : Bool)
  deriving Inhabited
private def useArgTok : IR.Arg → ExpTok
  | .var x => .useV x.idx | .erased => .box0
private def pushLits (a : Array ExpTok) (ss : Array String) : Array ExpTok :=
  ss.foldl (fun r s => r.push (.lit s)) a
private def pushCommaArgs (a : Array ExpTok) (args : Array IR.Arg) : Array ExpTok := Id.run do
  let mut o := a
  for i in [:args.size] do o := (if i > 0 then o.push (.lit ",") else o).push (useArgTok args[i]!)
  return o
private structure EmitIRCtx where
  (env : Environment) (cSym : Name → String) (getParams : Name → Option (Array IR.Param))
  (isLocal : String → Bool) (isLocalPtr : String → Bool) (isOnce : String → Bool)
  (fnNm : Name) (fnParams : Array IR.Param)
private structure EmitIRSt where
  (toks : Array ExpTok := #[]) (varTy : HashMap Nat IR.IRType := {})
  (jpParams : HashMap Nat (Array IR.Param) := {}) (ok : Bool := true)
private abbrev EmitIRM := ReaderT EmitIRCtx (StateM EmitIRSt)
private def emitLnE (ts : Array ExpTok) : EmitIRM Unit :=
  modify fun s => { s with toks := s.toks ++ ts }
private def failEmitE : EmitIRM Unit := modify fun s => { s with ok := false }
private def emitTailCallE (args : Array IR.Arg) : EmitIRM Unit := do
  let ps0 := (← read).fnParams; if ps0.size != args.size then failEmitE; return
  let mut (ps, as) : Array IR.Param × Array IR.Arg := (#[], #[])
  for i in [:ps0.size] do if !ps0[i]!.ty.isVoid then ps := ps.push ps0[i]!; as := as.push args[i]!
  let paramEq (p : IR.Param) (a : IR.Arg) : Bool := match a with | .var x => p.x == x | _ => false
  let mut ov := false
  for i in [:ps.size] do for j in [i + 1 : ps.size] do if paramEq ps[i]! as[j]! then ov := true
  if ov then
    emitLnE #[.lit "{"]
    for i in [:ps.size] do if !paramEq ps[i]! as[i]! then emitLnE (pushLits #[] (irTyToks ps[i]!.ty)
      ++ #[.lit s!"_tmp_{i}", .lit "=", useArgTok as[i]!, .lit ";"])
    for i in [:ps.size] do if !paramEq ps[i]! as[i]! then
      emitLnE #[.useV ps[i]!.x.idx, .lit "=", .lit s!"_tmp_{i}", .lit ";"]
    emitLnE #[.lit "}"]
  else for i in [:ps.size] do if !paramEq ps[i]! as[i]! then
    emitLnE #[.useV ps[i]!.x.idx, .lit "=", useArgTok as[i]!, .lit ";"]
  emitLnE #[.lit "goto", .lit "_start", .lit ";"]
private def emitVDeclE (v : IR.VarId) (ty : IR.IRType) (e : IR.Expr) : EmitIRM Unit := do
  let ctx ← read; let (lh, L, uV) := (ExpTok.bindV v.idx ty, ExpTok.lit, ExpTok.useV v.idx)
  match e with
  | .ctor ci args =>
    if ci.size == 0 && ci.usize == 0 && ci.ssize == 0 then
      emitLnE #[lh, L "=", L "lean_box", L "(", L (toString ci.cidx), L ")", L ";"]
    else
      emitLnE (pushLits #[lh, L "=", L "lean_alloc_ctor", L "(", L (toString ci.cidx), L ",",
        L (toString ci.size), L ","] (scSizeToks ci.usize ci.ssize) ++ #[L ")", L ";"])
      for i in [:args.size] do emitLnE #[L "lean_ctor_set", L "(", uV, L ",", L (toString i),
        L ",", useArgTok args[i]!, L ")", L ";"]
  | .reset n x =>
    emitLnE #[L "if", L "(", L "lean_is_exclusive", L "(", .useV x.idx, L ")", L ")", L "{"]
    for i in [:n] do emitLnE #[L "lean_ctor_release", L "(", .useV x.idx, L ",", L (toString i),
      L ")", L ";"]
    emitLnE #[lh, L "=", .useV x.idx, L ";", L "}", L "else", L "{", L "lean_dec_ref", L "(",
      .useV x.idx, L ")", L ";", uV, L "=", .box0, L ";", L "}"]
  | .reuse x ci upd args =>
    emitLnE #[L "if", L "(", L "lean_is_scalar", L "(", .useV x.idx, L ")", L ")", L "{"]
    emitLnE (pushLits #[lh, L "=", L "lean_alloc_ctor", L "(", L (toString ci.cidx), L ",",
      L (toString ci.size), L ","] (scSizeToks ci.usize ci.ssize) ++ #[L ")", L ";", L "}",
      L "else", L "{", uV, L "=", .useV x.idx, L ";"])
    if upd then emitLnE #[L "lean_ctor_set_tag", L "(", uV, L ",", L (toString ci.cidx), L ")",
      L ";"]
    emitLnE #[L "}"]
    for i in [:args.size] do emitLnE #[L "lean_ctor_set", L "(", uV, L ",", L (toString i), L ",",
      useArgTok args[i]!, L ")", L ";"]
  | .proj i x => emitLnE #[lh, L "=", L "lean_ctor_get", L "(", .useV x.idx, L ",", L (toString i),
      L ")", L ";"]
  | .uproj i x => emitLnE #[lh, L "=", L "lean_ctor_get_usize", L "(", .useV x.idx, L ",",
      L (toString i), L ")", L ";"]
  | .sproj n off x =>
    let op := sprojOpOf ty; if op.isEmpty then failEmitE; return
    emitLnE (pushLits #[lh, L "=", L op, L "(", .useV x.idx, L ","] (offExprToks n off) ++
      #[L ")", L ";"])
  | .box bty x => emitLnE #[lh, L "=", L (boxOpOf bty), L "(", .useV x.idx, L ")", L ";"]
  | .unbox x => emitLnE #[lh, L "=", L (unboxOpOf ty), L "(", .useV x.idx, L ")", L ";"]
  | .isShared x => emitLnE #[lh, L "=", L "!", L "lean_is_exclusive", L "(", .useV x.idx, L ")",
      L ";"]
  | .lit (.num n) =>
    let rTks : Array String := match ty with
      | .uint8 | .uint16 | .uint32 => #[toString n] | .uint64 => #[s!"{n}ULL"]
      | .usize => #["(", "(", "size_t", ")", s!"{n}ULL", ")"]
      | _ => if n < 4294967296 then #["lean_unsigned_to_nat", "(", s!"{n}u", ")"]
        else if n < 18446744073709551616 then #["lean_uint64_to_nat", "(", s!"{n}ULL", ")"]
        else #["lean_cstr_to_nat", "(", s!"\"{n}\"", ")"]
    emitLnE ((pushLits #[lh, L "="] rTks).push (L ";"))
  | .lit (.str s) => emitLnE #[lh, L "=", L "lean_mk_string_unchecked", L "(", L (quoteStringE s),
      L ",", L (toString s.utf8ByteSize), L ",", L (toString s.length), L ")", L ";"]
  | .pap fn args =>
    let some ps := ctx.getParams fn | failEmitE; return
    emitLnE #[lh, L "=", L "lean_alloc_closure", L "(", L "(", L "void", L "*", L ")", L "(",
      L (ctx.cSym fn), L ")", L ",", L (toString ps.size), L ",", L (toString args.size), L ")",
      L ";"]
    for i in [:args.size] do emitLnE #[L "lean_closure_set", L "(", uV, L ",", L (toString i),
      L ",", useArgTok args[i]!, L ")", L ";"]
  | .ap x args =>
    if args.isEmpty then failEmitE; return
    if args.size > 16 then
      emitLnE (pushCommaArgs #[L "{", L "lean_object", L "*", L "_aargs", L "[", L "]", L "=",
        L "{"] args ++ #[L "}", L ";", lh, L "=", L "lean_apply_m", L "(", .useV x.idx, L ",",
        L (toString args.size), L ",", L "_aargs", L ")", L ";", L "}"])
    else emitLnE (pushCommaArgs #[lh, L "=", L s!"lean_apply_{args.size}", L "(", .useV x.idx,
      L ","] args ++ #[L ")", L ";"])
  | .fap fn args => match getExternAttrData? ctx.env fn |>.bind (getExternEntryFor · `c) with
    | some (.standard _ cfn) =>
      let some ps := ctx.getParams fn | failEmitE; return
      let mut fArgs : Array IR.Arg := #[]
      for i in [:min ps.size args.size] do
        if !(ps[i]!.ty.isVoid || ps[i]!.ty.isErased) then fArgs := fArgs.push args[i]!
      emitLnE (pushCommaArgs #[lh, L "=", L cfn, L "("] fArgs ++ #[L ")", L ";"])
    | some (.inline _ pat) =>
      let phs := (List.range args.size).map fun i => s!"__LEANC_A_{i}__"
      for raw in s!"__LEANC_L__ = {Lean.expandExternPattern pat phs};".splitOn "\n" do
        let tr := raw.trimAscii.toString; if tr.isEmpty then continue
        let mut et : Array ExpTok := #[]
        for tk in tokCEmit tr do
          if tk == "__LEANC_L__" then et := et.push lh
          else if tk.startsWith "__LEANC_A_" && tk.endsWith "__" then
            match ((tk.drop 10).dropEnd 2).toString.toNat? with
            | some k => if h : k < args.size then et := et.push (useArgTok args[k]) else failEmitE
            | none => failEmitE
          else et := et.push (L tk)
        emitLnE et
    | some .opaque | none =>
      let sym := ctx.cSym fn
      if args.isEmpty then emitLnE #[lh, L "=", .fap0 sym ty (ctx.isLocal sym) (ctx.isLocalPtr sym)
          (ctx.isOnce sym), L ";"]
      else
        let some ps := ctx.getParams fn | failEmitE; return
        let mut fArgs : Array IR.Arg := #[]
        for i in [:min ps.size args.size] do if !ps[i]!.ty.isVoid then fArgs := fArgs.push args[i]!
        emitLnE (pushCommaArgs #[lh, L "=", L sym, L "("] fArgs ++ #[L ")", L ";"])
    | _ => failEmitE
mutual
private partial def emitBBE (cSz : HashMap Nat Nat) (b : IR.FnBody) : EmitIRM Unit := do
  if !(← get).ok then return
  let L := ExpTok.lit
  match b with
  | .jdecl j ps _ k =>
    modify fun s => let vt := ps.foldl (init := s.varTy) fun m p => m.insert p.x.idx p.ty
      { s with jpParams := s.jpParams.insert j.idx ps, varTy := vt }
    emitBBE cSz k
  | .vdecl v ty e k =>
    if let (.fap fn args, .ret (.var v')) := (e, k) then
      if v == v' && fn == (← read).fnNm then emitTailCallE args; return
    modify fun s => { s with varTy := s.varTy.insert v.idx ty }; emitVDeclE v ty e
    emitBBE (match e with
      | .ctor ci _ | .reuse _ ci _ _ =>
        if ci.size + ci.usize + ci.ssize > 0 then cSz.insert v.idx ci.size else cSz
      | _ => cSz) k
  | .inc x n chk pers k =>
    if !pers then emitLnE (if n == 1 then #[L (if chk then "lean_inc" else "lean_inc_ref"),
      L "(", .useV x.idx, L ")", L ";"] else #[L (if chk then "lean_inc_n" else "lean_inc_ref_n"),
      L "(", .useV x.idx, L ",", L (toString n), L ")", L ";"])
    emitBBE cSz k
  | .dec x n chk pers k =>
    if !pers then
      if n != 1 then failEmitE; return
      if chk then emitLnE #[L "lean_dec", L "(", .useV x.idx, L ")", L ";"]
      else if let some sz := cSz[x.idx]? then emitLnE #[.decKnown x.idx sz]
      else emitLnE #[L "lean_dec_ref", L "(", .useV x.idx, L ")", L ";"]
    emitBBE cSz k
  | .del x k => emitLnE #[L "lean_del_object", L "(", .useV x.idx, L ")", L ";"]; emitBBE cSz k
  | .setTag x cidx k => emitLnE #[L "lean_ctor_set_tag", L "(", .useV x.idx, L ",",
      L (toString cidx), L ")", L ";"]; emitBBE cSz k
  | .set x i y k => emitLnE #[L "lean_ctor_set", L "(", .useV x.idx, L ",", L (toString i), L ",",
      useArgTok y, L ")", L ";"]; emitBBE cSz k
  | .uset x i y k => emitLnE #[L "lean_ctor_set_usize", L "(", .useV x.idx, L ",", L (toString i),
      L ",", .useV y.idx, L ")", L ";"]; emitBBE cSz k
  | .sset x i off y ty k =>
    let op := ssetOpOf ty; if op.isEmpty then failEmitE; return
    emitLnE (pushLits #[L op, L "(", .useV x.idx, L ","] (offExprToks i off) ++
      #[L ",", .useV y.idx, L ")", L ";"]); emitBBE cSz k
  | .case _ x _ alts =>
    let tagTks : Array ExpTok := if ((← get).varTy[x.idx]?.getD .object).isObj then
      #[L "lean_obj_tag", L "(", .useV x.idx, L ")"] else #[.useV x.idx]
    let updSz (ci : IR.CtorInfo) :=
      if ci.size + ci.usize + ci.ssize > 0 then cSz.insert x.idx ci.size else cSz
    if h2 : alts.size = 2 then match alts[0] with
      | .ctor ci0 b0 =>
        emitLnE (#[.lit "if", .lit "("] ++ tagTks ++ #[.lit "=", .lit "=", .lit (toString ci0.cidx),
          .lit ")"]); emitCodeE (updSz ci0) b0; emitLnE #[.lit "else"]
        match alts[1] with
        | .ctor ci1 b1 => emitCodeE (updSz ci1) b1 | .default b1 => emitCodeE cSz b1
        return
      | _ => pure ()
    emitLnE (#[.lit "switch", .lit "("] ++ tagTks ++ #[.lit ")", .lit "{"])
    let convLast := !(alts.any fun | .default _ => true | _ => false) && alts.size >= 2
    for idx in [:alts.size] do match alts[idx]! with
      | .ctor ci ab => emitLnE (if convLast && idx + 1 == alts.size then #[.lit "default", .lit ":"]
          else #[.lit "case", .lit (toString ci.cidx), .lit ":"]); emitCodeE (updSz ci) ab
      | .default ab => emitLnE #[.lit "default", .lit ":"]; emitCodeE cSz ab
    emitLnE #[.lit "}"]
  | .jmp j args =>
    let some ps := (← get).jpParams[j.idx]? | failEmitE; return
    if ps.size != args.size then failEmitE; return
    for i in [:ps.size] do emitLnE #[.bindV ps[i]!.x.idx ps[i]!.ty, .lit "=", useArgTok args[i]!,
      .lit ";"]
    emitLnE #[.lit "goto", .jpLbl j.idx, .lit ";"]
  | .ret y => emitLnE #[.lit "return", useArgTok y, .lit ";"]
  | .unreachable => emitLnE #[.lit "lean_internal_panic_unreachable", .lit "(", .lit ")", .lit ";"]
private partial def emitJpsE (cSz : HashMap Nat Nat) (b : IR.FnBody) : EmitIRM Unit := do
  if !(← get).ok then return else match b with
  | .jdecl j _ v k => emitLnE #[.jpLbl j.idx, .lit ":"]; emitCodeE cSz v; emitJpsE cSz k
  | .vdecl v _ (.ctor ci _) k | .vdecl v _ (.reuse _ ci _ _) k =>
    emitJpsE (if ci.size + ci.usize + ci.ssize > 0 then cSz.insert v.idx ci.size else cSz) k
  | .vdecl _ _ _ k | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k | .set _ _ _ k | .uset _ _ _ k
  | .sset _ _ _ _ _ k | .setTag _ _ k => emitJpsE cSz k | _ => pure ()
private partial def emitCodeE (cSz : HashMap Nat Nat) (b : IR.FnBody) : EmitIRM Unit := do
  emitLnE #[.lit "{"]; emitBBE cSz b; emitJpsE cSz b; emitLnE #[.lit "}"]
end
def parsePureDeclLineE (ts : Array String) : Option (Array (String × String)) := Id.run do
  if ts.isEmpty || ts.back! != ";" then return none
  let mut (i, n, out) : Nat × Nat × Array (String × String) := (0, ts.size, #[])
  while i < n do
    if i + 3 < n && ts[i]! == "lean_object" && ts[i + 1]! == "*" &&
        ts[i + 2]!.startsWith "v_" && ts[i + 3]! == ";" then
      out := out.push ("lean_object*", ts[i + 2]!); i := i + 4
    else if i + 2 < n && #["uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "double",
        "float"].contains ts[i]! && ts[i + 1]!.startsWith "v_" && ts[i + 2]! == ";" then
      out := out.push (ts[i]!, ts[i + 1]!); i := i + 3
    else return none
  return if out.isEmpty then none else some out
def verifyIRFnC (env : Environment) (cSym : Name → String)
    (getParams : Name → Option (Array IR.Param)) (isLocal isLocalPtr isOnce : String → Bool)
    (d : IR.Decl) (cLines0 : Array String) : Bool := Id.run do
  let .fdecl fnNm xs rt bd _ := d | return false
  let cLines := cLines0.filterMap fun l =>
    let t := l.trimAscii.toString; if t.isEmpty then none else some t
  if cLines.size < 4 || cLines.back! != "}" then return false
  let sym := cSym fnNm; let hdr := tokCEmit cLines[0]!
  let nvPs := xs.filter (!·.ty.isVoid)
  let mut (i2c, c2i, cVarTy) :
      HashMap Nat String × HashMap String Nat × HashMap String String := ({}, {}, {})
  let mut bodyIdx : Nat := 1
  if xs.isEmpty then
    let expH := (#["static"] ++ irTyToks rt) ++ #["_init_" ++ sym, "(", "void", ")", "{"]
    if hdr != expH then return false
  else
    let pre := #["LEAN_EXPORT"] ++ irTyToks rt ++ #[sym, "("]
    if hdr.size < pre.size + 2 || hdr.extract 0 pre.size != pre ||
        hdr[hdr.size - 2]! != ")" || hdr[hdr.size - 1]! != String.singleton '{' then return false
    let pToks := hdr.extract pre.size (hdr.size - 2)
    if nvPs.size > 16 && Compiler.LCNF.isBoxedName fnNm then
      if pToks != #["lean_object", "*", "*", "_args"] then return false
      if 1 + nvPs.size >= cLines.size then return false
      for k in [:nvPs.size] do
        match tokCEmit cLines[1 + k]! with
        | #["lean_object", "*", cv, "=", "_args", "[", ix, "]", ";"] =>
          if !cv.startsWith "v_" || ix != toString k || c2i.contains cv then return false
          let p := nvPs[k]!
          if irTyToC p.ty != "lean_object*" then return false
          i2c := i2c.insert p.x.idx cv; c2i := c2i.insert cv p.x.idx
          cVarTy := cVarTy.insert cv "lean_object*"
        | _ => return false
      bodyIdx := 1 + nvPs.size
    else
      let mut (pi, k) := (0, 0)
      while k < nvPs.size do
        if k > 0 then
          if pi >= pToks.size || pToks[pi]! != "," then return false
          pi := pi + 1
        let p := nvPs[k]!; let tTks := irTyToks p.ty
        if pi + tTks.size >= pToks.size || pToks.extract pi (pi + tTks.size) != tTks then
          return false
        let cv := pToks[pi + tTks.size]!
        if !cv.startsWith "v_" || c2i.contains cv then return false
        i2c := i2c.insert p.x.idx cv; c2i := c2i.insert cv p.x.idx
        cVarTy := cVarTy.insert cv (irTyToC p.ty); pi := pi + tTks.size + 1; k := k + 1
      if pi != pToks.size then return false
  if bodyIdx >= cLines.size - 1 || cLines[bodyIdx]! != "_start:" then return false
  let bodyStart := bodyIdx + 1; let bodyEnd := cLines.size - 1
  let mut (assignCnt, mutOrRc, flatGot) : HashMap String Nat × HashSet String × Array String :=
    ({}, {}, Array.emptyWithCapacity ((bodyEnd - bodyStart) * 6))
  for k in [:bodyEnd - bodyStart] do
    let ts := tokCEmit cLines[bodyStart + k]!
    if let some decls := parsePureDeclLineE ts then
      for (tyS, cv) in decls do
        if cVarTy.contains cv then return false
        cVarTy := cVarTy.insert cv tyS
    else
      if ts.size >= 3 && ts[0]!.startsWith "v_" && ts[1]! == "=" then
        assignCnt := assignCnt.insert ts[0]! (assignCnt[ts[0]!]?.getD 0 + 1)
      else if ts.size >= 4 && ts[1]! == "(" && ts[2]!.startsWith "v_" then
        let op := ts[0]!
        if op.startsWith "lean_inc" || op.startsWith "lean_dec" || op == "lean_del_object" ||
            op.startsWith "lean_ctor_set" || op == "lean_closure_set" then
          mutOrRc := mutOrRc.insert ts[2]!
      flatGot := flatGot ++ ts
  let initVT := xs.foldl (init := ({} : HashMap Nat IR.IRType)) fun m p => m.insert p.x.idx p.ty
  let ctx : EmitIRCtx := ⟨env, cSym, getParams, isLocal, isLocalPtr, isOnce, fnNm, xs⟩
  let (_, st) := (emitCodeE {} bd).run ctx |>.run { varTy := initVT }
  if !st.ok then return false
  let jpVarTy : HashMap Nat IR.IRType := st.jpParams.fold (init := {}) fun m _ ps =>
    ps.foldl (fun a p => a.insert p.x.idx p.ty) m
  let flatExp := st.toks
  let mut (ei, gi, j2c, c2j, erasedC) :
      Nat × Nat × HashMap Nat String × HashMap String Nat × HashSet String := (0, 0, {}, {}, {})
  let mut erasedStk : Array (HashSet String) := #[]
  let mut afterTerm : Bool := false
  while ei < flatExp.size do
    let curExp := flatExp[ei]!
    let step? := match curExp with
      | .lit s => if gi < flatGot.size && flatGot[gi]! == s then some (1, i2c, c2i, j2c, c2j)
          else none
      | .bindV idx ty =>
        if gi < flatGot.size then
          let cv := flatGot[gi]!
          if cv.startsWith "v_" && cVarTy[cv]? == some (irTyToC ty) then
            match i2c[idx]?, c2i[cv]? with
            | some cv', some idx' =>
              if cv' == cv && idx' == idx then some (1, i2c, c2i, j2c, c2j) else none
            | none, none => some (1, i2c.insert idx cv, c2i.insert cv idx, j2c, c2j) | _, _ => none
          else none
        else none
      | .useV idx =>
        if gi < flatGot.size then
          let cv := flatGot[gi]!
          match i2c[idx]? with
          | some cv' => if cv' == cv then some (1, i2c, c2i, j2c, c2j) else none
          | none => match jpVarTy[idx]? with
            | some ty =>
              if cv.startsWith "v_" && cVarTy[cv]? == some (irTyToC ty) && !c2i.contains cv then
                some (1, i2c.insert idx cv, c2i.insert cv idx, j2c, c2j)
              else none
            | none => none
        else none
      | .box0 =>
        if gi + 3 < flatGot.size && flatGot[gi]! == "lean_box" && flatGot[gi + 1]! == "(" &&
            flatGot[gi + 2]! == "0" && flatGot[gi + 3]! == ")" then some (4, i2c, c2i, j2c, c2j)
        else if gi < flatGot.size && erasedC.contains flatGot[gi]! then some (1, i2c, c2i, j2c, c2j)
        else none
      | .jpLbl j =>
        if gi < flatGot.size then
          let cl := flatGot[gi]!
          if cl.startsWith "v_" then
            match j2c[j]?, c2j[cl]? with
            | some cl', some j' =>
              if cl' == cl && j' == j then some (1, i2c, c2i, j2c, c2j) else none
            | none, none => some (1, i2c, c2i, j2c.insert j cl, c2j.insert cl j) | _, _ => none
          else none
        else none
      | .decKnown idx sz =>
        if gi + 4 < flatGot.size && flatGot[gi + 1]! == "(" then
          let cv := flatGot[gi + 2]!
          let vOk := match i2c[idx]? with
            | some cv' => if cv' == cv then some (i2c, c2i) else none
            | none => match jpVarTy[idx]? with
              | some ty =>
                if cv.startsWith "v_" && cVarTy[cv]? == some (irTyToC ty) && !c2i.contains cv then
                  some (i2c.insert idx cv, c2i.insert cv idx)
                else none
              | none => none
          match vOk with
          | none => none
          | some (i2c', c2i') =>
            if gi + 6 < flatGot.size && flatGot[gi]! == "lean_dec_ref_known" &&
                flatGot[gi + 3]! == "," && flatGot[gi + 4]! == toString sz &&
                flatGot[gi + 5]! == ")" && flatGot[gi + 6]! == ";" then
              some (7, i2c', c2i', j2c, c2j)
            else if flatGot[gi]! == "lean_dec_ref" && flatGot[gi + 3]! == ")" &&
                flatGot[gi + 4]! == ";" then
              some (5, i2c', c2i', j2c, c2j)
            else none
        else none
      | .fap0 sym ty isLoc locPtr isOn =>
        if isOn then
          let op := onceOpOf ty
          if gi + 9 < flatGot.size && flatGot[gi]! == op && flatGot[gi + 1]! == "(" &&
              flatGot[gi + 2]! == "&" && flatGot[gi + 3]! == sym && flatGot[gi + 4]! == "," &&
              flatGot[gi + 5]! == "&" && flatGot[gi + 6]! == sym ++ "_once" &&
              flatGot[gi + 7]! == "," && flatGot[gi + 8]! == "_init_" ++ sym &&
              flatGot[gi + 9]! == ")" then some (10, i2c, c2i, j2c, c2j)
          else none
        else if locPtr then
          if gi + 8 < flatGot.size && flatGot[gi]! == "(" && flatGot[gi + 1]! == "(" &&
              flatGot[gi + 2]! == "lean_object" && flatGot[gi + 3]! == "*" &&
              flatGot[gi + 4]! == ")" && flatGot[gi + 5]! == "(" && flatGot[gi + 6]! == sym &&
              flatGot[gi + 7]! == ")" && flatGot[gi + 8]! == ")" then some (9, i2c, c2i, j2c, c2j)
          else none
        else if gi < flatGot.size && flatGot[gi]! == sym then some (1, i2c, c2i, j2c, c2j)
        else if !isLoc && gi + 8 < flatGot.size && flatGot[gi]! == "(" &&
            flatGot[gi + 1]! == "(" && flatGot[gi + 2]! == "lean_object" &&
            flatGot[gi + 3]! == "*" && flatGot[gi + 4]! == ")" && flatGot[gi + 5]! == "(" &&
            flatGot[gi + 6]! == sym && flatGot[gi + 7]! == ")" && flatGot[gi + 8]! == ")" then
          some (9, i2c, c2i, j2c, c2j)
        else none
    match step? with
    | some (adv, i2c', c2i', j2c', c2j') =>
      match curExp with
      | .lit "{" => erasedStk := erasedStk.push erasedC
      | .lit "}" =>
        erasedC := erasedStk.back?.getD {}; erasedStk := erasedStk.pop; afterTerm := false
      | .lit "case" | .lit "default" => erasedC := {}; afterTerm := false
      | .lit "return" | .lit "goto" => afterTerm := true
      | .jpLbl _ =>
        if flatExp[ei + 1]? matches some (.lit ":") then erasedC := {}; afterTerm := false
      | _ => pure ()
      i2c := i2c'; c2i := c2i'; j2c := j2c'; c2j := c2j'; ei := ei + 1; gi := gi + adv
    | none =>
      if !afterTerm && gi + 6 < flatGot.size && flatGot[gi + 1]! == "=" &&
          flatGot[gi + 2]! == "lean_box" && flatGot[gi + 3]! == "(" &&
          flatGot[gi + 4]! == "0" && flatGot[gi + 5]! == ")" && flatGot[gi + 6]! == ";" then
        let ve := flatGot[gi]!
        if ve.startsWith "v_" && cVarTy[ve]? == some "lean_object*" && !c2i.contains ve &&
            assignCnt[ve]? == some 1 && !mutOrRc.contains ve then
          erasedC := erasedC.insert ve; gi := gi + 7
        else return false
      else return false
  return gi == flatGot.size
private inductive GrArg where
  | tagged (n : Nat) | ref (nm : Name) | rawRef (s : String)
private inductive GrVal where
  | arg (a : GrArg) | arrB (els : List GrArg) (rem : Nat)
  | u8 (v : UInt8) | u16 (v : UInt16) | u32 (v : UInt32) | u64 (v : UInt64) | usize (v : UInt64)
private inductive GrExpr where
  | ctor (cidx : Nat) (oa : Array GrArg) (ua : Array UInt64) (sa : Array UInt8)
  | str (s : String) | pap (fn : Name) (args : Array GrArg) | ref (nm : Name)
  | nameMkStr (args : Array (Name × UInt64)) | arr (els : Array GrArg) | bArr (bs : Array UInt8)
private def u64LE (n : UInt64) : Array UInt8 :=
  #[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8,
    (n >>> 32).toUInt8, (n >>> 40).toUInt8, (n >>> 48).toUInt8, (n >>> 56).toUInt8]
private partial def getStrLitIR (getIR : Name → Option IR.Decl) (fuel : Nat) (nm : Name) :
    Option String := do
  if fuel == 0 then none
  let some (.fdecl _ #[] _ bd _) := getIR nm | none
  match bd with
  | .vdecl v _ (.lit (.str s)) (.ret (.var v'))
  | .vdecl v _ (.lit (.str s)) (.inc _ _ _ true (.ret (.var v'))) =>
    if v == v' then some s else none
  | .vdecl v _ (.fap r #[]) (.ret (.var v'))
  | .vdecl v _ (.fap r #[]) (.inc _ _ _ true (.ret (.var v'))) =>
    if v == v' then getStrLitIR getIR (fuel - 1) r else none
  | _ => none
private partial def interpNameIR (getIR : Name → Option IR.Decl) (fuel : Nat) (nm : Name) :
    Option Name := do
  if fuel == 0 then none
  let some (.fdecl _ #[] _ bd _) := getIR nm | none
  let mkStrs := #[``Name.mkStr1, ``Name.mkStr2, ``Name.mkStr3, ``Name.mkStr4, ``Name.mkStr5,
    ``Name.mkStr6, ``Name.mkStr7, ``Name.mkStr8]
  let getPre (vm : HashMap Nat (Option Nat × Option Name)) : IR.Arg → Option Name
    | .var x => match vm[x.idx]? with
      | some (some 0, _) => some .anonymous
      | some (_, some r) => interpNameIR getIR (fuel - 1) r | _ => none
    | _ => none
  let mkStrP (vm : HashMap Nat (Option Nat × Option Name)) (a0 a1 : IR.Arg) : Option Name := do
    let p ← getPre vm a0
    match a1 with
    | .var sx => match vm[sx.idx]? with
      | some (_, some sr) => some (.str p (← getStrLitIR getIR (fuel - 1) sr)) | _ => none
    | _ => none
  let mkNumP (vm : HashMap Nat (Option Nat × Option Name)) (a0 a1 : IR.Arg) : Option Name := do
    let p ← getPre vm a0
    match a1 with
    | .var ix => match vm[ix.idx]? with | some (some i, _) => some (.num p i) | _ => none
    | _ => none
  let rec go (vm : HashMap Nat (Option Nat × Option Name)) : IR.FnBody → Option Name
    | .inc _ _ _ true k => go vm k
    | .vdecl v _ (.fap c #[]) (.ret (.var v'))
    | .vdecl v _ (.fap c #[]) (.inc _ _ _ true (.ret (.var v'))) =>
      if v == v' then interpNameIR getIR (fuel - 1) c else none
    | .vdecl v _ (.fap ``Name.str._override #[a0, a1]) (.ret (.var v'))
    | .vdecl v _ (.fap ``Name.str._override #[a0, a1]) (.inc _ _ _ true (.ret (.var v'))) =>
      if v != v' then none else mkStrP vm a0 a1
    | .vdecl v _ (.fap ``Name.num._override #[a0, a1]) (.ret (.var v'))
    | .vdecl v _ (.fap ``Name.num._override #[a0, a1]) (.inc _ _ _ true (.ret (.var v'))) =>
      if v != v' then none else mkNumP vm a0 a1
    | .vdecl v _ (.fap fn as) (.ret (.var v'))
    | .vdecl v _ (.fap fn as) (.inc _ _ _ true (.ret (.var v'))) =>
      if v != v' || !mkStrs.contains fn then none else as.foldlM (init := .anonymous) fun acc a =>
        match a with
        | .var sx => match vm[sx.idx]? with
          | some (_, some sr) => (getStrLitIR getIR (fuel - 1) sr).map (.str acc ·) | _ => none
        | _ => none
    | .vdecl v _ (.ctor ci #[]) k => if ci.size == 0 && ci.usize == 0 && ci.ssize == 0 then
        go (vm.insert v.idx (some ci.cidx, none)) k else none
    | .vdecl v _ (.lit (.num n)) k => go (vm.insert v.idx (some n, none)) k
    | .vdecl v _ (.fap c #[]) k => go (vm.insert v.idx (none, some c)) k
    | .vdecl v _ (.ctor ci #[a0, a1]) (.sset v2 _ _ _ _ (.ret (.var v'))) =>
      if v != v2 || v != v' then none
      else if ci.cidx == 1 then mkStrP vm a0 a1
      else if ci.cidx == 2 then mkNumP vm a0 a1 else none
    | _ => none
  go {} bd
private partial def resolveGrIR (getIR : Name → Option IR.Decl) (fuel : Nat) (nm : Name)
    (chaseRef := false) : Option GrExpr := do
  if fuel == 0 then none
  let some (.fdecl _ #[] _ bd _) := getIR nm | none
  let rec go (vm : HashMap Nat GrVal) (b : IR.FnBody) : Option GrExpr := do
    let getArg : IR.Arg → Option GrArg
      | .var x => match vm[x.idx]? with | some (.arg a) => some a | _ => none
      | .erased => some (.tagged 0)
    let getStr (a : IR.Arg) : Option (Name × String) := match getArg a with
      | some (.ref r) => (getStrLitIR getIR (fuel - 1) r).map (r, ·) | _ => none
    let interpNm : GrArg → Option Name
      | .tagged 0 => some .anonymous | .ref r => interpNameIR getIR 64 r | _ => none
    let rec setChain (vid : Nat) (ci : IR.CtorInfo) (oa : Array GrArg) (ua : Array UInt64)
        (sa : Array UInt8) : IR.FnBody → Option GrExpr
      | .ret (.var x) => if x.idx == vid then some (.ctor ci.cidx oa ua sa) else none
      | .sset x i off y _ k => do
        if x.idx != vid then none
        let bo := (i - oa.size - ua.size) * 8 + off
        let sa' ← match vm[y.idx]? with
          | some (.u8 v) => some (sa.set! bo v)
          | some (.u16 v) => some ((sa.set! bo v.toUInt8).set! (bo + 1) (v >>> 8).toUInt8)
          | some (.u32 v) =>
            let s0 := (sa.set! bo v.toUInt8).set! (bo + 1) (v >>> 8).toUInt8
            some ((s0.set! (bo + 2) (v >>> 16).toUInt8).set! (bo + 3) (v >>> 24).toUInt8)
          | some (.u64 v) =>
            let bs := u64LE v
            some ((List.range 8).foldl (init := sa) fun s k => s.set! (bo + k) bs[k]!)
          | _ => none
        setChain vid ci oa ua sa' k
      | .uset x i y k => match vm[y.idx]? with
        | some (.usize v) => if x.idx != vid then none
          else setChain vid ci oa (ua.set! (i - oa.size) v) sa k
        | _ => none
      | _ => none
    let finalLet : IR.Expr → Option GrExpr
      | .lit (.str s) => some (.str s)
      | .ctor ci as => if ci.usize != 0 || ci.ssize != 0 || as.isEmpty then none
        else do return .ctor ci.cidx (← as.mapM getArg) #[] #[]
      | .fap ``Name.num._override as => do
        if as.size < 2 then none
        let pre ← getArg as[0]!
        match getArg as[1]! with
        | some (.tagged i) =>
          return .ctor 2 #[pre, .tagged i] #[] (u64LE (Name.num (← interpNm pre) i).hash)
        | _ => none
      | .fap ``Name.str._override as => do
        if as.size < 2 then none
        let (pre, (sr, s)) := (← getArg as[0]!, ← getStr as[1]!)
        return .ctor 1 #[pre, .ref sr] #[] (u64LE (Name.str (← interpNm pre) s).hash)
      | .fap fn as => do
        if #[``Name.mkStr1, ``Name.mkStr2, ``Name.mkStr3, ``Name.mkStr4, ``Name.mkStr5,
            ``Name.mkStr6, ``Name.mkStr7, ``Name.mkStr8].contains fn then
          let mut (acc, out) : Name × Array (Name × UInt64) := (.anonymous, #[])
          for a in as do let (sr, s) ← getStr a; acc := .str acc s; out := out.push (sr, acc.hash)
          return .nameMkStr out
        else if (fn == ``Array.mkEmpty || fn == ``Array.emptyWithCapacity) && as.size == 2 then
          match getArg as[1]! with | some (.tagged 0) => some (.arr #[]) | _ => none
        else if fn == ``ByteArray.mk && as.size == 1 then
          let .var aid := as[0]! | none
          match vm[aid.idx]? with
          | some (.arrB els 0) =>
            let bs ← els.mapM fun | .tagged n => some n.toUInt8 | _ => none
            some (.bArr bs.toArray.reverse)
          | some (.arg (.ref r)) => match resolveGrIR getIR (fuel - 1) r true with
            | some (.arr els) =>
              let bs ← els.mapM fun | .tagged n => some n.toUInt8 | _ => none
              some (.bArr bs)
            | _ => none
          | _ => none
        else if fn == ``Array.push && as.size == 3 then
          let .var aid := as[1]! | none
          let some (.arrB els rem) := vm[aid.idx]? | none
          if rem > 1 then none
          let ea ← getArg as[2]!
          some (.arr (ea :: els).toArray.reverse)
        else if as.isEmpty then
          if chaseRef then resolveGrIR getIR (fuel - 1) fn true else some (.ref fn)
        else none
      | .box _ x => match vm[x.idx]? with
        | some (.u64 v) => some (.ctor 0 #[] #[] (u64LE v))
        | some (.usize v) => some (.ctor 0 #[] #[v] #[]) | _ => none
      | .pap fn ys => return .pap fn (← ys.mapM getArg) | _ => none
    match b with
    | .inc _ _ _ true k => go vm k
    | .vdecl v _ e (.ret (.var v')) | .vdecl v _ e (.inc _ _ _ true (.ret (.var v'))) =>
      if v == v' then finalLet e else none
    | .vdecl v ty e k => match e with
      | .fap c #[] => go (vm.insert v.idx (.arg (.ref c))) k
      | .lit (.num n) =>
        let gv? : Option GrVal := match ty with
          | .tagged => if n < 2147483648 then some (.arg (.tagged n)) else none
          | .uint8 => some (.u8 n.toUInt8) | .uint16 => some (.u16 n.toUInt16)
          | .uint32 => some (.u32 n.toUInt32) | .uint64 => some (.u64 n.toUInt64)
          | .usize => some (.usize n.toUInt64) | _ => none
        go (vm.insert v.idx (← gv?)) k
      | .ctor ci oa =>
        if ci.size == 0 && ci.usize == 0 && ci.ssize == 0 then
          go (vm.insert v.idx (.arg (.tagged ci.cidx))) k
        else
          setChain v.idx ci (← oa.mapM getArg) (Array.replicate ci.usize 0)
            (Array.replicate (((ci.ssize + 7) / 8) * 8) 0) k
      | .box _ x => match vm[x.idx]? with
        | some (.u8 n) => go (vm.insert v.idx (.arg (.tagged n.toNat))) k
        | some (.u16 n) => go (vm.insert v.idx (.arg (.tagged n.toNat))) k | _ => none
      | .fap fn as =>
        if (fn == ``Array.mkEmpty || fn == ``Array.emptyWithCapacity) && as.size == 2 then
          match getArg as[1]! with
          | some (.tagged sz) => go (vm.insert v.idx (.arrB [] sz)) k | _ => none
        else if fn == ``Array.push && as.size == 3 then match as[1]! with
          | .var aid => match vm[aid.idx]? with
            | some (.arrB els rem) =>
              go (vm.insert v.idx (.arrB ((← getArg as[2]!) :: els) (rem - 1))) k
            | _ => none
          | _ => none
        else none
      | _ => none
    | _ => none
  go {} bd
private partial def resolveRefSym (getIR : Name → Option IR.Decl) (cSym : Name → String)
    (fuel : Nat) (nm : Name) : String :=
  if fuel == 0 then cSym nm ++ "_value" else match getIR nm with
    | some (.fdecl _ #[] _ (.vdecl v _ (.fap r #[]) (.ret (.var v'))) _)
    | some (.fdecl _ #[] _ (.vdecl v _ (.fap r #[]) (.inc _ _ _ true (.ret (.var v')))) _) =>
      if v == v' then resolveRefSym getIR cSym (fuel - 1) r else cSym nm ++ "_value"
    | _ => cSym nm ++ "_value"
def verifyStaticGroundOneC (cSym : Name → String) (getIR : Name → Option IR.Decl)
    (getParams : Name → Option (Array IR.Param)) (vM : HashMap String (String × String))
    (sym tgt : String) (d : IR.Decl) : Option (Array String) := Id.run do
  let .fdecl fnNm #[] _ _ _ := d | return none
  let some gr := resolveGrIR getIR 32 fnNm false | return none
  let scSz (u s : Nat) : String := if u == 0 then toString s
    else if s == 0 then s!"sizeof(size_t)*{u}" else s!"sizeof(size_t)*{u} + {s}"
  let argCLit : GrArg → String
    | .tagged n => s!"((lean_object*)(((size_t)({n}) << 1) | 1))"
    | .ref r => s!"((lean_object*)&{resolveRefSym getIR cSym 16 r})"
    | .rawRef s => s!"((lean_object*)&{s})"
  let mkCtor (cidx : Nat) (oa : Array GrArg) (ua : Array UInt64) (sa : Array UInt8) : String :=
    let hdr := s!"\{.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*{oa.size} + " ++
      s!"{scSz ua.size sa.size}, .m_other = {oa.size}, .m_tag = {cidx}}"
    let (oS, uS) := (oa.map argCLit, ua.map fun v => s!"(lean_object*)(size_t)({v}ULL)")
    let sS := (Array.range (sa.size / 8)).map fun c => "LEAN_SCALAR_PTR_LITERAL(" ++
      ", ".intercalate ((List.range 8).map fun k => toString sa[c * 8 + k]!) ++ ")"
    s!"\{.m_header = {hdr}, .m_objs = \{" ++ ",".intercalate (oS ++ uS ++ sS).toList ++ "}}"
  let eqV (vNm expTy expRhs : String) : Bool := (vM[vNm]?).any fun (gTy, gRhs) =>
    gTy == expTy && tokCEmit gRhs == tokCEmit expRhs
  let okS (t r : String) := if eqV tgt t r then some #[tgt] else none
  match gr with
  | .ctor cidx oa ua sa => return okS "lean_ctor_object" (mkCtor cidx oa ua sa)
  | .str s =>
    let sz := s.utf8ByteSize + 1
    return okS "lean_string_object"
      (s!"\{.m_header = \{.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = {sz}, "
        ++ s!".m_capacity = {sz}, .m_length = {s.length}, .m_data = {quoteStringE s}}")
  | .pap fn args =>
    let some ps := getParams fn | return none
    let (nf, aS) := (args.size, ",".intercalate (args.map argCLit).toList)
    let rhs := s!"\{.m_header = \{.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + " ++
      s!"sizeof(void*)*{nf}, .m_other = 0, .m_tag = 245}, .m_fun = (void*){cSym fn}, " ++
      s!".m_arity = {ps.size}, .m_num_fixed = {nf}, .m_objs = \{{aS}} }"
    if eqV tgt "lean_closure_object" rhs then return some #[tgt] else return none
  | .arr els =>
    let aS := ",".intercalate (els.map argCLit).toList
    let rhs := s!"\{.m_header = \{.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + " ++
      s!"sizeof(void*)*{els.size}, .m_other = 0, .m_tag = 246}, .m_size = {els.size}, " ++
      s!".m_capacity = {els.size}, .m_data = \{{aS}}}"
    if eqV tgt "lean_array_object" rhs then return some #[tgt] else return none
  | .bArr bs =>
    let dS := ",".intercalate (bs.map toString).toList
    let rhs := s!"\{.m_header = \{.m_rc = 0, .m_cs_sz = sizeof(lean_sarray_object) + {bs.size}, " ++
      s!".m_other = 1, .m_tag = 248}, .m_size = {bs.size}, .m_capacity = {bs.size}, " ++
      s!".m_data = \{{dS}}}"
    if eqV tgt "lean_sarray_object" rhs then return some #[tgt] else return none
  | .nameMkStr xs =>
    if xs.isEmpty then return none
    let mut prevAux : Option String := none
    let mut vs : Array String := #[]
    for k in [:xs.size] do
      let (sr, h) := xs[k]!
      let preA := match prevAux with | some ax => GrArg.rawRef ax | none => .tagged 0
      let lit := mkCtor 1 #[preA, .ref sr] #[] (u64LE h)
      if k + 1 == xs.size then
        if !eqV tgt "lean_ctor_object" lit then return none
        vs := vs.push tgt
      else
        let axNm := s!"{sym}_value_aux_{k}"
        if !eqV axNm "lean_ctor_object" lit then return none
        vs := vs.push axNm; prevAux := some axNm
    return some vs
  | .ref r => if tgt == resolveRefSym getIR cSym 16 r then return some #[] else return none
def verifyAllStaticGroundC (cSym : Name → String) (getIR : Name → Option IR.Decl)
    (getParams : Name → Option (Array IR.Param)) (own : HashMap String (Name × IR.Decl))
    (pM : HashMap String String) (vM : HashMap String (String × String))
    (modNm : Name) : Option Name := Id.run do
  let mut verified : HashSet String := {}
  for (sym, tgt) in pM do
    let some (nm, irD@(.fdecl ..)) := own[sym]? | return some modNm
    let some vs := verifyStaticGroundOneC cSym getIR getParams vM sym tgt irD | return some nm
    for v in vs do verified := verified.insert v
  for (vs, _) in vM do if !verified.contains vs then return some modNm
  return none
private partial def irCallNamesE : IR.FnBody → Array Name
  | .vdecl _ _ (.fap f _) k | .vdecl _ _ (.pap f _) k => #[f] ++ irCallNamesE k
  | .vdecl _ _ _ k | .set _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => irCallNamesE k
  | .jdecl _ _ v k => irCallNamesE v ++ irCallNamesE k
  | .case _ _ _ alts => alts.foldl (init := #[]) fun a alt => a ++ irCallNamesE alt.body
  | _ => #[]
private def stripIrNmE : Name → Name
  | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
private def afterAtE (n : Name) : Option Name := go n []
where go : Name → List (Sum String Nat) → Option Name
  | .str _ "_at_", acc => some (acc.foldl (init := .anonymous) fun r s =>
      match s with | .inl a => .str r a | .inr k => .num r k)
  | .str p s, acc => go p (.inl s :: acc) | .num p k, acc => go p (.inr k :: acc)
  | .anonymous, _ => none
private def irOwnCE (ce : Kernel.Environment) : Name → Name
  | n@(.str p _) | n@(.num p _) => if (ce.find? n).isSome then n else irOwnCE ce p | n => n
def stripHygAuxE : Name → Name
  | .str p s =>
    if s.startsWith "_closed_" || s.startsWith "_lam_" || s.startsWith "_elam_" ||
        s == "_redArg" || s == "_boxed" || s.startsWith "_boxed_const_" then stripHygAuxE p
    else .str (stripHygAuxE p) s
  | .num p k => .num (stripHygAuxE p) k | .anonymous => .anonymous
private def peelLamsE : Nat → Expr → Option Expr
  | 0, e => some e | k + 1, .lam _ _ b _ => peelLamsE k b | _, _ => none
def isGenCtorIdxImplE (e : Environment) (ce : Kernel.Environment) (c im : Name) : Bool :=
  match c, ce.find? c, ce.find? im with
  | .str ind "ctorIdx", some (.defnInfo cv), some (.defnInfo w) =>
    match ce.find? ind with
    | some (.inductInfo iv) =>
      let (lp, mI, p, n, k) := (iv.levelParams, e.getModuleIdxFor? ind, iv.numParams, iv.numIndices,
        iv.numCtors)
      let ar := p + n + 1
      match peelLamsE ar cv.value, peelLamsE ar w.value with
      | some cB, some (.app (.app (.const tf [_]) indTy) (.bvar 0)) =>
        let as := cB.getAppArgs
        im == c.str "_impl" && !iv.isUnsafe && k != 1 && cv.safety == .safe && !isExtern e c &&
        isProtected e c && isProtected e im && e.getModuleIdxFor? c == mI &&
        e.getModuleIdxFor? im == mI && cv.levelParams == lp &&
        cB.getAppFn == .const (mkCasesOnName ind) (Level.one :: lp.map Level.param) &&
        as.size == ar + 1 + k && as[ar]! == .bvar 0 &&
        (List.range p).all (fun i => as[i]! == .bvar (n + p - i)) &&
        (List.range n).all (fun j => as[p + 1 + j]! == .bvar (n - j)) &&
        (List.range k).all (fun i => match iv.ctors[i]?.bind ce.find? with
          | some (.ctorInfo u) => peelLamsE u.numFields as[ar + 1 + i]! == some (.lit (.natVal i))
          | _ => false) &&
        !isExtern e im && (Compiler.getImplementedBy? e im).isNone && w.levelParams == lp &&
        w.type == cv.type && w.safety == .unsafe && w.hints == .opaque && tf == ``getObjTagNat &&
        indTy.getAppFn.constName? == some ind
      | _, _ => false
    | _ => false
  | _, _, _ => false
def isGenCtorIdxImplTargetE (e : Environment) (ce : Kernel.Environment) (im : Name) : Bool :=
  match im with | .str c "_impl" => Compiler.getImplementedBy? e c == some im &&
    isGenCtorIdxImplE e ce c im | _ => false
def irCallsMetaE (e : Environment) (ce : Kernel.Environment) (d : IR.Decl)
    (findIR : Name → Option IR.Decl := IR.findEnvDecl e)
    (extraBad : Name → Bool := fun _ => false) : Bool :=
  match d with
  | .fdecl nm _ _ bd _ =>
    let ow (n : Name) :=
      let u := stripIrNmE n
      let has (x : Name) : Bool := (ce.find? x).isSome || isMarkedMeta e x
      let rec ownOf : Name → Name
        | k@(.str p _) | k@(.num p _) => if has k then k else ownOf p | k => k
      if has u then u
      else
        let b := (afterAtE n).getD n; let r := ownOf b
        if r != .anonymous then r else ownOf (stripHygAuxE b)
    let isClosed : Name → Bool | .str _ s => s.startsWith "_closed_" | _ => false
    let rec hasSpec : Name → Bool
      | .str p s => s.startsWith "spec_" || hasSpec p | .num p _ => hasSpec p | .anonymous => false
    let rec beforeAt : Name → Name
      | .str p "_at_" => p | .str p _ | .num p _ => beforeAt p | .anonymous => .anonymous
    let w := ow nm
    let callerHasLean : Bool := (e.getModuleIdxFor? w).any fun mi =>
      (e.header.moduleData[mi.toNat]?).any fun md =>
        md.imports.any fun imp => !imp.isMeta && imp.module.getRoot == `Lean
    let isPureLean (um : Name) : Bool := let s := um.toString
      #[`Lean.Message, `Lean.Syntax, `Lean.Expr, `Lean.Level, `Lean.Exception, `Lean.Data.Options,
        `Lean.Data.Format, `Lean.Data.KVMap, `Lean.Data.Position].contains um ||
      s.startsWith "Lean.Data.Name" || s.startsWith "Lean.Data.Persistent"
    let badCallee (wV : Name) : Bool :=
      let um? := (e.getModuleIdxFor? wV).bind (e.header.moduleNames[·.toNat]?)
      let isStd := um?.any fun um => #[`Init, `Std].contains um.getRoot
      wV == .anonymous || extraBad wV ||
      um?.any (fun um => #[`Lean, `Lake].contains um.getRoot && !(callerHasLean && isPureLean um))
      || ((ce.find? wV).any (·.isUnsafe) && !isGenCtorIdxImplTargetE e ce wV && (!isStd ||
        #[`unsafeCast, `unsafeIO, `unsafeBaseIO, `unsafeEIO, `unsafeST, `ptrAddrUnsafe].contains
          wV))
    let isMetaAuxCand (u : Name) : Bool := (ce.find? (stripIrNmE u)).isNone &&
      (isClosed u || ((afterAtE u).isSome && hasSpec u && !isMarkedMeta e (beforeAt u)))
    let isPureSafeAux (root : Name) (reqZero : Bool) : Bool := Id.run do
      let mut (stk, vis, steps) : Array (Name × Bool) × HashSet Name × Nat :=
        (#[(root, reqZero)], {}, 0)
      while !stk.isEmpty do
        if steps >= 512 then return false else steps := steps + 1
        let (cur, zArg) := stk.back!; stk := stk.pop
        if vis.contains cur then continue else vis := vis.insert cur
        let some (.fdecl _ xs _ bdC _) := findIR cur | return false
        if zArg && !xs.isEmpty then return false
        for v in irCallNamesE bdC do
          let wV := ow v
          if isMarkedMeta e v || badCallee wV then return false
          if isMarkedMeta e wV then
            if !isMetaAuxCand v then return false
            else if !vis.contains v then stk := stk.push (v, isClosed v)
      return true
    if w == .anonymous || isMarkedMeta e nm || isMarkedMeta e w then false
    else (irCallNamesE bd).any fun u =>
      if isMarkedMeta e u then true
      else if isMarkedMeta e (ow u) then
        if isMetaAuxCand u then !isPureSafeAux u (isClosed u) else true
      else false
  | _ => false
private def isBenignMetaExtE (en : Name) : Bool :=
  let (u, s) := (privateToUserName en, (privateToUserName en).toString)
  let hP (p : String) (xs : Array String) :=
    s.startsWith p && xs.contains (s.drop p.length).toString
  #[`reducibilityCore, `reducibilityExtra, `recExt, `specMap, `internalSpecMap].contains u ||
  hP "Lean." #["protectedExt", "aliasExtension", "classExtension", "declRangeExt", "docStringExt",
    "versoDocStringExt", "inheritDocStringExt", "moduleDocExt", "versoModuleDocExt",
    "noncomputableExt", "auxRecExt", "noConfusionExt", "projectionFnInfoExt",
    "auxParentProjInfoExt", "sparseCasesOnExt", "structureExt", "namespacesExt", "metaExt",
    "declMetaExt", "modPkgExt", "privateConstKindsExt", "indirectModUseExt", "extraModUses",
    "isExtraRevModUseExt", "matchPatternAttr", "ppNoDotAttr", "ppUsingAnonymousConstructorAttr",
    "defeqAttr", "backwardDefeqAttr", "neverExtractAttr", "IR.declMapExt", "IR.sorryDepExt",
    "IR.UnboxResult.unboxAttr", "Compiler.inlineAttrs", "Compiler.specializeAttr",
    "Compiler.nospecializeAttr", "Compiler.weakSpecializeAttr"] ||
  hP "Lean.Compiler.LCNF." #["baseExt", "monoExt", "monoTypeExt", "impureSigExt", "impureTypeExt",
    "ctorLayoutExt", "trivialStructureInfoExt", "impureTrivialStructureInfoExt", "specExtension",
    "Specialize.specCacheExt", "postponedCompileDeclsExt", "taggedReturnAttr",
    "UnreachableBranches.functionSummariesExt"] ||
  hP "Lean.Meta." #["sparseCasesOnInfoExt", "Match.Extension.extension", "coeExt", "coeDeclAttr",
    "congrExtension", "congrKindsExt", "defaultInstanceExtension", "eqnOptionsExt",
    "Ext.extExtension", "funIndInfoExt", "matcherLikeExt", "Monotonicity.monotoneExt",
    "Rfl.reflExt", "Symm.symmExt", "structuralRecArgPosExt", "unificationHintExtension",
    "customEliminatorExt", "completionBlackListExt", "MethodSpecs.methodSpecsAttr"] ||
  #["Lean.Meta.simpExtension", "Lean.Meta.sevalSimpExtension", "Lean.Meta.instanceExtension",
    "Lean.Meta.MethodSpecs.methodSpecsSimpExtension", "Lean.Meta.Grind.", "Lean.Meta.NormCast.",
    "Lean.Meta.Tactic.BVDecide.", "Lean.bool_to_prop", "Std.Internal.treeTacExt"].any
    (s.startsWith ·)
def isDangerCompModE (eP : Environment) (m : Name)
    (getModIR : Nat → Array IR.Decl := fun _ => #[]) : Bool := Id.run do
  let isComp (x : Name) : Bool :=
    #[`Lean, `Lean.Environment, `Lean.CoreM, `Lean.Compiler, `Lean.IR, `Lean.Elab, `Lean.Meta,
      `Lean.AuxRecursor, `Lean.ProjFns, `Lean.EnvExtension, `Lean.AddDecl, `Lean.LoadDynlib,
      `Lean.Dynlib, `Lake].contains x ||
    #["Lean.Compiler.", "Lean.IR.", "Lean.Environment.", "Lean.Elab.", "Lean.Meta.", "Lake.",
      "Lean.LoadDynlib."].any (x.toString.startsWith ·)
  let pubReachOf (ci : ModuleIdx) : HashSet Name := Id.run do
    let mut (res, q) : HashSet Name × Array Name := ({}, #[])
    if let some md := eP.header.moduleData[ci.toNat]? then
      for d in md.imports do if d.isExported && !res.contains d.module then q := q.push d.module
    while !q.isEmpty do
      let u := q.back!; q := q.pop
      if res.contains u then continue
      res := res.insert u; if #[`Init, `Std].contains u.getRoot then continue
      if let some ui := eP.getModuleIdx? u then
        if let some umd := eP.header.moduleData[ui.toNat]? then
          for d in umd.imports do
            if (d.isExported || !umd.isModule) && !res.contains d.module then q := q.push d.module
    return res
  let pubMetaLeaksPriv (ci : ModuleIdx) (md : ModuleData) : Bool := Id.run do
    if !(regularInitAttr.ext.getModuleEntries eP ci.toNat).isEmpty ||
       !(regularInitAttr.ext.getModuleIREntries eP ci.toNat).isEmpty ||
       !(builtinInitAttr.ext.getModuleEntries eP ci.toNat).isEmpty ||
       !(builtinInitAttr.ext.getModuleIREntries eP ci.toNat).isEmpty then return true
    let pubR := pubReachOf ci
    let isAllowM (um : Name) : Bool := #[`Init, `Std].contains um.getRoot || pubR.contains um
    let (stripIr, irOwn) := (stripIrNmE, irOwnCE eP.checked.get)
    let afterAt (n : Name) (_ : List (Sum String Nat)) := afterAtE n
    let checkNm (u : Name) (vis0 : HashSet Name) : Option Name × Bool :=
      if eP.getModuleIdxFor? u == some ci then (if !vis0.contains u then some u else none, false)
      else match eP.getModuleIdxFor? u |>.bind (eP.header.moduleNames[·.toNat]?) with
        | some um => (none, !isAllowM um || (!#[`Init, `Std, `Lean].contains um.getRoot &&
            isPrivateName u))
        | none => (none, true)
    let (ce, modIR) := (eP.checked.get, getModIR ci.toNat)
    let mut (ciIrMap, ciByOwn) : HashMap Name IR.Decl × HashMap Name (Array Name) := ({}, {})
    let owOf (n : Name) :=
      let u := stripIr n; if (ce.find? u).isSome then u else irOwn ((afterAt n []).getD n)
    for d in modIR do
      ciIrMap := ciIrMap.insert d.name d
      for k in #[irOwn ((afterAt d.name []).getD d.name), irOwn (stripIr d.name)] do
        if eP.getModuleIdxFor? k == some ci then
          ciByOwn := ciByOwn.insert k ((ciByOwn[k]?.getD #[]).push d.name)
    let findIR (x : Name) := ciIrMap[x]? <|> IR.findEnvDecl eP x
    let isForPriv (wV : Name) : Bool := eP.getModuleIdxFor? wV != some ci &&
      ((eP.getModuleIdxFor? wV).bind (eP.header.moduleNames[·.toNat]?)).elim true fun um =>
        !isAllowM um || (!#[`Init, `Std].contains um.getRoot && isPrivateName wV)
    for d in modIR do
      if irCallsMetaE eP ce d findIR isForPriv then return true
      if let .fdecl nm _ _ bd _ := d then
        if !isMarkedMeta eP nm && !isMarkedMeta eP (owOf nm) then for u in irCallNamesE bd do
          let wU := owOf u
          let um? := (eP.getModuleIdxFor? wU).bind (eP.header.moduleNames[·.toNat]?)
          let isStdU := um?.any fun um => #[`Init, `Std].contains um.getRoot
          if (ce.find? wU).any (·.isUnsafe) && !isGenCtorIdxImplTargetE eP ce wU && (!isStdU ||
              #[`unsafeCast, `unsafeIO, `unsafeBaseIO, `unsafeEIO, `unsafeST,
                `ptrAddrUnsafe].contains wU) then return true
          if eP.getModuleIdxFor? wU != some ci && um?.elim true (fun um =>
              !isAllowM um || #[`Lean, `Lake].contains um.getRoot ||
              (!isStdU && isPrivateName wU)) then return true
    if md.entries.any fun (en, es) => !es.isEmpty && !isBenignMetaExtE en then return true
    let mut (stk, vis) : Array Name × HashSet Name := (#[], {})
    for c in md.constNames do if isMarkedMeta eP c then stk := stk.push c
    if stk.isEmpty then return false
    let mut (irStk, irVis) : Array Name × HashSet Name := (#[], {})
    while !stk.isEmpty || !irStk.isEmpty do
      if !stk.isEmpty then
        let x := stk.back!; stk := stk.pop; if vis.contains x then continue else vis := vis.insert x
        if (Compiler.getImplementedBy? eP x).isSome || isExtern eP x then return true
        let some cinfo := eP.checked.get.find? x | return true
        if cinfo.isUnsafe || cinfo.isAxiom then return true
        match cinfo with
        | .opaqueInfo _ => return true
        | .inductInfo iv => for ct in iv.ctors do if !vis.contains ct then stk := stk.push ct
        | _ => pure ()
        let checkExpr (e : Expr) : Array Name × Bool := e.foldConsts (#[], false) fun u (acc, b0) =>
          if b0 then (acc, true) else let (n?, b) := checkNm u vis
            (n?.elim acc acc.push, b)
        let (s1, b1) := checkExpr cinfo.type; if b1 then return true else stk := stk ++ s1
        if let some v := cinfo.value? true then
          let (s2, b2) := checkExpr v; if b2 then return true else stk := stk ++ s2
        for irN in #[x, x.str "_redArg", x.str "_boxed", (x.str "_redArg").str "_boxed"] ++
            ciByOwn[x]?.getD #[] do
          if !irVis.contains irN && (ciIrMap.contains irN || (IR.findEnvDecl eP irN).isSome) then
            irStk := irStk.push irN
      else
        let irN := irStk.back!; irStk := irStk.pop; if irVis.contains irN then continue
        irVis := irVis.insert irN; let inCi := ciIrMap.contains irN
        let some d := ciIrMap[irN]? <|> IR.findEnvDecl eP irN | return true
        let (uB, at?) := (stripIr irN, afterAt irN [])
        let hasK := (eP.checked.get.find? uB).isSome
        match d with
        | .extern .. =>
          if inCi || !hasK || eP.getModuleIdxFor? uB == some ci || (checkNm uB vis).2 then
            return true
        | .fdecl _ _ _ bd _ =>
          if let some atN := at? then
            let owA := irOwn atN
            if eP.getModuleIdxFor? owA == some ci then if !vis.contains owA then stk := stk.push owA
            else if (checkNm owA vis).2 then return true
          if hasK then
            if eP.getModuleIdxFor? uB != some ci then
              if (checkNm uB vis).2 then return true
              if !inCi && at?.isNone then continue
            else if !vis.contains uB then stk := stk.push uB
          else
            let ow := irOwn (at?.getD irN)
            if let some ui := eP.getModuleIdxFor? ow then
              if ui != ci && (eP.header.moduleNames[ui.toNat]?.map fun um => !isAllowM um ||
                  (!#[`Init, `Std, `Lean].contains um.getRoot && isPrivateName ow)).getD true then
                return true
          for u in irCallNamesE bd do
            let cuB := stripIr u; let inCiU := ciIrMap.contains u
            let hasAtU := (afterAt u []).isSome
            if (eP.checked.get.find? cuB).isSome then
              let (n?, b) := checkNm cuB vis
              if b then return true
              if let some n := n? then stk := stk.push n
              if (inCiU || hasAtU || eP.getModuleIdxFor? cuB == some ci) && !irVis.contains u then
                irStk := irStk.push u
            else if !irVis.contains u then irStk := irStk.push u
    return false
  let initImps : Array Import := if m == eP.header.mainModule then eP.header.imports
    else (eP.getModuleIdx? m).bind (eP.header.moduleData[·.toNat]?) |>.elim #[] (·.imports)
  let mut (stk, seen) : Array (Name × Bool × Bool) × HashSet (Name × Bool × Bool) := (#[], {})
  for imp in initImps do
    if isComp imp.module then return true
    stk := stk.push (imp.module, imp.isMeta, imp.importAll)
  while !stk.isEmpty do
    let (cur, inMeta, allF) := stk.back!; stk := stk.pop
    if seen.contains (cur, inMeta, allF) then continue
    seen := seen.insert (cur, inMeta, allF); if isComp cur then return true
    if #[`Init, `Std].contains cur.getRoot then continue
    if #[`Lean, `Lake].contains cur.getRoot then
      let some ci := eP.getModuleIdx? cur | return true
      let some md := eP.header.moduleData[ci.toNat]? | return true
      for d in md.imports do
        let nxt := (d.module, inMeta || d.isMeta, allF || d.importAll)
        if !seen.contains nxt then stk := stk.push nxt
    else if let some ci := eP.getModuleIdx? cur then
      if let some md := eP.header.moduleData[ci.toNat]? then
        let hasPubMeta := !inMeta && !allF && md.isModule && md.imports.any (!·.isExported) &&
          pubMetaLeaksPriv ci md
        for d in md.imports do if inMeta || allF || !md.isModule || d.isExported || hasPubMeta then
          let nxt := (d.module, inMeta || d.isMeta, d.importAll)
          if !seen.contains nxt then stk := stk.push nxt
  return false
private def peelAllLamsE : Expr → Nat × Expr
  | .lam _ _ b _ => let (k, r) := peelAllLamsE b; (k + 1, r) | e => (0, e)
private def peelForallsE : Nat → Expr → Option (Array Expr × Expr)
  | 0, e => some (#[], e)
  | k + 1, .forallE _ d b _ => (peelForallsE k b).map fun (ds, r) => (#[d] ++ ds, r) | _, _ => none
private def isEqHEqE (e : Expr) : Bool := let (fn, n) := (e.getAppFn, e.getAppNumArgs)
  (fn.isConstOf ``Eq && n == 3) || (fn.isConstOf ``HEq && n == 4)
private def eqExactBvarsE (e : Expr) (lhsB rhsB : Nat) : Bool :=
  let (f, a) := (e.getAppFn, e.getAppArgs)
  (f.isConstOf ``Eq && a.size == 3 && a[1]! == .bvar lhsB && a[2]! == .bvar rhsB) ||
  (f.isConstOf ``HEq && a.size == 4 && a[1]! == .bvar lhsB && a[3]! == .bvar rhsB)
private def isReflArgE (e : Expr) : Bool :=
  let fn := e.getAppFn; fn.isConstOf ``Eq.refl || fn.isConstOf ``HEq.refl
private def isGenCtorIdxE (e : Environment) (ce : Kernel.Environment) (p : Name)
    (iv : InductiveVal) (us : List Level) : Bool := match ce.find? (p.str "ctorIdx") with
  | some (.defnInfo ci) =>
    ci.safety == .safe && !isExtern e (p.str "ctorIdx") &&
    e.getModuleIdxFor? (p.str "ctorIdx") == e.getModuleIdxFor? p &&
    ci.levelParams.length == iv.levelParams.length &&
    let ar := iv.numParams + iv.numIndices + 1
    (peelLamsE ar (ci.value.instantiateLevelParams ci.levelParams us)).any fun cB =>
      let as := cB.getAppArgs
      cB.getAppFn == .const (mkCasesOnName p) (Level.one :: us) &&
      as.size == ar + 1 + iv.numCtors && as[ar]! == .bvar 0 &&
      (List.range iv.numCtors).all fun i => match iv.ctors[i]?.bind ce.find? with
        | some (.ctorInfo cv) => peelLamsE cv.numFields as[ar + 1 + i]! == some (.lit (.natVal i))
        | _ => false
  | _ => false
private def chkNoConfKArrowE (kArrow : Expr) (pIdx nf1 nf2 gap : Nat) : Option Nat := Id.run do
  let .forallE _ kTy (.bvar pRet) _ := kArrow | return none
  if pRet != pIdx + 1 then return none
  let mut (cur, cnt) := (kTy, 0)
  while true do match cur with
    | .forallE _ eqD b _ =>
      let (fn, as) := (eqD.getAppFn, eqD.getAppArgs)
      let (l?, r?) := if fn.isConstOf ``Eq && as.size == 3 then (some as[1]!, some as[2]!)
        else if fn.isConstOf ``HEq && as.size == 4 then (some as[1]!, some as[3]!) else (none, none)
      let (some (.bvar lb), some (.bvar rb)) := (l?, r?) | return none
      if !(lb >= nf2 + gap + cnt && lb < nf2 + gap + nf1 + cnt && rb >= cnt && rb < nf2 + cnt)
          then return none
      cur := b; cnt := cnt + 1
    | .bvar pr => return if pr == pIdx + cnt && cnt <= nf1 then some cnt else none
    | _ => return none
  return none
private def chkNoConfTypeE (e : Environment) (ce : Kernel.Environment) (p : Name)
    (iv : InductiveVal) (lp : List Name) (lv : Level) (us : List Level) (isEnum : Bool) :
    Option (Array Expr × Array Nat) := Id.run do
  let ntNm := p.str "noConfusionType"
  let some (.defnInfo ntv) := ce.find? ntNm | return none
  if ntv.safety != .safe || isExtern e ntNm || (Compiler.getImplementedBy? e ntNm).isSome ||
     e.getModuleIdxFor? ntNm != e.getModuleIdxFor? p ||
     ntv.levelParams.length != lp.length then return none
  let ntvTy := ntv.type.instantiateLevelParams ntv.levelParams (lv :: us)
  let ntvVal := ntv.value.instantiateLevelParams ntv.levelParams (lv :: us)
  if isEnum then
    let indTy := mkConst p us
    let some (nds, nr) := peelForallsE 3 ntvTy | return none
    let some nb := peelLamsE 3 ntvVal | return none
    if nds[0]! != .sort lv || nds[1]! != indTy || nds[2]! != indTy || nr != .sort lv then
      return none
    let bOk := if iv.numCtors == 1 then nb matches .forallE _ (.bvar 2) (.bvar 3) _
      else let as := nb.getAppArgs; match nb.getAppFn with
        | .const fn [_, lv'] => fn == ``noConfusionTypeEnum && lv' == lv && as.size == 5 &&
          as[0]! == indTy && as[1]! == .const (p.str "ctorIdx") us && as[2]! == .bvar 2 &&
          as[3]! == .bvar 1 && as[4]! == .bvar 0 && isGenCtorIdxE e ce p iv us | _ => false
    return if bOk then some (nds, Array.replicate iv.numCtors 0) else none
  let (k, base) := (iv.numParams + iv.numIndices + 1, iv.numParams + 1 + iv.numIndices + 1)
  let some (nds, nr) := peelForallsE (1 + 2 * k) ntvTy | return none
  let some nb := peelLamsE (1 + 2 * k) ntvVal | return none
  if nds[0]! != .sort lv || nr != .sort lv || nds[k]!.getAppFn != .const p us ||
     nds[2 * k]!.getAppFn != .const p us then return none
  let nAs := nb.getAppArgs
  if nb.getAppFn != .const (mkCasesOnName p) (lv.succ :: us) ||
     nAs.size != base + iv.numCtors || nAs[base - 1]! != .bvar k then return none
  let mut cnts : Array Nat := #[]
  for i in [:iv.numCtors] do
    let some (.ctorInfo ci1) := ce.find? iv.ctors[i]! | return none
    let (nf1, pB) := (ci1.numFields, 2 * k + ci1.numFields)
    let some alt1 := peelLamsE nf1 nAs[base + i]! | return none
    if alt1.getAppFn == .const (mkCasesOnName p) (lv.succ :: us) then
      let a1As := alt1.getAppArgs
      if a1As.size != base + iv.numCtors || a1As[base - 1]! != .bvar nf1 then return none
      let mut myCnt : Option Nat := none
      for j in [:iv.numCtors] do
        let some (.ctorInfo ci2) := ce.find? iv.ctors[j]! | return none
        let (nf2, pB2) := (ci2.numFields, pB + ci2.numFields)
        let some alt2 := peelLamsE nf2 a1As[base + j]! | return none
        if i != j then if alt2 != .bvar pB2 then return none
        else myCnt := chkNoConfKArrowE alt2 pB2 nf1 nf2 0; if myCnt.isNone then return none
      let some m := myCnt | return none
      cnts := cnts.push m
    else if alt1.getAppFn.isConstOf ``dite && alt1.getAppNumArgs == 5 then
      let (dAs, eqAs) := (alt1.getAppArgs, alt1.getAppArgs[1]!.getAppArgs)
      if dAs[0]! != .sort lv || !isGenCtorIdxE e ce p iv us || !dAs[1]!.getAppFn.isConstOf ``Eq ||
         eqAs.size != 3 || eqAs[1]!.getAppFn != .const (p.str "ctorIdx") us ||
         eqAs[1]!.getAppArgs.back? != some (.bvar nf1) || eqAs[2]! != .lit (.natVal i) then
        return none
      let .lam _ _ (.bvar eP) _ := dAs[4]! | return none
      if eP != pB + 1 then return none
      let .lam _ _ tBd _ := dAs[3]! | return none
      let (tAs, elimNm) := (tBd.getAppArgs, iv.ctors[i]!.str "elim")
      if tBd.getAppFn != .const elimNm (lv.succ :: us) ||
         tAs.size != iv.numParams + 1 + iv.numIndices + 3 || tAs[tAs.size - 3]! != .bvar (nf1 + 1)
         || tAs[tAs.size - 2]! != .bvar 0 then return none
      let some alt2 := peelLamsE nf1 tAs.back! | return none
      let some m := chkNoConfKArrowE alt2 (pB + 1 + nf1) nf1 nf1 1 | return none
      cnts := cnts.push m
    else return none
  return some (nds, cnts)
private def isUnwrapEqBvarE (e : Expr) (target : Nat) : Bool := e == .bvar target ||
  ((e.getAppFn.isConstOf ``eq_of_heq || e.getAppFn.isConstOf ``heq_of_eq) &&
    e.getAppArgs.back? == some (.bvar target))
partial def isGenuineNoConfE (e : Environment) (ce : Kernel.Environment) (n : Name)
    (info : NoConfusionInfo) : Bool := Id.run do
  let some (.defnInfo v) := ce.find? n | return false
  if v.safety != .safe || isExtern e n || (Compiler.getImplementedBy? e n).isSome then return false
  let .str p "noConfusion" := n | return false
  let nMod := e.getModuleIdxFor? n; if e.getModuleIdxFor? p != nMod then return false
  match info with
  | .regular arity lhsPos rhsPos =>
    let some (.inductInfo iv) := ce.find? p | return false
    if iv.isUnsafe then return false
    let k := iv.numParams + iv.numIndices + 1
    let enumOk : Bool := Id.run do
      if !(arity == 4 && lhsPos == 1 && rhsPos == 2 && iv.numParams == 0 && iv.numIndices == 0 &&
          iv.ctors.all fun c => match ce.find? c with
            | some (.ctorInfo cv) => cv.numFields == 0 | _ => false) then return false
      if v.levelParams.length != iv.levelParams.length + 1 then return false
      let lv :: us := v.levelParams.map Level.param | return false
      if (chkNoConfTypeE e ce p iv v.levelParams lv us true).isNone then return false
      let some (ds, r) := peelForallsE 4 v.type | return false
      let some body := peelLamsE 4 v.value | return false
      let indTy := mkConst p us
      let tyOk := ds[0]! == .sort lv && ds[1]! == indTy && ds[2]! == indTy &&
        eqExactBvarsE ds[3]! 1 0 && ds[3]!.getAppArgs[0]! == indTy
      let rOk := r == mkApp3 (.const (p.str "noConfusionType") (lv :: us))
        (.bvar 3) (.bvar 2) (.bvar 1)
      let bOk := if iv.numCtors == 1 then body matches .lam _ (.bvar 3) (.bvar 0) _
        else let as := body.getAppArgs; match body.getAppFn with
          | .const fn [_, lv'] => fn == ``noConfusionEnum && lv' == lv && as.size == 6 &&
            as[0]! == indTy && as[1]! == .const (p.str "ctorIdx") us && as[2]! == .bvar 3 &&
            as[3]! == .bvar 2 && as[4]! == .bvar 1 && as[5]! == .bvar 0 | _ => false
      return tyOk && rOk && bOk
    if enumOk then return true
    if arity != 1 + 3 * k || lhsPos != 1 + iv.numParams + iv.numIndices ||
       rhsPos != 1 + 2 * iv.numParams + 2 * iv.numIndices + 1 then return false
    let some (.defnInfo cv) := ce.find? (mkCasesOnName p) | return false
    if v.levelParams.length != cv.levelParams.length then return false
    let lv :: us := v.levelParams.map Level.param | return false
    let some (nds, fieldCnts) := chkNoConfTypeE e ce p iv v.levelParams lv us false | return false
    let some (ds, r) := peelForallsE arity v.type | return false
    let some body := peelLamsE arity v.value | return false
    if ds[0]! != .sort lv then return false
    for t in [1 : 1 + 2 * k] do if ds[t]! != nds[t]! then return false
    for j in [:k] do if !eqExactBvarsE ds[1 + 2 * k + j]! (2 * k - 1) (k - 1) then return false
    let rAs := r.getAppArgs
    let rOk := r.getAppFn == .const (p.str "noConfusionType") (lv :: us) &&
      rAs.size == 1 + 2 * k && (List.range (1 + 2 * k)).all fun t => rAs[t]! == .bvar (3 * k - t)
    let mut (cur, hPos, elimH) : Expr × Array Nat × HashSet Nat :=
      (body, (Array.range k).map (fun j => k - 1 - j), {})
    for _ in [:k] do
      let (nl, c0) := peelAllLamsE cur; if nl > 0 then hPos := hPos.map (· + nl)
      let (fn, as) := (c0.getAppFn, c0.getAppArgs)
      let some hIdx := (if fn.isConstOf ``Eq.ndrec && as.size >= 6 then some 5
        else if fn.isConstOf ``HEq.ndrec && as.size >= 7 then some 6 else none) | return false
      let some j := (Array.range k).find? (fun j =>
        !elimH.contains j && isUnwrapEqBvarE as[hIdx]! hPos[j]!) | return false
      elimH := elimH.insert j
      let (extra, (mNl, mBd)) := (as.extract (hIdx + 1) as.size, peelAllLamsE as[3]!)
      hPos := (Array.range k).map fun j => match extra.findIdx? (isUnwrapEqBvarE · hPos[j]!) with
        | some eIdx => if eIdx < mNl then mNl - 1 - eIdx else hPos[j]! + mNl
        | none => hPos[j]! + mNl
      cur := mBd
    let (_, c1) := peelAllLamsE cur
    let cAs := c1.getAppArgs; let base := iv.numParams + 1 + iv.numIndices + 1
    if c1.getAppFn != .const (mkCasesOnName p) (lv :: us) ||
       cAs.size != base + iv.numCtors then return false
    for idx in [:iv.numCtors] do
      let some (.ctorInfo ctorV) := ce.find? iv.ctors[idx]! | return false
      let some ab := peelLamsE (ctorV.numFields + 1) cAs[base + idx]! | return false
      if ab.getAppFn != .bvar 0 || ab.getAppArgs.size != fieldCnts[idx]! ||
         !ab.getAppArgs.all isReflArgE then return false
    return rOk
  | .perCtor arity numFields =>
    let some (.ctorInfo cv) := ce.find? p | return false
    let some (.inductInfo iv) := ce.find? cv.induct | return false
    if iv.isUnsafe || e.getModuleIdxFor? cv.induct != nMod then return false
    let some rci := ce.find? (mkRecName cv.induct) | return false
    if cv.numFields == 0 || v.levelParams.length != rci.levelParams.length then return false
    let lv :: us := v.levelParams.map Level.param | return false
    let (indK, pPos) := (iv.numParams + iv.numIndices + 1, iv.numParams)
    if !isGenuineNoConfE e ce (cv.induct.str "noConfusion") (.regular (1 + 3 * indK)
        (1 + iv.numParams + iv.numIndices) (1 + 2 * iv.numParams + 2 * iv.numIndices + 1)) then
      return false
    let baseAr := iv.numParams + 1 + 2 * cv.numFields
    if arity < baseAr + 1 || arity > baseAr + iv.numIndices + 1 then return false
    let some (ds, r) := peelForallsE (arity + 1) v.type | return false
    let some body := peelLamsE (arity + 1) v.value | return false
    let pIdxInR := arity - pPos
    if ds[pPos]! != .sort lv || r != .bvar pIdxInR then return false
    for j in [:(arity - baseAr)] do if !isEqHEqE ds[baseAr + j]! then return false
    let mkCtorApp (depth fOff : Nat) : Expr := mkAppN (.const p us)
      ((Array.range iv.numParams).map (fun i => .bvar (depth - 1 - i)) ++
       (Array.range cv.numFields).map (fun i => .bvar (depth - 1 - (fOff + i))))
    let (expC1, expC2, leq) := (mkCtorApp (arity - 1) (iv.numParams + 1),
      mkCtorApp (arity - 1) (iv.numParams + 1 + cv.numFields), ds[arity - 1]!)
    if !((leq.getAppFn.isConstOf ``Eq && leq.getAppNumArgs == 3 && leq.getAppArgs[1]! == expC1 &&
          leq.getAppArgs[2]! == expC2) || (leq.getAppFn.isConstOf ``HEq && leq.getAppNumArgs == 4
          && leq.getAppArgs[1]! == expC1 && leq.getAppArgs[3]! == expC2)) then return false
    let some (kDs, kR) := peelForallsE numFields ds[arity]! | return false
    if !kDs.all isEqHEqE || kR != .bvar (pIdxInR - 1 + numFields) then return false
    match body with
    | .app (.app (.const ``id [lv']) (.bvar pB)) inner =>
      let iAs := inner.getAppArgs
      return lv' == lv && pB == pIdxInR &&
        inner.getAppFn == .const (cv.induct.str "noConfusion") (lv :: us) &&
        iAs.size == 1 + 3 * indK + 1 && iAs[0]! == .bvar pIdxInR &&
        iAs[1 + iv.numParams + iv.numIndices]! == mkCtorApp (arity + 1) (iv.numParams + 1) &&
        iAs[1 + indK + iv.numParams + iv.numIndices]! ==
          mkCtorApp (arity + 1) (iv.numParams + 1 + cv.numFields) &&
        isUnwrapEqBvarE iAs[1 + 2 * indK + iv.numParams + iv.numIndices]! 1 && iAs.back! == .bvar 0
    | _ => return false
def isGenuineProjFnE (e : Environment) (ce : Kernel.Environment) (n : Name)
    (info : ProjectionFunctionInfo) : Bool := Id.run do
  let (lp, val) ← match ce.find? n with
    | some (.defnInfo dv) =>
      if dv.safety != .safe || isExtern e n || (Compiler.getImplementedBy? e n).isSome then
        return false
      (dv.levelParams, dv.value)
    | some (.thmInfo tv) => (tv.levelParams, tv.value) | _ => return false
  let some (.ctorInfo cv) := ce.find? info.ctorName | return false
  let some (.inductInfo iv) := ce.find? cv.induct | return false
  if iv.isUnsafe || iv.numCtors != 1 || iv.numIndices != 0 || cv.numParams != info.numParams ||
     info.i >= cv.numFields || e.getModuleIdxFor? n != e.getModuleIdxFor? info.ctorName ||
     lp != iv.levelParams then return false
  let some bd0 := peelLamsE (info.numParams + 1) val | return false
  match bd0.consumeMData with
  | .proj sNm idx (.bvar 0) => return sNm == cv.induct && idx == info.i
  | bd =>
    let (fn, as) := (bd.getAppFn, bd.getAppArgs)
    if as.size != info.numParams + 3 then return false
    let exp := some (.bvar (cv.numFields - 1 - info.i))
    return (fn.isConstOf (mkCasesOnName cv.induct) && as[info.numParams + 1]! == .bvar 0 &&
        peelLamsE cv.numFields as[info.numParams + 2]! == exp) ||
      (fn.isConstOf (mkRecName cv.induct) && as[info.numParams + 2]! == .bvar 0 &&
        peelLamsE cv.numFields as[info.numParams + 1]! == exp)
def isBannedCompExtCSymE (m : Name) (pkg? : Option String) (allowInitExt : Bool)
    (sym : String) : Bool :=
  if pkg? == some "LeanQbe" && #[`LeanQbe.T.Native.Std3GuardElab, `LeanQbe.T.Native.Std3GuardC,
      `LeanQbe.T.Native.Std3GuardCEmit, `LeanQbe.T.Native.Std3GuardCInit].contains m then false
  else
    let snapOk := pkg? == some "LeanQbe" && #[`LeanQbe.T.Examples.Quartz.Elab.PackageElab,
      `LeanQbe.T.Examples.Quartz.Elab.StructElab, `LeanQbe.T.Frontend.C0.BlobElab,
      `LeanQbe.T.Frontend.C0.ConstTableElab].contains m
    if sym.startsWith "l_Lean_Compiler_LCNF_baseExt" ||
        sym.startsWith "l_Lean_Compiler_LCNF_monoExt" then !snapOk
    else if pkg? == some "LeanQbe" && m == `LeanQbe.T.AsmV2.ImageCheckElabCore &&
        sym.startsWith "l_Lean_setDeclMeta" then false
    else if pkg? == some "LeanQbe" && m == `LeanQbe.T.LeanLCNF.Splice &&
        (sym.startsWith "l_Lean_markMeta" || sym.startsWith "l_Lean_setDeclMeta") then false
    else if pkg? == some "tier1" && m == `Bao1xNetlist.JitCecCore &&
        #["l_Lean_IR_declMapExt", "l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt",
          "l_Lean_Compiler_LCNF_impureExt", "l_Lean_Compiler_LCNF_impureSigExt",
          "l_Lean_Compiler_LCNF_closedTermCacheExt", "l_Lean_metaExt",
          "l_Lean_declMetaExt", "l_Lean_searchPathRef", "l_Lean_initSearchPath"].any
          (sym.startsWith ·) then false
    else if pkg? == some "LeanQbe" && ((m == `LeanQbe.T.Native.QbePhoasJitBridgeElab &&
        #["l_Lean_searchPathRef", "l_Lean_initSearchPath",
          "l___private_Lean_Util_Path_0__Lean_initSearchPathInternal"].any (sym.startsWith ·)) ||
        (m == `Kraken.ForLean && #["l_Lean_enableInitializersExecution", "l_Lean_initSearchPath",
          "l___private_Lean_Util_Path_0__Lean_initSearchPathInternal"].any (sym.startsWith ·)))
        then false
    else if !allowInitExt && #["PersistentEnvExtension_modifyState",
        "PersistentEnvExtension_addEntry", "SimplePersistentEnvExtension_addEntry",
        "SimplePersistentEnvExtension_setState", "SimplePersistentEnvExtension_modifyState",
        "ScopedEnvExtension_modifyState", "ScopedEnvExtension_setState",
        "EnvExtension_modifyState", "Elab_registerDerivingHandler", "registerBuiltinAttribute",
        "KeyedDeclsAttribute_addBuiltin", "Meta_Simp_registerSimprocAttr",
        "registerParametricAttribute", "registerEnumAttributes", "registerTagAttribute"].any
        (fun s => sym.startsWith ("l_Lean_" ++ s)) then true
    else if !(allowInitExt || isScopedAddOkE m pkg?) &&
        sym.startsWith "l_Lean_ScopedEnvExtension_add" then true
    else if (allowInitExt || (pkg? == some "LeanQbe" && (m == `Kraken.SyntaxAffixed ||
        (m.toString.startsWith "LeanQbe.T." && #["Native.Qbe3WpElab", "Native.ExecConfigElab",
          "Logic.TailrecLoopTactics", "Logic.FrameCalc.WnfTacticsCore",
          "Examples.Quartz.Elab.PackageElab", "Examples.Quartz.Elab.StructElab",
          "Examples.Cpc.Rare.DecodeK", "Frontend.C0.Cpp.CoreElab", "Frontend.C0.BlobElab",
          "Frontend.C0.ConstTableElab"].contains (m.toString.drop 10).toString)))) &&
        sym.startsWith "l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore" then
      false
    else if sym.startsWith "l_Lean_Meta_evalExprCore" || sym.startsWith "l_Lean_compileDecls" ||
        (!isEvExpOkE m pkg? && sym.startsWith "l_Lean_Meta_evalExpr") ||
        (!(pkg? == some "LeanQbe" &&
            m == `LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoTactics) &&
          sym.startsWith "l_Lean_addAndCompile") ||
        (!isCompDeclOkE m pkg? && sym.startsWith "l_Lean_compileDecl") then true
    else
      let hasL (xs : Array String) := xs.any fun s => sym.startsWith ("l_Lean_" ++ s)
      let hasLC (xs : Array String) := xs.any fun s => sym.startsWith ("l_Lean_Compiler_LCNF_" ++ s)
      let hasP (xs : Array String) := xs.any fun s => sym.startsWith ("l___private_Lean_" ++ s)
      let wS (xs : List String) := (String.intercalate " " xs).splitOn " " |>.toArray
      let hLs p (xs : List String) := hasL ((wS xs).map (p ++ ·))
      hasLC (wS ["saveImpureDeclCore saveImpureDecl saveMonoDeclCore saveBaseDeclCore saveImpure",
        "recordFinalImpureDecl Decl_saveBase Decl_saveMono Decl_saveImpure Decl_save",
        "UnreachableBranches_addFunctionSummary UnreachableBranches_functionSummariesExt impureExt",
        "impureSigExt closedTermCacheExt declOrderExt postponedCompileDeclsExt passManagerExt",
        "Simp_ConstantFold_folderExt addSimpleGroundDecl simpleGroundDeclExt",
        "baseTransparentDeclsExt monoTransparentDeclsExt impureTransparentDeclsExt",
        "setDeclTransparent ctorLayoutExt trivialStructureInfoExt impureTrivialStructureInfoExt",
        "monoTypeExt impureTypeExt builtinPassManager Pass_run PassInstaller_run addPass",
        "Simp_ConstantFold_registerFolder resumeCompilation Pass_saveBase Pass_saveMono",
        "Pass_saveImpure Pass_init CompilerM_run PassManager_run main saveSpecEntries",
        "Specialize_cacheSpec getPassManager PassManager Specialize_specCacheExt"]) ||
      hasL (wS ["Compiler_compile IR_compile IR_addDecls IR_addDecl IR_declMapExt IR_toIR",
        "markAuxRecursor auxRecExt markNoConfusion noConfusionExt markSparseCasesOn",
        "sparseCasesOnExt Meta_sparseCasesOnInfoExt setExtern Compiler_setImplementedBy",
        "Compiler_CSimp_add Compiler_CSimp_ext markMeta setDeclMeta metaExt declMetaExt",
        "EnvExtension_modifyStateCore evalConst EnvExtension_setState persistentEnvExtensionsRef",
        "Environment_evalConst Elab_Term_evalTerm Elab_derivingHandlersRef attributeMapRef",
        "Meta_automationAttrsRef attributeImplBuilderTableRef Meta_getEqnsFnsRef",
        "Meta_getUnfoldEqnFnsRef PersistentEnvExtension_setState addProjectionFnInfo",
        "projectionFnInfoExt registerAutomationAttr registerAttributeImplBuilder",
        "Meta_registerGetEqnsFn Meta_registerGetUnfoldEqnFn Elab_runFrontend Elab_process",
        "Elab_IO_processCommands Elab_Frontend_processCommands EnvExtension_envExtensionsRef",
        "Elab_DocString_Builtin_Postponed_addBuiltinHandler scopedEnvExtensionsRef ppFnsRef",
        "registerReservedNameAction reservedNameActionsRef Meta_simpExtensionMapRef",
        "Meta_Sym_Simp_symSimpExtensionMapRef labelExtensionMapRef searchPathRef withImporting",
        "registerInitAttr interpretedModInits registerReservedNamePredicate",
        "CollectAxioms_resolvedRef loadPlugin Meta_Sym_registerSymExtension",
        "Elab_Tactic_VCGen_builtinRIntroEntries loadDynlib Dynlib_",
        "PrettyPrinter_Formatter_registerAlias PrettyPrinter_Parenthesizer_registerAlias",
        "enableInitializersExecution initSearchPath ParserCompiler_registerParserCompiler",
        "PrettyPrinter_registerParserCompilers registerPersistentEnvExtensionUnsafe",
        "registerScopedEnvExtensionUnsafe CodeAction_builtinCmdCodeActions",
        "CodeAction_insertBuiltin"]) ||
      hLs "Elab_Command_" ["lintersRef moduleLintersRef statefulLintersRef addLinter",
        "addModuleLinter registerStatefulLinter"] || hLs "Meta_Simp_" ["builtinSimprocsRef",
        "simprocExtensionMapRef registerBuiltinSimproc registerBuiltinDSimproc",
        "builtinSimprocDeclsRef builtinSEvalprocsRef addSimprocBuiltinAttr",
        "addSEvalprocBuiltinAttr"] || hLs "Meta_Grind_" ["builtinPropagatorsRef",
        "registerBuiltinUpwardPropagator registerBuiltinDownwardPropagator",
        "registerBuiltinSimpPropagator registerBuiltinPropagator extensionMapRef",
        "registerSolverExtension SolverExtension_setMethods"] || hLs "Meta_Tactic_Cbv_"
        ["registerBuiltinCbvSimproc builtinCbvSimprocDeclsRef builtinCbvSimprocsRef",
        "addCbvSimprocBuiltinAttr"] || hLs "Doc_" ["DeferredCheck_addBuiltinHandler",
        "DeferredCheck_builtinHandlers DeferredCheck_handlerExt builtinDoc builtinCode",
        "addBuiltin builtinInlineMdRenderers builtinBlockMdRenderers"] || hLs "Linter_"
        ["checkDeprecatedAtRef MissingDocs_addBuiltinHandler MissingDocs_builtinHandlersRef",
        "builtinUnusedVariablesIgnoreFnsRef addBuiltinUnusedVariablesIgnoreFn",
        "builtinLinterSetsRef addBuiltinLinterSet"] || hLs "Parser_" ["parserAttributeHooks",
        "registerParserAttributeHook categoryParserFnRef builtinParserCategoriesRef",
        "parserAliasesRef addBuiltin registerAlias"] || hLs "Fmt_" ["builtinFmtProvidersRef",
        "builtinCommentCollectorsRef builtinStickyTermFnsRef addBuiltin"] || hLs "Server_"
        ["requestHandlers statefulRequestHandlers registerLspRequestHandler",
        "registerCompleteStatefulLspRequestHandler registerBuiltinRpcProcedure",
        "registerPartialStatefulLspRequestHandler addBuiltinCodeActionProvider",
        "chainLspRequestHandler"] ||
      hasP (wS ["Environment_0__Lean_EnvExtension_modifyStateCore",
        "Environment_0__Lean_EnvExtension_envExtensionsRef",
        "ReservedNameAction_0__Lean_reservedNameActionsRef",
        "Elab_PreDefinition_Basic_0__Lean_Elab_compileDecl ImportingFlag_0__Lean_importingRef",
        "ImportingFlag_0__Lean_runInitializersRef ResolveName_0__Lean_reservedNamePredsRef",
        "Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_solverExtensionsRef",
        "Meta_Sym_SymM_0__Lean_Meta_Sym_symExtensionsRef",
        "Server_Rpc_RequestHandling_0__Lean_Server_builtinRpcProcedures",
        "Parser_Extension_0__Lean_Parser_addBuiltinParserCategory",
        "Util_Path_0__Lean_initSearchPathInternal Data_Options_0__Lean_metaRestrictedRef",
        "Util_Path_0__Lean_oleanRootCacheRef"]) || (wS ["l_Lean_Environment_addDeclWithoutChecking",
        "l_Lean_addDeclWithoutChecking lean_load_plugin lean_load_dynlib lean_dynlib_load",
        "lean_dynlib_get lean_dynlib_symbol_run_as_init"]).any (sym.startsWith ·)
abbrev CtorLayE := Nat × Nat × Nat × Array (UInt8 × Nat × IR.IRType) × Bool × Option IR.IRType
private def scalarWidthE : IR.IRType → Nat
  | .uint8 => 1 | .uint16 => 2 | .uint32 | .float32 => 4 | .uint64 | .float => 8 | _ => 0
private def builtinTyE : Name → Option (UInt8 × IR.IRType)
  | ``UInt8 | ``Bool => some (2, .uint8) | ``UInt16 => some (2, .uint16)
  | ``UInt32 | ``Char => some (2, .uint32) | ``Float32 => some (2, .float32)
  | ``UInt64 => some (2, .uint64) | ``Float => some (2, .float) | ``USize => some (1, .usize)
  | ``Int => some (0, .object) | _ => none
private def enumIrTyE (n : Nat) : Option IR.IRType :=
  if n == 1 then none else if n < 256 then some .uint8 else if n < 65536 then some .uint16
  else if n < 4294967296 then some .uint32 else none
private def packCtorFldsE (rs : Array (UInt8 × IR.IRType)) :
    Option (Nat × Nat × Nat × Array (UInt8 × Nat × IR.IRType)) := Id.run do
  let mut (raw, nO) : Array (UInt8 × Nat × IR.IRType) × Nat := (#[], 0)
  for (k, it) in rs do
    if k == 0 then raw := raw.push (0, nO, .object); nO := nO + 1
    else raw := raw.push (k, if k == 2 then scalarWidthE it else 0, it)
  if nO > maxCtorNumObjs then return none
  let mut (nU, flds, off) := (nO, raw, 0)
  for i in [:flds.size] do if flds[i]!.1 == 1 then flds := flds.set! i (1, nU, .usize); nU := nU + 1
  for tSz in #[8, 4, 2, 1] do for i in [:flds.size] do if flds[i]!.1 == 2 && raw[i]!.2.1 == tSz then
    flds := flds.set! i (2, off, raw[i]!.2.2); off := off + tSz
  return some (nO, nU - nO, off, flds)
private def hasTrivE (imp : Bool) (nm : Name) : MetaM (Option (Name × Nat × Nat)) := do
  let env ← getEnv; if Compiler.LCNF.isRuntimeBuiltinType nm then return none
  let some (.inductInfo iv) := env.find? nm | return none
  if iv.isUnsafe || iv.isRec then return none
  let [cn] := iv.ctors | return none
  let some (.ctorInfo cv) := env.find? cn | return none
  if (← Compiler.LCNF.toLCNFType cv.type).isErased then return none
  let go := Meta.forallTelescopeReducing cv.type fun xs _ => do
    let mut r? : Option Nat := none
    for i in [:xs.size - cv.numParams] do
      let ty ← Meta.inferType xs[cv.numParams + i]!
      let isV ← if !imp then pure false else
        pure ((← Meta.whnfD ty) matches
          .proj ``Subtype 0 (.app (.const ``ST.Internal.Void.nonemptyType []) _))
      if !(← Meta.isProp ty <||> Meta.isTypeFormerType ty) && !isV then
        if r?.isSome then return none else r? := some i
    return r?.map (cn, iv.numParams, ·)
  if !isPrivateName nm && isPrivateName cn then try withExporting go catch _ => return none else go
private partial def toMonoTyE (d : Nat) (ty : Expr) : MetaM (Option Expr) := do
  if d == 0 then return none
  let (er, an) := (Compiler.LCNF.erasedExpr, Compiler.LCNF.anyExpr)
  match ty.headBeta with
  | .forallE n dom b bi =>
    let some mb ← toMonoTyE (d - 1) (b.instantiate1 an) | return none
    if mb.isErased then return some er else (·.map (.forallE n · mb bi)) <$> toMonoTyE (d - 1) dom
  | .sort _ => return some er | .mdata m b => (·.map (.mdata m)) <$> toMonoTyE (d - 1) b
  | e@(.const ..) | e@(.app ..) => match e.getAppFn, e.getAppArgs with
    | .const ``lcErased _, _ => return some er | .const ``lcAny _, _ => return some an
    | .const nm us, as =>
      if let some (cn, np, fi) ← hasTrivE false nm then
        let ct ← Compiler.LCNF.getOtherDeclBaseType cn []
        let some pt := (Compiler.LCNF.getParamTypes
          (← Meta.instantiateForall ct (as.extract 0 np)))[fi]? | return none
        toMonoTyE (d - 1) pt
      else
        let mut (res, t) := (mkConst nm, ← Compiler.LCNF.getOtherDeclBaseType nm us)
        if t.isErased then return some er
        for a in as do
          let .forallE _ dom b _ := t.headBeta | return none
          let a := a.headBeta
          if dom matches .const ``lcErased _ | .sort _ then
            let some ma ← toMonoTyE (d - 1) a | return none
            res := mkApp res ma
          else res := mkApp res an
          t := b.instantiate1 a
        return some res
    | _, _ => return some an
  | _ => return some an
private partial def ctorLayCoreE (c : Name) : CoreM (Option CtorLayE) := do
  let env ← getEnv
  let some (.ctorInfo cv) := env.find? c | return none
  let some (.inductInfo iv0) := env.find? cv.induct | return none
  Meta.MetaM.run' do
    if ← Meta.isPropFormerType iv0.type then return none
    let monoOf (e : Expr) := do toMonoTyE 1024 (← Compiler.LCNF.toLCNFType e)
    let enumOf (iv : InductiveVal) : MetaM (Option IR.IRType) := do
      for cn in iv.ctors do
        let some (.ctorInfo c1) := env.find? cn | return none
        if ← Meta.forallTelescopeReducing c1.type fun ps _ => ps[c1.numParams:].anyM fun x =>
          return (← monoOf (← Meta.inferType x)).all (!·.isErased) then return none
      return enumIrTyE iv.numCtors
    let rec toImp (d : Nat) (mty : Expr) : MetaM (Option (UInt8 × IR.IRType)) := do
      if d == 0 then return none
      match mty with
      | .forallE .. => return some (0, .object) | .mdata _ b => toImp (d - 1) b
      | e => match e.getAppFn with
        | .const ``lcErased _ | .const ``lcVoid _ => return some (3, .erased)
        | .const nm _ =>
          if let some (cn, np, fi) ← hasTrivE true nm then
            let ct ← Compiler.LCNF.getOtherDeclBaseType cn []
            let some pt := (Compiler.LCNF.getParamTypes
              (← Meta.instantiateForall ct (e.getAppArgs.extract 0 np)))[fi]? | return none
            let some mt ← toMonoTyE (d - 1) pt | return none
            toImp (d - 1) mt
          else if let some r := builtinTyE nm then return some r
          else match env.find? nm with
            | some (.inductInfo iv) => return (← enumOf iv).elim (some (0, .object)) (some ⟨2, ·⟩)
            | _ => return some (0, .object)
        | _ => return some (0, .object)
    let en? ← enumOf iv0
    Meta.forallTelescopeReducing cv.type fun ps _ => do
      if ps.size < cv.numParams + cv.numFields then return none
      let rs0 ← ps[cv.numParams:(cv.numParams + cv.numFields)].toArray.mapM fun x => do
        let some mt ← monoOf (← Meta.inferType x) | return none
        toImp 256 mt
      let some rs := rs0.mapM id | return none
      let some (nO, nU, off, flds) := packCtorFldsE rs | return none
      let isT := (← hasTrivE true cv.induct).isSome && (flds.filter (·.1 != 3)).size == 1
      return some (nO, nU, off, flds, isT, en?)
partial def computeCtorLayoutTyE (ce : Kernel.Environment) (cn : Name) : Option CtorLayE :=
  Id.run do
  let some (.ctorInfo cv) := ce.find? cn | return none
  let some (.inductInfo iv0) := ce.find? cv.induct | return none
  let rec unwrapP (d : Nat) (e : Expr) : Expr := if d == 0 then e else
    match e.consumeMData.headBeta with
    | .letE _ _ v b _ => unwrapP (d - 1) (b.instantiate1 v)
    | e0 => let fn := e0.getAppFn.consumeMData
      if ((fn.isConstOf ``optParam || fn.isConstOf ``autoParam) && e0.getAppNumArgs >= 2) ||
         ((fn.isConstOf ``outParam || fn.isConstOf ``semiOutParam) && e0.getAppNumArgs >= 1) then
        unwrapP (d - 1) e0.getAppArgs[0]! else e0
  let rec isPropTy (d : Nat) (e : Expr) : Bool := if d == 0 then false else match unwrapP 4 e with
    | .sort l => l.isZero | .forallE _ _ b _ => isPropTy (d - 1) b
    | e1 => (e1.getAppFn.consumeMData.constName?.bind ce.find?).any (isPropTy (d - 1) ·.type)
  let rec isErTy (d : Nat) (e : Expr) : Bool := if d == 0 then false else match unwrapP 4 e with
    | .sort _ => true | .forallE _ _ b _ => isErTy (d - 1) b
    | e1 => isPropTy 8 e1 || match e1.getAppFn.consumeMData with
      | .const nm ls => match ce.find? nm with
        | some (.inductInfo iv) => isPropTy 8 iv.type
        | some (.defnInfo dv) => dv.safety == .safe &&
          isErTy (d - 1) ((dv.value.instantiateLevelParams dv.levelParams ls).beta e1.getAppArgs)
        | _ => false
      | _ => false
  let rec dropP : Nat → Expr → Option Expr
    | k' + 1, .forallE _ _ b _ => dropP k' b | 0, x => some x | _, _ => none
  let rec peel : Nat → Expr → Array Expr → Array Expr
    | k' + 1, .forallE _ dom b _, acc => peel k' b (acc.push dom) | _, _, acc => acc
  let enumOf (iv : InductiveVal) : Option IR.IRType := if iv.ctors.all (fun c => match ce.find? c
    with | some (.ctorInfo c1) => (dropP c1.numParams c1.type).any fun t =>
      (peel c1.numFields t #[]).all (isErTy 8) | _ => false) then enumIrTyE iv.numCtors else none
  let rec clsTy (d : Nat) (ty : Expr) : Option (UInt8 × IR.IRType) := if d == 0 then none else
    match unwrapP 4 ty with
    | .sort _ => some (3, .erased)
    | .forallE _ _ b _ => some (if isPropTy 8 b then (3, .erased) else (0, .object))
    | e => if isPropTy 8 e then some (3, .erased) else match e.getAppFn.consumeMData with
      | .const nm ls => if let some r := builtinTyE nm then some r else match ce.find? nm with
        | some (.inductInfo iv) => if isPropTy 8 iv.type then some (3, .erased)
          else if let some et := enumOf iv then some (2, et)
          else if !Compiler.LCNF.isRuntimeBuiltinType nm && iv.numCtors == 1 && !iv.isRec &&
              !iv.isUnsafe then match iv.ctors[0]?.bind ce.find? with
            | some (.ctorInfo c1) => let as := e.getAppArgs
              (dropP c1.numParams (c1.type.instantiateLevelParams c1.levelParams ls)).bind fun t =>
                let t' := if as.size >= c1.numParams then
                    t.instantiateRev (as.extract 0 c1.numParams) else t
                ((peel c1.numFields t' #[]).foldlM (init := #[]) fun acc ft =>
                  (clsTy (d - 1) ft).map fun r => if r.1 == 3 then acc else acc.push r).map
                  fun rel => if rel.size == 1 then rel[0]! else (0, .object)
            | _ => none else some (0, .object)
        | some (.defnInfo dv) => if dv.safety == .safe then
            clsTy (d - 1) ((dv.value.instantiateLevelParams dv.levelParams ls).beta e.getAppArgs)
          else none
        | some (.opaqueInfo _) | some (.quotInfo _) => some (0, .object)
        | some ci => if ci.isAxiom || e.hasLooseBVars then some (0, .object) else none
        | none => none
      | .proj ``Subtype 0 (.app (.const ``ST.Internal.Void.nonemptyType []) _) => some (3, .erased)
      | .bvar _ | .proj .. => some (0, .object) | _ => none
  let some t0 := dropP cv.numParams cv.type | return none
  let doms := peel cv.numFields t0 #[]; if doms.size != cv.numFields then return none
  let some rs := doms.mapM (clsTy 8) | return none
  let some (nO, nU, off, flds) := packCtorFldsE rs | return none
  let isT := !Compiler.LCNF.isRuntimeBuiltinType cv.induct && iv0.numCtors == 1 && !iv0.isRec &&
    !iv0.isUnsafe && (flds.filter (·.1 != 3)).size == 1
  return some (nO, nU, off, flds, isT, enumOf iv0)
def computeCtorLayoutE (ce : Kernel.Environment) (cn : Name) :
    Option (Nat × Nat × Nat × Array (UInt8 × Nat)) :=
  (computeCtorLayoutTyE ce cn).map fun (a, b, c, fs, _, _) =>
    (a, b, c, fs.map fun (k, o, _) => (k, o))
private def isClosedAuxNmE : Name → Bool
  | .str p s => s.startsWith "_closed_" || isClosedAuxNmE p | .num p _ => isClosedAuxNmE p
  | .anonymous => false
partial def collectIRRefsE : IR.FnBody → Array Name → Array Name
  | .vdecl _ _ (.fap f _) k, a | .vdecl _ _ (.pap f _) k, a => collectIRRefsE k (a.push f)
  | .vdecl _ _ _ k, a => collectIRRefsE k a
  | .jdecl _ _ u k, a => collectIRRefsE k (collectIRRefsE u a)
  | .case _ _ _ as, a => as.foldl (fun s al => collectIRRefsE al.body s) a
  | x, a => if x.isTerminal then a else collectIRRefsE x.body a
private def hasSegPfxE (p : String → Bool) : Name → Bool
  | .str q s => p s || hasSegPfxE p q | .num q _ => hasSegPfxE p q | .anonymous => false
private def isSpecAuxNmE (n : Name) : Bool :=
  hasSegPfxE (· == "_at_") n && hasSegPfxE (·.startsWith "spec_") n
def collectForeignClosedOwnersE (env : Environment) (ce : Kernel.Environment) (c : Name)
    (isCompDef : Name → Bool) (ownerOf : Name → Name) : Array Name := Id.run do
  let rec addAtOws (n : Name) (acc : Array Name) : Array Name := match n with
    | .str p "_at_" => let o := ownerOf p
      addAtOws p (if o != .anonymous && !acc.contains o then acc.push o else acc)
    | .str p _ | .num p _ => addAtOws p acc | .anonymous => acc
  let rec visit : Nat → Name → HashSet Name → Array Name → HashSet Name × Array Name
    | 0, _, owS, acc => (owS, acc)
    | fuel' + 1, curOw, owS, acc => if acc.size >= 32 || owS.contains curOw then (owS, acc)
      else Id.run do
        let mut (owS, acc) := (owS.insert curOw, acc); let curMod := env.getModuleIdxFor? curOw
        let mut (stk, seen, deps) : Array Name × HashSet Name × Array Name := (#[curOw], {}, #[])
        while !stk.isEmpty do
          let f := stk.back!; stk := stk.pop; if seen.contains f then continue
          seen := seen.insert f
          if let some (.fdecl _ _ _ bd _) := IR.findEnvDecl env f then
            for g in collectIRRefsE bd #[] do if (ce.find? g).isNone then
              for ow in addAtOws g #[ownerOf g] do
                if ow == curOw then if !seen.contains g then stk := stk.push g
                else
                  let owMod := env.getModuleIdxFor? ow
                  let sameVis := owMod == curMod || (curMod.any fun mi =>
                    env.header.moduleData[mi.toNat]?.any fun md => !md.isModule ||
                      md.imports.any fun imp =>
                        imp.importAll && env.getModuleIdx? imp.module == owMod)
                  if (isClosedAuxNmE g || isSpecAuxNmE g) && sameVis && isCompDef ow &&
                      !owS.contains ow && !deps.contains ow then deps := deps.push ow
        for dep in deps do if !owS.contains dep then
            let (owS', acc') := visit fuel' dep owS acc; owS := owS'; acc := acc'.push dep
        return (owS, acc)
  return (visit 8 c {} #[]).2
def mergeImpMetaExtsE {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ]
    (bE mE : PersistentEnvExtension α α (PHashMap Name α))
    (sE : PersistentEnvExtension β β (PHashMap Name β))
    (fE : PersistentEnvExtension (Name × γ) (Name × γ) (List (Name × γ) × PHashMap Name γ))
    (gA : α → Name) (gB : β → Name) (orig upd : Environment) (keepK : Name → Bool)
    (maskB : α → α := id) (maskM : α → α := id) (skipF : Bool := false) : Environment :=
  let insS {τ : Type} (gn : τ → Name) (arr xs : Array τ) : Array τ :=
    let ns : HashSet Name := xs.foldl (fun s v => s.insert (gn v)) {}
    ((arr.filter fun v => !ns.contains (gn v)) ++ xs).qsort fun a b => Name.quickLt (gn a) (gn b)
  let putImp {τ : Type} (gn : τ → Name) (imp0 : Array (Array τ)) (byM : HashMap Nat (Array τ)) :=
    byM.fold (init := imp0) fun imp mi xs =>
      if h : mi < imp.size then imp.set mi (insS gn imp[mi] xs) else imp
  let updMap {τ : Type} [Inhabited τ] (ext : PersistentEnvExtension τ τ (PHashMap Name τ))
      (gn : τ → Name) (mFn : τ → τ) (acc : Environment) : Environment :=
    let ee := ext.toEnvExtension
    let (sO, sU) := (ee.getState (asyncMode := .sync) orig, ee.getState (asyncMode := .sync) upd)
    let (st', byM) := sU.state.foldl (init := (sO.state, ({} : HashMap Nat (Array τ))))
      fun (st, bm) k v => if !keepK k then (st, bm) else match orig.getModuleIdxFor? k with
        | some mi => (st, bm.insert mi.toNat ((bm[mi.toNat]?.getD #[]).push (mFn v)))
        | none => (st.insert k (mFn v), bm)
    ee.setState (asyncMode := .sync) (log := .unlogged) acc ⟨putImp gn sO.importedEntries byM, st'⟩
  let e3 := updMap sE gB id (updMap mE gA maskM (updMap bE gA maskB orig))
  if skipF then e3 else
    let ee := fE.toEnvExtension
    let (sO, sU) := (ee.getState (asyncMode := .sync) orig, ee.getState (asyncMode := .sync) upd)
    let (m', byM) := sU.state.2.foldl (init := (sO.state.2, ({} : HashMap Nat (Array (Name × γ)))))
      fun (st, bm) k v => if !keepK k then (st, bm) else match orig.getModuleIdxFor? k with
        | some mi => (st, bm.insert mi.toNat ((bm[mi.toNat]?.getD #[]).push (k, v)))
        | none => (st.insert k v, bm)
    ee.setState (asyncMode := .sync) (log := .unlogged) e3
      ⟨putImp (·.1) sO.importedEntries byM, (sO.state.1, m')⟩
def mergeGrpExtsE {α β γ : Type} [Inhabited α] [Inhabited β] [Inhabited γ]
    (bE mE : PersistentEnvExtension α α (PHashMap Name α))
    (sE : PersistentEnvExtension β β (PHashMap Name β))
    (fE : PersistentEnvExtension (Name × γ) (Name × γ) (List (Name × γ) × PHashMap Name γ))
    (orig upd : Environment) (keepK : Name → Bool) : Environment :=
  let updMap {τ : Type} [Inhabited τ] (ext : PersistentEnvExtension τ τ (PHashMap Name τ))
      (acc : Environment) : Environment :=
    let ee := ext.toEnvExtension
    let (sO, sU) := (ee.getState (asyncMode := .sync) orig, ee.getState (asyncMode := .sync) upd)
    let m' := sU.state.foldl (init := sO.state) fun m k v => if keepK k then m.insert k v else m
    ee.setState (asyncMode := .sync) (log := .unlogged) acc { sO with state := m' }
  let (e3, eeF) := (updMap sE (updMap mE (updMap bE upd)), fE.toEnvExtension)
  let (sFO, sFU) := (eeF.getState (asyncMode := .sync) orig, eeF.getState (asyncMode := .sync) upd)
  let mF := sFU.state.2.foldl (init := sFO.state.2) fun m k v => if keepK k then m.insert k v else m
  eeF.setState (asyncMode := .sync) (log := .unlogged) e3 { sFO with state := (sFO.state.1, mF) }
private partial def stripAuxCollectCodeE (isAux : Name → Bool) :
    Compiler.LCNF.Code .pure → Array Name → Compiler.LCNF.Code .pure × Array Name
  | .let d k, acc =>
    let (v', acc1) := match d.value with
      | .const nm _ as => if isAux nm then (.const `_a [] as, acc.push nm) else (d.value, acc)
      | v => (v, acc)
    let (k', acc2) := stripAuxCollectCodeE isAux k acc1
    (.let { d with value := v' } k', acc2)
  | .fun d k, acc =>
    let (dv', acc1) := stripAuxCollectCodeE isAux d.value acc
    let (k', acc2) := stripAuxCollectCodeE isAux k acc1
    (.fun ⟨d.fvarId, d.binderName, d.params, d.type, dv'⟩ k', acc2)
  | .jp d k, acc =>
    let (dv', acc1) := stripAuxCollectCodeE isAux d.value acc
    let (k', acc2) := stripAuxCollectCodeE isAux k acc1
    (.jp ⟨d.fvarId, d.binderName, d.params, d.type, dv'⟩ k', acc2)
  | .cases cs, acc =>
    let (alts', acc') := cs.alts.foldl (init := (#[], acc)) fun (s, a) al => match al with
      | .alt c ps b => let (b', a1) := stripAuxCollectCodeE isAux b a; (s.push (.alt c ps b'), a1)
      | .default b => let (b', a1) := stripAuxCollectCodeE isAux b a; (s.push (.default b'), a1)
    (.cases ⟨cs.typeName, cs.resultType, cs.discr, alts'⟩, acc')
  | c, acc => (c, acc)
private abbrev LcnfJmpSiteE :=
  FVarIdMap FVarId × Array (Compiler.LCNF.Arg .pure) × Array (Compiler.LCNF.Arg .pure)
private abbrev LcnfJmpLogE := HashMap (FVarId × FVarId) (Array LcnfJmpSiteE)
private partial def findLcnfJpPermE (p1 p2 : Array (Compiler.LCNF.Param .pure))
    (sites : Array LcnfJmpSiteE) (tryVal : FVarIdMap FVarId → Option LcnfJmpLogE)
    (mp : FVarIdMap FVarId) (i : Nat) (used : Array Bool) (fuel : Nat) :
    Option LcnfJmpLogE × Nat :=
  if fuel == 0 then (none, 0)
  else if h : i < p1.size then
    let rec loop (j rem : Nat) : Option LcnfJmpLogE × Nat :=
      if rem == 0 then (none, 0)
      else if hj : j < p2.size then
        if !used[j]! && Id.run ((Compiler.LCNF.AlphaEqv.eqvType p1[i].type p2[j].type).run mp) &&
            sites.all (fun (m, a1, a2) =>
              Id.run ((Compiler.LCNF.AlphaEqv.eqvArg a1[i]! a2[j]!).run m)) then
          let (res?, rem') := findLcnfJpPermE p1 p2 sites tryVal
            (mp.insert p2[j].fvarId p1[i].fvarId) (i + 1) (used.set! j true) rem
          if res?.isSome then (res?, rem') else loop (j + 1) rem'
        else loop (j + 1) rem
      else (none, rem)
    loop 0 fuel
  else (tryVal mp, fuel - 1)
private partial def lcnfJpEqvE (mp : FVarIdMap FVarId) (jps : HashSet (FVarId × FVarId))
    (jmps : LcnfJmpLogE) (c1 c2 : Compiler.LCNF.Code .pure) : Option LcnfJmpLogE :=
  let eqT (e1 e2 : Expr) (m : FVarIdMap FVarId) : Bool :=
    Id.run ((Compiler.LCNF.AlphaEqv.eqvType e1 e2).run m)
  let bindPs (m0 : FVarIdMap FVarId) (p1 p2 : Array (Compiler.LCNF.Param .pure)) :
      Option (FVarIdMap FVarId) := Id.run do
    if p1.size != p2.size then return none
    let mut m := m0
    for i in [:p1.size] do
      if !eqT p1[i]!.type p2[i]!.type m then return none
      m := m.insert p2[i]!.fvarId p1[i]!.fvarId
    return some m
  match c1, c2 with
  | .let d1 k1, .let d2 k2 =>
    if eqT d1.type d2.type mp &&
        Id.run ((Compiler.LCNF.AlphaEqv.eqvLetValue d1.value d2.value).run mp) then
      lcnfJpEqvE (mp.insert d2.fvarId d1.fvarId) jps jmps k1 k2 else none
  | .fun d1 k1, .fun d2 k2 => do
    if !eqT d1.type d2.type mp then none
    let jmps1 ← lcnfJpEqvE (← bindPs mp d1.params d2.params) jps jmps d1.value d2.value
    lcnfJpEqvE (mp.insert d2.fvarId d1.fvarId) jps jmps1 k1 k2
  | .jp d1 k1, .jp d2 k2 => do
    if d1.params.size != d2.params.size then none
    let jpK := (d1.fvarId, d2.fvarId)
    let jmps1 ← lcnfJpEqvE (mp.insert d2.fvarId d1.fvarId) (jps.insert jpK) jmps k1 k2
    let (sites, jmps2) := (jmps1[jpK]?.getD #[], jmps1.erase jpK)
    if !sites.all (fun (_, a1, _) => a1.size == d1.params.size) then none
    let tryVal (mpV : FVarIdMap FVarId) := lcnfJpEqvE mpV jps jmps2 d1.value d2.value
    if let some mpId := bindPs mp d1.params d2.params then
      if sites.all (fun (m, a1, a2) => Id.run ((Compiler.LCNF.AlphaEqv.eqvArgs a1 a2).run m)) then
        if let some r := tryVal mpId then return r
    (findLcnfJpPermE d1.params d2.params sites tryVal mp 0
      (Array.replicate d2.params.size false) 32).1
  | .jmp j1 as1, .jmp j2 as2 =>
    if as1.size != as2.size || mp.getD j2 j2 != j1 then none
    else if jps.contains (j1, j2) then
      some (jmps.insert (j1, j2) ((jmps[(j1, j2)]?.getD #[]).push (mp, as1, as2)))
    else if Id.run ((Compiler.LCNF.AlphaEqv.eqvArgs as1 as2).run mp) then some jmps else none
  | .cases cs1, .cases cs2 => do
    if cs1.typeName != cs2.typeName || mp.getD cs2.discr cs2.discr != cs1.discr ||
        cs1.alts.size != cs2.alts.size || !eqT cs1.resultType cs2.resultType mp then none
    let mut js := jmps
    for i in [:cs1.alts.size] do match cs1.alts[i]!, cs2.alts[i]! with
      | .alt n1 p1 b1, .alt n2 p2 b2 =>
        if n1 != n2 then none else js ← lcnfJpEqvE (← bindPs mp p1 p2) jps js b1 b2
      | .default b1, .default b2 => js ← lcnfJpEqvE mp jps js b1 b2 | _, _ => none
    return js
  | .return f1, .return f2 => if mp.getD f2 f2 == f1 then some jmps else none
  | .unreach t1, .unreach t2 => if eqT t1 t2 mp then some jmps else none | _, _ => none
private def lcnfDeclEqPairsE (isAux : Name → Bool) (d1 d2 : Compiler.LCNF.Decl .pure) :
    Option (Array (Name × Name)) :=
  if d1.params.size != d2.params.size then none
  else match d1.value, d2.value with
    | .code c1, .code c2 =>
      let ((c1', a1), (c2', a2)) :=
        (stripAuxCollectCodeE isAux c1 #[], stripAuxCollectCodeE isAux c2 #[])
      if a1.size != a2.size then none else
      let mp := (List.range d1.params.size).foldl (init := ({} : FVarIdMap FVarId)) fun m i =>
        m.insert d2.params[i]!.fvarId d1.params[i]!.fvarId
      if Id.run ((Compiler.LCNF.AlphaEqv.eqv c1' c2').run mp) ||
          (lcnfJpEqvE mp {} {} c1' c2').isSome then
        some ((Array.range a1.size).map fun i => (a1[i]!, a2[i]!)) else none
    | .extern e1, .extern e2 => if e1 == e2 then some #[] else none | _, _ => none
def buildOldPureByOwnerE
    (ext : PersistentEnvExtension (Compiler.LCNF.Decl .pure) (Compiler.LCNF.Decl .pure)
      (PHashMap Name (Compiler.LCNF.Decl .pure)))
    (env : Environment) (ce : Kernel.Environment) (isClrMod : Nat → Bool)
    (isTodo : Name → Bool) (ownerOf : Name → Name) :
    HashMap Name (Array (Compiler.LCNF.Decl .pure)) := Id.run do
  let mut out : HashMap Name (Array (Compiler.LCNF.Decl .pure)) := {}
  let addD (mp : HashMap Name (Array (Compiler.LCNF.Decl .pure))) (d : Compiler.LCNF.Decl .pure) :=
    let ow := if (ce.find? d.name).isSome then d.name else ownerOf d.name
    if isTodo ow then mp.insert ow ((mp[ow]?.getD #[]).push d) else mp
  for i in [:env.header.moduleNames.size] do if isClrMod i then
    for d in ext.getModuleEntries env i do out := addD out d
    for d in ext.getModuleIREntries env i do out := addD out d
  for (_, d) in (ext.getState env).toList do out := addD out d
  return out
private partial def hasCstE (g : Name) : Compiler.LCNF.Code .pure → Bool
  | .let d k => (match d.value with | .const nm _ _ => nm == g | _ => false) || hasCstE g k
  | .fun d k | .jp d k => hasCstE g d.value || hasCstE g k
  | .cases cs => cs.alts.any (hasCstE g ·.getCode) | _ => false
def chkPureExtsMatchE (env eNext : Environment) (isAux : Name → Bool) (ownerOf : Name → Name)
    (c : Name) (oldBs oldMs : Array (Compiler.LCNF.Decl .pure))
    (bE mE : PersistentEnvExtension (Compiler.LCNF.Decl .pure) (Compiler.LCNF.Decl .pure)
      (PHashMap Name (Compiler.LCNF.Decl .pure))) (irPairOk : Name → Name → Bool) : Bool :=
  let isOwn (k : Name) : Bool := k == c || (isAux k && ownerOf k == c)
  let chkOne (ext : PersistentEnvExtension (Compiler.LCNF.Decl .pure) (Compiler.LCNF.Decl .pure)
        (PHashMap Name (Compiler.LCNF.Decl .pure))) (isMono : Bool)
      (olds : Array (Compiler.LCNF.Decl .pure)) : Bool :=
    if olds.isEmpty then true else
    let newMap := ext.getState eNext
    let newOwns := newMap.foldl (init := #[]) fun a k d => if isOwn k then a.push d else a
    let chkPair (d1 d2 : Compiler.LCNF.Decl .pure) : Bool := Id.run do
      let mut (stk, vis) : Array (Compiler.LCNF.Decl .pure × Compiler.LCNF.Decl .pure) ×
          HashSet (Name × Name) := (#[(d1, d2)], {})
      while !stk.isEmpty do
        let (x1, x2) := stk.back!; stk := stk.pop
        if vis.contains (x1.name, x2.name) then continue else vis := vis.insert (x1.name, x2.name)
        let some ps := lcnfDeclEqPairsE isAux x1 x2 | return false
        for (a1, a2) in ps do if a1 != a2 && !vis.contains (a1, a2) then
          match Compiler.LCNF.getDeclCore? env ext a1,
              newMap.find? a2 <|> Compiler.LCNF.getDeclCore? eNext ext a2 with
          | some da1, some da2 => stk := stk.push (da1, da2)
          | none, some _ => if !(isMono && isClosedAuxNmE a1 && irPairOk a1 a2) then return false
          | none, none => pure () | _, _ => return false
      return true
    let trivClPap (x : Compiler.LCNF.Decl .pure) : Bool :=
      isMono && x.params.isEmpty && x.inlineAttr?.all (· == .noinline) && isClosedAuxNmE x.name &&
      match x.value with
      | .code (.let ld (.return r)) => (match ld.value with
        | .const g [] #[] => r == ld.fvarId && !isAux g &&
            (newMap.find? c).any (fun d => match d.value with | .code k => hasCstE g k | _ => false)
            && match IR.findEnvDecl env x.name with
            | some (.fdecl _ #[] _ (.vdecl y _ (.pap g' #[]) (.ret (.var y'))) _) =>
              y == y' && (g' == g || g' == g.str "_boxed") | _ => false
        | _ => false) | _ => false
    olds.all fun dO =>
      if dO.name == c then (newMap.find? c).any (chkPair dO)
      else (newMap.find? dO.name).any (chkPair dO) || newOwns.any (chkPair dO) || trivClPap dO
  chkOne bE false oldBs && chkOne mE true oldMs
def isValidAuxRecEntryE (e : Environment) (ce : Kernel.Environment) (n : Name) : Bool :=
  if isSparseCasesOn e n then true else
  let okDef : ConstantInfo → Bool := fun
    | .thmInfo _ => true
    | .defnInfo dv => dv.safety == .safe && !isExtern e n && (Compiler.getImplementedBy? e n).isNone
    | _ => false
  let okLv (ci : ConstantInfo) (iv : InductiveVal) : Bool :=
    ci.levelParams.length == iv.levelParams.length + 1 ||
    ci.levelParams.length == iv.levelParams.length
  match n with
  | .str (.str ind ctorNm) "elim" => match ce.find? (.str ind ctorNm), ce.find? ind, ce.find? n with
    | some (.ctorInfo cv), some (.inductInfo iv), some ci =>
      cv.induct == ind && !iv.isUnsafe && okDef ci && okLv ci iv &&
      e.getModuleIdxFor? n == e.getModuleIdxFor? ind &&
      match (ci.value? (allowOpaque := true)).bind
          (peelLamsE (iv.numParams + 1 + iv.numIndices + 3)) with
      | some bd =>
        let as := bd.getAppArgs
        bd.getAppFn == .const (ind.str "ctorElim") (ci.levelParams.map Level.param) &&
        as.size == iv.numParams + 1 + 1 + iv.numIndices + 3 &&
        as[iv.numParams + 1]! == .lit (.natVal cv.cidx)
      | none => false
    | _, _, _ => false
  | .str ind "ctorElim" => match ce.find? ind, ce.find? n with
    | some (.inductInfo iv), some ci =>
      !iv.isUnsafe && okDef ci && okLv ci iv && e.getModuleIdxFor? n == e.getModuleIdxFor? ind &&
      ((ci.value? (allowOpaque := true)).bind
        (peelLamsE (iv.numParams + 1 + 1 + iv.numIndices + 3))).any fun bd =>
        bd.getAppFn.isConstOf (mkCasesOnName ind)
    | _, _ => false
  | .str ind s =>
    let isAuxSuf : Bool := #["recOn", "below", "ibelow", "brecOn", "binductionOn", "ndrec",
      "ndrecOn"].contains s || #["below_", "ibelow_", "brecOn_", "binductionOn_"].any fun p =>
        s.startsWith p && (let t := (s.drop p.length).toString; !t.isEmpty && t.all Char.isDigit)
    if isAuxSuf then match ce.find? ind, ce.find? n with
      | some (.inductInfo iv), some ci => !iv.isUnsafe && !ci.isUnsafe && !isExtern e n &&
          (Compiler.getImplementedBy? e n).isNone && e.getModuleIdxFor? n == e.getModuleIdxFor? ind
          && (ci matches .defnInfo _ | .thmInfo _)
      | _, _ => false else false
  | _ =>
    let rec findM : Name → Option Name
      | .str p "match_on_same_ctor" => some p | .str p _ | .num p _ => findM p | .anonymous => none
    match findM n, ce.find? n with
    | some indM, some (.defnInfo dv) => match ce.find? indM with
      | some (.inductInfo iv) => !iv.isUnsafe && dv.safety == .safe && !isExtern e n &&
          (Compiler.getImplementedBy? e n).isNone && e.getModuleIdxFor? n == e.getModuleIdxFor? indM
      | _ => false
    | _, _ => false
def mkExtResetE (env : Environment) (targetNm : Name) :
    IO ((Environment → Environment) × (Environment → Environment → Environment)) := do
  match (← persistentEnvExtensionsRef.get).find? fun x => privateToUserName x.name == targetNm with
  | some x =>
    let ee := x.toEnvExtension; let s := ee.getState (asyncMode := .sync) env
    let xes := s.importedEntries.map fun _ => #[]; let st0 ← x.addImportedFn xes ⟨env, {}⟩
    return (fun e => ee.setState (asyncMode := .sync) (log := .unlogged) e ⟨xes, st0⟩,
            fun eSrc eDst => ee.setState (asyncMode := .sync) (log := .unlogged) eDst
              (ee.getState (asyncMode := .sync) eSrc))
  | none => return (id, fun _ e => e)
def overlayExpPureExtsE {γ : Type} [Inhabited γ]
    (bE mE : PersistentEnvExtension (Compiler.LCNF.Decl .pure) (Compiler.LCNF.Decl .pure)
      (PHashMap Name (Compiler.LCNF.Decl .pure)))
    (fE : PersistentEnvExtension (Name × γ) (Name × γ) (List (Name × γ) × PHashMap Name γ))
    (eIn ePub : Environment) (cMod : Option ModuleIdx) (isClrMod : Nat → Bool)
    (isClrDecl : Name → Bool) (keepCur : Nat → Bool := fun _ => false) : Environment :=
  let ov (ext : PersistentEnvExtension (Compiler.LCNF.Decl .pure) (Compiler.LCNF.Decl .pure)
      (PHashMap Name (Compiler.LCNF.Decl .pure))) (acc : Environment) : Environment :=
    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) acc
    let imp' := s.importedEntries.mapIdx fun mi cur =>
      if some mi == cMod.map (·.toNat) || keepCur mi then cur
      else match acc.header.moduleNames[mi]?.bind ePub.getModuleIdx? with
        | some pmi => let es := ext.getModuleEntries ePub pmi
          if isClrMod mi then es.filter fun d => !isClrDecl d.name else es
        | none => cur
    ee.setState (asyncMode := .sync) (log := .unlogged) acc { s with importedEntries := imp' }
  let (acc2, eeF) := (ov mE (ov bE eIn), fE.toEnvExtension)
  let sF := eeF.getState (asyncMode := .sync) acc2
  let impF := sF.importedEntries.mapIdx fun mi cur =>
    if some mi == cMod.map (·.toNat) then cur else if keepCur mi then #[]
    else match acc2.header.moduleNames[mi]?.bind ePub.getModuleIdx? with
      | some pmi => let es := fE.getModuleEntries ePub pmi
        if isClrMod mi then es.filter fun (k, _) => !isClrDecl k else es
      | none => cur
  eeF.setState (asyncMode := .sync) (log := .unlogged) acc2 { sF with importedEntries := impF }
def clearAllDangerExtE {α γ : Type} (ext : PersistentEnvExtension α α (PHashMap Name γ))
    (env : Environment) (isDangerMod : Nat → Bool) (pred : Name → Bool) (getNm : α → Name) :
    Environment :=
  let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) env
  let imp' := s.importedEntries.mapIdx fun mi arr =>
    if isDangerMod mi then arr.filter fun a => !pred (getNm a) else arr
  let st' := s.state.foldl (init := ({} : PHashMap Name γ)) fun m k v =>
    if pred k then m else m.insert k v
  ee.setState (asyncMode := .sync) (log := .unlogged) env
    { s with importedEntries := imp', state := st' }
partial def irStripAuxE (isAux : Name → Bool) (b : IR.FnBody) : IR.FnBody × Array Name := go b #[]
where
  go (x : IR.FnBody) (acc : Array Name) : IR.FnBody × Array Name := match x with
    | .vdecl v t (.fap f xs) k =>
      let (k', a') := go k (if isAux f then acc.push f else acc)
      (.vdecl v t (.fap (if isAux f then `_a else f) xs) k', a')
    | .vdecl v t (.pap f xs) k =>
      let (k', a') := go k (if isAux f then acc.push f else acc)
      (.vdecl v t (.pap (if isAux f then `_a else f) xs) k', a')
    | .jdecl j ps u k =>
      let (u', a1) := go u acc; let (k', a2) := go k a1; (.jdecl j ps u' k', a2)
    | .case n v t as =>
      let (as', a') := as.foldl (init := (#[], acc)) fun (s, a) al =>
        let (u', a1) := go al.body a; (s.push (al.setBody u'), a1)
      (.case n v t as', a')
    | _ => if x.isTerminal then (x, acc) else let (k', a') := go x.body acc; (x.setBody k', a')
private def stdRedArgTargetE (env : Environment) (trustedStd : Std.HashSet Name) (f : Name) :
    Option (Name × Array Bool) :=
  let isStd := (env.getModuleIdxFor? f).bind (env.header.moduleNames[·.toNat]?) |>.any
    trustedStd.contains
  if !isStd then none
  else
    let rNm := f.str "_redArg"
    match IR.findEnvDecl env f with
    | some (.fdecl _ xs _ (.vdecl r _ (.fap g ys) (.ret (.var r'))) _) =>
      if g == rNm && r == r' && ys.size < xs.size then
        let keep := xs.map fun p => ys.any fun | .var v => v == p.x | .erased => false
        let keptXs := (List.range xs.size).filterMap fun k =>
          if keep[k]! then some (IR.Arg.var xs[k]!.x) else none
        if keptXs.toArray == ys then some (rNm, keep) else none
      else none
    | _ => none
partial def hoistScCtorE (env : Environment) (trustedStd : Std.HashSet Name)
    (b : IR.FnBody) : IR.FnBody :=
  let normFap (f : Name) (xs : Array IR.Arg) : IR.Expr :=
    match stdRedArgTargetE env trustedStd f with
    | some (rNm, keep) =>
      if xs.size == keep.size && (List.range xs.size).all (fun k => keep[k]! || xs[k]! == .erased)
          then
        .fap rNm ((List.range xs.size).filterMap
          (fun k => if keep[k]! then some xs[k]! else none)).toArray
      else .fap f xs
    | none => .fap f xs
  let rec peel (x : IR.FnBody) (sc : Array (IR.VarId × IR.IRType × IR.CtorInfo)) :
      Array (IR.VarId × IR.IRType × IR.CtorInfo) × IR.FnBody := match x with
    | .vdecl v t (.ctor ci #[]) k =>
      if ci.size == 0 && ci.usize == 0 && ci.ssize == 0 then peel k (sc.push (v, t, ci))
      else let (s2, k2) := peel k sc; (s2, .vdecl v t (.ctor ci #[]) k2)
    | .vdecl v t (.fap f xs) k => let (s2, k2) := peel k sc; (s2, .vdecl v t (normFap f xs) k2)
    | .vdecl v t e k => let (s2, k2) := peel k sc; (s2, .vdecl v t e k2)
    | .jdecl j ps u k =>
      let (s2, k2) := peel k sc; (s2, .jdecl j ps (hoistScCtorE env trustedStd u) k2)
    | .case n v t as =>
      (sc, .case n v t (as.map fun a => a.setBody (hoistScCtorE env trustedStd a.body)))
    | _ => if x.isTerminal then (sc, x) else let (s2, k2) := peel x.body sc; (s2, x.setBody k2)
  let (sc, rest) := peel b #[]
  let scS := sc.qsort fun a b => a.2.2.cidx < b.2.2.cidx ||
    (a.2.2.cidx == b.2.2.cidx && a.2.2.name.toString < b.2.2.name.toString)
  scS.foldr (init := rest) fun (v, t, ci) acc => .vdecl v t (.ctor ci #[]) acc
def isGenAuxNmE : Name → Bool
  | .str p s => s.startsWith "_lam_" || s.startsWith "_elam_" || s.startsWith "_boxed_const_" ||
      isGenAuxNmE p | .num p _ => isGenAuxNmE p | .anonymous => false
def matchByteArrayLEBlockE (lines : Array String) (idx : Nat) :
    Option (Nat × String × String × String × Option String) := do
  let isV (s : String) : Bool :=
    s.startsWith "v_" && !s.isEmpty && (s.splitOn "_").all (·.all Char.isAlphanum)
  let getL (k : Nat) : Option String :=
    lines[idx + k]?.map fun s => s.trimAscii.toString
  let l0 ← getL 0
  if let [lh, rh] := l0.splitOn " = ({ " then
    if !isV lh then none
    else if rh == "uint32_t _v;" || rh == "uint64_t _v;" then
      let is32 := rh == "uint32_t _v;"
      let l1 ← getL 1; let l2 ← getL 2; let l3 ← getL 3
      let pre := "__builtin_memcpy(&_v, lean_sarray_cptr("
      let suf := if is32 then ", 4);" else ", 8);"
      let bs := if is32 then "32" else "64"
      if !l1.startsWith pre || !l1.endsWith suf || l3 != "_v; });" ||
          l2 != s!"if (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__) _v = __builtin_bswap{bs}(_v);"
          then none
      else
        let mid := ((l1.drop pre.length).dropEnd suf.length).toString
        match mid.splitOn ") + " with
        | [arr, off] => if isV arr && isV off then some (4, lh, arr, off, none) else none
        | _ => none
    else if rh.startsWith "lean_object *_r = (" && rh.endsWith ");" then
      let arr := ((rh.drop 19).dropEnd 2).toString
      if !isV arr then none
      else
        let l1 ← getL 1; let l2 ← getL 2; let l3 ← getL 3; let l4 ← getL 4
        let l5 ← getL 5; let l6 ← getL 6; let l7 ← getL 7; let l8 ← getL 8
        if l1 != "if (LEAN_UNLIKELY(!lean_is_exclusive(_r))) {" ||
            l2 != "_r = lean_sarray_ensure_exclusive(_r);" ||
            l3 != "if (!lean_is_exclusive(_r)) __builtin_unreachable();" ||
            l4 != String.singleton '}' || l8 != "_r; });" then none
        else
          let (is32, val?) :=
            if l5.startsWith "uint32_t _v = (" && l5.endsWith ");" then
              (true, some ((l5.drop 15).dropEnd 2).toString)
            else if l5.startsWith "uint64_t _v = (" && l5.endsWith ");" then
              (false, some ((l5.drop 15).dropEnd 2).toString)
            else (false, none)
          let val ← val?; let (bs, pre, suf) := (if is32 then "32" else "64",
            "__builtin_memcpy(lean_sarray_cptr(_r) + ", if is32 then ", &_v, 4);" else ", &_v, 8);")
          if !isV val || !l7.startsWith pre || !l7.endsWith suf ||
              l6 != s!"if (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__) _v = __builtin_bswap{bs}(_v);"
            then none else
          let off := ((l7.drop pre.length).dropEnd suf.length).toString
          if isV off then some (9, lh, arr, off, some val) else none
    else none
  else none
private partial def hasTemplateParamTyE : Expr → Bool
  | .forallE _ d b _ => d.isSort || d.isForall || hasTemplateParamTyE b | _ => false
private def pureBaseOfE : Name → Name | .str p "_redArg" | .str p "_boxed" => pureBaseOfE p | n => n
abbrev PureDeclExtE := PersistentEnvExtension (Compiler.LCNF.Decl .pure)
  (Compiler.LCNF.Decl .pure) (PHashMap Name (Compiler.LCNF.Decl .pure))
def maskPureDeclE (e : Environment) (ePub? : Option Environment) (ext : PureDeclExtE)
    (d : Compiler.LCNF.Decl .pure) : Compiler.LCNF.Decl .pure :=
  let keep : Bool := match ePub? with
    | some ep => (d.value matches .extern ..) ||
        (Compiler.LCNF.getDeclCore? ep ext d.name).any (·.value matches .code _)
    | none => let bn := pureBaseOfE d.name
      d.inlineAttr?.isSome || (Compiler.getInlineAttribute? e bn).isSome ||
      (e.find? bn).any (fun ci => hasTemplateParamTyE ci.type) || (d.value matches .extern ..)
  if keep then d else { d with value := .extern { entries := [.opaque] } }
def prepCleanMetaE (eP eClean0 : Environment) (cP : Kernel.Environment) (isNS : Nat → Bool)
    (bE mE : PureDeclExtE) : Environment :=
  let isLam : Name → Bool | .str _ s => s.startsWith "_lam_" | _ => false
  let mkT (n : Name) : Compiler.LCNF.Decl .pure :=
    { name := n, levelParams := [], type := .const ``lcErased [], params := #[],
      value := .extern { entries := [.opaque] }, safe := true, recursive := false,
      inlineAttr? := none }
  let addT (ext : PersistentEnvExtension (Compiler.LCNF.Decl .pure) (Compiler.LCNF.Decl .pure)
        (PHashMap Name (Compiler.LCNF.Decl .pure))) (acc : Environment) : Environment :=
    let ee := ext.toEnvExtension
    let (s, sP) := (ee.getState (asyncMode := .sync) acc, ee.getState (asyncMode := .sync) eP)
    let imp' := s.importedEntries.mapIdx fun i a => if !isNS i then a else
      (sP.importedEntries[i]?.getD #[]).filterMap fun d =>
        if (cP.find? d.name).isNone && isLam d.name then some (mkT d.name) else none
    ee.setState (asyncMode := .sync) (log := .unlogged) acc { s with importedEntries := imp' }
  addT mE (addT bE eClean0)
def hideForeignPureExtsE {γ : Type} [Inhabited γ] (bE mE : PureDeclExtE)
    (fE : PersistentEnvExtension (Name × γ) (Name × γ) (List (Name × γ) × PHashMap Name γ))
    (e : Environment) (cMod : Option ModuleIdx) (ePub? : Option Environment := none) :
    Environment :=
  let isStdIdx (mi : Nat) : Bool := (e.header.moduleNames[mi]?.map fun m =>
    #[`Init, `Std, `Lean, `Lake].contains m.getRoot).getD false
  let hideOne (ext : PureDeclExtE) (acc : Environment) : Environment :=
    let maskD := maskPureDeclE e ePub? ext
    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) acc
    let imp1 := s.importedEntries.mapIdx fun mi arr =>
      if some mi == cMod.map (·.toNat) || isStdIdx mi then arr else arr.map maskD
    let st1 := s.state.foldl (init := ({} : PHashMap Name (Compiler.LCNF.Decl .pure))) fun m k v =>
      let mi? := acc.getModuleIdxFor? k <|> acc.getModuleIdxFor? (pureBaseOfE k)
      m.insert k (if mi? == cMod || mi?.any (fun i => isStdIdx i.toNat) then v else maskD v)
    ee.setState (asyncMode := .sync) (log := .unlogged) acc ⟨imp1, st1⟩
  let acc2 := hideOne mE (hideOne bE e); let eeF := fE.toEnvExtension
  let sF := eeF.getState (asyncMode := .sync) acc2
  let impF := sF.importedEntries.mapIdx fun mi arr =>
    if some mi == cMod.map (·.toNat) || isStdIdx mi then arr else #[]
  eeF.setState (asyncMode := .sync) (log := .unlogged) acc2 { sF with importedEntries := impF }
def patchSameModOvE {β γ : Type} [Inhabited β] [Inhabited γ] (bE mE : PureDeclExtE)
    (sE : PersistentEnvExtension β β (PHashMap Name β))
    (fE : PersistentEnvExtension (Name × γ) (Name × γ) (List (Name × γ) × PHashMap Name γ))
    (eOv eCur : Environment) (cMod : Option ModuleIdx) : Environment :=
  let setMod {τ : Type} (dst src : Array (Array τ)) : Array (Array τ) := match cMod with
    | some ci => if h : ci.toNat < dst.size then dst.set ci.toNat (src[ci.toNat]?.getD #[]) else dst
    | none => dst
  let cpM (ext : PureDeclExtE) (acc : Environment) : Environment :=
    let ee := ext.toEnvExtension
    let (sM, sC) := (ee.getState (asyncMode := .sync) acc, ee.getState (asyncMode := .sync) eCur)
    let st1 := sC.state.foldl (init := sM.state) fun m k v =>
      if (eCur.getModuleIdxFor? k <|> eCur.getModuleIdxFor? (pureBaseOfE k)) == cMod then
        m.insert k v else m
    ee.setState (asyncMode := .sync) (log := .unlogged) acc
      ⟨setMod sM.importedEntries sC.importedEntries, st1⟩
  let eeS := sE.toEnvExtension
  let e2 := eeS.setState (asyncMode := .sync) (log := .unlogged) (cpM mE (cpM bE eOv))
    (eeS.getState (asyncMode := .sync) eCur)
  let eeF := fE.toEnvExtension
  let (sFM, sFC) := (eeF.getState (asyncMode := .sync) e2, eeF.getState (asyncMode := .sync) eCur)
  eeF.setState (asyncMode := .sync) (log := .unlogged) e2
    ⟨setMod sFM.importedEntries sFC.importedEntries, sFC.state⟩
private def isTypeFormerTyE : Expr → Bool
  | .forallE _ _ b _ | .mdata _ b => isTypeFormerTyE b | .sort l => !l.isZero | _ => false
def collectNonStdIndsE (env : Environment) (sr : HashSet Name) (seeds : Array Name) :
    Array Name := Id.run do
  let isStd (n : Name) : Bool := (env.getModuleIdxFor? n).any fun mi =>
    env.header.moduleNames[mi.toNat]?.any fun m =>
      sr.contains m || #[`Lean, `Lake].contains m.getRoot
  let mut (q, vis, seenI, out) : Array Name × HashSet Name × HashSet Name × Array Name :=
    (seeds, {}, {}, #[])
  let addU (qs ds : Array Name) := ds.foldl (fun a d => if vis.contains d then a else a.push d) qs
  while !q.isEmpty do
    let x := q.back!; q := q.pop; if vis.contains x || isStd x then continue
    vis := vis.insert x
    match env.find? x with
    | some (.inductInfo iv) =>
      for ia in iv.all do if !seenI.contains ia && !isStd ia then
        seenI := seenI.insert ia; out := out.push ia
      q := addU q (iv.all.toArray ++ iv.type.getUsedConstants ++ iv.ctors.toArray)
    | some (.ctorInfo cv) => q := addU q (cv.type.getUsedConstants.push cv.induct)
    | some (.recInfo rv) => q := addU q rv.all.toArray
    | some (.defnInfo dv) => if isTypeFormerTyE dv.type then
        q := addU q (dv.type.getUsedConstants ++ dv.value.getUsedConstants)
    | some (.opaqueInfo ov) => if isTypeFormerTyE ov.type then q := addU q ov.type.getUsedConstants
    | _ => pure ()
  return out
private def indExtNamesE : Array Name := #[`Lean.Compiler.LCNF.ctorLayoutExt,
  `Lean.Compiler.LCNF.trivialStructureInfoExt, `Lean.Compiler.LCNF.impureTrivialStructureInfoExt,
  `Lean.Compiler.LCNF.monoTypeExt, `Lean.Compiler.LCNF.impureTypeExt]
partial def verifyCtorIrE (ce : Kernel.Environment) (c : Name) (isBoxed : Bool) (d : IR.Decl)
    (unbD? : Option IR.Decl := none) (lay? : Option CtorLayE := none)
    (sigBor? : Option (Array Bool) := none) : Bool :=
  match ce.find? c, lay? <|> computeCtorLayoutTyE ce c, d with
  | some (.ctorInfo cv), some (nO, nU, ss, flds, isTriv, enumTy?), .fdecl nm ps rty bd _ =>
    (ps.foldl (init := ({} : HashSet Nat)) fun s p => s.insert p.x.idx).size == ps.size &&
    sigBor?.all (· == ps.map (·.borrow)) &&
    let (relIdxs, numSc) := ((Array.range flds.size).filter (flds[·]!.1 != 3),
      (flds.filter (·.1 == 2)).size)
    let expRet? : Option IR.IRType := if isTriv then let fl := flds[relIdxs[0]!]!
        if fl.1 == 1 then some .usize else if fl.1 == 2 then some fl.2.2 else none else enumTy?
    if isBoxed && (nm matches .str _ "_boxed") then
      let isFullP := ps.size == cv.numParams + cv.numFields
      let trivObjBor := isTriv && flds[relIdxs[0]!]!.1 == 0 && unbD?.any fun ud => match ud with
        | .fdecl _ ups _ _ _ =>
          let ui := if ups.size == cv.numParams + cv.numFields then cv.numParams + relIdxs[0]!
            else 0
          ups[ui]?.any (·.borrow) && verifyCtorIrE ce c false ud none lay?
        | _ => false
      (isFullP || ps.size == relIdxs.size) && !ps.any (fun p => p.ty.isScalar || p.borrow) &&
      !rty.isScalar &&
      let (decOkPs, heapBoxPs, unbOkPs) : HashSet Nat × HashSet Nat × HashMap Nat IR.IRType :=
        (Array.range ps.size).foldl (init := ({}, {}, {})) fun (ds, hs, um) i =>
          let fl := if isFullP then
              if i < cv.numParams then (3, 0, .erased) else flds[i - cv.numParams]!
            else flds[relIdxs[i]!]!
          let px := ps[i]!.x.idx
          (if fl.1 != 0 || trivObjBor then ds.insert px else ds,
           if fl.1 == 1 || (fl.1 == 2 && (fl.2.2 == .uint64 || fl.2.2 == .float)) then hs.insert px
             else hs,
           if fl.1 == 1 then um.insert px .usize else if fl.1 == 2 then um.insert px fl.2.2 else um)
      let rec okB (unb : HashMap Nat (Nat × IR.IRType)) (res? : Option (Nat × Bool))
          (decs incs : HashSet Nat) : IR.FnBody → Bool
        | .vdecl x ty (.unbox v) k => res?.isNone && x.idx != v.idx &&
          unbOkPs[v.idx]? == some ty && okB (unb.insert x.idx (v.idx, ty)) res? decs incs k
        | .vdecl x ty (.fap f as) k => res?.isNone && (f == c || f == c.str "_redArg") &&
          (!trivObjBor || unbD?.any (·.name == f)) &&
          (match expRet? with | some et => ty == et | none => !ty.isScalar) &&
          let isFullA := isFullP && as.size == cv.numParams + cv.numFields
          (isFullA || as.size == relIdxs.size) && ((Array.range as.size).all fun i =>
            let (expP, fl) := if isFullA then
                (ps[i]!, if i < cv.numParams then (3, 0, .erased) else flds[i - cv.numParams]!)
              else (if isFullP then ps[cv.numParams + relIdxs[i]!]! else ps[i]!, flds[relIdxs[i]!]!)
            match fl.1, as[i]! with
            | 1, .var v => unb[v.idx]? == some (expP.x.idx, .usize)
            | 2, .var v => unb[v.idx]? == some (expP.x.idx, fl.2.2)
            | 0, .var v | 3, .var v => v.idx == expP.x.idx | 3, .erased => true | _, _ => false) &&
          okB unb (some (x.idx, expRet?.isSome)) decs incs k
        | .vdecl x ty (.box bt v) k => res? == some (v.idx, true) && expRet? == some bt &&
          !ty.isScalar && okB unb (some (x.idx, false)) decs incs k
        | .inc v n chk pers k => n == 1 && !pers && (chk || heapBoxPs.contains v.idx) &&
          res?.isNone && !incs.contains v.idx && ps.any (·.x == v) &&
          okB unb res? decs (incs.insert v.idx) k
        | .dec v n chk pers k => n == 1 && !pers && (chk || heapBoxPs.contains v.idx) &&
          res?.isSome && !decs.contains v.idx && res?.map (·.1) != some v.idx &&
          decOkPs.contains v.idx && okB unb res? (decs.insert v.idx) incs k
        | .ret (.var v) => res? == some (v.idx, false) | _ => false
      okB {} none {} {} bd
    else if nO == 0 && nU == 0 && ss == 0 then
      (ps.size == 0 || ps.size == cv.numParams + cv.numFields) && !ps.any (·.borrow) &&
      match enumTy?, bd with
      | some et, .vdecl x ty (.lit (.num n)) (.ret (.var v)) =>
        rty == et && ty == et && n == cv.cidx && v == x
      | none, .vdecl x ty (.ctor ci #[]) (.ret (.var v)) => !rty.isScalar && !ty.isScalar &&
        ci.cidx == cv.cidx && ci.size == 0 && ci.usize == 0 && ci.ssize == 0 && v == x
      | _, _ => false
    else
      let fldVar? : Option (Array (Option (IR.VarId × IR.IRType))) :=
        if ps.size == cv.numParams + cv.numFields then some ((Array.range flds.size).map fun i =>
            let p := ps[cv.numParams + i]!; some (p.x, p.ty))
        else if ps.size == relIdxs.size then some (Id.run do
            let mut (a, k) := (Array.replicate flds.size none, 0)
            for i in [:flds.size] do if flds[i]!.1 != 3 then
              let p := ps[k]!; a := a.set! i (some (p.x, p.ty)); k := k + 1
            return a) else none
      let borPs : HashSet Nat := ps.foldl (init := {}) fun s p =>
        if p.borrow && !p.ty.isScalar && !p.ty.isErased then s.insert p.x.idx else s
      fldVar?.any fun fvs =>
        let expBor (p : IR.Param) := isTriv && flds[relIdxs[0]!]!.1 == 0 &&
          fvs[relIdxs[0]!]!.map (·.1) == some p.x
        ps.all (fun p => p.borrow == expBor p) &&
        ((Array.range flds.size).all fun i => match flds[i]!, fvs[i]! with
          | (0, _, _), some (_, t) => !t.isScalar | (1, _, _), some (_, t) => t == .usize
          | (2, _, et), some (_, t) => t == et && scalarWidthE t > 0
          | (3, _, _), _ => true | _, _ => false) &&
        let rec okC (cv? : Option Nat) (sU sS incs : HashSet Nat) : IR.FnBody → Bool
          | .vdecl x _ (.ctor ci ys) k => !isTriv && cv?.isNone && ci.cidx == cv.cidx &&
            ci.size == nO && ci.usize == nU && ci.ssize == ss && ys.size == nO &&
            ((Array.range flds.size).all fun i => match flds[i]! with
              | (0, oI, _) => ys[oI]? == fvs[i]!.map (·.1 |> .var) | _ => true) &&
            okC (some x.idx) sU sS incs k
          | .uset x uI v k => cv? == some x.idx && !sU.contains uI && ((Array.range flds.size).any
            fun i => flds[i]!.1 == 1 && flds[i]!.2.1 == uI && fvs[i]!.map (·.1) == some v) &&
            okC cv? (sU.insert uI) sS incs k
          | .sset x nOff bOff v ty k => cv? == some x.idx && nOff == nO + nU && !sS.contains bOff
            && scalarWidthE ty > 0 && bOff + scalarWidthE ty <= ss && ((Array.range flds.size).any
            fun i => flds[i]! == (2, bOff, ty) && fvs[i]! == some (v, ty)) &&
            okC cv? sU (sS.insert bOff) incs k
          | .inc v n chk pers k => n == 1 && chk && !pers && borPs.contains v.idx &&
            !incs.contains v.idx && okC cv? sU sS (incs.insert v.idx) k
          | .ret (.var rv) => incs.size == borPs.size && (if isTriv then
              cv?.isNone && fvs[relIdxs[0]!]!.map (·.1) == some rv &&
              (let fl := flds[relIdxs[0]!]!; if fl.1 == 0 then !rty.isScalar else rty == fl.2.2)
            else !rty.isScalar && cv? == some rv.idx && sU.size == nU && sS.size == numSc)
          | _ => false
        okC none {} {} {} bd
  | _, _, _ => false
def chkIndExtForE (env : Environment) (sr : HashSet Name) (getModIR : Nat → Array IR.Decl)
    (getSigBor? : Name → Option (Array Bool) := fun _ => none) : IO (Option Name) := do
  let (e0, cP, ms) := (env.setExporting false, env.checked.get, env.header.moduleNames)
  let mut (found, monoChk, ctorChk) : Nat × Array (Name × Name × Expr) ×
      Array (Name × Name × Bool × IR.Decl × Option IR.Decl) := (0, #[], #[])
  for x in (← persistentEnvExtensionsRef.get) do
    let nm := privateToUserName x.name; if !indExtNamesE.contains nm then continue
    found := found + 1
    if nm == `Lean.Compiler.LCNF.monoTypeExt then
      for i in [:ms.size] do if !sr.contains ms[i]! then
        for es in #[Compiler.LCNF.monoTypeExt.getModuleEntries env i,
            Compiler.LCNF.monoTypeExt.getModuleIREntries env i] do
          let mut sn : HashSet Name := {}
          for (k, ty) in es do
            if sn.contains k then return some ms[i]! else sn := sn.insert k
            match e0.find? k with
            | some (.inductInfo _) | some (.ctorInfo _) =>
              if env.getModuleIdxFor? k != some i then return some ms[i]!
            | some _ =>
              if env.getModuleIdxFor? k != some i &&
                  (env.getModuleIdxFor? k).all (fun oi => ms[oi.toNat]?.any sr.contains) then
                return some ms[i]!
              monoChk := monoChk.push (ms[i]!, k, ty)
            | none => return some ms[i]!
      for (k, ty) in (Compiler.LCNF.monoTypeExt.getState env).toList do match e0.find? k with
        | some (.inductInfo _) | some (.ctorInfo _) =>
          if (env.getModuleIdxFor? k).isSome then return some env.header.mainModule
        | some _ => monoChk := monoChk.push (env.header.mainModule, k, ty)
        | none => return some env.header.mainModule
    else
      let some rep := x.toEnvExtension.replay? | return some nm
      let initSt ← x.toEnvExtension.mkInitial
      for i in [:ms.size] do if !sr.contains ms[i]! then
        let cns := (env.header.moduleData[i]?.elim #[] (·.constNames)).toList
        for es in #[x.getModuleEntries env i, x.getModuleIREntries env i] do if !es.isEmpty then
          let kept := (rep initSt { initSt with state := es.foldl x.addEntryFn initSt.state }
            cns initSt).state
          if (x.exportEntriesFn e0 kept).private.size != es.size then return some ms[i]!
      let locEs := (x.exportEntriesFn e0 (x.toEnvExtension.getState (asyncMode := .sync)
        env).state).private
      if !locEs.isEmpty then
        let kept := (rep initSt { initSt with state := locEs.foldl x.addEntryFn initSt.state }
          (e0.constants.map₂.toList.map (·.1)) initSt).state
        if (x.exportEntriesFn e0 kept).private.size != locEs.size then
          return some env.header.mainModule
  let addCtor (m : Name) (d : IR.Decl) (acc : Array (Name × Name × Bool × IR.Decl × Option IR.Decl))
      :=
    let c := match d.name with
      | .str (.str p "_redArg") "_boxed" | .str p "_redArg" | .str p "_boxed" => p | u => u
    if cP.find? c matches some (.ctorInfo _) then
      let (isB, uD?) := match d.name with
        | .str p "_boxed" => (true, IR.findEnvDecl env p) | _ => (false, none)
      acc.push (m, c, isB, d, uD?)
    else acc
  for i in [:ms.size] do if !sr.contains ms[i]! then
    for d in getModIR i do ctorChk := addCtor ms[i]! d ctorChk
  for d in IR.getDecls env do ctorChk := addCtor env.header.mainModule d ctorChk
  if !monoChk.isEmpty || !ctorChk.isEmpty then
    let need := #[`reducibilityCore, `reducibilityExtra, `Lean.Meta.Match.Extension.extension,
      `Lean.structureExt, `Lean.projectionFnInfoExt]
    let eH0 ← (← persistentEnvExtensionsRef.get).foldlM (init := e0) fun acc y => do
      if !need.contains (privateToUserName y.name) then return acc
      let ee := y.toEnvExtension; let s := ee.getState (asyncMode := .sync) acc
      let st1 := (y.exportEntriesFn e0 s.state).private.foldl y.addEntryFn
        (← y.addImportedFn s.importedEntries ⟨acc, {}⟩)
      pure <| ee.setState (asyncMode := .sync) (log := .unlogged) acc ⟨s.importedEntries, st1⟩
    let eeB := Compiler.LCNF.baseTypeExt.toEnvExtension
    let eH := eeB.setState (asyncMode := .sync) (log := .unlogged) eH0 ([], {})
    let ctx : Core.Context := { fileName := "<mono>", fileMap := default, maxHeartbeats := 0 }
    let bad? ← try (·.1) <$> (Core.CoreM.toIO (ctx := ctx) (s := { env := eH })) do
      for (m, k, ty) in monoChk do
        let some ci := eH.find? k | return some m
        if (← Meta.MetaM.run' do toMonoTyE 1024 (← Compiler.LCNF.toLCNFType ci.type)) != some ty
          then return some m
      for (m, c, isB, d, uD?) in ctorChk do
        let some lay ← ctorLayCoreE c | return some m
        if !verifyCtorIrE cP c isB d uD? (some lay) (getSigBor? d.name) then return some m
      return none
      catch _ => pure (some (if h : 0 < monoChk.size then monoChk[0].1 else ctorChk[0]!.1))
    if bad?.isSome then return bad?
  return if found != indExtNamesE.size then some `indExtMissing else none
def filterMetaCompExtsE {σ : Type} [Inhabited σ]
    (ncExt : PersistentEnvExtension (Name × NoConfusionInfo) (Name × NoConfusionInfo) σ)
    (env : Environment) (srE : HashSet Name) : IO Environment := do
  let (cP, mns) := (env.checked.get, env.header.moduleNames)
  let filt {α β τ} [Inhabited τ] (x : PersistentEnvExtension α β τ) (p : α → Bool)
      (e : Environment) : IO Environment := do
    let ee := x.toEnvExtension; let s := ee.getState (asyncMode := .sync) e
    let xes := s.importedEntries.mapIdx fun i a =>
      if mns[i]?.any srE.contains then a else a.filter p
    pure <| ee.setState (asyncMode := .sync) (log := .unlogged) e
      ⟨xes, ← x.addImportedFn xes ⟨e, {}⟩⟩
  let e1 ← filt ncExt (fun (n, z) => isGenuineNoConfE env cP n z) env
  let e2 ← filt projectionFnInfoExt.toPersistentEnvExtension
    (fun (n, z) => isGenuineProjFnE env cP n z) e1
  filt auxRecExt (fun n => match n with
    | .str d "casesOn" => (cP.find? d matches some (.inductInfo _)) &&
        env.getModuleIdxFor? n == env.getModuleIdxFor? d
    | _ => isValidAuxRecEntryE env cP n) e2
def filterMonoIndE (env : Environment) (isClr : Nat → Bool) : IO Environment := do
  let (ee, cP) := (Compiler.LCNF.monoTypeExt.toEnvExtension, env.checked.get)
  let xes := (ee.getState (asyncMode := .sync) env).importedEntries.mapIdx fun mi a =>
    if !isClr mi then a else a.filter fun (k, _) =>
      cP.find? k matches some (.inductInfo _) | some (.ctorInfo _)
  pure <| ee.setState (asyncMode := .sync) (log := .unlogged) env
    ⟨xes, ← Compiler.LCNF.monoTypeExt.addImportedFn xes ⟨env, {}⟩⟩
def clearScopedPExtsE (env : Environment) (isClrMod : Nat → Bool) : IO Environment := do
  let (clrAll, clrLoc) := (`Lean.IR.UnboxResult.unboxAttr,
    #[Name.mkStr3 "Lean" "IR" "declMapExt"] ++ indExtNamesE)
  let e1 ← (← persistentEnvExtensionsRef.get).foldlM (init := env) fun acc x => do
    let n := privateToUserName x.name; if n != clrAll && !clrLoc.contains n then return acc
    let ee := x.toEnvExtension; let s := ee.getState (asyncMode := .sync) acc
    let xes := if n == clrAll then
        s.importedEntries.mapIdx fun mi a => if isClrMod mi then #[] else a else s.importedEntries
    pure <| ee.setState (asyncMode := .sync) (log := .unlogged) acc
      ⟨xes, ← x.addImportedFn xes ⟨acc, {}⟩⟩
  filterMonoIndE e1 isClrMod
def compileClrIndsE (compileInds : Array Name → CoreM Unit) (env : Environment) (sr : HashSet Name)
    (seeds : Array Name) : IO (Option Environment) := do
  let indArr := (collectNonStdIndsE env sr seeds).filter fun ia => (env.getModuleIdxFor? ia).isNone
  if indArr.isEmpty then return some env
  let ctx : Core.Context := { fileName := "<ind-cmp>", fileMap := default, maxHeartbeats := 0 }
  try pure (some (← (Core.CoreM.toIO (ctx := ctx) (s := { env })) (compileInds indArr)).2.env)
  catch _ => pure none
end
end AuditAxiomsCEmit
