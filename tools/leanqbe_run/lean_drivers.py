#!/usr/bin/env python3
"""Ephemeral single-ISA Lean 4 driver templates for `leanqbe_run.py`."""

from __future__ import annotations


def lean_str_lit(text: str) -> str:
    """Encode a Python string as a valid Lean 4 string literal."""
    out: list[str] = ['"']
    for ch in text:
        code = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif code < 0x20:
            out.append(f"\\x{code:02x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


DISCOVER_ELAB_SNIPPET = r"""
open Lean Meta Elab in
elab "lqbe_discover_mod! " modName:str declOpt:str : term => do
  let env ← getEnv
  let wantDecl := declOpt.getString
  let modTy := Lean.mkConst ``LeanQbe.T.Module
  let fnTy := Lean.mkConst ``LeanQbe.T.Fn
  let listFnTy ← mkAppM ``List #[fnTy]
  let cands : List Name ←
    if modName.getString.isEmpty then
      pure (env.constants.map₂.toList.map (·.1))
    else
      let targetMod := modName.getString.toName
      let some modIdx := env.getModuleIdx? targetMod
        | throwError s!"module '{targetMod}' not found in environment"
      pure (env.header.moduleData[modIdx]!).constNames.toList
  let mut modHits : Array Name := #[]
  let mut listHits : Array Name := #[]
  let mut fnHits : Array Name := #[]
  for nm in cands do
    if nm.isInternalDetail then continue
    if nm == `_lqbeTargetFns then continue
    if !wantDecl.isEmpty then
      let s := nm.toString
      if s != wantDecl && !s.endsWith ("." ++ wantDecl) then continue
    let some ci := env.find? nm | continue
    if ← isDefEq ci.type modTy then
      modHits := modHits.push nm
    else if ← isDefEq ci.type listFnTy then
      listHits := listHits.push nm
    else if ← isDefEq ci.type fnTy then
      fnHits := fnHits.push nm
  if let some m := modHits[0]? then
    return mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) (Lean.mkConst m)
  if let some l := listHits[0]? then
    return Lean.mkConst l
  if !fnHits.isEmpty then
    return ← mkListLit fnTy (fnHits.toList.map Lean.mkConst)
  let scope := if modName.getString.isEmpty then "input .lean file" else modName.getString
  if !wantDecl.isEmpty then
    throwError s!"declaration '{wantDecl}' (Module / List Fn / Fn) not found in {scope}"
  throwError s!"no public Module, List Fn, or Fn declarations found in {scope}"
"""


def arch_imports_and_exprs(arch: str, loop_align: bool) -> tuple[list[str], str, str, str]:
    """Return single-ISA imports and printer/ELF64 callbacks for `'x64'` or `'arm64'`."""
    align_lit = "true" if loop_align else "false"
    if arch == "x64":
        imports = [
            "LeanQbe.T.Amd64.Isa",
            "LeanQbe.T.Amd64.PrintATTAlign",
            "LeanQbe.T.Amd64.AsmV2.ElfLower",
            "Kraken.X64.PrintATT",
        ]
        isa_lt = "LeanQbe.T.Amd64.x64Isa LeanQbe.T.Amd64.x64LegalTarget"
        printer_expr = (
            "(fun code => (if "
            + align_lit
            + " then LeanQbe.T.Amd64.toATTAligned code"
            + ' else Kraken.X64.toATT code) ++ "\\n")'
        )
        elf_expr = (
            "(fun globals code => "
            f"LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64 globals code {align_lit} true)"
        )
    else:
        imports = [
            "LeanQbe.T.Arm64.Isa",
            "LeanQbe.T.Arm64.PrintAlign",
            "LeanQbe.T.Arm64.AsmV2.ElfLower",
        ]
        isa_lt = "LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget"
        printer_expr = (
            '(fun code => ".p2align 2\\n" ++ (if '
            + align_lit
            + " then LeanQbe.T.Arm64.toAsmAligned code"
            + ' else LeanQbe.T.Arm64.toAsm code) ++ "\\n")'
        )
        elf_expr = (
            "(fun globals code => "
            f"LeanQbe.T.Arm64.AsmV2.assembleDirectivesToElf64 globals code {align_lit} true)"
        )
    return imports, isa_lt, printer_expr, elf_expr


_COMPILE_TAIL_TEMPLATE = r"""
def runEmit (fns : List LeanQbe.T.Fn) : IO UInt32 := do
  if fns.isEmpty then
    IO.eprintln "compile error: module contains zero functions"
    return 1
  match LeanQbe.T.Driver.parseOptFlags {} __OPT_SPEC__ with
  | .error e =>
    IO.eprintln s!"compile error: {e}"
    return 2
  | .ok optCfg =>
    let fns' :=
      if optCfg.enableEarly then (LeanQbe.T.Module.optInline { fns := fns }).fns else fns
    match LeanQbe.T.Driver.compileFnsWith optCfg __ISA_LT__ fns' with
    | .error e =>
      IO.eprintln s!"compile error: {e}"
      return 1
    | .ok code =>
      if __IS_ASM__ then
        let asm := LeanQbe.T.Driver.emitAsm __PRINTER__ fns' code
        LeanQbe.T.Driver.writeTextOut (__OUT_EXPR__) asm
        return 0
      else
        let globals := fns'.map (·.name)
        match (__ELF_EMIT__) globals code with
        | .error e =>
          IO.eprintln s!"ELF64 lowering error: {e}"
          return 1
        | .ok bytes =>
          match (__OUT_EXPR__ : Option String) with
          | some p =>
            IO.FS.writeBinFile p bytes
            return 0
          | none =>
            IO.eprintln "ELF64 output path missing"
            return 2
"""


def emit_compile_tail_lean(
    arch: str,
    fmt: str,
    out_path: str | None,
    opt_spec: str,
    loop_align: bool,
) -> tuple[list[str], str]:
    """Build single-ISA `runEmit` tail for `leanqbe_run.py compile`."""
    arch_imps, isa_lt, printer_expr, elf_expr = arch_imports_and_exprs(arch, loop_align)
    out_expr = f"some {lean_str_lit(out_path)}" if out_path is not None else "none"
    tail = (
        _COMPILE_TAIL_TEMPLATE.replace("__OPT_SPEC__", lean_str_lit(opt_spec))
        .replace("__ISA_LT__", isa_lt)
        .replace("__IS_ASM__", "true" if fmt == "asm" else "false")
        .replace("__PRINTER__", printer_expr)
        .replace("__ELF_EMIT__", elf_expr)
        .replace("__OUT_EXPR__", out_expr)
    )
    return arch_imps, tail


_WASM_CHECK_BODY = r"""
private def jEsc (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ => acc.push c) ""

private def jStr (s : String) : String := "\"" ++ jEsc s ++ "\""
private def jBool (b : Bool) : String := if b then "true" else "false"
private def jOptStr : Option String → String | none => "null" | some s => jStr s
private def jOptNat : Option Nat → String | none => "null" | some n => toString n
private def vtyStr : WValTy → String | .i32 => "i32" | .i64 => "i64"
private def jStrList (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map jStr) ++ "]"

private def collectWasmCallees (m : WModule) : List WInstr → List String
  | [] => []
  | i :: rest =>
    let hd := match i with
      | .call idx => match m.funcs[idx]? with | some f => [f.name] | none => []
      | .block _ b | .loop _ b => collectWasmCallees m b
      | .if_ _ t e => collectWasmCallees m t ++ collectWasmCallees m e
      | _ => []
    hd ++ collectWasmCallees m rest

__ASM_BLOCK__

def inspectWModule (pipeline : String) (wm : WModule) (asmOut : String) : IO (UInt32 × String) := do
  let valOk := validateModule wm
  if !valOk then
    return (1, "{\"ok\":false,\"stage\":\"validate\",\"pipeline\":" ++ jStr pipeline ++
      ",\"error\":\"validateModule rejected Wasm module\"}")
  let qm := lowerModule wm
  let directAcyclic := qm.checkAcyclic
  let names := (wm.funcs.map WFunc.name).toArray
  let calls := (wm.funcs.map fun f => (collectWasmCallees wm f.body).eraseDups).toArray
  let (topoOk, orderAcyclic, orderedFns, cycNote) :=
    match topoOrderIndices names calls with
    | .ok ord =>
      let wAcyc := wasmOrderAcyclic wm ord
      let ofns := (ord.filterMap (fun i => wm.funcs[i]?)).map (lowerFn wm)
      (true, wAcyc, ofns, none)
    | .error cycErr =>
      (false, false, qm.fns, some cycErr)
  let hasMem := wm.memory.isSome
  let initPages := (wm.memory.map (·.initPages)).getD 0
  let maxPages := wm.memory.bind (·.maxPages)
  let sfiThm :=
    if pipeline == "core" then "LeanQbe.Claims.Core.WasmSfi.decodeAndLowerWasm_semScc"
    else if wm.auxBytes == 0 then "LeanQbe.Claims.Core.WasmSfi.decodeNormalizeAndLowerWasm_semScc"
    else "LeanQbe.Claims.Core.WasmSfi.decodeNormalizeAndLowerWasm_state_semScc"
  let (asmDone, asmErr) ← emitOptionalAsm orderedFns asmOut
  if asmErr.isSome then
    return (1, "{\"ok\":false,\"stage\":\"asm\",\"pipeline\":" ++ jStr pipeline ++
      ",\"error\":" ++ jOptStr asmErr ++ "}")
  let funcsJson := "[" ++ String.intercalate "," (wm.funcs.map fun f =>
    let ft := (wm.types[f.typeIdx]?).getD {}
    "{\"name\":" ++ jStr f.name ++
    ",\"params\":" ++ jStrList (ft.params.map vtyStr) ++
    ",\"results\":" ++ jStrList (ft.results.map vtyStr) ++ "}") ++ "]"
  let rep := "{\"ok\":true,\"pipeline\":" ++ jStr pipeline ++
    ",\"validate_ok\":true,\"sfi_isolated\":true" ++
    ",\"sfi_theorem\":" ++ jStr sfiThm ++
    ",\"has_memory\":" ++ jBool hasMem ++
    ",\"init_pages\":" ++ toString initPages ++
    ",\"max_pages\":" ++ jOptNat maxPages ++
    ",\"aux_bytes\":" ++ toString wm.auxBytes ++
    ",\"globals_count\":" ++ toString wm.globals.length ++
    ",\"data_segments\":" ++ toString wm.dataSegs.length ++
    ",\"direct_acyclic\":" ++ jBool directAcyclic ++
    ",\"topo_acyclic\":" ++ jBool (topoOk && orderAcyclic) ++
    ",\"cycle_info\":" ++ jOptStr cycNote ++
    ",\"asm_emitted\":" ++ jBool asmDone ++
    ",\"functions\":" ++ funcsJson ++ "}"
  return (0, rep)

def main (args : List String) : IO UInt32 := do
  let [wasmPath, mode, outJson, asmOut] := args
    | do IO.eprintln "usage: wasm_check_driver <wasm> <mode> <json> <asm>"; return 2
  let bs ← IO.FS.readBinFile wasmPath
  let (rc, payload) ←
    if mode == "core" then
      match decodeWasmBytes bs with
      | .ok wm => inspectWModule "core" wm asmOut
      | .error e =>
        pure (1, "{\"ok\":false,\"stage\":\"decode\",\"pipeline\":\"core\",\"error\":" ++
          jStr e ++ "}")
    else if mode == "normalize" then
      match decodeNormalizeWasm {} bs with
      | .ok wm => inspectWModule "normalize" wm asmOut
      | .error e =>
        pure (1, "{\"ok\":false,\"stage\":\"normalize\",\"pipeline\":\"normalize\",\"error\":" ++
          jStr e ++ "}")
    else
      match decodeWasmBytes bs with
      | .ok wm =>
        if validateModule wm then inspectWModule "core" wm asmOut
        else
          match decodeNormalizeWasm {} bs with
          | .ok nwm => inspectWModule "normalize" nwm asmOut
          | .error e =>
            pure (1, "{\"ok\":false,\"stage\":\"validate\",\"pipeline\":\"auto\",\"error\":" ++
              jStr e ++ "}")
      | .error coreErr =>
        match decodeNormalizeWasm {} bs with
        | .ok nwm => inspectWModule "normalize" nwm asmOut
        | .error normErr =>
          pure (1, "{\"ok\":false,\"stage\":\"decode\",\"pipeline\":\"auto\",\"error\":" ++
            jStr (coreErr ++ " (normalize: " ++ normErr ++ ")") ++ "}")
  IO.FS.writeFile outJson (payload ++ "\n")
  return rc
"""


def build_wasm_check_lean(arch: str | None) -> tuple[list[str], str]:
    """Build ephemeral Lean 4 `wasm-check` driver source and required Lake targets."""
    req_targets = [
        "LeanQbe.T.Wasm.Pipeline",
        "LeanQbe.T.Wasm.OrderAcyclic",
        "LeanQbe.T.TopoSort",
    ]
    arch_imps: list[str] = []
    asm_block = (
        "def emitOptionalAsm (_fns : List Fn) (_asmOut : String) : "
        "IO (Bool × Option String) := pure (false, none)"
    )
    if arch is not None:
        arch_imps, isa_lt, printer_expr, _ = arch_imports_and_exprs(arch, True)
        arch_imps.insert(0, "LeanQbe.T.Driver")
        req_targets.append("Main" if arch == "x64" else "MainArm64")
        asm_block = (
            "def emitOptionalAsm (fns : List Fn) (asmOut : String) : "
            "IO (Bool × Option String) := do\n"
            "  if asmOut.isEmpty then return (false, none)\n"
            f"  match LeanQbe.T.Driver.compileFns {isa_lt} fns with\n"
            "  | .error e => return (false, some e)\n"
            "  | .ok code =>\n"
            f"    let txt := LeanQbe.T.Driver.emitAsm {printer_expr} fns code\n"
            "    IO.FS.writeFile asmOut txt\n"
            "    return (true, none)"
        )

    src = "\n".join([
        "import LeanQbe.T.Wasm.Pipeline",
        "import LeanQbe.T.Wasm.OrderAcyclic",
        "import LeanQbe.T.TopoSort",
        *(f"import {m}" for m in arch_imps),
        "open LeanQbe.T LeanQbe.T.Wasm",
        _WASM_CHECK_BODY.replace("__ASM_BLOCK__", asm_block),
    ])
    return req_targets, src


_VM_RUNNER_TEMPLATE = r"""
def valToU64 : {t : Ty} → Val t → Option UInt64
  | .bool, b => some (if b then 1 else 0)
  | .bits n, bv => if n ≤ 64 then some (UInt64.ofNat bv.toNat) else none
  | _, _ => none

def mkValFromNat : (t : Ty) → Nat → Option ((t' : Ty) × Val t')
  | .bool, n => some ⟨.bool, n != 0⟩
  | .bits w, n => if w ≤ 64 then some ⟨.bits w, BitVec.ofNat w n⟩ else none
  | _, _ => none

def collectRets : {rs : List Ty} → Tup Val rs → List String
  | [], () => []
  | _ :: _, (v, vs) =>
    let s := match valToU64 v with | some u => toString u.toNat | none => "<non-scalar>"
    s :: collectRets vs

def putLe64 (ba : ByteArray) (off : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut b := ba
  for k in [0:8] do
    b := b.set! (off + k) (UInt8.ofNat ((v.toNat >>> (8 * k)) &&& 0xff))
  return b

def runFnsInVm (fns : List Fn) (isWasm : Bool) (initPages : Nat)
    (dataSegs : List (Nat × ByteArray)) : IO UInt32 := do
  if fns.isEmpty then
    IO.eprintln "run error: module has no functions"
    return 1
  let wantName := __WANT_FN__
  let targetFn? :=
    if wantName.isEmpty then fns.getLast?
    else fns.find? (fun f => f.name == wantName)
  let some fn := targetFn?
    | do
      IO.eprintln s!"run error: function '{wantName}' not found (available: {fns.map (·.name)})"
      return 2
  let rawNums : List Nat := __RAW_ARGS__
  let fm := LeanQbe.T.Native.FlatModule.ofModule { fns := fns }
  let tf := LeanQbe.T.Native.FlatFn.ofFn fn
  if isWasm then
    let pages := Nat.max initPages __MIN_PAGES__
    let capBytes := pages * 65536
    let userParams := fn.as.drop 2
    if rawNums.length != userParams.length then
      IO.eprintln (s!"run error: Wasm '{fn.name}' expects {userParams.length} arg(s), " ++
        s!"got {rawNums.length}")
      return 2
    let arena0 := LeanQbe.T.Native.ArenaMem.init #[] #[64, capBytes]
    let (ctxBase, ctxBytes0) := arena0.regions[0]!
    let (memBase, memBytes0) := arena0.regions[1]!
    let initLen := UInt64.ofNat (initPages * 65536)
    let capU64 := UInt64.ofNat capBytes
    let mut ctxBuf := ctxBytes0
    ctxBuf := putLe64 ctxBuf 0 memBase
    ctxBuf := putLe64 ctxBuf 8 initLen
    ctxBuf := putLe64 ctxBuf 16 capU64
    let mut memBuf := memBytes0
    for (off, seg) in dataSegs do
      for k in [0:seg.size] do
        if off + k < memBuf.size then
          memBuf := memBuf.set! (off + k) (seg.get! k)
    let arena := { arena0 with regions := #[(ctxBase, ctxBuf), (memBase, memBuf)] }
    let mut vs : Array ((t : Ty) × Val t) := #[
      ⟨i64, ctxBase.toBitVec⟩,
      ⟨i64, BitVec.ofNat 64 __FUEL__⟩
    ]
    for (pty, num) in userParams.zip rawNums do
      let some entry := mkValFromNat pty num
        | do IO.eprintln "run error: unsupported parameter type"; return 1
      vs := vs.push entry
    match LeanQbe.T.Native.interpFlatFast fm __FUEL__ [] vs tf.body arena with
    | .ok rets _ =>
      let vals := collectRets rets
      let status := vals[0]?.getD "0"
      let results := vals.drop 2
      if __IS_JSON__ then
        IO.println ("{\"ok\":true,\"fn\":\"" ++ fn.name ++ "\",\"wasm_status\":" ++
          status ++ ",\"results\":[" ++ String.intercalate "," results ++ "]}")
      else if status != "0" then
        IO.eprintln s!"wasm trap (status={status}) in {fn.name}"
        return 1
      else
        IO.println (String.intercalate " " results)
      return 0
    | .outOfFuel => IO.eprintln "run error: interpreter fuel exhausted"; return 1
    | .ub => IO.eprintln "run error: interpreter hit undefined behavior / trap"; return 1
    | .exit sym _ _ => IO.eprintln s!"run error: exited via {sym}"; return 1
  else
    if rawNums.length != fn.as.length then
      IO.eprintln s!"run error: '{fn.name}' expects {fn.as.length} arg(s), got {rawNums.length}"
      return 2
    let arena := LeanQbe.T.Native.ArenaMem.init #[] #[__SCRATCH_BYTES__]
    let mut vs : Array ((t : Ty) × Val t) := #[]
    for (pty, num) in fn.as.zip rawNums do
      let some entry := mkValFromNat pty num
        | do IO.eprintln "run error: unsupported non-scalar parameter type"; return 1
      vs := vs.push entry
    match LeanQbe.T.Native.interpFlatFast fm __FUEL__ [] vs tf.body arena with
    | .ok rets _ =>
      let vals := collectRets rets
      if __IS_JSON__ then
        IO.println ("{\"ok\":true,\"fn\":\"" ++ fn.name ++ "\",\"results\":[" ++
          String.intercalate "," vals ++ "]}")
      else
        IO.println (String.intercalate " " vals)
      return 0
    | .outOfFuel => IO.eprintln "run error: interpreter fuel exhausted"; return 1
    | .ub => IO.eprintln "run error: interpreter hit undefined behavior / hlt"; return 1
    | .exit sym _ _ => IO.eprintln s!"run error: exited via {sym}"; return 1
"""


def emit_vm_runner_tail(
    want_fn: str,
    u64_args: list[int],
    fuel: int,
    mem_pages: int,
    as_json: bool,
) -> str:
    """Build `runFnsInVm` tail for `leanqbe_run.py run`."""
    min_pages = max(1, mem_pages)
    args_lean = "[" + ", ".join(str(v) for v in u64_args) + "]"
    return (
        _VM_RUNNER_TEMPLATE.replace("__WANT_FN__", lean_str_lit(want_fn))
        .replace("__RAW_ARGS__", args_lean)
        .replace("__MIN_PAGES__", str(min_pages))
        .replace("__SCRATCH_BYTES__", str(min_pages * 65536))
        .replace("__FUEL__", str(max(1, fuel)))
        .replace("__IS_JSON__", "true" if as_json else "false")
    )
