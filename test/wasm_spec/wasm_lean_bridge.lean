import LeanQbe.T.Wasm.Decode
import LeanQbe.T.Wasm.Normalize
import LeanQbe.T.Wasm.Safety
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign

/-!
# M0 Wasm-to-x64 Lean Bridge (`wasm_lean_bridge.lean`)

Batch driver invoked via:
`lake env lean --run test/wasm_spec/wasm_lean_bridge.lean <manifest.tsv> <out.json>`.
For each `.wasm` binary in `<manifest.tsv>`, exercises BOTH `T/Wasm`'s strict core pipeline
(`decodeWasmBytes` -> `validateModule` -> `lowerModule` -> x64 asm) and normalizer pipeline
(`decodeRawWasmBytes` -> `normalizeRawModule` -> `validateModule` -> `lowerModule` -> x64 asm),
emitting assembly files and a structured JSON report for `run_wast_diff.py`.
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Amd64

private def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      if c.toNat < 0x20 then
        acc ++ s!"\\u00{String.ofList (Nat.toDigits 16 c.toNat)}"
      else
        acc.push c) ""

private def jStr (s : String) : String := s!"\"{jsonEscape s}\""
private def jBool (b : Bool) : String := if b then "true" else "false"
private def jOptStr : Option String → String
  | none => "null"
  | some s => jStr s
private def jOptNat : Option Nat → String
  | none => "null"
  | some n => toString n

private def valTyStr : WValTy → String
  | .i32 => "i32"
  | .i64 => "i64"

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

private def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut out := ""
  for i in [0:bs.size] do
    let b := (bs.get! i).toNat
    out := out.push (hexDigit (b >>> 4))
    out := out.push (hexDigit (b &&& 0xf))
  return out

private def dataSegJson (seg : WDataSeg) : String :=
  "{\"offset\":" ++ toString seg.offset.toNat ++
  ",\"hex\":" ++ jStr (bytesToHex seg.data) ++ "}"

private def auxInitJson (e : UInt32 × WValTy × BitVec 64) : String :=
  let (off, ty, val) := e
  "{\"offset\":" ++ toString off.toNat ++
  ",\"ty\":" ++ jStr (valTyStr ty) ++
  ",\"val\":" ++ toString val.toNat ++ "}"

private def jStrList (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map jStr) ++ "]"

private def isSafeAsmSym (s : String) : Bool :=
  !s.isEmpty && !s.startsWith "." &&
    s.all (fun c => c.isAlphanum || c == '_' || c == '.')

private def funcJson (wm : WModule) (f : WFunc) : String :=
  let ft := (wm.types[f.typeIdx]?).getD {}
  let ps := jStrList (ft.params.map valTyStr)
  let rs := jStrList (ft.results.map valTyStr)
  "{\"name\":" ++ jStr f.name ++ ",\"params\":" ++ ps ++ ",\"results\":" ++ rs ++ "}"

private def compileModToAsm (qm : Module) : Except String String := do
  let mut parts : Array String := #[]
  for f in qm.fns do
    if !isSafeAsmSym f.name then
      throw s!"unsafe asm symbol name: {f.name}"
    let ds ← Driver.compileFnFlat x64Isa x64LegalTarget f
    let s := toATTAligned ds
    if !s.isEmpty then parts := parts.push s
  let hdr := ".text\n" ++ String.join (qm.fns.map fun f => s!".globl {f.name}\n")
  .ok (hdr ++ String.intercalate "\n" parts.toList ++
    "\n.section .note.GNU-stack,\"\",@progbits\n")

private def runCoreDecode (bs : ByteArray) (asmPath : String) : IO String := do
  let decRes := decodeWasmBytes bs
  match decRes with
  | .error e =>
    return "{\"decode_ok\":false,\"decode_err\":" ++ jStr e ++
      ",\"validate_ok\":false,\"asm_ok\":false}"
  | .ok wm =>
    let valOk := validateModule wm
    let hasMem := wm.memory.isSome
    let initPages := (wm.memory.map (·.initPages)).getD 0
    let maxPages := wm.memory.bind (·.maxPages)
    let funcsJ := "[" ++ String.intercalate "," (wm.funcs.map (funcJson wm)) ++ "]"
    if !valOk then
      return "{\"decode_ok\":true,\"validate_ok\":false,\"asm_ok\":false" ++
        ",\"has_mem\":" ++ jBool hasMem ++ ",\"init_pages\":" ++ toString initPages ++
        ",\"max_pages\":" ++ jOptNat maxPages ++ ",\"funcs\":" ++ funcsJ ++ "}"
    let qm := lowerModule wm
    let dataSegsJ := "[" ++ String.intercalate "," (wm.dataSegs.map dataSegJson) ++ "]"
    let auxInitsJ := "[" ++ String.intercalate "," (wm.auxInits.map auxInitJson) ++ "]"
    let (asmOk, asmErr) ← match compileModToAsm qm with
      | .ok asmTxt => do
        IO.FS.writeFile asmPath asmTxt
        pure (true, none)
      | .error e => pure (false, some e)
    return "{\"decode_ok\":true,\"validate_ok\":true,\"asm_ok\":" ++ jBool asmOk ++
      ",\"asm_err\":" ++ jOptStr asmErr ++
      ",\"asm_path\":" ++ (if asmOk then jStr asmPath else "null") ++
      ",\"has_mem\":" ++ jBool hasMem ++ ",\"init_pages\":" ++ toString initPages ++
      ",\"max_pages\":" ++ jOptNat maxPages ++
      ",\"aux_bytes\":" ++ toString wm.auxBytes ++
      ",\"aux_inits\":" ++ auxInitsJ ++
      ",\"data_segs\":" ++ dataSegsJ ++
      ",\"globals_count\":" ++ toString wm.globals.length ++
      ",\"funcs\":" ++ funcsJ ++ "}"

private def runNormalize (bs : ByteArray) (asmPath : String) : IO String := do
  match decodeRawWasmBytes bs with
  | .error e =>
    return "{\"raw_decode_ok\":false,\"raw_decode_err\":" ++ jStr e ++
      ",\"norm_ok\":false,\"validate_ok\":false,\"asm_ok\":false}"
  | .ok raw =>
    match normalizeRawModule {} raw with
    | .error e =>
      return "{\"raw_decode_ok\":true,\"norm_ok\":false,\"norm_err\":" ++ jStr e ++
        ",\"validate_ok\":false,\"asm_ok\":false}"
    | .ok wm =>
      let valOk := validateModule wm
      let hasMem := wm.memory.isSome
      let initPages := (wm.memory.map (·.initPages)).getD 0
      let maxPages := wm.memory.bind (·.maxPages)
      let funcsJ := "[" ++ String.intercalate "," (wm.funcs.map (funcJson wm)) ++ "]"
      if !valOk then
        return "{\"raw_decode_ok\":true,\"norm_ok\":true,\"validate_ok\":false" ++
          ",\"asm_ok\":false,\"has_mem\":" ++ jBool hasMem ++
          ",\"init_pages\":" ++ toString initPages ++
          ",\"max_pages\":" ++ jOptNat maxPages ++ ",\"funcs\":" ++ funcsJ ++ "}"
      let qm := lowerModule wm
      let dataSegsJ := "[" ++ String.intercalate "," (wm.dataSegs.map dataSegJson) ++ "]"
      let auxInitsJ := "[" ++ String.intercalate "," (wm.auxInits.map auxInitJson) ++ "]"
      let (asmOk, asmErr) ← match compileModToAsm qm with
        | .ok asmTxt => do
          IO.FS.writeFile asmPath asmTxt
          pure (true, none)
        | .error e => pure (false, some e)
      return "{\"raw_decode_ok\":true,\"norm_ok\":true,\"validate_ok\":true" ++
        ",\"asm_ok\":" ++ jBool asmOk ++ ",\"asm_err\":" ++ jOptStr asmErr ++
        ",\"asm_path\":" ++ (if asmOk then jStr asmPath else "null") ++
        ",\"has_mem\":" ++ jBool hasMem ++ ",\"init_pages\":" ++ toString initPages ++
        ",\"max_pages\":" ++ jOptNat maxPages ++
        ",\"aux_bytes\":" ++ toString wm.auxBytes ++
        ",\"aux_inits\":" ++ auxInitsJ ++
        ",\"data_segs\":" ++ dataSegsJ ++
        ",\"globals_count\":" ++ toString wm.globals.length ++
        ",\"funcs\":" ++ funcsJ ++ "}"

def main (args : List String) : IO UInt32 := do
  let [manifestPath, outJsonPath] := args
    | do IO.eprintln "usage: wasm_lean_bridge.lean <manifest.tsv> <out.json>"; return 2
  let manifest ← IO.FS.readFile manifestPath
  let lines := manifest.splitOn "\n" |>.filter (fun l => !l.trimAscii.isEmpty)
  let mut entries : Array String := #[]
  for line in lines do
    let cols := line.splitOn "\t"
    match cols with
    | [modId, wasmPath, doDec, decAsm, doNorm, normAsm] =>
      let bs ← IO.FS.readBinFile wasmPath
      let decJ ← if doDec == "1" then runCoreDecode bs decAsm else pure "null"
      let normJ ← if doNorm == "1" then runNormalize bs normAsm else pure "null"
      entries := entries.push
        ("{\"id\":" ++ jStr modId ++ ",\"decode\":" ++ decJ ++
         ",\"normalize\":" ++ normJ ++ "}")
    | _ =>
      IO.eprintln s!"malformed manifest line: {line}"
      return 3
  IO.FS.writeFile outJsonPath ("{\"results\":[" ++ String.intercalate "," entries.toList ++ "]}\n")
  return 0
