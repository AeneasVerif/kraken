/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import LeanQbe.T.Examples.WasmShowcase.GuestBytes

/-!
# Materialized WModule AST Generator (`examples/wasm_sfi_lz4/gen_ast.lean`)

Decodes & normalizes `lz4GuestWasmBytes` into `GuestAst.lean` (`auxBytes = 0`) and
`GuestIsoAst.lean` (`auxBytes = 8`).
-/

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Examples.WasmShowcase

private def ppValTy : WValTy → String
  | .i32 => ".i32"
  | .i64 => ".i64"

private def ppFuncTy (ft : WFuncTy) : String :=
  let ps := "[" ++ String.intercalate ", " (ft.params.map ppValTy) ++ "]"
  let rs := "[" ++ String.intercalate ", " (ft.results.map ppValTy) ++ "]"
  s!"⟨{ps}, {rs}⟩"

private def ppBlockTy : WBlockTy → String
  | .empty => ".empty"
  | .val t => s!".val {ppValTy t}"
  | .func i => s!".func {i}"
  | .inline ft => s!".inline {ppFuncTy ft}"

private def ppWidth : WMemWidth → String
  | .w8 => ".w8" | .w16 => ".w16" | .w32 => ".w32" | .w64 => ".w64"

private def ppUnOp : WUnOp → String
  | .clz => ".clz" | .ctz => ".ctz" | .popcnt => ".popcnt"
  | .extend8_s => ".extend8_s" | .extend16_s => ".extend16_s" | .extend32_s => ".extend32_s"

private def ppBinOp : WBinOp → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul"
  | .div_u => ".div_u" | .div_s => ".div_s" | .rem_u => ".rem_u" | .rem_s => ".rem_s"
  | .and => ".and" | .or => ".or" | .xor => ".xor"
  | .shl => ".shl" | .shr_u => ".shr_u" | .shr_s => ".shr_s"
  | .rotl => ".rotl" | .rotr => ".rotr"

private def ppRelOp : WRelOp → String
  | .eq => ".eq" | .ne => ".ne"
  | .lt_s => ".lt_s" | .lt_u => ".lt_u" | .gt_s => ".gt_s" | .gt_u => ".gt_u"
  | .le_s => ".le_s" | .le_u => ".le_u" | .ge_s => ".ge_s" | .ge_u => ".ge_u"

private def ppMemArg (a : WMemArg) : String :=
  if a.offset == 0 && a.align == 0 then "{}"
  else s!"\{ offset := {a.offset}, align := {a.align} }"

private def natHex (n : Nat) : String :=
  if n == 0 then "0" else "0x" ++ String.ofList (Nat.toDigits 16 n)

mutual
private def ppInstr : WInstr → String
  | .unreachable => ".unreachable"
  | .nop => ".nop"
  | .block bt body => s!".block ({ppBlockTy bt}) {ppSeq body}"
  | .loop bt body => s!".loop ({ppBlockTy bt}) {ppSeq body}"
  | .if_ bt tb [] => s!".if_ ({ppBlockTy bt}) {ppSeq tb} []"
  | .if_ bt tb eb => s!".if_ ({ppBlockTy bt}) {ppSeq tb} {ppSeq eb}"
  | .br d => s!".br {d}"
  | .br_if d => s!".br_if {d}"
  | .br_table ts d =>
    let tsS := "[" ++ String.intercalate ", " (ts.map toString) ++ "]"
    s!".br_table {tsS} {d}"
  | .return_ => ".return_"
  | .call i => s!".call {i}"
  | .drop => ".drop"
  | .select => ".select"
  | .local_get i => s!".local_get {i}"
  | .local_set i => s!".local_set {i}"
  | .local_tee i => s!".local_tee {i}"
  | .global_get i => s!".global_get {i}"
  | .load t w sg arg => s!".load {ppValTy t} {ppWidth w} {sg} {ppMemArg arg}"
  | .store t w arg => s!".store {ppValTy t} {ppWidth w} {ppMemArg arg}"
  | .aux_load t arg => s!".aux_load {ppValTy t} {ppMemArg arg}"
  | .aux_store t arg => s!".aux_store {ppValTy t} {ppMemArg arg}"
  | .memory_size => ".memory_size"
  | .memory_grow => ".memory_grow"
  | .memory_copy => ".memory_copy"
  | .memory_fill => ".memory_fill"
  | .i32_const v => s!".i32_const ({natHex v.toNat}#32)"
  | .i64_const v => s!".i64_const ({natHex v.toNat}#64)"
  | .eqz w => s!".eqz {ppValTy w}"
  | .unop w op => s!".unop {ppValTy w} {ppUnOp op}"
  | .binop w op => s!".binop {ppValTy w} {ppBinOp op}"
  | .relop w op => s!".relop {ppValTy w} {ppRelOp op}"
  | .wrap_i64 => ".wrap_i64"
  | .extend_i32_s => ".extend_i32_s"
  | .extend_i32_u => ".extend_i32_u"

private def ppSeq : List WInstr → String
  | [] => "[]"
  | x :: xs => "[" ++ ppSeqTail (ppInstr x) xs ++ "]"

private def ppSeqTail (acc : String) : List WInstr → String
  | [] => acc
  | y :: ys => ppSeqTail (acc ++ ", " ++ ppInstr y) ys
end

mutual
private def ppSeqLoop (indent cur : String) (xs : List WInstr) : List String :=
  match xs with
  | [] => if cur.isEmpty then [] else [cur]
  | .block bt body :: rest =>
    let comma := if rest.isEmpty then "" else ","
    let pre := if cur.isEmpty then [] else [cur]
    let inner := ppSeqLoop (indent ++ "  ") "" body
    let sub := [s!"{indent}.block ({ppBlockTy bt}) ["] ++ inner ++ [s!"{indent}]{comma}"]
    pre ++ sub ++ ppSeqLoop indent "" rest
  | .loop bt body :: rest =>
    let comma := if rest.isEmpty then "" else ","
    let pre := if cur.isEmpty then [] else [cur]
    let inner := ppSeqLoop (indent ++ "  ") "" body
    let sub := [s!"{indent}.loop ({ppBlockTy bt}) ["] ++ inner ++ [s!"{indent}]{comma}"]
    pre ++ sub ++ ppSeqLoop indent "" rest
  | .if_ bt tb [] :: rest =>
    let comma := if rest.isEmpty then "" else ","
    let pre := if cur.isEmpty then [] else [cur]
    let inner := ppSeqLoop (indent ++ "  ") "" tb
    let sub := [s!"{indent}.if_ ({ppBlockTy bt}) ["] ++ inner ++ [s!"{indent}] []{comma}"]
    pre ++ sub ++ ppSeqLoop indent "" rest
  | .if_ bt tb eb :: rest =>
    let comma := if rest.isEmpty then "" else ","
    let pre := if cur.isEmpty then [] else [cur]
    let itb := ppSeqLoop (indent ++ "  ") "" tb
    let ieb := ppSeqLoop (indent ++ "  ") "" eb
    let sub :=
      [s!"{indent}.if_ ({ppBlockTy bt}) ["] ++ itb ++ [s!"{indent}] ["] ++ ieb ++
        [s!"{indent}]{comma}"]
    pre ++ sub ++ ppSeqLoop indent "" rest
  | instr :: rest =>
    let comma := if rest.isEmpty then "" else ","
    let tok := ppInstr instr ++ comma
    if cur.isEmpty then
      ppSeqLoop indent (indent ++ tok) rest
    else if cur.length + 1 + tok.length ≤ 96 then
      ppSeqLoop indent (cur ++ " " ++ tok) rest
    else
      cur :: ppSeqLoop indent (indent ++ tok) rest
termination_by sizeOf xs
end

private def ppLocals (ls : List WValTy) : String :=
  if ls.length ≤ 10 then "[" ++ String.intercalate ", " (ls.map ppValTy) ++ "]"
  else
    let pre := ls.take 10 |>.map ppValTy
    let post := ls.drop 10 |>.map ppValTy
    "[" ++ String.intercalate ", " pre ++ ",\n      " ++ String.intercalate ", " post ++ "]"

private def emitModuleFile (path modName prefix_ doc : String) (wm : WModule) : IO Unit := do
  let mut out : Array String := #[
    "module",
    "",
    "public import LeanQbe.T.Wasm.Ast",
    "",
    s!"/-! # {doc} -/",
    "",
    "set_option autoImplicit false",
    "",
    s!"namespace {modName}",
    "",
    "open LeanQbe.T.Wasm",
    "",
    "@[expose] public section",
    ""
  ]
  let mut fnNames : Array String := #[]
  for (f, i) in wm.funcs.zipIdx do
    let dn := s!"{prefix_}Fn{i}"
    fnNames := fnNames.push dn
    out := out.push s!"def {dn} : WFunc :="
    out := out.push s!"  \{ name := \"{f.name}\""
    out := out.push s!"    typeIdx := {f.typeIdx}"
    out := out.push s!"    locals := {ppLocals f.locals}"
    out := out.push "    body := ["
    for ln in ppSeqLoop "      " "" f.body do
      out := out.push ln
    out := out.push "    ] }"
    out := out.push ""
  out := out.push s!"def {prefix_}Types : List WFuncTy :="
  out := out.push ("  [" ++ String.intercalate ",\n   " (wm.types.map ppFuncTy) ++ "]")
  out := out.push ""
  let memStr := match wm.memory with
    | none => "none"
    | some ms => s!"some \{ initPages := {ms.initPages}, maxPages := {repr ms.maxPages} }"
  let globStr := "[" ++ String.intercalate ", " (wm.globals.map fun g =>
    s!"\{ ty := {ppValTy g.ty}, mut_ := {g.mut_}, init := {natHex g.init.toNat}#64 }") ++ "]"
  let auxInitStr := "[" ++ String.intercalate ", " (wm.auxInits.map fun (o, t, v) =>
    s!"({o}, {ppValTy t}, {natHex v.toNat}#64)") ++ "]"
  out := out.push s!"def {prefix_}Wm : WModule :="
  out := out.push s!"  \{ types := {prefix_}Types"
  out := out.push ("    funcs := [" ++ String.intercalate ", " fnNames.toList ++ "]")
  out := out.push s!"    memory := {memStr}"
  out := out.push s!"    globals := {globStr}"
  out := out.push s!"    auxBytes := {wm.auxBytes}"
  out := out.push s!"    auxInits := {auxInitStr} }"
  out := out.push ""
  out := out.push "end"
  out := out.push ""
  out := out.push s!"end {modName}"
  IO.FS.writeFile path (String.intercalate "\n" out.toList ++ "\n")
  IO.println s!"Wrote {path}: {out.size} lines"

public def main : IO Unit := do
  let .ok wm0 := decodeNormalizeWasm lz4WNormCfg lz4GuestWasmBytes
    | throw (IO.userError "decode 0 failed")
  let .ok wm1 := decodeNormalizeWasm lz4IsoWNormCfg lz4GuestWasmBytes
    | throw (IO.userError "decode iso failed")
  emitModuleFile "LeanQbe/T/Examples/WasmShowcase/GuestAst.lean"
    "LeanQbe.T.Examples.WasmShowcase" "lz4Core"
    "Materialized Core WModule AST for Freestanding LZ4 Codec (auxBytes = 0)" wm0
  emitModuleFile "LeanQbe/T/Examples/WasmShowcase/GuestIsoAst.lean"
    "LeanQbe.T.Examples.WasmShowcase" "lz4IsoCore"
    "Materialized Core WModule AST for Freestanding LZ4 Codec (auxBytes = 8)" wm1
