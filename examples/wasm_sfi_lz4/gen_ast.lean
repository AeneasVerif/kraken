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

private def moduleHeader (modName doc : String) (imports : List String) : Array String :=
  #[
    "module",
    ""
  ] ++ (imports.map (s!"public import {·}")).toArray ++ #[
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

private def pushCoreDef (out : Array String) (doc nm ty : String) (xs : List WInstr) :
    Array String := Id.run do
  let mut res := out.push s!"/-- {doc} -/"
  res := res.push s!"def {nm} : {ty} := ["
  for ln in ppSeqLoop "      " "" xs do
    res := res.push ln
  res.push "    ]" |>.push ""

private def emitWmFooter (modName prefix_ : String) (wm : WModule) (fnNames : List String) :
    Array String :=
  let memStr := match wm.memory with
    | none => "none"
    | some ms => s!"some \{ initPages := {ms.initPages}, maxPages := {repr ms.maxPages} }"
  let globStr := "[" ++ String.intercalate ", " (wm.globals.map fun g =>
    s!"\{ ty := {ppValTy g.ty}, mut_ := {g.mut_}, init := {natHex g.init.toNat}#64 }") ++ "]"
  let auxInitStr := "[" ++ String.intercalate ", " (wm.auxInits.map fun (o, t, v) =>
    s!"({o}, {ppValTy t}, {natHex v.toNat}#64)") ++ "]"
  #[
    s!"def {prefix_}Types : List WFuncTy :=",
    "  [" ++ String.intercalate ",\n   " (wm.types.map ppFuncTy) ++ "]",
    "",
    s!"def {prefix_}Wm : WModule :=",
    s!"  \{ types := {prefix_}Types",
    "    funcs := [" ++ String.intercalate ", " fnNames ++ "]",
    s!"    memory := {memStr}",
    s!"    globals := {globStr}",
    s!"    auxBytes := {wm.auxBytes}",
    s!"    auxInits := {auxInitStr} }",
    "",
    "end",
    "",
    s!"end {modName}"
  ]

private def emitGuestAstFile (path modName : String) (wm0 wm1 : WModule) : IO Unit := do
  let #[f0, f1, f2, f3, f4, f5] := wm0.funcs.toArray
    | throw (IO.userError s!"expected 6 funcs in wm0, got {wm0.funcs.length}")
  let #[g0, g1, g2, g3, _g4] := wm1.funcs.toArray
    | throw (IO.userError s!"expected 5 funcs in wm1, got {wm1.funcs.length}")
  if f1.body.length != 19 || g0.body.length != 18 then
    throw (IO.userError s!"compress wrapper len mismatch: {f1.body.length} vs {g0.body.length}")
  let corePp (xs : List WInstr) := ppSeqLoop "      " "" xs
  if corePp [f1.body[10]!] != corePp [g0.body[9]!] then
    throw (IO.userError "compress core mismatch between wm0 and wm1")
  if corePp (f2.body.drop 1) != corePp g1.body ||
      corePp (f3.body.drop 4) != corePp g2.body ||
      corePp (f4.body.drop 1) != corePp g3.body then
    throw (IO.userError "shared core mismatch between wm0 and wm1")
  let mut out := moduleHeader modName
    "Materialized Core WModule AST for Freestanding LZ4 Codec (auxBytes = 0)"
    ["LeanQbe.T.Wasm.Ast"]
  out := out.push "def lz4CoreFn0 : WFunc :="
  out := out.push s!"  \{ name := \"{f0.name}\""
  out := out.push s!"    typeIdx := {f0.typeIdx}"
  out := out.push s!"    locals := {ppLocals f0.locals}"
  out := out.push "    body := ["
  for ln in ppSeqLoop "      " "" f0.body do
    out := out.push ln
  out := out.push "    ] }" |>.push ""
  out := out ++ #[
    "/-- One-shot `__init_data` guard prepended to non-isolated entry points. -/",
    "def lz4InitGuard : WInstr :=",
    "  .block (.empty) [",
    "    .i32_const (0x3f8#32), .load .i32 .w32 false { offset := 0, align := 2 }, .br_if 0,",
    "    .call 0",
    "  ]",
    "",
    "/-- Stack-pointer reset sequence (`0x3fc := 0x9000`) for non-isolated entry points. -/",
    "def lz4SpReset : List WInstr :=",
    "  [.i32_const (0x3fc#32), .i32_const (0x9000#32),",
    "   .store .i32 .w32 { offset := 0, align := 2 }]",
    "",
    "/-- Shared inner body of `lz4_compress_block` across standard and isolated-aux builds. -/",
    "def lz4CompressCore : WInstr :="
  ]
  for ln in ppSeqLoop "      " "" [f1.body[10]!] do
    out := out.push ln
  out := out ++ #[
    "",
    "/-- Parameterized `lz4_compress_block` builder (`iso := true` uses isolated aux memory). -/",
    "def mkLz4CompressFn (iso : Bool) : WFunc :=",
    "  let spLoad : List WInstr :=",
    "    if iso then [.i32_const (0#32), .aux_load .i32 {}]",
    "    else [.i32_const (0x3fc#32), .load .i32 .w32 false { offset := 0, align := 2 }]",
    "  let spStore : List WInstr :=",
    "    if iso then [.i32_const (0#32), .local_get 22, .aux_store .i32 {}]",
    "    else [.i32_const (0x3fc#32), .local_get 22, .store .i32 .w32 { offset := 0, align := 2 }]",
    "  let guard : List WInstr := if iso then [] else [lz4InitGuard]",
    s!"  \{ name := \"{f1.name}\"",
    "    typeIdx := if iso then 0 else 1",
    s!"    locals := {ppLocals f1.locals}",
    "    body := guard ++ spLoad ++",
    "      [.i32_const (0x4000#32), .binop .i32 .sub, .local_tee 4, .local_set 22] ++",
    "      spStore ++ [lz4CompressCore] ++",
    "      [.local_get 4, .i32_const (0x4000#32), .binop .i32 .add, .local_set 22] ++",
    "      spStore ++ [.local_get 5] }",
    "",
    "def lz4CoreFn1 : WFunc := mkLz4CompressFn false",
    ""
  ]
  out := pushCoreDef out
    "Shared inner body of `lz4_decompress_block` across standard and isolated-aux builds."
    "lz4DecompressCore" "List WInstr" (f2.body.drop 1)
  out := out ++ #[
    "/-- Parameterized `lz4_decompress_block` builder (`iso := true` drops guard). -/",
    "def mkLz4DecompressFn (iso : Bool) : WFunc :=",
    s!"  \{ name := \"{f2.name}\"",
    "    typeIdx := if iso then 0 else 1",
    s!"    locals := {ppLocals f2.locals}",
    "    body := (if iso then [] else [lz4InitGuard]) ++ lz4DecompressCore }",
    "",
    "def lz4CoreFn2 : WFunc := mkLz4DecompressFn false",
    ""
  ]
  out := pushCoreDef out
    "Shared inner body of `lz4_decompress_hostile` across standard and isolated-aux builds."
    "lz4DecompressHostileCore" "List WInstr" (f3.body.drop 4)
  out := out ++ #[
    "/-- Parameterized `lz4_decompress_hostile` builder (`iso := true` omits SP reset & guard). -/",
    "def mkLz4DecompressHostileFn (iso : Bool) : WFunc :=",
    s!"  \{ name := \"{f3.name}\"",
    "    typeIdx := if iso then 0 else 1",
    s!"    locals := {ppLocals f3.locals}",
    "    body := (if iso then [] else lz4InitGuard :: lz4SpReset) ++ lz4DecompressHostileCore }",
    "",
    "def lz4CoreFn3 : WFunc := mkLz4DecompressHostileFn false",
    ""
  ]
  out := pushCoreDef out
    "Shared inner body of `lz4_crc32` across standard and isolated-aux builds."
    "lz4Crc32Core" "List WInstr" (f4.body.drop 1)
  out := out ++ #[
    "/-- Parameterized `lz4_crc32` builder (`iso := true` omits `__init_data` guard). -/",
    "def mkLz4Crc32Fn (iso : Bool) : WFunc :=",
    s!"  \{ name := \"{f4.name}\"",
    "    typeIdx := if iso then 1 else 2",
    s!"    locals := {ppLocals f4.locals}",
    "    body := (if iso then [] else [lz4InitGuard]) ++ lz4Crc32Core }",
    "",
    "def lz4CoreFn4 : WFunc := mkLz4Crc32Fn false",
    "",
    "/-- Parameterized `lz4_roundtrip_check` builder (`iso` shifts callees, drops guard). -/",
    "def mkLz4RoundtripFn (iso : Bool) : WFunc :=",
    "  let cOff : Nat := if iso then 0 else 1",
    s!"  \{ name := \"{f5.name}\"",
    "    typeIdx := if iso then 0 else 1",
    s!"    locals := {ppLocals f5.locals}",
    "    body := (if iso then [] else lz4InitGuard :: lz4SpReset) ++ [",
    "      .i32_const (0xffffffff#32), .local_set 4,",
    "      .block (.empty) [",
    "        .local_get 0, .local_get 1, .local_get 2, .local_get 3, .i32_const (0x1#32),",
    "        .binop .i32 .shr_u, .local_tee 3, .call cOff, .local_tee 5,",
    "        .i32_const (0xffffffff#32), .relop .i32 .eq, .br_if 0, .local_get 2,",
    "        .local_get 5, .local_get 3, .local_get 2, .binop .i32 .add, .local_tee 6,",
    "        .local_get 3, .call (cOff + 1), .local_get 1, .relop .i32 .ne, .br_if 0,",
    "        .local_get 5, .i32_const (0xffffffff#32), .local_get 0, .local_get 1,",
    "        .call (cOff + 3), .local_get 6, .local_get 1, .call (cOff + 3),",
    "        .relop .i32 .eq, .select, .local_set 4",
    "      ],",
    "      .local_get 4",
    "    ] }",
    "",
    "def lz4CoreFn5 : WFunc := mkLz4RoundtripFn false",
    ""
  ]
  let fnNames := (List.range wm0.funcs.length).map (s!"lz4CoreFn{·}")
  out := out ++ emitWmFooter modName "lz4Core" wm0 fnNames
  IO.FS.writeFile path (String.intercalate "\n" out.toList ++ "\n")
  IO.println s!"Wrote {path}: {out.size} lines"

private def emitGuestIsoAstFile (path modName : String) (wm1 : WModule) : IO Unit := do
  let mut out := moduleHeader modName
    "Materialized Core WModule AST for Freestanding LZ4 Codec (auxBytes = 8)"
    ["LeanQbe.T.Wasm.Ast", "LeanQbe.T.Examples.WasmShowcase.GuestAst"]
  let fnNames := (List.range wm1.funcs.length).map (s!"lz4IsoCoreFn{·}")
  out := out ++ #[
    "def lz4IsoCoreFn0 : WFunc := mkLz4CompressFn true",
    "def lz4IsoCoreFn1 : WFunc := mkLz4DecompressFn true",
    "def lz4IsoCoreFn2 : WFunc := mkLz4DecompressHostileFn true",
    "def lz4IsoCoreFn3 : WFunc := mkLz4Crc32Fn true",
    "def lz4IsoCoreFn4 : WFunc := mkLz4RoundtripFn true",
    ""
  ] ++ emitWmFooter modName "lz4IsoCore" wm1 fnNames
  IO.FS.writeFile path (String.intercalate "\n" out.toList ++ "\n")
  IO.println s!"Wrote {path}: {out.size} lines"

public def main : IO Unit := do
  let .ok wm0 := decodeNormalizeWasm lz4WNormCfg lz4GuestWasmBytes
    | throw (IO.userError "decode 0 failed")
  let .ok wm1 := decodeNormalizeWasm lz4IsoWNormCfg lz4GuestWasmBytes
    | throw (IO.userError "decode iso failed")
  emitGuestAstFile "LeanQbe/T/Examples/WasmShowcase/GuestAst.lean"
    "LeanQbe.T.Examples.WasmShowcase" wm0
    wm1
  emitGuestIsoAstFile "LeanQbe/T/Examples/WasmShowcase/GuestIsoAst.lean"
    "LeanQbe.T.Examples.WasmShowcase" wm1
