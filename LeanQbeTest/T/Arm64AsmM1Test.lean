module

import LeanQbe.T.Arm64.Asm.Lower
import LeanQbe.T.Arm64.Asm.EmitElf
import LeanQbe.T.Arm64.Asm.LowerSound
import LeanQbe.T.Arm64.Asm.Decode
import LeanQbe.T.Asm.Elf64
import Kraken.AArch64.Syntax
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Arm64.Asm.Lower
meta import LeanQbe.T.Arm64.Asm.EmitElf
meta import LeanQbe.T.Arm64.Asm.LowerSound
meta import LeanQbe.T.Arm64.Asm.Decode
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs

/-!
# AArch64 Verified Assembler M1 Tests (`Arm64AsmM1Test`)

Verifies M1 program lowering, inline literal pools, ELF64 `.o` emission, and constructive
soundness (`<= std3`, zero gaps/cheats):
1. Constructive theorem witnesses composing `LowerSound` (`lowerDirectives_wf`, `lowerFn_wf`,
   `lowerDirModule_wf`, `lowerInstrModule_wf`, `emitText_decode_insn`, `emitText_pool_sound`,
   `emitText_reloc_sound`, and `toElf64Input_wf`).
2. `Except String` error-path tests (missing `.globl`, duplicate labels, undefined targets,
   empty branch symbol, out-of-range `TBZ` `imm14`, invalid `TBZ` bit, unsupported directives).
3. `.p2align 4` backward-loop alignment, deduplicated 8-byte-aligned literal pools with `$x`/`$d`,
   intra-module `.globl` `CALL26`/`JUMP26` relocs, `STB_LOCAL` resolved calls, and compiled
   `LeanQbe.T.programs` suites (`loopAlign = false` and `true`).
4. Bounded differential oracle checks against `aarch64-linux-gnu-as` (`2.47`), `llvm-mc`,
   `llvm-objdump`, and `readelf`, plus linking via `aarch64-linux-gnu-gcc` & `qemu-aarch64` run.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64AsmM1Test

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Asm LeanQbe.T.Asm

/-! ## 1. Constructive Soundness Theorem Witnesses (`<= std3`) -/

/-- Any successfully lowered directive stream has every instruction word roundtrip cleanly,
every pool load resolve to an 8-byte aligned literal slot, and valid ELF64 inputs. -/
theorem lowerDirectives_sound_bundle (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign = .ok lm) :
    let inp := toElf64Input lm
    (emitText lm).size = lm.poolStart + 8 * lm.poolEntries.length ∧
    inp.mach = .aarch64 ∧
    { name := "$x", textOff := 0 } ∈ inp.mapSyms ∧
    (∀ (i : Nat) (hi : i < lm.insns.length),
      decode (readU32LE (emitText lm) (4 * i)) = some lm.insns[i].resolved) ∧
    (∀ (i : Nat) (hi : i < lm.insns.length) (slot : Nat),
      lm.insns[i].poolSlot? = some slot →
      ∃ (imm19 : BitVec 19) (_ : slot < lm.poolEntries.length),
        lm.poolStart % 8 = 0 ∧
        (4 * i : Int) + (imm19.signExtend 64).toInt * 4 = (lm.poolStart + 8 * slot : Int) ∧
        readU64LE (emitText lm) (lm.poolStart + 8 * slot) = lm.poolEntries[slot]) ∧
    (∀ r ∈ inp.relocs,
      r.offset % 4 = 0 ∧ r.offset + 4 ≤ lm.codeEnd ∧ lm.codeEnd ≤ inp.text.size ∧
      r.addend = 0) := by
  have hwf := lowerDirectives_wf globals dirs loopAlign lm h
  have helf := toElf64Input_wf lm hwf
  refine ⟨emitText_size lm hwf, helf.1, helf.2.2.1,
    fun i hi => lowerDirectives_decode_insn globals dirs loopAlign lm h i hi,
    fun i hi slot hs => ?_, fun r hr => ?_⟩
  · rcases emitText_pool_sound lm hwf i hi slot hs with ⟨imm19, hsl, _, ha, hd, hr⟩
    exact ⟨imm19, hsl, ha, hd, hr⟩
  · have hrs := emitText_reloc_sound lm hwf r hr
    exact ⟨hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1⟩

/-- Every module lowered by `lowerFn`, `lowerDirModule`, or `lowerInstrModule` satisfies
all M1 soundness guarantees (`decode`, literal pools, relocations, and ELF64 input WF). -/
theorem module_entrypoints_sound_wf
    (fnsD : List (String × List Directive)) (fnsI : List (String × List Instr))
    (la : Bool) (lmD lmI : LoweredModule)
    (hD : lowerDirModule fnsD la = .ok lmD) (hI : lowerInstrModule fnsI la = .ok lmI) :
    LoweredModuleWf lmD ∧ LoweredModuleWf lmI ∧
    (∀ r ∈ lmD.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ (emitText lmD).size) ∧
    (∀ i (hi : i < lmI.insns.length),
      decode (readU32LE (emitText lmI) (4 * i)) = some lmI.insns[i].resolved) := by
  have hwD := lowerDirModule_wf fnsD la lmD hD
  have hwI := lowerInstrModule_wf fnsI la lmI hI
  refine ⟨hwD, hwI, fun r hr => ?_, fun i hi => emitText_decode_insn lmI hwI i hi⟩
  have hrs := emitText_reloc_sound lmD hwD r hr
  exact ⟨hrs.1, Nat.le_trans hrs.2.1 hrs.2.2.1⟩

/-! ## 2. Helpers & Negative `Except String` Error-Path Tests -/

private meta def r0 (w : RegWidth) : RegOrZr w := .low (.reg .X0) w
private meta def r1 (w : RegWidth) : RegOrZr w := .low (.reg .X1) w
private meta def r30 : RegOrZr .W64 := .low (.reg .X30) .W64
private meta def sp64 : RegOrSp .W64 := .low .SP .W64
private meta def s0 (w : RegWidth) : RegOrSp w := .low (.reg .X0) w

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: unexpected error: {e}"

private meta def expectErr {α : Type} (tag : String) : Except String α → MetaM Unit
  | .error _ => pure ()
  | .ok _ => throwError "{tag}: expected Except.error, got ok"

private meta def checkErrorPaths : MetaM Unit := do
  let retDir : Directive := .instr ⟨.W64, .RET r30⟩
  expectErr "missing_global" (lowerDirectives ["missing"] [.label "fn", retDir])
  expectErr "dup_label" (lowerDirectives ["f"] [.label "f", .label "f", retDir])
  expectErr "undef_bcond" (lowerFn "f" [.instr ⟨.W64, .B_cond .EQ (.label "no_such")⟩])
  expectErr "empty_bl" (lowerFn "f" [.instr ⟨.W64, .BL (.label "")⟩])
  expectErr "empty_b" (lowerFn "f" [.instr ⟨.W64, .B (.label "")⟩])
  expectErr "tbz_bad_bit" (lowerFn "f"
    [.instr ⟨.W64, .TBZ (r0 .W64) 64 (.label "f")⟩, retDir])
  let padNops : List Directive := List.replicate 8200 (.instr ⟨.W64, .NOP⟩)
  expectErr "tbz_range" (lowerFn "f"
    ([.instr ⟨.W64, .TBZ (r0 .W64) 1 (.label "L_far")⟩] ++ padNops ++ [.label "L_far", retDir]))
  expectErr "bad_andi" (lowerFn "f"
    [.instr ⟨.W64, .AND_i (s0 .W64) (r0 .W64) (.int64 0)⟩, retDir])
  expectErr "bytearray_dir" (lowerFn "f" [.byteArray ByteArray.empty, retDir])
  expectErr "word_dir" (lowerFn "f" [.word 4 (.int64 0), retDir])

/-! ## 3. Lowering Invariants: `.p2align 4`, Literal Pools, Mapping Syms & Relocs -/

private meta def mkShowcaseModule : List (String × List Directive) :=
  let imm0 : ImmExpr := { imm := .int64 0, shift := .S0 }
  let imm1 : ImmExpr := { imm := .int64 1, shift := .S0 }
  let imm5 : ImmExpr := { imm := .int64 5, shift := .S0 }
  let imm10 : ImmExpr := { imm := .int64 10, shift := .S0 }
  let imm16 : ImmExpr := { imm := .int64 16, shift := .S0 }
  let spOff0 : AddrExpr := { base := sp64, off := .imm { imm := .int64 0, index := none } }
  let kHex : Int64 := 0x0123456789abcdef
  let kNeg : Int64 := Int64.ofInt (-0x1122334455667788)
  [ ("m1_pool_const",
      [ .instr ⟨.W64, .LDR (r0 .W64) (.lit (.pool { expr := .int64 kHex }))⟩
      , .instr ⟨.W64, .LDR (r1 .W64) (.lit (.pool { expr := .int64 kHex }))⟩
      , .instr ⟨.W64, .EOR_s (r1 .W64) (r1 .W64) { reg := r0 .W64, amount := 0, shift := .LSL }⟩
      , .instr ⟨.W64, .LDR (r1 .W64) (.lit (.pool { expr := .int64 kNeg }))⟩
      , .instr ⟨.W64, .RET r30⟩ ])
  , ("m1_local_call",
      [ .instr ⟨.W64, .SUB_e sp64 sp64 (.imm imm16)⟩
      , .instr ⟨.W64, .STR r30 spOff0⟩
      , .instr ⟨.W64, .BL (.label "m1_leaf_local")⟩
      , .instr ⟨.W64, .LDR r30 spOff0⟩
      , .instr ⟨.W64, .ADD_e sp64 sp64 (.imm imm16)⟩
      , .instr ⟨.W64, .RET r30⟩
      , .label "m1_leaf_local"
      , .instr ⟨.W64, .ADD_e (s0 .W64) (s0 .W64) (.imm imm10)⟩
      , .instr ⟨.W64, .RET r30⟩ ])
  , ("m1_caller",
      [ .instr ⟨.W64, .SUB_e sp64 sp64 (.imm imm16)⟩
      , .instr ⟨.W64, .STR r30 spOff0⟩
      , .instr ⟨.W64, .BL (.label "m1_local_call")⟩
      , .instr ⟨.W64, .ADD_e (s0 .W64) (s0 .W64) (.imm imm5)⟩
      , .instr ⟨.W64, .LDR r30 spOff0⟩
      , .instr ⟨.W64, .ADD_e sp64 sp64 (.imm imm16)⟩
      , .instr ⟨.W64, .B (.label "c_tail_add")⟩ ])
  , ("m1_loop_sum",
      [ .instr ⟨.W64, .MOVZ (r1 .W64) 0 .LSL0⟩
      , .label "m1_loop_sum.Lhdr"
      , .instr ⟨.W64, .CBZ (r0 .W64) (.label "m1_loop_sum.Ldone")⟩
      , .instr ⟨.W64, .ADD_s (r1 .W64) (r1 .W64) { reg := r0 .W64, amount := 0, shift := .LSL }⟩
      , .instr ⟨.W64, .SUB_e (.low (.reg .X0) .W64) (s0 .W64) (.imm imm1)⟩
      , .instr ⟨.W64, .B (.label "m1_loop_sum.Lhdr")⟩
      , .label "m1_loop_sum.Ldone"
      , .instr ⟨.W64, .ADD_e (s0 .W64) (.low (.reg .X1) .W64) (.imm imm0)⟩
      , .instr ⟨.W64, .RET r30⟩ ]) ]

private meta def checkRuntimeModuleWf (tag : String) (lm : LoweredModule) : MetaM Unit := do
  let text := emitText lm
  if lm.codeEnd != 4 * lm.insns.length then
    throwError "{tag}: codeEnd mismatch"
  if lm.poolEntries.isEmpty then
    if lm.needPadWord || lm.poolStart != lm.codeEnd then
      throwError "{tag}: unexpected pool padding"
  else
    if lm.poolStart % 8 != 0 || lm.needPadWord != (lm.codeEnd % 8 != 0) then
      throwError "{tag}: bad pool alignment"
  if text.size != lm.poolStart + 8 * lm.poolEntries.length then
    throwError "{tag}: text size mismatch"
  for (li, idx) in lm.insns.zip (List.range lm.insns.length) do
    if li.offset != 4 * idx then
      throwError "{tag}: offset mismatch at {idx}"
    let w := readU32LE text (4 * idx)
    if decode w != some li.resolved then
      throwError "{tag}: decode mismatch at {idx}: {w}"
    if let some slot := li.poolSlot? then
      let val := readU64LE text (lm.poolStart + 8 * slot)
      if val != lm.poolEntries[slot]! then
        throwError "{tag}: pool value mismatch at slot {slot}"
  for r in lm.relocs do
    if r.offset % 4 != 0 || r.offset + 4 > lm.codeEnd then
      throwError "{tag}: invalid reloc offset {r.offset}"

private meta def checkShowcaseInvariants : MetaM Unit := do
  let lmAl ← expectOk "showcase_align" (lowerDirModule mkShowcaseModule true)
  let lmNo ← expectOk "showcase_noalign" (lowerDirModule mkShowcaseModule false)
  checkRuntimeModuleWf "showcase_align" lmAl
  checkRuntimeModuleWf "showcase_noalign" lmNo
  -- Pool dedup: 0x0123456789abcdef used twice + -0x1122334455667788 -> 2 entries
  if lmAl.poolEntries.length != 2 then
    throwError "expected 2 deduped pool entries, got {lmAl.poolEntries.length}"
  -- .p2align 4 on odd-offset m1_loop_sum.Lhdr inserts NOPs so header is 16B aligned
  let hdrLbl? := lmAl.labels.find? (·.name == "m1_loop_sum.Lhdr")
  let some hdrLbl := hdrLbl? | throwError "missing m1_loop_sum.Lhdr"
  if hdrLbl.offset % 16 != 0 then
    throwError "expected 16B alignment on m1_loop_sum.Lhdr, got {hdrLbl.offset}"
  if lmAl.insns.length <= lmNo.insns.length then
    throwError "expected loopAlign=true to insert .p2align 4 NOPs"
  -- Reloc kinds: intra-module .globl CALL26, tail JUMP26, zero reloc for m1_leaf_local
  let rels := lmAl.relocs
  if rels.length != 2 then
    throwError "expected 2 relocs (CALL26 + JUMP26), got {rels.length}"
  if !rels.any (fun r => r.sym == "m1_local_call" && r.kind == .aarch64Call26) then
    throwError "missing R_AARCH64_CALL26 for intra-module .globl call"
  if !rels.any (fun r => r.sym == "c_tail_add" && r.kind == .aarch64Jump26) then
    throwError "missing R_AARCH64_JUMP26 for extern tail call"
  -- InstrModule entrypoint roundtrip
  let im : List (String × List Instr) :=
    [ ("id_x0", [⟨.W64, .RET r30⟩]) ]
  let lmI ← expectOk "instr_mod" (lowerInstrModule im false)
  checkRuntimeModuleWf "instr_mod" lmI
  let _ ← expectOk "instr_mod_elf" (assembleInstrModuleToElf64 im false)
  -- Check STB_LOCAL non-.L label in .symtab, .L omitted, $x/$d present
  let inp := toElf64Input lmAl
  if inp.syms.any (·.name == "m1_loop_sum.Lhdr") then
    throwError "local .L block leaked into Elf64Input syms"
  if !inp.syms.any (fun s => s.name == "m1_leaf_local" && !s.isGlobal && s.isDefined) then
    throwError "missing STB_LOCAL defined symbol m1_leaf_local"
  if !inp.syms.any (fun s => s.name == "c_tail_add" && s.isGlobal && !s.isDefined) then
    throwError "missing SHN_UNDEF symbol c_tail_add"
  if inp.mapSyms != [{ name := "$x", textOff := 0 },
      { name := "$d", textOff := lmAl.poolStart }] then
    throwError "unexpected mapping symbols: {repr inp.mapSyms}"

/-! ## 4. Differential Oracle (GAS, `llvm-mc`, `llvm-objdump`, `readelf`) & `qemu-aarch64` -/

private meta def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["30"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def diffWithTools (dir : System.FilePath) (stem sTxt : String)
    (leanO : ByteArray) (checkLlvm : Bool) : MetaM Nat := do
  let sPath := dir / s!"{stem}.s"
  let leanPath := dir / s!"{stem}.lean.o"
  let gasPath := dir / s!"{stem}.gas.o"
  let leanBin := dir / s!"{stem}.lean.bin"
  let gasBin := dir / s!"{stem}.gas.bin"
  IO.FS.writeFile sPath sTxt
  IO.FS.writeBinFile leanPath leanO
  let _ ← runCmd ["aarch64-linux-gnu-as", "-o", gasPath.toString, sPath.toString]
  let _ ← runCmd ["aarch64-linux-gnu-objcopy", "-O", "binary", "--only-section=.text",
    leanPath.toString, leanBin.toString]
  let _ ← runCmd ["aarch64-linux-gnu-objcopy", "-O", "binary", "--only-section=.text",
    gasPath.toString, gasBin.toString]
  let lb ← IO.FS.readBinFile leanBin
  let gb ← IO.FS.readBinFile gasBin
  if lb != gb then
    throwError "{stem}: .text mismatch vs GAS 2.47 ({lb.size}B vs {gb.size}B)"
  let lr ← runCmd ["readelf", "-rW", leanPath.toString]
  let gr ← runCmd ["readelf", "-rW", gasPath.toString]
  let parseRelocs := fun (s : String) =>
    ((s.splitOn "\n").filter (·.startsWith "0000")).map fun l =>
      let toks := (l.splitOn " ").filter (!·.isEmpty)
      -- tokens: [offset, info, type, symVal, symName, "+", addend]
      match toks with
      | off :: _ :: kind :: symVal :: sym :: rest =>
        String.intercalate " " ([off, kind, symVal, sym] ++ rest)
      | _ => l
  if parseRelocs lr != parseRelocs gr then
    throwError "{stem}: relocs mismatch vs GAS:\nlean:\n{lr}\ngas:\n{gr}"
  let syms ← runCmd ["readelf", "-sW", leanPath.toString]
  if !hasSubstr syms "$x" then
    throwError "{stem}: missing $x in readelf -sW"
  let dis ← runCmd ["llvm-objdump", "-d", "-r", leanPath.toString]
  if dis.isEmpty then
    throwError "{stem}: empty llvm-objdump output"
  if checkLlvm then
    let llvmPath := dir / s!"{stem}.llvm.o"
    let llvmBin := dir / s!"{stem}.llvm.bin"
    let _ ← runCmd ["llvm-mc", "-triple=aarch64", "-filetype=obj",
      "-o", llvmPath.toString, sPath.toString]
    let _ ← runCmd ["aarch64-linux-gnu-objcopy", "-O", "binary", "--only-section=.text",
      llvmPath.toString, llvmBin.toString]
    let lvb ← IO.FS.readBinFile llvmBin
    if lb != lvb then
      throwError "{stem}: .text mismatch vs llvm-mc"
  pure lb.size

private meta def showcaseAsmText (fns : List (String × List Directive)) : String :=
  let (globals, dirs) := flattenDirModule fns
  ".text\n" ++ String.join (globals.map fun g => s!".globl {g}\n") ++
    toAsmAligned dirs ++ "\n"

private meta def cDriverSource : String :=
  String.intercalate "\n"
    [ "#include <stdint.h>"
    , "#include <stdio.h>"
    , "#include <stdlib.h>"
    , "extern long sumto(long n);"
    , "extern long callinc(long a, long b);"
    , "extern long ifelse(long a, long b);"
    , "extern long evenodd(long n);"
    , "extern long nested(long n, long m, long k);"
    , "extern long swap(long n, long a, long b);"
    , "extern long m1_pool_const(void);"
    , "extern long m1_local_call(long x);"
    , "extern long m1_caller(long x);"
    , "extern long m1_loop_sum(long n);"
    , "long c_tail_add(long x) { return x + 100; }"
    , "int main(void) {"
    , "  if (sumto(10) != 55) return 1;"
    , "  if (callinc(40, 1) != 42) return 2;"
    , "  if (ifelse(1, 7) != 8 || ifelse(0, 7) != 7) return 3;"
    , "  if (evenodd(10) != 1 || evenodd(11) != 0) return 4;"
    , "  if (nested(3, 4, 2) != 48) return 5;"
    , "  if (swap(5, 11, 22) != 22) return 6;"
    , "  if (m1_pool_const() != 0x0123456789abcdefL) return 7;"
    , "  if (m1_local_call(7) != 17) return 8;"
    , "  if (m1_caller(7) != 122) return 9;"
    , "  if (m1_loop_sum(10) != 55) return 10;"
    , "  puts(\"QEMU_M1_OK\");"
    , "  return 0;"
    , "}" ]

private meta def checkDifferentialAndQemu : MetaM Unit := do
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_arm64_m1_{ts}"
  IO.FS.createDirAll outDir
  try
    let showLm ← expectOk "show_lm" (lowerDirModule mkShowcaseModule true)
    let showElf ← expectOk "show_elf" (emitElf64 showLm)
    let mut totalBytes ← diffWithTools outDir "m1_showcase"
      (showcaseAsmText mkShowcaseModule) showElf false
    let suiteNames := ["ifelse", "sumto", "evenodd", "nested", "swap", "spill10",
      "callinc", "twice", "uf", "lrat_trim", "bignum_mul4x4", "chacha20"]
    let mut llvmCount := 0
    for nm in suiteNames do
      let some fs := LeanQbe.T.programs.lookup nm | throwError "missing program {nm}"
      let inl := (Module.optInline { fns := fs }).fns
      let globals := inl.map (·.name)
      let ds ← expectOk s!"compile_{nm}" (Driver.compileFns armIsa armLegalTarget inl)
      for loopAlign in [false, true] do
        let tag := if loopAlign then "al" else "no"
        let lm ← expectOk s!"lower_{nm}_{tag}" (lowerDirectives globals ds loopAlign)
        checkRuntimeModuleWf s!"{nm}_{tag}" lm
        let elf ← expectOk s!"elf_{nm}_{tag}" (emitElf64 lm)
        let sTxt := (if loopAlign then Driver.emitAsm toAsmAligned inl ds
          else Driver.emitAsm toAsm inl ds) ++ "\n"
        let noPool := !hasSubstr sTxt "="
        if noPool then llvmCount := llvmCount + 1
        totalBytes := totalBytes +
          (← diffWithTools outDir s!"{nm}_{tag}" sTxt elf noPool)
    -- Link & execute showcase + compiled suites under qemu-aarch64
    let cPath := outDir / "driver.c"
    let exePath := outDir / "m1_run.exe"
    IO.FS.writeFile cPath cDriverSource
    let linkObjs := ["m1_showcase.lean.o", "sumto_al.lean.o", "callinc_al.lean.o",
      "ifelse_al.lean.o", "evenodd_al.lean.o", "nested_al.lean.o", "swap_al.lean.o"]
    let _ ← runCmd (["aarch64-linux-gnu-gcc", "-O1", "-o", exePath.toString,
      cPath.toString] ++ linkObjs.map (fun f => (outDir / System.FilePath.mk f).toString))
    let qOut ← runCmd ["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu", exePath.toString]
    if !hasSubstr qOut "QEMU_M1_OK" then
      throwError "unexpected qemu-aarch64 output: {qOut}"
    IO.println (s!"OK (Arm64AsmM1Test): {suiteNames.length}x2 suites + showcase " ++
      s!"({totalBytes}B .text GAS-identical, {llvmCount} llvm-mc, qemu-aarch64 PASS)")
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()

run_meta do
  checkErrorPaths
  checkShowcaseInvariants
  checkDifferentialAndQemu

end LeanQbeTest.T.Arm64AsmM1Test
