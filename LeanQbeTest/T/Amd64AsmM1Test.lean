module

import LeanQbe.T.Amd64.Asm.Lower
import LeanQbe.T.Amd64.Asm.EmitElf
import LeanQbe.T.Amd64.Asm.LowerSound
import LeanQbe.T.Amd64.Asm.Decode
import LeanQbe.T.Asm.Elf64
import Kraken.X64.Syntax
import Kraken.X64.PrintATT
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.ScalarTarg
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Notation
meta import LeanQbe.T.Amd64.Asm.Lower
meta import LeanQbe.T.Amd64.Asm.EmitElf
meta import LeanQbe.T.Amd64.Asm.LowerSound
meta import LeanQbe.T.Amd64.Asm.Decode
meta import LeanQbe.T.Asm.Elf64
meta import Kraken.X64.Syntax
meta import Kraken.X64.PrintATT
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.ScalarTarg
meta import LeanQbe.T.Amd64.PrintATTAlign
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Notation

/-!
# x86-64 Verified Assembler M1 Tests (`Amd64AsmM1Test`)

Verifies M1 program lowering, ELF64 `.o` emission, and constructive soundness (`<= std3`):
1. Constructive theorem witnesses composing `LowerSound` (`lowerDirectives_wf`, `lowerFn_wf`,
   `lowerDirModule_wf`, `lowerInstrModule_wf`, `emitText_decode_insn`, `emitText_decodeAll`,
   `emitText_reloc_sound`, and `toElf64Input_wf`).
2. `Except String` error-path tests (missing `.globl`, duplicate globals/labels, empty label,
   undefined/empty branch/call/RIP targets, invalid `.word`, non-const `.word`, invalid SIB/high-8,
   AVX insn, out-of-range disp/short-branch imm).
3. `.p2align 5,,12` backward-loop alignment, short->near branch relaxation, RIP-relative local
   `.word 8` constant table (0 relocs) + global `R_X86_64_PC32` (including trailing-imm addends),
   intra-module `.globl` `R_X86_64_PLT32`, `STB_LOCAL` vs `STB_GLOBAL` vs `SHN_UNDEF` in `.symtab`,
   and compiled `LeanQbe.T.programs` (`loopAlign = false`/`true`, `chacha20` + `rt_x64_forms`).
4. Differential oracle checks against `llvm-mc -triple=x86_64`, GNU `as`, `llvm-objdump`, `objcopy`,
   and `readelf`, plus native `gcc` link & execution on this Linux x86-64 host.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64AsmM1Test

open Lean Meta
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Asm LeanQbe.T.Asm

/-! ## 1. Constructive Soundness Theorem Witnesses (`<= std3`) -/

/-- Any successfully lowered directive stream has every lowered instruction decode verbatim from
`emitText`, pure-code streams `decodeAll` completely, and valid `Elf64Input` invariants. -/
theorem lowerDirectives_sound_bundle (globals : List String) (dirs : List Directive)
    (loopAlign : Bool) (lm : LoweredModule)
    (h : lowerDirectives globals dirs loopAlign = .ok lm) :
    let inp := toElf64Input lm
    (emitText lm).size = lm.codeEnd ∧
    inp.mach = .x86_64 ∧
    inp.textAlign = (if lm.loopAlign then 32 else 16) ∧
    inp.mapSyms = [] ∧
    (∀ li ∈ lm.insns,
      decode ((emitText lm).data.toList.drop li.offset) =
        some (li.resolved,
          (emitText lm).data.toList.drop (li.offset + (encodeResolved li.resolved).length))) ∧
    (lm.isPureCode = true →
      decodeAll (emitText lm).data.toList = some (lm.insns.map (·.resolved))) ∧
    (∀ r ∈ inp.relocs,
      r.offset + 4 ≤ lm.codeEnd ∧ lm.codeEnd = inp.text.size ∧
      !r.sym.isEmpty = true ∧
      ((inp.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) ∧
      ((r.kind = .x86_64Plt32 ∧ r.addend = -4) ∨ r.kind = .x86_64Pc32)) := by
  have hwf := lowerDirectives_wf globals dirs loopAlign lm h
  have helf := toElf64Input_wf lm hwf
  refine ⟨emitText_size lm hwf, helf.1, helf.2.2.1, helf.2.2.2.1,
    fun li hmem => lowerDirectives_decode_insn globals dirs loopAlign lm h li hmem,
    fun hpure => lowerDirectives_decodeAll globals dirs loopAlign lm h hpure,
    fun r hr => ?_⟩
  have hrs := emitText_reloc_sound lm hwf r hr
  exact ⟨hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2⟩

/-- Every module lowered by `lowerFn`, `lowerDirModule`, or `lowerInstrModule` satisfies
all M1 soundness guarantees (`decode`, `decodeAll`, relocations, and ELF64 input WF). -/
theorem module_entrypoints_sound_wf (nm : String) (dirs : List Directive)
    (fnsD : List (String × List Directive)) (fnsI : List (String × List Instr))
    (la : Bool) (lmF lmD lmI : LoweredModule)
    (hF : lowerFn nm dirs la = .ok lmF)
    (hD : lowerDirModule fnsD la = .ok lmD)
    (hI : lowerInstrModule fnsI la = .ok lmI) :
    LoweredModuleWf lmF ∧ LoweredModuleWf lmD ∧ LoweredModuleWf lmI ∧
    (∀ r ∈ lmD.relocs, r.offset + 4 ≤ (emitText lmD).size) ∧
    (∀ li ∈ lmI.insns,
      decode ((emitText lmI).data.toList.drop li.offset) =
        some (li.resolved,
          (emitText lmI).data.toList.drop (li.offset + (encodeResolved li.resolved).length))) := by
  have hwF := lowerFn_wf nm dirs la lmF hF
  have hwD := lowerDirModule_wf fnsD la lmD hD
  have hwI := lowerInstrModule_wf fnsI la lmI hI
  refine ⟨hwF, hwD, hwI, fun r hr => ?_, fun li hmem => emitText_decode_insn lmI hwI li hmem⟩
  have hrs := emitText_reloc_sound lmD hwD r hr
  exact hrs.2.1 ▸ hrs.1

/-! ## 2. Helpers & Negative `Except String` Error-Path Tests -/

private meta def r64 (g : Reg64) : Reg .W64 := .low g .W64
private meta def r32 (g : Reg64) : Reg .W32 := .low g .W32
private meta def r8 (g : Reg64) : Reg .W8 := .low g .W8

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: unexpected error: {e}"

private meta def expectErr {α : Type} (tag : String) : Except String α → MetaM Unit
  | .error _ => pure ()
  | .ok _ => throwError "{tag}: expected Except.error, got ok"

private meta def checkErrorPaths : MetaM Unit := do
  let retDir : Directive := .instr (.regular .W64 .W64 .ret)
  expectErr "missing_global" (lowerDirectives ["missing"] [.label "fn", retDir])
  expectErr "empty_global" (lowerDirectives [""] [.label "fn", retDir])
  expectErr "dup_global" (lowerDirectives ["f", "f"] [.label "f", retDir])
  expectErr "empty_label" (lowerFn "f" [.label "", retDir])
  expectErr "dup_label" (lowerDirectives ["f"] [.label "f", .label "f", retDir])
  expectErr "two_mem_opds" (lowerFn "f"
    [.instr (.regular .W64 .W64 (.mov (.mem { base := some (.reg .rax), idx := none })
      (.mem { base := some (.reg .rdi), idx := none }))), retDir])
  expectErr "disp_oob" (lowerFn "f"
    [.instr (.regular .W64 .W64 (.mov (r64 .rax) (.mem
      { base := some (.reg .rdi), idx := none, disp := .int64 0x100000000 }))), retDir])
  expectErr "empty_jcc" (lowerFn "f" [.instr (.regular .W64 .W64 (.jcc .z ""))])
  expectErr "empty_call" (lowerFn "f" [.instr (.regular .W64 .W64 (.call (.rel (.label ""))))])
  expectErr "empty_jmp" (lowerFn "f" [.instr (.regular .W64 .W64 (.jmp (.rel (.label ""))))])
  expectErr "empty_rip" (lowerFn "f"
    [.instr (.regular .W64 .W64
      (.lea (r64 .rax) { base := some .rip, idx := none, disp := .label "" })),
     retDir])
  expectErr "bad_word_width" (lowerFn "f" [.word 3 (.int64 0), retDir])
  expectErr "nonconst_word" (lowerFn "f" [.word 8 (.label "x"), retDir])
  expectErr "rsp_sib_idx" (lowerFn "f"
    [.instr (.regular .W64 .W64 (.mov (r64 .rax) (.mem
      { base := some (.reg .rax), idx := some ⟨.rsp, .W8⟩, disp := .int64 0 }))),
     retDir])
  expectErr "high8_rex_conflict" (lowerFn "f"
    [.instr (.regular .W64 .W8 (.mov (.reg .ah) (.reg (r8 .r8)))), retDir])
  expectErr "avx_unsupported" (lowerFn "f"
    [.instr (.avx .W64 .W128 .vzeroupper), retDir])
  expectErr "short_imm_oob" (lowerFn "f"
    [.instr (.regular .W64 .W64 (.jmp (.rel (.int64 0x100000000)))), retDir])

/-! ## 3. Lowering Invariants: `.p2align 5,,12`, RIP-Rel Tables, & Relocs -/

private meta def mkShowcaseModule : List (String × List Directive) :=
  let mRipLocal : AddrExpr := { base := some .rip, idx := none, disp := .label "m1_local_k8" }
  let mRipExtVal : AddrExpr := { base := some .rip, idx := none, disp := .label "c_ext_val" }
  let mRipExtMut : AddrExpr := { base := some .rip, idx := none, disp := .label "c_ext_mut" }
  let mRipExtByte : AddrExpr := { base := some .rip, idx := none, disp := .label "c_ext_byte" }
  [ ("m1_rip_const_tbl",
      [ .instr (.regular .W64 .W64 (.mov (r64 .rax) (.mem mRipLocal)))
      , .instr (.regular .W64 .W64 .ret)
      , .label "m1_local_k8"
      , .word 8 (.int64 0x0123456789abcdef) ])
  , ("m1_rip_globals",
      [ .instr (.regular .W64 .W64 (.lea (r64 .rax) mRipExtVal))
      , .instr (.regular .W64 .W64 (.mov (r64 .rax) (.mem mRipExtVal)))
      , .instr (.regular .W64 .W32 (.add (.mem mRipExtMut) (.imm (.int64 0x12345678))))
      , .instr (.regular .W64 .W8 (.add (.mem mRipExtByte) (.imm (.int64 5))))
      , .instr (.regular .W64 .W64 .ret) ])
  , ("m1_local_call",
      [ .instr (.regular .W64 .W64 (.sub (.reg (r64 .rsp)) (.imm (.int64 8))))
      , .instr (.regular .W64 .W64 (.call (.rel (.label "m1_leaf_local"))))
      , .instr (.regular .W64 .W64 (.add (.reg (r64 .rsp)) (.imm (.int64 8))))
      , .instr (.regular .W64 .W64 .ret)
      , .label "m1_leaf_local"
      , .instr (.regular .W64 .W64 (.lea (r64 .rax)
          { base := some (.reg .rdi), idx := none, disp := .int64 10 }))
      , .instr (.regular .W64 .W64 .ret) ])
  , ("m1_caller",
      [ .instr (.regular .W64 .W64 (.sub (.reg (r64 .rsp)) (.imm (.int64 8))))
      , .instr (.regular .W64 .W64 (.call (.rel (.label "m1_local_call"))))
      , .instr (.regular .W64 .W64 (.add (.reg (r64 .rax)) (.imm (.int64 5))))
      , .instr (.regular .W64 .W64 (.mov (r64 .rdi) (.reg (r64 .rax))))
      , .instr (.regular .W64 .W64 (.add (.reg (r64 .rsp)) (.imm (.int64 8))))
      , .instr (.regular .W64 .W64 (.jmp (.rel (.label "c_tail_add")))) ])
  , ("m1_loop_sum",
      -- Pad prologue so `m1_loop_sum.Lhdr` lands at `offset % 32 ∈ 20..31` (`.p2align 5,,12`).
      List.replicate 7 (.instr (.regular .W64 .W64 (.add (.reg (r64 .rax)) (.imm (.int64 0))))) ++
      [ .instr (.regular .W64 .W32 (.xor (.reg (r32 .rax)) (.reg (r32 .rax))))
      , .label "m1_loop_sum.Lhdr"
      , .instr (.regular .W64 .W64 (.test (.reg (r64 .rdi)) (.reg (r64 .rdi))))
      , .instr (.regular .W64 .W64 (.jcc .z "m1_loop_sum.Ldone"))
      , .instr (.regular .W64 .W64 (.add (.reg (r64 .rax)) (.reg (r64 .rdi))))
      , .instr (.regular .W64 .W64 (.sub (.reg (r64 .rdi)) (.imm (.int64 1))))
      , .instr (.regular .W64 .W64 (.jmp (.rel (.label "m1_loop_sum.Lhdr"))))
      , .label "m1_loop_sum.Ldone"
      , .instr (.regular .W64 .W64 .ret) ]) ]

private meta def checkRuntimeModuleWf (tag : String) (lm : LoweredModule) : MetaM Unit := do
  let text := emitText lm
  if text.size != lm.codeEnd then
    throwError "{tag}: text.size ({text.size}) != codeEnd ({lm.codeEnd})"
  let mut cur := 0
  for it in lm.items do
    if it.offset != cur then
      throwError "{tag}: item offset {it.offset} != expected {cur}"
    match it with
    | .insn li =>
      let enc := encodeResolved li.resolved
      if decode (text.data.toList.drop cur) !=
          some (li.resolved, text.data.toList.drop (cur + enc.length)) then
        throwError "{tag}: decode mismatch at {cur}: {repr li.resolved}"
      if let some r := li.reloc? then
        if r.offset < li.offset || r.offset + 4 > li.offset + enc.length then
          throwError "{tag}: invalid reloc offset {r.offset} for {repr li.resolved}"
        if (text.data.toList.drop r.offset).take 4 != [0, 0, 0, 0] then
          throwError "{tag}: non-zero reloc slot at {r.offset}"
    | .data _ bs =>
      if (text.data.toList.drop cur).take bs.length != bs then
        throwError "{tag}: data bytes mismatch at {cur}"
    cur := cur + it.byteLen
  if cur != lm.codeEnd then
    throwError "{tag}: sum {cur} != codeEnd {lm.codeEnd}"

private meta def checkShowcaseInvariants : MetaM Unit := do
  let lmAl ← expectOk "showcase_align" (lowerDirModule mkShowcaseModule true)
  let lmNo ← expectOk "showcase_noalign" (lowerDirModule mkShowcaseModule false)
  checkRuntimeModuleWf "showcase_align" lmAl
  checkRuntimeModuleWf "showcase_noalign" lmNo
  -- .p2align 5,,12 on m1_loop_sum.Lhdr inserts NOPs so header is 32B aligned
  let some hdrLbl := lmAl.labels.find? (·.name == "m1_loop_sum.Lhdr")
    | throwError "missing m1_loop_sum.Lhdr"
  if hdrLbl.offset % 32 != 0 then
    throwError "expected 32B alignment on m1_loop_sum.Lhdr, got {hdrLbl.offset}"
  if !lmAl.insns.any (·.isAlignNop) || lmAl.insns.length <= lmNo.insns.length then
    throwError "expected loopAlign=true to insert .p2align 5,,12 NOPs on m1_loop_sum.Lhdr"
  -- Relocs: 4 PC32 (`c_ext_val` x2 with addend -4, `c_ext_mut` -8, `c_ext_byte` -5) +
  --         2 PLT32 (`m1_local_call`, `c_tail_add`); 0 relocs for local symbols.
  let rels := lmAl.relocs
  if rels.length != 6 then
    throwError "expected 6 relocs, got {rels.length}: {repr rels}"
  if !rels.any (fun r => r.sym == "m1_local_call" && r.kind == .x86_64Plt32 && r.addend == -4) then
    throwError "missing R_X86_64_PLT32 for intra-module .globl call m1_local_call"
  if !rels.any (fun r => r.sym == "c_tail_add" && r.kind == .x86_64Plt32 && r.addend == -4) then
    throwError "missing R_X86_64_PLT32 for extern tail call c_tail_add"
  let valRels := rels.filter (fun r =>
    r.sym == "c_ext_val" && r.kind == .x86_64Pc32 && r.addend == -4)
  if valRels.length != 2 then
    throwError "expected 2 R_X86_64_PC32 (-4) relocs for c_ext_val"
  if !rels.any (fun r => r.sym == "c_ext_mut" && r.kind == .x86_64Pc32 && r.addend == -8) then
    throwError "missing R_X86_64_PC32 (-8) for addl imm32 RIP-rel c_ext_mut"
  if !rels.any (fun r => r.sym == "c_ext_byte" && r.kind == .x86_64Pc32 && r.addend == -5) then
    throwError "missing R_X86_64_PC32 (-5) for addb imm8 RIP-rel c_ext_byte"
  if rels.any (fun r => r.sym == "m1_local_k8" || r.sym == "m1_leaf_local") then
    throwError "local non-global symbols should resolve locally with 0 relocs"
  -- Short->near branch relaxation (>127B)
  let farDirs : List Directive :=
    [.instr (.regular .W64 .W64 (.jcc .z "L_far"))] ++
      List.replicate 45 (.instr (.regular .W64 .W64 (.add (.reg (r64 .rax)) (.reg (r64 .rcx))))) ++
      [.label "L_far", .instr (.regular .W64 .W64 .ret)]
  let farLm ← expectOk "far_rel" (lowerFn "far_rel" farDirs false)
  checkRuntimeModuleWf "far_rel" farLm
  match farLm.insns[0]? with
  | some li =>
    match li.resolved with
    | .jcc32 .z _ => pure ()
    | other => throwError "expected jcc32 after relaxation, got {repr other}"
  | none => throwError "missing relaxed jcc32"
  -- Raw `.byteArray` directive + `lowerInstrModule` + `assembleInstrModuleToElf64`
  let baLm ← expectOk "byteArray" (lowerFn "ba_fn"
    [.byteArray (ByteArray.mk #[0xc3]), .instr (.regular .W64 .W64 .ret)] false)
  checkRuntimeModuleWf "byteArray" baLm
  if baLm.isPureCode then throwError "expected isPureCode = false with .byteArray"
  let im : List (String × List Instr) :=
    [ ("id_rdi",
      [.regular .W64 .W64 (.mov (r64 .rax) (.reg (r64 .rdi))), .regular .W64 .W64 .ret]) ]
  let lmI ← expectOk "instr_mod" (lowerInstrModule im false)
  checkRuntimeModuleWf "instr_mod" lmI
  let _ ← expectOk "instr_mod_elf" (assembleInstrModuleToElf64 im false)
  -- Symtab invariants: STB_LOCAL non-.L label present, .L* scrubbed, SHN_UNDEF, mapSyms == []
  let inp := toElf64Input lmAl
  if !inp.mapSyms.isEmpty then throwError "expected empty mapSyms for x86_64"
  if inp.textAlign != 32 then throwError "expected textAlign = 32 when loopAlign = true"
  if inp.syms.any (·.name == "m1_loop_sum.Lhdr") then
    throwError "local .L block leaked into Elf64Input syms"
  if !inp.syms.any (fun s => s.name == "m1_leaf_local" && !s.isGlobal && s.isDefined) then
    throwError "missing STB_LOCAL defined symbol m1_leaf_local"
  if !inp.syms.any (fun s => s.name == "c_tail_add" && s.isGlobal && !s.isDefined) then
    throwError "missing SHN_UNDEF symbol c_tail_add"

/-! ## 4. Differential Oracle (`llvm-mc`, GAS, `llvm-objdump`, `readelf`) & Native Execution -/

private meta def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["30"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def parseRelocs (s : String) : List String :=
  let rows := ((s.splitOn "\n").filter (·.startsWith "0000")).map fun l =>
    let toks := (l.splitOn " ").filter (!·.isEmpty)
    match toks with
    | off :: _ :: kind :: symVal :: sym :: rest =>
      String.intercalate " " ([off, kind, symVal, sym] ++ rest)
    | _ => l
  (rows.toArray.qsort (· < ·)).toList

private meta def diffWithTools (dir : System.FilePath) (stem sTxt : String)
    (leanO : ByteArray) (requireBothExact : Bool) : MetaM (Nat × Bool × Bool) := do
  let sPath := dir / s!"{stem}.s"
  let leanPath := dir / s!"{stem}.lean.o"
  let llvmPath := dir / s!"{stem}.llvm.o"
  let gasPath := dir / s!"{stem}.gas.o"
  let leanBin := dir / s!"{stem}.lean.bin"
  let llvmBin := dir / s!"{stem}.llvm.bin"
  let gasBin := dir / s!"{stem}.gas.bin"
  IO.FS.writeFile sPath sTxt
  IO.FS.writeBinFile leanPath leanO
  let _ ← runCmd ["llvm-mc", "-triple=x86_64", "-filetype=obj",
    "-o", llvmPath.toString, sPath.toString]
  let _ ← runCmd ["as", "-o", gasPath.toString, sPath.toString]
  let _ ← runCmd ["objcopy", "-O", "binary", "--only-section=.text",
    leanPath.toString, leanBin.toString]
  let _ ← runCmd ["objcopy", "-O", "binary", "--only-section=.text",
    llvmPath.toString, llvmBin.toString]
  let _ ← runCmd ["objcopy", "-O", "binary", "--only-section=.text",
    gasPath.toString, gasBin.toString]
  let lb ← IO.FS.readBinFile leanBin
  let lvb ← IO.FS.readBinFile llvmBin
  let gb ← IO.FS.readBinFile gasBin
  let lr := parseRelocs (← runCmd ["readelf", "-rW", leanPath.toString])
  let lvr := parseRelocs (← runCmd ["readelf", "-rW", llvmPath.toString])
  let gr := parseRelocs (← runCmd ["readelf", "-rW", gasPath.toString])
  let llvmExact := lb == lvb && lr == lvr
  let gasExact := lb == gb && lr == gr
  if requireBothExact && !(llvmExact && gasExact) then
    throwError ("{stem}: expected exact .text+relocs match vs both llvm-mc and GAS " ++
      s!"(lean={lb.size}B, llvm={lvb.size}B, gas={gb.size}B)")
  if !llvmExact && !gasExact then
    throwError ("{stem}: .text+relocs mismatch vs both llvm-mc and GAS " ++
      s!"(lean={lb.size}B, llvm={lvb.size}B, gas={gb.size}B)")
  let syms ← runCmd ["readelf", "-sW", leanPath.toString]
  if syms.isEmpty then
    throwError "{stem}: empty readelf -sW"
  let dis ← runCmd ["llvm-objdump", "-d", "-r", leanPath.toString]
  if dis.isEmpty then
    throwError "{stem}: empty llvm-objdump output"
  pure (lb.size, llvmExact, gasExact)

private meta def showcaseAsmText (fns : List (String × List Directive)) : String :=
  let (globals, dirs) := flattenDirModule fns
  ".text\n" ++ String.join (globals.map fun g => s!".globl {g}\n") ++
    toATTAligned dirs ++ "\n"

private meta def cDriverSource : String :=
  String.intercalate "\n"
    [ "#include <stdint.h>"
    , "#include <stdio.h>"
    , "extern long sumto(long n);"
    , "extern long callinc(long a, long b);"
    , "extern long ifelse(long a, long b);"
    , "extern long evenodd(long n);"
    , "extern long nested(long n, long m, long k);"
    , "extern long swap(long n, long a, long b);"
    , "extern long m1_rip_const_tbl(void);"
    , "extern long* m1_rip_globals(void);"
    , "extern long m1_local_call(long x);"
    , "extern long m1_caller(long x);"
    , "extern long m1_loop_sum(long n);"
    , "long c_ext_val = 0x1122334455667788L;"
    , "uint32_t c_ext_mut = 0x10000000U;"
    , "uint8_t c_ext_byte = 37;"
    , "long c_tail_add(long x) { return x + 100; }"
    , "int main(void) {"
    , "  if (sumto(10) != 55) return 1;"
    , "  if (callinc(40, 1) != 42) return 2;"
    , "  if (ifelse(1, 7) != 8 || ifelse(0, 7) != 7) return 3;"
    , "  if (evenodd(10) != 1 || evenodd(11) != 0) return 4;"
    , "  if (nested(3, 4, 2) != 48) return 5;"
    , "  if (swap(5, 11, 22) != 22) return 6;"
    , "  if (m1_rip_const_tbl() != 0x0123456789abcdefL) return 7;"
    , "  if ((long)m1_rip_globals() != 0x1122334455667788L) return 8;"
    , "  if (c_ext_mut != 0x22345678U || c_ext_byte != 42) return 9;"
    , "  if (m1_local_call(7) != 17) return 10;"
    , "  if (m1_caller(7) != 122) return 11;"
    , "  if (m1_loop_sum(10) != 55) return 12;"
    , "  puts(\"NATIVE_X64_M1_OK\");"
    , "  return 0;"
    , "}" ]

private meta def dedupProgs : List (String × List Fn) → List String → List (String × List Fn)
  | [], _ => []
  | (nm, fs) :: rest, seen =>
    let key := String.intercalate "," (fs.map (·.name))
    if seen.contains key then dedupProgs rest seen
    else (nm, fs) :: dedupProgs rest (key :: seen)

private meta def scalarBitX64Fn : Fn :=
  ⟨"rt_x64_forms", [i8, i16, i32, i64, i64], [i64],
    fun _ _ (a8, a16, a32, a64, ptr, ()) =>
    .load i8 (.var ptr) fun m8 =>
    .load i16 (.var ptr) fun m16 =>
    .load i32 (.var ptr) fun m32 =>
    .let_ (op1 (.sext 8 64) (.var m8)) fun (sm8, ()) =>
    .let_ (op1 (.sext 16 64) (.var m16)) fun (sm16, ()) =>
    .let_ (op1 (.sext 32 64) (.var m32)) fun (sm32, ()) =>
    .let_ (op2 (.udiv 8) (.var a8) (.imm 3#8)) fun (ud8, ()) =>
    .let_ (op2 (.sdiv 16) (.var a16) (.imm 5#16)) fun (sd16, ()) =>
    .let_ (op2 (.udiv 32) (.var a32) (.imm 7#32)) fun (ud32, ()) =>
    .let_ (op2 (.sdiv 64) (.var a64) (.imm 9#64)) fun (sd64, ()) =>
    .let_ (op1 (.clz 32) (.var ud32)) fun (lz, ()) =>
    .let_ (op1 (.ctz 64) (.var sd64)) fun (tz, ()) =>
    .let_ (op1 (.popcnt 64) (.var tz)) fun (pc, ()) =>
    .let_ (op1 (.bswap i16) (.var sd16)) fun (b16, ()) =>
    .let_ (op1 (.bswap i32) (.var lz)) fun (b32, ()) =>
    .let_ (op1 (.bswap i64) (.var pc)) fun (b64, ()) =>
    .let_ (op2 (.lshr i64) (.var b64) (.var a64)) fun (lsr64, ()) =>
    .let_ (op2 (.ashr i64) (.var lsr64) (.var a64)) fun (asr64, ()) =>
    .let_ (op2 (.rotr i64) (.var asr64) (.var a64)) fun (ror64, ()) =>
    .let_ (op3 (.addc 32) (.var b32) (.var a32) (.imm false)) fun (ac, cy, ()) =>
    .let_ (op3 (.subb 64) (.var ror64) (.var a64) (.var cy)) fun (sb, _, ()) =>
    .let_ (op2 (.smulw 64) (.var sb) (.var a64)) fun (slo, shi, ()) =>
    .let_ (op2 (.cmp .slt i32 .bool rfl) (.var ac) (.imm 10#32)) fun (c0, ()) =>
    .let_ (op2 (.cmp .sge i64 .bool rfl) (.var slo) (.imm (-1#64))) fun (c1, ()) =>
    .let_ (op2 (.and .bool) (.var c0) (.var c1)) fun (cc, ()) =>
    .let_ (op2 (.cmp .slt i8 .bool rfl) (.var m8) (.imm 5#8)) fun (cb8, ()) =>
    .let_ (op2 (.and .bool) (.var cb8) (.var cc)) fun (cc2, ()) =>
    .let_ (op1 (.neg i64) (.var sm32)) fun (nsm32, ()) =>
    .let_ (op3 (.select i64) (.var cc2) (.var sm32) (.var nsm32)) fun (selNeg, ()) =>
    .let_ (op3 (.select i64) (.var cc) (.var sm8) (.var sm16)) fun (sel, ()) =>
    .let_ (op1 (.zext 8 64) (.var ud8)) fun (z8, ()) =>
    .let_ (op1 (.sext 16 64) (.var b16)) fun (s16, ()) =>
    .let_ (op2 (.add i64) (.var sel) (.var selNeg)) fun (t0, ()) =>
    .let_ (op2 (.add i64) (.var t0) (.var shi)) fun (t1, ()) =>
    .let_ (op2 (.add i64) (.var t1) (.var z8)) fun (t2, ()) =>
    .let_ (op2 (.add i64) (.var t2) (.var s16)) fun (out64, ()) =>
    .jnz (.var cc2) (.ret (.var out64, ())) (.ret (.var selNeg, ()))⟩

private meta def checkDifferentialAndNative : MetaM Unit := do
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_amd64_m1_{ts}"
  IO.FS.createDirAll outDir
  try
    let showLm ← expectOk "show_lm" (lowerDirModule mkShowcaseModule true)
    let showElf ← expectOk "show_elf" (emitElf64 showLm)
    let (showBytes, _, _) ← diffWithTools outDir "m1_showcase"
      (showcaseAsmText mkShowcaseModule) showElf false
    let mut totalBytes := showBytes
    let mut llvmExactCnt := 0
    let mut gasExactCnt := 0
    let suites := dedupProgs LeanQbe.T.programs [] ++ [("rt_x64_forms", [scalarBitX64Fn])]
    for (nm, fs) in suites do
      let inl := (Module.optInline { fns := fs }).fns
      let globals := inl.map (·.name)
      let ds ←
        if nm == "chacha20" then
          expectOk s!"compile_{nm}" (Driver.compileFns x64ScalarIsa x64ScalarLegalTarget inl)
        else
          expectOk s!"compile_{nm}" (Driver.compileFns x64Isa x64LegalTarget inl)
      for loopAlign in [false, true] do
        let tag := if loopAlign then "al" else "no"
        let lm ← expectOk s!"lower_{nm}_{tag}" (lowerDirectives globals ds loopAlign)
        checkRuntimeModuleWf s!"{nm}_{tag}" lm
        let elf ← expectOk s!"elf_{nm}_{tag}" (emitElf64 lm)
        let sTxt := (if loopAlign then Driver.emitAsm toATTAligned inl ds
          else Driver.emitAsm Kraken.X64.toATT inl ds) ++ "\n"
        let (sz, lOk, gOk) ← diffWithTools outDir s!"{nm}_{tag}" sTxt elf (!loopAlign)
        totalBytes := totalBytes + sz
        if lOk then llvmExactCnt := llvmExactCnt + 1
        if gOk then gasExactCnt := gasExactCnt + 1
    -- Link & natively execute showcase + compiled suites on this Linux x86-64 host
    let cPath := outDir / "driver.c"
    let exePath := outDir / "m1_run.exe"
    IO.FS.writeFile cPath cDriverSource
    let linkObjs := ["m1_showcase.lean.o", "sumto_al.lean.o", "callinc_al.lean.o",
      "ifelse_al.lean.o", "evenodd_al.lean.o", "nested_al.lean.o", "swap_al.lean.o"]
    let _ ← runCmd (["gcc", "-no-pie", "-O1", "-o", exePath.toString,
      cPath.toString] ++ linkObjs.map (fun f => (outDir / System.FilePath.mk f).toString))
    let runOut ← runCmd [exePath.toString]
    if !hasSubstr runOut "NATIVE_X64_M1_OK" then
      throwError "unexpected native execution output: {runOut}"
    IO.println (s!"OK (Amd64AsmM1Test): {suites.length}x2 suites + showcase " ++
      s!"({totalBytes}B .text, {llvmExactCnt} llvm-mc exact, " ++
      s!"{gasExactCnt} GAS exact, native x86-64 PASS)")
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()

run_meta do
  checkErrorPaths
  checkShowcaseInvariants
  checkDifferentialAndNative

end LeanQbeTest.T.Amd64AsmM1Test
