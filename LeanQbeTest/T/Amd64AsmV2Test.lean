module

import LeanQbe.T.Amd64.AsmV2.Sound
import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
import LeanQbe.T.Amd64.AsmV2.CodeBlobCertBridge
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import LeanQbe.T.Asm.Elf64
import LeanQbeTest.T.Common.Fixtures
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.AsmV2.Sound
meta import LeanQbe.T.Amd64.AsmV2.CodeImageBridge
meta import LeanQbe.T.Amd64.AsmV2.CodeBlobCertBridge
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbeTest.T.KissatSrcCorpusCommon
meta import LeanQbe.T.Examples.Bitblast.Src.Split
meta import LeanQbe.T.LeanLCNF.LcnfC0ArrayDemo
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Clean-Slate Authoritative x86-64 Assembler Test Suite (`Amd64AsmV2Test`)

1. Comprehensive instruction coverage across all supported `Kraken.X64` operations, widths
   (`W8/W16/W32/W64`), addressing modes (`baseDisp`, `sib`, `idxOnly`, `ripRel`), `CondCode`s,
   `RelaxChoices` (`allRel32` & `shortBranches`), `placeEntryZero` (`k₀ = 0` & `k₀ = 1` trampoline),
   negative rejection tests (`alignLoopHeaders = true`, unsupported `.cld`), `CodeBlob` `.bin`
   roundtrip & digest check, and `Elf64` `.o` structure validation (`readelf`).
2. `LinkedCert` and `LinkedCertScc` soundness instantiation (`linkedCert_codeBlob_sound` and
   `linkedCertScc_codeBlob_sound`), `<= std3` axiom audit (`checkAllowedAxioms`), and module
   isolation (`0` Arm64 / `Vll`).
3. Verbatim Intel XED `292`-block containment check against
   `third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt`.
4. Differential disassembly via `objdump -d` and `llvm-objdump -d` across the full op suite and
   compiled corpus (`KissatSrc`, `Bitblast+ARiSCA`, `ArrayDemo C0`, `LratBytes`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64AsmV2Test

open Kraken.X64
open Lean Lean.Meta
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Asm
open LeanQbeTest.T.Common.Fixtures
open LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. Verified `LinkedCert` & `LinkedCertScc` `CodeBlob` Instantiation -/

linked_seg_cert! x64V2Cert
  x64Target x64Layout x64LegalTarget x64LabelClean certMod
  (hints := live) (chunkSize := 2) (compile := true)

private theorem x64V2Cert_calls :
    checkChunksCalls [] [] (x64V2Cert.chunks.map Chunk.acyc) = true := by
  rfl

noncomputable def x64V2Scc :
    LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean certMod [] [] 0 2048 [] :=
  LinkedCertScc.ofLinkedCert x64V2Cert rfl x64V2Cert_calls

theorem x64V2Cert_codeBlob_sound
    {rc : RelaxChoices} {entry? : Option String} {blob : CodeBlob}
    (hasm : assembleX64With rc x64V2Cert.code entry? = .ok blob) (baseAddr : Int64)
    (Γ : Env) (hwf : ∀ f ∈ certMod.fns, f.Wf)
    (hwp : ∀ f ∈ certMod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    ∃ (effProg : Kraken.X64.Program) (k₀ : Nat) (h : _root_.Host),
      h.prog = effProg ∧ h.layout.toSpec = mkX64V2Layout rc effProg baseAddr ∧
      x64V2Cert.code.IsInfixAt h.prog k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg h.layout.toSpec blob ∧
      (∀ f ∈ certMod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget (Env.ofModule certMod Γ) f.name
            (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (x64V2Cert.bound f.name) 0) :=
  linkedCert_codeBlob_sound x64V2Cert hasm baseAddr Γ rfl hwf hwp

theorem x64V2Scc_codeBlob_sound
    {rc : RelaxChoices} {entry? : Option String} {blob : CodeBlob}
    (hasm : assembleX64With rc x64V2Scc.code entry? = .ok blob) (baseAddr : Int64)
    (hwf : ∀ f ∈ certMod.fns, f.Wf) :
    ∃ (effProg : Kraken.X64.Program) (k₀ : Nat) (h : _root_.Host),
      h.prog = effProg ∧ h.layout.toSpec = mkX64V2Layout rc effProg baseAddr ∧
      x64V2Scc.code.IsInfixAt h.prog k₀ ∧
      blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
      @_root_.Host.LabelsUnique h ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        effProg h.layout.toSpec blob ∧
      (∀ f ∈ certMod.fns,
        x64Target.Defined h f.name ∧
        x64Target.FnSpec h f.name
          (legalEnv x64LegalTarget
            (Env.onlyFn f (x64V2Scc.sem (fun _ _ _ _ _ _ _ => False)))
            f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
          (x64V2Scc.bound f.name) 0) :=
  linkedCertScc_codeBlob_sound x64V2Scc hasm baseAddr hwf

/-! ## 2. Comprehensive Instruction & Addressing-Mode Coverage Fixtures -/

private meta def r (g : Reg64) (w : Width) : Reg w := .low g w
private meta def rm (g : Reg64) (w : Width) : RegOrMem w := .reg (.low g w)
private meta def opR (g : Reg64) (w : Width) : Operand w := .reg (.low g w)
private meta def opI {w : Width} (v : Int64) : Operand w := .imm (.int64 v)
private meta def ins (w : Width) (op : Operation w) : Kraken.X64.Directive :=
  .instr (.regular .W64 w op)

private meta def addrZero : AddrExpr := { base := some (.reg .rax), idx := none, disp := .int64 0 }
private meta def addrDisp8 : AddrExpr :=
  { base := some (.reg .rsp), idx := none, disp := .int64 16 }
private meta def addrDisp32 : AddrExpr :=
  { base := some (.reg .r13), idx := none, disp := .int64 0x1234 }
private meta def addrSib : AddrExpr :=
  { base := some (.reg .rbp), idx := some { reg := .r12, scale := .W64 }, disp := .int64 (-8) }
private meta def addrIdxOnly : AddrExpr :=
  { base := none, idx := some { reg := .rcx, scale := .W32 }, disp := .int64 0x40 }
private meta def addrRipLbl : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.label "L_end") .after_current_instruction }
private meta def addrRipNum : AddrExpr := { base := some .rip, idx := none, disp := .int64 32 }

private meta def allCondCodes : List CondCode :=
  [.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

meta def allOpsTestProg : Kraken.X64.Program :=
  [ .label "entry_fn"
  , ins .W64 (.push (.regOrMem (.reg (r .rbp .W64))))
  , ins .W64 (.push (.regOrMem (.reg (r .r15 .W64))))
  , ins .W64 (.mov (rm .rbp .W64) (opR .rsp .W64))
  -- Widths W8/W16/W32/W64 + low8 REX + mem modes
  , ins .W8  (.mov (rm .rsp .W8) (opR .r9 .W8))
  , ins .W8  (.mov (rm .rax .W8) (opI (-1)))
  , ins .W16 (.mov (rm .rbx .W16) (opI 0x1234))
  , ins .W32 (.mov (rm .rcx .W32) (opI 0x12345678))
  , ins .W64 (.mov (rm .rdx .W64) (opI (-5)))
  , ins .W64 (.mov (rm .r10 .W64) (opI 0x1122334455667788))
  , ins .W64 (.mov (.mem addrZero) (opR .rax .W64))
  , ins .W64 (.mov (rm .rax .W64) (.mem addrDisp8))
  , ins .W64 (.mov (rm .rsi .W64) (.mem addrDisp32))
  , ins .W64 (.mov (rm .rdi .W64) (.mem addrSib))
  , ins .W64 (.mov (rm .r8  .W64) (.mem addrIdxOnly))
  , ins .W64 (.mov (rm .r11 .W64) (.mem addrRipLbl))
  , ins .W32 (.mov (rm .r12 .W32) (.mem addrRipNum))
  -- movsx / movzx
  , ins .W16 (.movsx (w' := .W8)  (rm .rax .W16) (rm .rsi .W8))
  , ins .W32 (.movsx (w' := .W8)  (rm .rcx .W32) (.mem addrZero))
  , ins .W64 (.movsx (w' := .W8)  (rm .r8  .W64) (rm .rsp .W8))
  , ins .W32 (.movsx (w' := .W16) (rm .rdx .W32) (rm .rdi .W16))
  , ins .W64 (.movsx (w' := .W16) (rm .r9  .W64) (.mem addrDisp8))
  , ins .W64 (.movsx (w' := .W32) (rm .r10 .W64) (rm .r11 .W32))
  , ins .W16 (.movzx (w' := .W8)  (rm .rax .W16) (rm .rcx .W8))
  , ins .W32 (.movzx (w' := .W8)  (rm .rbx .W32) (.mem addrSib))
  , ins .W64 (.movzx (w' := .W8)  (rm .r12 .W64) (rm .rbp .W8))
  , ins .W32 (.movzx (w' := .W16) (rm .rdx .W32) (rm .rsi .W16))
  , ins .W64 (.movzx (w' := .W16) (rm .r13 .W64) (.mem addrDisp32))
  -- ALU ops across widths
  , ins .W8  (.add (rm .rax .W8)  (opR .rcx .W8))
  , ins .W16 (.or  (rm .rbx .W16) (opI 0x0f0f))
  , ins .W32 (.adc (rm .rcx .W32) (.mem addrZero))
  , ins .W64 (.sbb (rm .rdx .W64) (opI (-16)))
  , ins .W64 (.and (.mem addrDisp8) (opR .rsi .W64))
  , ins .W32 (.sub (rm .r8  .W32) (opI 42))
  , ins .W64 (.xor (rm .r9  .W64) (opR .r9 .W64))
  , ins .W64 (.cmp (rm .r10 .W64) (.mem addrSib))
  -- Unary rmGrp
  , ins .W8  (.not   (rm .rax .W8))
  , ins .W16 (.neg   (rm .rbx .W16))
  , ins .W32 (.mul   (rm .rcx .W32))
  , ins .W64 (.imul1 (.mem addrZero))
  , ins .W32 (.div   (rm .rdx .W32))
  , ins .W64 (.idiv  (rm .r8  .W64))
  , ins .W8  (.inc   (rm .rsi .W8))
  , ins .W64 (.dec   (.mem addrDisp8))
  -- Shifts & Double shifts & BMI2
  , ins .W8  (.rol  (rm .rax .W8)  (.imm8 (.int64 3)))
  , ins .W16 (.ror  (rm .rbx .W16) .cl)
  , ins .W32 (.shl  (rm .rcx .W32) (.imm8 (.int64 1)))
  , ins .W64 (.shr  (rm .rdx .W64) (.imm8 (.int64 7)))
  , ins .W64 (.sar  (.mem addrSib) .cl)
  , ins .W32 (.shld (rm .rax .W32) (r .rcx .W32) (.imm8 (.int64 4)))
  , ins .W64 (.shrd (rm .r8  .W64) (r .r9  .W64) .cl)
  , ins .W32 (.shlx (r .rax .W32) (.mem addrZero) (r .rcx .W32))
  , ins .W64 (.sarx (r .r10 .W64) (rm .r11 .W64) (r .r12 .W64))
  , ins .W64 (.shrx (r .r13 .W64) (.mem addrDisp8) (r .r14 .W64))
  -- Bitcnt & ADX & BMI2 RORX/MULX
  , ins .W32 (.popcnt (r .rax .W32) (rm .rcx .W32))
  , ins .W64 (.tzcnt  (r .r8  .W64) (.mem addrSib))
  , ins .W64 (.lzcnt  (r .r9  .W64) (rm .r10 .W64))
  , ins .W32 (.adcx   (r .rax .W32) (rm .rbx .W32))
  , ins .W64 (.adox   (r .rcx .W64) (.mem addrDisp32))
  , ins .W32 (.rorx   (r .rdx .W32) (rm .rsi .W32) (.int64 5))
  , ins .W64 (.rorx   (r .r11 .W64) (.mem addrZero) (.int64 13))
  , ins .W32 (.mulx   (r .rax .W32) (r .rcx .W32) (rm .rdx .W32))
  , ins .W64 (.mulx   (r .r12 .W64) (r .r13 .W64) (.mem addrSib))
  -- LEA, TEST, IMUL2, BSWAP
  , ins .W32 (.lea (r .rax .W32) addrDisp8)
  , ins .W64 (.lea (r .r14 .W64) addrSib)
  , ins .W64 (.lea (r .r15 .W64) addrRipLbl)
  , ins .W8  (.test (rm .rax .W8)  (opI 0x7f))
  , ins .W32 (.test (rm .rcx .W32) (opR .rdx .W32))
  , ins .W64 (.test (.mem addrZero) (opI (-1)))
  , ins .W16 (.imul none (.reg (r .rax .W16)) (.regOrMem (rm .rbx .W16)))
  , ins .W32 (.imul none (.reg (r .rcx .W32)) (.imm (.int64 7)))
  , ins .W64 (.imul none (.reg (r .r8  .W64)) (.imm (.int64 0x12345)))
  , ins .W64 (.imul none (.reg (r .r9  .W64)) (.regOrMem (.mem addrDisp8)))
  , ins .W32 (.bswap (r .rax .W32))
  , ins .W64 (.bswap (r .r15 .W64))
  -- Non-faulting cache prefetches (PREFETCHT0 / PREFETCHT1)
  , ins .W64 (.prefetch .t0 addrZero)
  , ins .W64 (.prefetch .t0 addrDisp8)
  , ins .W64 (.prefetch .t1 addrSib)
  , ins .W64 (.prefetch .t1 addrDisp32)
  ] ++
  (allCondCodes.map fun cc => ins .W8 (.setcc cc (rm .rax .W8))) ++
  (allCondCodes.map fun cc => ins .W64 (.cmovcc cc (r .r8 .W64) (rm .r9 .W64))) ++
  (allCondCodes.map fun cc => ins .W64 (.jcc cc "L_end")) ++
  [ ins .W64 (.call (.rel (.sub (.label "helper_fn") .after_current_instruction)))
  , ins .W64 (.call (.rel (.int64 0)))
  , ins .W64 (.call (.reg (r .r10 .W64)))
  , ins .W64 (.call (.mem addrZero))
  , ins .W64 (.jmp (.rel (.sub (.label "L_end") .after_current_instruction)))
  , ins .W64 (.jmp (.rel (.int64 0)))
  , ins .W64 (.jmp (.reg (r .r11 .W64)))
  , ins .W64 (.jmp (.mem addrDisp8))
  , .label "L_end"
  , ins .W64 (.pop (rm .r15 .W64))
  , ins .W64 (.pop (rm .rbp .W64))
  , ins .W64 .ret
  , .label "helper_fn"
  , ins .W64 .ret
  ]

private meta def branchRelaxProg : Kraken.X64.Program :=
  [ .label "fn0"
  , ins .W64 (.jcc .z "fn1")
  , ins .W64 (.jmp (.rel (.sub (.label "fn1") .after_current_instruction)))
  , .label "fn1"
  , ins .W64 .ret
  ]

/-! ## 3. Unit Tests, XED Verbatim Containment, `MiniElf64`, & Differential Disassembly -/

private meta def containsSubstr (haystack needle : String) : Bool :=
  needle.isEmpty || (haystack.splitOn needle).length > 1

private meta def checkVerbatimXedBlocks : IO Unit := do
  let xedPath := "third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt"
  let xedText ← IO.FS.readFile xedPath
  let blocks := xedSubsetBlocks
  if blocks.size == 0 then
    throw <| IO.userError "XedSubsetText.xedSubsetBlocks is empty"
  for i in [:blocks.size] do
    let (iclass, blkText) := blocks[i]!
    if !containsSubstr xedText blkText then
      throw <| IO.userError
        s!"XED block #{i} ({iclass}) is NOT a verbatim substring of {xedPath}"
  IO.println s!"OK (XED verbatim check): {blocks.size}/{blocks.size} blocks verified verbatim"

private meta def checkCodeBlobRoundtripAndRelax : IO Unit := do
  let blob32 ← IO.ofExcept <| assembleX64With .allRel32 branchRelaxProg (some "fn0")
  if blob32.bytes.size != 12 then
    throw <| IO.userError s!"expected 12 bytes under allRel32, got {blob32.bytes.size}"
  let rcShort : RelaxChoices := { shortBranches := #[true, true], alignLoopHeaders := false }
  let blobShort ← IO.ofExcept <| assembleX64With rcShort branchRelaxProg (some "fn0")
  if blobShort.bytes.size != 5 then
    throw <| IO.userError s!"expected 5 bytes under shortBranches, got {blobShort.bytes.size}"
  let blobTramp ← IO.ofExcept <| assembleX64With .allRel32 branchRelaxProg (some "fn1")
  if blobTramp.bytes.size != 17 then
    throw <| IO.userError s!"expected 17 bytes with 5B tramp, got {blobTramp.bytes.size}"
  -- alignLoopHeaders = true must fail closed
  match assembleX64With { alignLoopHeaders := true } branchRelaxProg none with
  | .ok _ => throw <| IO.userError "expected alignLoopHeaders=true to fail"
  | .error _ => pure ()
  -- Bare `.label` on `%rip` or in `.jmp (.rel _)` / `.call (.rel _)` must fail closed
  match assembleX64 [.label "L",
      .instr (.regular .W64 .W64 (.lea (.low .rax .W64)
        { base := some .rip, idx := none, disp := .label "L" }))] none with
  | .ok _ => throw <| IO.userError "expected bare .label on %rip to fail"
  | .error _ => pure ()
  match assembleX64 [.label "L",
      .instr (.regular .W64 .W64 (.jmp (.rel (.label "L"))))] none with
  | .ok _ => throw <| IO.userError "expected bare .label in jmp .rel to fail"
  | .error _ => pure ()
  match assembleX64 [.label "L",
      .instr (.regular .W64 .W64 (.call (.rel (.label "L"))))] none with
  | .ok _ => throw <| IO.userError "expected bare .label in call .rel to fail"
  | .error _ => pure ()
  -- Unsupported operation (.cld) must fail closed
  match assembleX64 [.instr (.regular .W64 .W64 .cld)] with
  | .ok _ => throw <| IO.userError "expected unsupported .cld to fail"
  | .error _ => pure ()
  -- CodeBlob .bin roundtrip + digest tamper rejection
  let bin := blob32.toBin
  let blobDec ← IO.ofExcept <| CodeBlob.ofBin bin
  if blobDec != blob32 then
    throw <| IO.userError "CodeBlob.toBin/ofBin roundtrip mismatch"
  let tampered := bin.set! 24 (bin.get! 24 ^^^ 0xff)
  match CodeBlob.ofBin tampered with
  | .ok _ => throw <| IO.userError "tampered CodeBlob.ofBin unexpectedly passed"
  | .error _ => pure ()
  -- .byteArray + .word (1/2/4/8) coverage
  let dataProg : Kraken.X64.Program :=
    [ .label "d0"
    , ins .W64 (.jmp (.rel (.sub (.label "d1") .after_current_instruction)))
    , .byteArray ⟨#[0x90, 0x90]⟩
    , .word 1 (.int64 0x42)
    , .word 2 (.int64 0x1234)
    , .word 4 (.int64 0x12345678)
    , .word 8 (.int64 0x1122334455667788)
    , .label "d1"
    , ins .W64 .ret
    ]
  let dataBlob ← IO.ofExcept <| assembleX64 dataProg (some "d0")
  if dataBlob.bytes.size != 23 then
    throw <| IO.userError s!"expected 23 bytes for dataProg, got {dataBlob.bytes.size}"

private meta def runTool (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{cmd} {args.toList} failed (exit {out.exitCode}): {out.stderr}"
  pure out.stdout

private meta def resolveLlvmObjdump : IO String := do
  let llvmBin :=
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/"
  for c in ["llvm-objdump", llvmBin ++ "llvm-objdump"] do
    try
      let res ← IO.Process.output { cmd := c, args := #["--version"] }
      if res.exitCode == 0 then return c
    catch _ => pure ()
  throw <| IO.userError "Amd64AsmV2Test: llvm-objdump not found in PATH or crosstool"

private meta def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private meta def countDisasmBytesAndInsns (outText : String) : Nat × Nat :=
  let lines := outText.splitOn "\n"
  lines.foldl (fun (bytesAcc, insnsAcc) ln =>
    let trimmed := ln.trimAsciiStart.toString
    if trimmed.isEmpty then (bytesAcc, insnsAcc)
    else
      match trimmed.splitOn ":" with
      | addrPart :: rhsParts =>
        if !addrPart.isEmpty && addrPart.toList.all isHexChar then
          let rhs := (String.intercalate ":" rhsParts).trimAsciiStart.toString
          let cols := rhs.splitOn "\t"
          let hexCol := cols.head!
          let byteToks := (hexCol.splitOn " ").filter fun tok =>
            tok.length == 2 && tok.toList.all isHexChar
          let hasMnemonic := cols.length >= 2 && !cols[1]!.trimAsciiStart.toString.isEmpty
          (bytesAcc + byteToks.length, insnsAcc + if hasMnemonic then 1 else 0)
        else (bytesAcc, insnsAcc)
      | _ => (bytesAcc, insnsAcc)) (0, 0)

private meta def checkObjdumpParity (tag : String) (prog : Kraken.X64.Program)
    (entry? : Option String) (verifyReadelf : Bool := false) : IO (Nat × Nat × Nat) := do
  let blob ← IO.ofExcept <| assembleX64 prog entry?
  let elfBytes ← IO.ofExcept <| serializeCodeBlobElf64 blob "main_fn"
  let pid ← IO.Process.getPID
  let tmpPath : System.FilePath := s!"/tmp/leanqbe_asmv2_{tag}_{pid}.o"
  IO.FS.writeBinFile tmpPath elfBytes
  try
    if verifyReadelf then
      let hdr ← runTool "readelf" #["-h", tmpPath.toString]
      let secs ← runTool "readelf" #["-S", "-W", tmpPath.toString]
      let syms ← runTool "readelf" #["-s", "-W", tmpPath.toString]
      let rels ← runTool "readelf" #["-r", tmpPath.toString]
      if !containsSubstr hdr "REL (Relocatable file)" ||
          !containsSubstr hdr "Advanced Micro Devices X86-64" then
        throw <| IO.userError s!"readelf header mismatch:\n{hdr}"
      if !containsSubstr secs ".text" || !containsSubstr secs ".note.GNU-stack" then
        throw <| IO.userError s!"readelf missing expected sections:\n{secs}"
      if !containsSubstr syms "FUNC    GLOBAL DEFAULT    1 main_fn" then
        throw <| IO.userError s!"readelf missing global main_fn symbol:\n{syms}"
      if !containsSubstr rels "There are no relocations in this file." then
        throw <| IO.userError s!"expected 0 relocations, got:\n{rels}"
    let objOut ← runTool "objdump" #["-d", "-M", "intel", tmpPath.toString]
    let llvmCmd ← resolveLlvmObjdump
    let llvmOut ← runTool llvmCmd #["-d", "--x86-asm-syntax=intel", tmpPath.toString]
    for (tool, txt) in [("objdump", objOut), ("llvm-objdump", llvmOut)] do
      if containsSubstr txt "(bad)" || containsSubstr txt "<unknown>" then
        throw <| IO.userError s!"{tag}: {tool} reported bad instruction:\n{txt}"
    let (objBytes, objInsns) := countDisasmBytesAndInsns objOut
    let (llvmBytes, llvmInsns) := countDisasmBytesAndInsns llvmOut
    let instrDirs := prog.foldl (fun n d => match d with | .instr _ => n + 1 | _ => n) 0
    let dataDirs := prog.foldl (fun n d =>
      match d with | .byteArray _ | .word _ _ => n + 1 | _ => n) 0
    if dataDirs == 0 then
      if objBytes != blob.bytes.size || llvmBytes != blob.bytes.size then
        throw <| IO.userError
          s!"{tag}: byte mismatch blob={blob.bytes.size} obj={objBytes} llvm={llvmBytes}"
      let expInsns :=
        if entry?.isSome && objInsns == instrDirs + 1 then instrDirs + 1 else instrDirs
      if objInsns != expInsns || llvmInsns != expInsns then
        throw <| IO.userError
          s!"{tag}: insn count mismatch exp={expInsns} obj={objInsns} llvm={llvmInsns}"
    pure (instrDirs, blob.bytes.size, objInsns)
  finally
    try IO.FS.removeFile tmpPath catch _ => pure ()

private meta def compileCorpus (tag : String) (m : LeanQbe.T.Module) : IO Kraken.X64.Program := do
  match Driver.compileFns x64Isa x64LegalTarget m.fns with
  | .ok dirs => pure (dirs ++ m.exits.map x64Frame.label)
  | .error e => throw <| IO.userError s!"{tag}: Driver.compileFns failed: {e}"

/-! ## 4. Negative Kernel Regression Tests (`¬ XedKrakenDecodeRel`) -/

private def chunkBlocksIclassOk (c : List (String × List String)) : Bool :=
  c.all fun p =>
    match p.2 with
    | [] => false
    | a :: rest =>
      rawBlockNoNewline (a :: rest) &&
      match parseXedLinesAux "" "" none none [] ((a :: rest).map (·.toByteArray.data.toList)) with
      | .ok forms => forms.all (·.iclass == p.1)
      | .error _ => true

private theorem xedChunk0_ic : chunkBlocksIclassOk xedBlocksAluRawChunk0 = true := by decide
private theorem xedChunk1_ic : chunkBlocksIclassOk xedBlocksAluRawChunk1 = true := by decide
private theorem xedChunk2_ic : chunkBlocksIclassOk xedBlocksAluRawChunk2 = true := by decide
private theorem xedChunk3_ic : chunkBlocksIclassOk xedBlocksAluRawChunk3 = true := by decide
private theorem xedChunk4_ic : chunkBlocksIclassOk xedBlocksAluRawChunk4 = true := by decide
private theorem xedChunk5_ic : chunkBlocksIclassOk xedBlocksAluRawChunk5 = true := by decide
private theorem xedChunk6_ic : chunkBlocksIclassOk xedBlocksCcRawChunk0 = true := by decide
private theorem xedChunk7_ic : chunkBlocksIclassOk xedBlocksCcRawChunk1 = true := by decide
private theorem xedChunk8_ic : chunkBlocksIclassOk xedBlocksCcRawChunk2 = true := by decide
private theorem xedChunk9_ic : chunkBlocksIclassOk xedBlocksCcRawChunk3 = true := by decide
private theorem xedChunk10_ic : chunkBlocksIclassOk xedBlocksMisc1RawChunk0 = true := by decide
private theorem xedChunk11_ic : chunkBlocksIclassOk xedBlocksMisc1RawChunk1 = true := by decide
private theorem xedChunk12_ic : chunkBlocksIclassOk xedBlocksMisc1RawChunk2 = true := by decide
private theorem xedChunk13_ic : chunkBlocksIclassOk xedBlocksMisc1RawChunk3 = true := by decide
private theorem xedChunk14_ic : chunkBlocksIclassOk xedBlocksMisc2RawChunk0 = true := by decide
private theorem xedChunk15_ic : chunkBlocksIclassOk xedBlocksMisc2RawChunk1 = true := by decide
private theorem xedChunk16_ic : chunkBlocksIclassOk xedBlocksMisc2RawChunk2 = true := by decide
private theorem xedChunk17_ic : chunkBlocksIclassOk xedBlocksMisc2RawChunk3 = true := by decide
private theorem xedChunk18_ic : chunkBlocksIclassOk xedBlocksVecF64Raw = true := by decide
private theorem xedChunk19_ic : chunkBlocksIclassOk xedBlocksVecAvx2BitRaw = true := by decide
private theorem xedChunk20_ic : chunkBlocksIclassOk xedBlocksVecAvx2PdRaw = true := by decide
private theorem xedChunk21_ic : chunkBlocksIclassOk xedBlocksVecEvexRaw = true := by decide

private theorem xedSubsetRawChunks_ic_ok :
    xedSubsetRawChunks.all chunkBlocksIclassOk = true := by
  simp only [xedSubsetRawChunks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨xedChunk0_ic, xedChunk1_ic, xedChunk2_ic, xedChunk3_ic, xedChunk4_ic, xedChunk5_ic,
    xedChunk6_ic, xedChunk7_ic, xedChunk8_ic, xedChunk9_ic, xedChunk10_ic, xedChunk11_ic,
    xedChunk12_ic, xedChunk13_ic, xedChunk14_ic, xedChunk15_ic, xedChunk16_ic, xedChunk17_ic,
    xedChunk18_ic, xedChunk19_ic, xedChunk20_ic, xedChunk21_ic⟩

private theorem xedSubsetBlocks_rawEntry {bi : Nat} (hlt : bi < xedSubsetBlocks.size) :
    ∃ (chunk : List (String × List String)) (ic : String) (a : String) (rest : List String),
      chunk ∈ xedSubsetRawChunks ∧ (ic, a :: rest) ∈ chunk ∧
      rawBlockNoNewline (a :: rest) = true ∧
      (xedSubsetBlocks[bi]'hlt) = (ic, xedJoinLines (a :: rest)) := by
  have hltL : bi < (xedSubsetRawChunks.flatten.map fun p => (p.1, xedJoinLines p.2)).length := hlt
  have hmem : (xedSubsetRawChunks.flatten.map fun p => (p.1, xedJoinLines p.2))[bi]'hltL ∈
      xedSubsetRawChunks.flatten.map fun p => (p.1, xedJoinLines p.2) := List.getElem_mem hltL
  simp only [List.mem_map, List.mem_flatten] at hmem
  rcases hmem with ⟨⟨ic, lines⟩, ⟨chunk, hchunk, hmemC⟩, heq⟩
  have hcb := List.all_eq_true.mp xedSubsetRawChunks_ic_ok chunk hchunk
  have hp := List.all_eq_true.mp hcb (ic, lines) hmemC
  cases lines with
  | nil => cases hp
  | cons a rest =>
    simp only [Bool.and_eq_true] at hp
    refine ⟨chunk, ic, a, rest, hchunk, hmemC, hp.1, ?_⟩
    have hidx : (xedSubsetBlocks[bi]'hlt) =
        (xedSubsetRawChunks.flatten.map fun p => (p.1, xedJoinLines p.2))[bi]'hltL := rfl
    rw [hidx, ← heq]

private def checkBlockLinesIc (bytes : ByteArray) (ic : String)
    (bad : XedDecodedInst → Bool) (p : String × List String) : Bool :=
  if p.1 != ic then true
  else match p.2 with
  | [] => true
  | a :: rest =>
    match evalSpinePrefix bytes with
    | none => true
    | some (sp, mp, env₁, off₀) =>
      match parseXedLinesAux "" "" none none [] ((a :: rest).map (·.toByteArray.data.toList)) with
      | .error _ => true
      | .ok forms =>
        forms.all fun form =>
          match matchFormAt form sp mp env₁ bytes off₀ with
          | none => true
          | some (env₂, len) =>
            if 1 ≤ len && len ≤ 15 && len ≤ bytes.size then
              bad { len, iclass := form.iclass, iform := form.iform,
                    env := env₂, ops := evalFormOperands form env₂ }
            else true

private def xedDecodesCheckIc (bytes : ByteArray) (ic : String)
    (bad : XedDecodedInst → Bool) : Bool :=
  xedSubsetRawChunks.all (·.all (checkBlockLinesIc bytes ic bad))

private theorem xedDecodesCheckIc_sound {bytes : ByteArray} {ic : String}
    {bad : XedDecodedInst → Bool}
    (hok : xedDecodesCheckIc bytes ic bad = true) {x : XedDecodedInst}
    (hxd : XedDecodes bytes x) (hic : x.iclass = ic) : bad x = true := by
  cases hxd with
  | @mk bi hlt forms form sp mp off₀ len env₁ env₂ hp hf hev hm hl1 hl15 hsz =>
    dsimp only at hic
    obtain ⟨chunk, ic0, a, rest, hchunk, hmemC, hno, hblkEq⟩ := xedSubsetBlocks_rawEntry hlt
    have hcb := List.all_eq_true.mp xedSubsetRawChunks_ic_ok chunk hchunk
    have hpc := List.all_eq_true.mp hcb (ic0, a :: rest) hmemC
    simp only [Bool.and_eq_true] at hpc
    have hpAux : parseXedBlock (xedSubsetBlocks[bi]'hlt).2 =
        parseXedLinesAux "" "" none none [] ((a :: rest).map (·.toByteArray.data.toList)) := by
      rw [hblkEq]; exact parseXedBlock_xedJoinLines a rest (by simpa [rawBlockNoNewline] using hno)
    rw [hp] at hpAux
    have hformIc : (form.iclass == ic0) = true := by
      have hp2 := hpc.2; rw [← hpAux] at hp2
      exact List.all_eq_true.mp hp2 form hf
    have hic0 : ic0 = ic := (beq_iff_eq.mp hformIc).symm.trans hic
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hok chunk hchunk) (ic0, a :: rest) hmemC
    unfold checkBlockLinesIc at hchk
    have hne : (ic0 != ic) = false := by simp [bne, hic0]
    dsimp only at hchk
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hev] at hchk
    rw [← hpAux] at hchk
    have hfm := List.all_eq_true.mp hchk form hf
    rw [hm] at hfm; dsimp only at hfm
    simp only [hl1, hl15, hsz, Bool.and_self, decide_true, ↓reduceIte] at hfm
    exact hfm

private def negRaxMem : AddrExpr := { base := some (.reg .rax), idx := none, disp := .int64 0 }
private def negRsiMem : AddrExpr := { base := some (.reg .rsi), idx := none, disp := .int64 0 }

private def badFirstMemNotV (x : XedDecodedInst) : Bool :=
  match x.ops.filter (fun o => o.vis != "SUPP") with
  | o0 :: _ => o0.width != "v"
  | [] => true

private def badEoszNot3 (x : XedDecodedInst) : Bool := x.env.get "EOSZ" != 3

private def badSecondOpNotB (x : XedDecodedInst) : Bool :=
  match x.ops.filter (fun o => o.vis != "SUPP") with
  | [_, o1] => o1.width != "b"
  | _ => true

private def badPrefixOrOsz (x : XedDecodedInst) : Bool :=
  x.env.get "ASZ" != 0 || x.env.get "SEG_OVD" != 0 ||
  x.env.get "LOCK" != 0 || x.env.get "OSZ" != 0

theorem neg_not_byte_as_w64 : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0xF6, 0x10] sz
      (.regular .W64 .W64 (.not (.mem negRaxMem))) pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound (bytes := ByteArray.mk #[0xF6, 0x10]) (ic := "NOT")
    (bad := badFirstMemNotV) (by decide) hxd hxm.2.2.1
  rcases hxm.2.2.2.2 with ⟨o0, hops, _, _, _, hmw⟩
  simp only [badFirstMemNotV, hops, hmw.1] at hbad; cases hbad

theorem neg_not_dword_as_w64 : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0xF7, 0x10] sz
      (.regular .W64 .W64 (.not (.mem negRaxMem))) pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound (bytes := ByteArray.mk #[0xF7, 0x10]) (ic := "NOT")
    (bad := badEoszNot3) (by decide) hxd hxm.2.2.1
  rcases hxm.2.2.2.2 with ⟨o0, _, _, _, _, hmw⟩
  simp only [badEoszNot3, hmw.2] at hbad; cases hbad

theorem neg_shl_byte_as_w64 : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0xD2, 0x20] sz
      (.regular .W64 .W64 (.shl (.mem negRaxMem) .cl)) pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound (bytes := ByteArray.mk #[0xD2, 0x20]) (ic := "SHL")
    (bad := badFirstMemNotV) (by decide) hxd hxm.2.2.1
  rcases hxm.2.2.2.2 with ⟨o0, _, hops, ⟨_, _, _, hmw⟩, _⟩
  simp only [badFirstMemNotV, hops, hmw.1] at hbad; cases hbad

theorem neg_add_dword_as_w64 : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0x83, 0x00, 0x01] sz
      (.regular .W64 .W64 (.add (.mem negRaxMem) (.imm (.int64 1)))) pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound (bytes := ByteArray.mk #[0x83, 0x00, 0x01]) (ic := "ADD")
    (bad := badEoszNot3) (by decide) hxd hxm.2.2.1
  rcases hxm.2.2.2.2 with ⟨o0, _, _, ⟨_, _, _, hmw⟩, _⟩
  simp only [badEoszNot3, hmw.2] at hbad; cases hbad

theorem neg_mov_dword_as_w64 : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0xC7, 0x00, 0x01, 0x00, 0x00, 0x00] sz
      (.regular .W64 .W64 (.mov (.mem negRaxMem) (.imm (.int64 1)))) pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound
    (bytes := ByteArray.mk #[0xC7, 0x00, 0x01, 0x00, 0x00, 0x00]) (ic := "MOV")
    (bad := badEoszNot3) (by decide) hxd hxm.2.2.1
  rcases hxm.2.2.2.2 with ⟨o0, _, _, ⟨_, _, _, hmw⟩, _⟩
  simp only [badEoszNot3, hmw.2] at hbad; cases hbad

theorem neg_movsx_word_as_w8 : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0x48, 0x0F, 0xBF, 0x06] sz
      (.regular .W64 .W64 (.movsx (w' := .W8) (.reg (.low .rax .W64)) (.mem negRsiMem)))
      pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound
    (bytes := ByteArray.mk #[0x48, 0x0F, 0xBF, 0x06]) (ic := "MOVSX")
    (bad := badSecondOpNotB) (by decide) hxd hxm.2.2.2.1
  rcases hxm.2.2.2.2.2 with ⟨o0, o1, hops, _, _, m, _, _, hmw⟩
  have hmw' : o1.width = "b" := hmw
  simp only [badSecondOpNotB, hops] at hbad
  rw [hmw'] at hbad
  cases hbad

-- Per vendored Intel XED `IMMUNE66_LOOP64()`, `0x66 + CALL [RAX]` (`66 FF 10`) clears `OSZ = 0`
-- and forces `EOSZ = 3` in 64-bit mode, whereas `0x66 + PUSH RAX` (`66 50`, `DF64()` without
-- `FORCE64()`/`IMMUNE66_LOOP64()`) decodes with `OSZ = 1, EOSZ = 1` (`PUSH AX`) and is rejected
-- as `.W64` `PUSH RAX`:
#guard xedDecodesCheckIc (ByteArray.mk #[0x66, 0xFF, 0x10]) "CALL_NEAR"
  (fun x => x.env.get "OSZ" == 0 && x.env.get "PREFIX66" == 1 && x.env.get "EOSZ" == 3) == true

theorem neg_push_osz_prefix : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0x66, 0x50] sz
      (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rax .W64))))) pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound (bytes := ByteArray.mk #[0x66, 0x50])
    (ic := "PUSH") (bad := badPrefixOrOsz) (by decide) hxd hxm.2.2.2.1
  rcases hxm.2.1 with ⟨h1, h2, h3, _⟩
  have h4 := hxm.2.2.2.2.1
  simp only [badPrefixOrOsz, h1, h2, h3, h4] at hbad; cases hbad

theorem neg_mov_asz_prefix : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0x67, 0x48, 0x8B, 0x00] sz
      (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem negRaxMem))))
      pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound
    (bytes := ByteArray.mk #[0x67, 0x48, 0x8B, 0x00]) (ic := "MOV")
    (bad := badPrefixOrOsz) (by decide) hxd hxm.2.2.1
  rcases hxm.2.1 with ⟨h1, h2, h3, _⟩
  have h4 := hxm.2.2.2.1
  simp only [badPrefixOrOsz, h1, h2, h3, h4] at hbad; cases hbad

theorem neg_mov_seg_prefix : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0x64, 0x48, 0x8B, 0x00] sz
      (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem negRaxMem))))
      pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound
    (bytes := ByteArray.mk #[0x64, 0x48, 0x8B, 0x00]) (ic := "MOV")
    (bad := badPrefixOrOsz) (by decide) hxd hxm.2.2.1
  rcases hxm.2.1 with ⟨h1, h2, h3, _⟩
  have h4 := hxm.2.2.2.1
  simp only [badPrefixOrOsz, h1, h2, h3, h4] at hbad; cases hbad

theorem neg_mov_lock_prefix : ∀ pc sz labels,
    ¬ XedKrakenDecodeRel [0xF0, 0x48, 0x8B, 0x00] sz
      (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem negRaxMem))))
      pc labels := by
  intro pc sz labels ⟨x, hxd, hxm⟩
  have hbad := xedDecodesCheckIc_sound
    (bytes := ByteArray.mk #[0xF0, 0x48, 0x8B, 0x00]) (ic := "MOV")
    (bad := badPrefixOrOsz) (by decide) hxd hxm.2.2.1
  rcases hxm.2.1 with ⟨h1, h2, h3, _⟩
  have h4 := hxm.2.2.2.1
  simp only [badPrefixOrOsz, h1, h2, h3, h4] at hbad; cases hbad

private def bareRipAddr (l : String) : AddrExpr :=
  { base := some .rip, idx := none, disp := .label l }

/-- Bare `.label l` is rejected by `extractRelLabel?` (only `l - after_current_instruction`
matches Kraken's `end + disp` semantics). -/
theorem neg_extractRelLabel_bare (l : String) :
    extractRelLabel? (.label l) = none ∧
    extractRelLabel? (.sub (.label l) .after_current_instruction) = some l :=
  ⟨rfl, rfl⟩

/-- Bare `.label l` with `%rip` base never satisfies `xedMemMatches` (Kraken's EA is `end + l`,
not `l`). -/
theorem neg_xedMemMatches_bare_rip_label (l : String) (m : XedMem)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) :
    ¬ xedMemMatches (bareRipAddr l) m pc sz labels := by
  intro h
  rcases h with ⟨_, _, _, _, v, hev, _⟩
  cases hev

/-- Generated AST with bare `.label l` on `%rip` never satisfies `XedKrakenDecodeRel`. -/
theorem neg_xedKrakenDecodeRel_bare_rip_label_lea (l : String) (bs : List UInt8) (sz : Nat)
    (pc : Int64) (labels : Kraken.Label → Int64) :
    ¬ XedKrakenDecodeRel bs sz
        (.regular .W64 .W64 (.lea (.low .rax .W64) (bareRipAddr l))) pc labels := by
  intro ⟨_, _, _, _, _, _, _, _, _, _, _, m, _, hmem⟩
  exact neg_xedMemMatches_bare_rip_label l m pc sz labels hmem

/-- Bare `.label l` never satisfies `xedRelMatches` (for `.jmp (.rel _)` / `.call (.rel _)`). -/
theorem neg_xedRelMatches_bare_label (l : String) (op : XedDecOp) (dw : Nat)
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) :
    ¬ xedRelMatches (.label l) op dw pc sz labels := by
  intro ⟨_, _, _, _, v, hev, _⟩
  cases hev

/-- `Codec` (`encodeDirectiveAt` and `assembleX64`) rejects generated ASTs using bare `.label l`
on `%rip` or in `.jmp (.rel _)` / `.call (.rel _)`. -/
theorem neg_codec_rejects_bare_rip_label (rc : RelaxChoices) (lookup : String → Option Nat)
    (curPc brIdx : Nat) (l : String) :
    (∀ r, encodeDirectiveAt rc lookup curPc brIdx
      (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (bareRipAddr l)))) ≠ .ok r) ∧
    (∀ r, encodeDirectiveAt rc lookup curPc brIdx
      (.instr (.regular .W64 .W64 (.jmp (.rel (.label l))))) ≠ .ok r) ∧
    (∀ r, encodeDirectiveAt rc lookup curPc brIdx
      (.instr (.regular .W64 .W64 (.call (.rel (.label l))))) ≠ .ok r) := by
  refine ⟨fun r h => ?_, fun r h => ?_, fun r h => ?_⟩
  · simp [encodeDirectiveAt, isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket,
      withRipEst, resolveReg64, resolveMemAddr, bareRipAddr, extractRelLabel?, evalConstInt,
      bind, Except.bind] at h
    change Except.error _ = Except.ok r at h
    cases h
  · simp [encodeDirectiveAt, isRelBranchInstr, extractRelLabel?, evalConstInt,
      Except.map, bind, Except.bind] at h
  · simp [encodeDirectiveAt, isRelBranchInstr, isRelCallInstr, extractRelLabel?, evalConstInt,
      Except.map, bind, Except.bind] at h

theorem neg_assembleX64_rejects_bare_rip_label (l : String) :
    ∀ b, assembleX64 [.label l,
      .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (bareRipAddr l)))] none ≠ .ok b := by
  intro b h
  have h1 : ∀ lookup curPc brIdx r,
      encodeDirectiveAt .allRel32 lookup curPc brIdx
        (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (bareRipAddr l)))) ≠ .ok r :=
    fun lookup curPc brIdx => (neg_codec_rejects_bare_rip_label .allRel32 lookup curPc brIdx l).1
  unfold assembleX64 assembleX64With at h
  simp only [RelaxChoices.allRel32, placeEntryZero, Bool.false_eq_true, ↓reduceIte,
    pure, Except.pure, bind, Except.bind] at h
  cases hp : pass1Layout { shortBranches := #[], alignLoopHeaders := false }
      [.label l, .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (bareRipAddr l)))] with
  | error _ => rw [hp] at h; cases h
  | ok p =>
    rw [hp] at h; dsimp only at h
    split at h
    · cases h
    · dsimp only [emitProgAux] at h
      have hlbl : encodeDirectiveAt { shortBranches := #[], alignLoopHeaders := false }
          (fun s => p.1[s]?) 0 0 (.label l) = .ok ([], 0) := rfl
      rw [hlbl] at h
      dsimp only [bind, Except.bind, List.length_nil, Nat.add_zero] at h
      cases he : encodeDirectiveAt { shortBranches := #[], alignLoopHeaders := false }
          (fun s => p.1[s]?) 0 0
          (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (bareRipAddr l)))) with
      | error _ => rw [he] at h; cases h
      | ok r => exact h1 (fun s => p.1[s]?) 0 0 r he

run_meta do
  checkVerbatimXedBlocks
  checkCodeBlobRoundtripAndRelax
  let (uDirs, uBytes, uInsns) ← checkObjdumpParity "allOps" allOpsTestProg (some "entry_fn") true
  let kProg ← compileCorpus "kissat" LeanQbeTest.T.KissatSrcCorpusCommon.srcClosedModule
  let bProg ← compileCorpus "bitblast"
    LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule
  let aProg ← compileCorpus "arrayDemo" LeanQbe.T.LeanLCNF.arrayDemoLinkedMod
  let lProg ← compileCorpus "lrat" LeanQbe.T.Examples.LratBytes.lratBytesModule
  let (kDirs, kBytes, kInsns) ← checkObjdumpParity "kissat" kProg none
  let (bDirs, bBytes, bInsns) ← checkObjdumpParity "bitblast" bProg none
  let (aDirs, aBytes, aInsns) ← checkObjdumpParity "arrayDemo" aProg none
  let (lDirs, lBytes, lInsns) ← checkObjdumpParity "lrat" lProg none
  checkAllowedAxioms
    [ ``LeanQbe.T.Asm.CodeBlob.verifyDigest_mkChecked
    , ``LeanQbe.T.Asm.CodeBlob.eq_of_parts
    , ``LeanQbe.T.Asm.CodeBlobRefinesProg.mono
    , ``LeanQbe.T.Amd64.AsmV2.encodeDirectiveAt_instr_sound
    , ``LeanQbe.T.Amd64.AsmV2.placeEntryZero_sound
    , ``LeanQbe.T.Amd64.AsmV2.assembleX64With_refines
    , ``LeanQbe.T.Amd64.AsmV2.x64AsmArch_assemble_refines
    , ``LeanQbe.T.Amd64.AsmV2.linkedCert_codeBlob_sound
    , ``LeanQbe.T.Amd64.AsmV2.linkedCertScc_codeBlob_sound
    , ``LeanQbeTest.T.Amd64AsmV2Test.x64V2Cert_codeBlob_sound
    , ``LeanQbeTest.T.Amd64AsmV2Test.x64V2Scc_codeBlob_sound
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_not_byte_as_w64
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_not_dword_as_w64
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_shl_byte_as_w64
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_add_dword_as_w64
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_mov_dword_as_w64
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_movsx_word_as_w8
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_push_osz_prefix
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_mov_asz_prefix
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_mov_seg_prefix
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_mov_lock_prefix
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_extractRelLabel_bare
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_xedMemMatches_bare_rip_label
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_xedKrakenDecodeRel_bare_rip_label_lea
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_xedRelMatches_bare_label
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_codec_rejects_bare_rip_label
    , ``LeanQbeTest.T.Amd64AsmV2Test.neg_assembleX64_rejects_bare_rip_label
    ]
  let env ← getEnv
  checkNoForbiddenMods "Amd64AsmV2Test" env.header.moduleNames
    (fun m => isForbiddenArmMod m || isForbiddenVllMod m)
  IO.println <|
    s!"OK (Amd64AsmV2Test): allOps={uDirs}/{uInsns} ({uBytes}B), " ++
    s!"kissat={kDirs}/{kInsns} ({kBytes}B), bitblast={bDirs}/{bInsns} ({bBytes}B), " ++
    s!"arrayDemo={aDirs}/{aInsns} ({aBytes}B), lrat={lDirs}/{lInsns} ({lBytes}B)"

#assert_std3 encodeDirectiveAt_instr_sound
#assert_std3 assembleX64With_refines
#assert_std3 x64AsmArch_assemble_refines
#assert_std3 linkedCert_codeBlob_sound
#assert_std3 linkedCertScc_codeBlob_sound
#assert_std3 x64V2Cert_codeBlob_sound
#assert_std3 x64V2Scc_codeBlob_sound

end LeanQbeTest.T.Amd64AsmV2Test
