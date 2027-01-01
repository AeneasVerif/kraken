module

import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.Amd64.AsmV2.InstrSound5
import LeanQbe.T.Amd64.Native.ByteSemInterp
import LeanQbeTest.T.Common.Fixtures
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
meta import LeanQbe.T.Amd64.Native.ByteSemInterp
meta import LeanQbeTest.T.Common.Fixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# x86-64 Option-A Multi-Byte NOP & Loop Alignment Tests (`Amd64LoopAlignTest`)

Verifies PR-K2 (`C6c` x64 `loopAlign = true`, Option A `<= 9`B pads):
1. Multi-byte NOP encode/decode for lengths `1..9` (`encodeNopPacket`, `decodeXed?`,
   `decodeToKraken`, and constructive `encodeNop_sound` `XedKrakenDecodeRel` witness).
2. `splitNopPad` & `encodeNop` `10..15`B two-NOP splitting (`[9, n - 9]`), sequential XED
   decode of both chunks, and `assembleX64Aligned` / `assembleX64Aligned_refines`.
3. `loopAlign := true` closed ELF lowering (`ElfLower.lowerDirectives`) on loops hitting both
   `1..9`B and `10..15`B pads, plus `lowerDirectives_closed_sound_aligned` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64LoopAlignTest

open Lean Meta
open Kraken.X64
open LeanQbe.T.Asm
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.Native
open LeanQbeTest.T.Common.AxiomAudit

private def mkLoopTestProg10B : Program :=
  let ins := fun (w : Width) (op : Operation w) => Kraken.Directive.instr (.regular .W64 w op)
  [ .label "entry"
  , ins .W64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 1)))
  , .byteArray ⟨#[0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90]⟩
  , .label ".L_loop"
  , ins .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 1)))
  , ins .W64 (.cmp (.reg (.low .rax .W64)) (.imm (.int64 10)))
  , ins .W64 (.jcc .l ".L_loop")
  , ins .W64 .ret
  , .label "fn2"
  , ins .W64 .ret
  ]

private def nop1to9EncodeOk : Bool :=
  (List.range 9).all fun i =>
    let k := i + 1
    match encodeNopPacket k with
    | .ok pkt =>
      let bs := encodePacket pkt
      bs.length == k && bs == encodeNop k
    | .error _ => false

private def nop10to15SplitOk : Bool :=
  (List.range 6).all fun i =>
    let n := i + 10
    let ks := splitNopPad n
    let bs := encodeNop n
    ks == [9, n - 9] &&
      ks.length == 2 &&
      (ks.all fun k => 1 ≤ k && k ≤ 9) &&
      ks.sum == n &&
      bs.length == n &&
      bs == encodeNopOne 9 ++ encodeNopOne (n - 9)

#guard nop1to9EncodeOk = true
#guard nop10to15SplitOk = true

private theorem alignedProg_sound (baseAddr : Int64) :
    ∀ lm, lowerDirectives ["entry", "fn2"] mkLoopTestProg10B true true = .ok lm →
      lm.relocs = [] →
      ∃ (rc : RelaxChoices) (dirsAligned : Program),
        DirsNopPadded mkLoopTestProg10B dirsAligned ∧
        assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
        let blob := CodeBlob.mkChecked .x86_64 lm.bytes
        let layout := mkX64V2Layout rc dirsAligned baseAddr
        let exe := layout.apply dirsAligned
        (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
          @Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
        CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
          dirsAligned layout blob :=
  fun lm hl hno => lowerDirectives_closed_sound_aligned ["entry", "fn2"]
    mkLoopTestProg10B true lm hl hno baseAddr

private theorem assembleAligned_example_sound (baseAddr : Int64) :
    ∀ blob, assembleX64Aligned .allRel32
        (fun l => if l == ".L_loop" then [9, 3] else []) mkLoopTestProg10B none = .ok blob →
      let padFn : String → List Nat := fun l => if l == ".L_loop" then [9, 3] else []
      let progAligned := insertPadNops padFn mkLoopTestProg10B
      let rc0 : RelaxChoices := { RelaxChoices.allRel32 with alignLoopHeaders := false }
      DirsNopPadded mkLoopTestProg10B progAligned ∧
      ∃ (effProg : Program) (k₀ : Nat),
        placeEntryZero rc0 progAligned none = .ok (effProg, k₀) ∧
        progAligned.IsInfixAt effProg k₀ ∧
        blob.arch = .x86_64 ∧ blob.verifyDigest = true ∧
        (∃ hsmall :
            ((mkX64V2Layout rc0 effProg baseAddr).apply effProg).sizeBefore
              effProg.length < 2 ^ 64,
          @Host.LabelsUnique
            (mkX64V2Host effProg (mkX64V2Layout rc0 effProg baseAddr) hsmall)) ∧
        CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
          effProg (mkX64V2Layout rc0 effProg baseAddr) blob := by
  intro blob h
  have hbounds : ∀ l k, k ∈ (if l == ".L_loop" then [9, 3] else []) → 1 ≤ k ∧ k ≤ 9 := by
    intro l k hk
    split at hk
    · simp only [List.mem_cons] at hk
      rcases hk with rfl | rfl | hnil
      · omega
      · omega
      · cases hnil
    · cases hk
  exact assembleX64Aligned_refines hbounds h baseAddr

private theorem nop1to9_sound_rel (k : Nat) (pkt : EncPacket)
    (hp : encodeNopPacket k = .ok pkt) (tail : List UInt8)
    (pc : Int64) (labels : Kraken.Label → Int64) :
    XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length
      (.regular (nopWidths k).1 (nopWidths k).2 .nop) pc labels := by
  have hlen : nopLen? (nopWidths k).1 (nopWidths k).2 = some k := by
    match k with
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | 0 | _ + 10 => cases hp
  exact encodeNop_sound tail hlen hp

private meta def insM (w : Width) (op : Operation w) : Directive :=
  .instr (.regular .W64 w op)

private meta def loopTestProg10BM : Program :=
  [ .label "entry"
  , insM .W64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 1)))
  , .byteArray ⟨#[0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90]⟩
  , .label ".L_loop"
  , insM .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 1)))
  , insM .W64 (.cmp (.reg (.low .rax .W64)) (.imm (.int64 10)))
  , insM .W64 (.jcc .l ".L_loop")
  , insM .W64 .ret
  , .label "fn2"
  , insM .W64 .ret
  ]

private meta def loopTestProgEntryPadM : Program :=
  [ .label "first"
  , .byteArray ⟨#[0x90, 0x90, 0x90, 0x90, 0x90]⟩
  , .label "aligned_entry"
  , insM .W64 .ret
  ]

private meta def checkNopRoundtrips : IO Unit := do
  -- 1. Check 1..9-byte NOP encode + ByteSemDecode/ByteSemInterp roundtrip
  for k in [1, 2, 3, 4, 5, 6, 7, 8, 9] do
    let pkt ← IO.ofExcept <| encodeNopPacket k
    let bs := encodePacket pkt
    if bs.length != k then
      throw <| IO.userError s!"encodeNopPacket {k} len={bs.length}"
    let arr := ByteArray.mk (bs ++ [0xC3]).toArray
    let some x := decodeXed? arr
      | throw <| IO.userError s!"decodeXed? failed for {k}-byte NOP"
    if x.len != k || x.iclass != "NOP" then
      throw <| IO.userError s!"decodeXed? {k}B NOP mismatch: len={x.len} ic={x.iclass}"
    let some dec := decodeToKraken x
      | throw <| IO.userError s!"decodeToKraken failed for {k}-byte NOP"
    if dec.len != k || dec.instr != .regular (nopWidths k).1 (nopWidths k).2 .nop then
      throw <| IO.userError s!"decodeToKraken {k}B NOP mismatch: len={dec.len}"
  -- 2. Check 10..15-byte Option-A two-NOP splitting + sequential XED decode
  for n in [10, 11, 12, 13, 14, 15] do
    let ks := splitNopPad n
    if ks != [9, n - 9] then
      throw <| IO.userError s!"splitNopPad {n} returned {ks}"
    let bs := encodeNop n
    if bs.length != n then
      throw <| IO.userError s!"encodeNop {n} len={bs.length}"
    let arr := ByteArray.mk (bs ++ [0xC3]).toArray
    let some x1 := decodeXed? arr
      | throw <| IO.userError s!"decodeXed? chunk1 failed for {n}B pad"
    let some dec1 := decodeToKraken x1
      | throw <| IO.userError s!"decodeToKraken chunk1 failed for {n}B pad"
    if dec1.len != 9 || dec1.instr != .regular (nopWidths 9).1 (nopWidths 9).2 .nop then
      throw <| IO.userError s!"chunk1 mismatch for {n}B pad: len={dec1.len}"
    let tail := ByteArray.mk ((bs.drop 9) ++ [0xC3]).toArray
    let some x2 := decodeXed? tail
      | throw <| IO.userError s!"decodeXed? chunk2 failed for {n}B pad"
    let some dec2 := decodeToKraken x2
      | throw <| IO.userError s!"decodeToKraken chunk2 failed for {n}B pad"
    let np2 := nopWidths (n - 9)
    if dec2.len != n - 9 || dec2.instr != .regular np2.1 np2.2 .nop then
      throw <| IO.userError s!"chunk2 mismatch for {n}B pad: len={dec2.len}"

private meta def checkLoopAlignLower : IO Unit := do
  -- Loop program: 12B loop pad (`9B + 3B` Option A at offset 20) & 5B entry pad (at offset 43)
  let lmLoop ← IO.ofExcept <|
    lowerDirectives ["entry", "fn2"] loopTestProg10BM true true
  if !lmLoop.loopAlign || !lmLoop.relocs.isEmpty then
    throw <| IO.userError "expected loopAlign=true and relocs=[] for loopTestProg10B"
  let some loopLbl := lmLoop.labels.find? (fun l => l.name == ".L_loop")
    | throw <| IO.userError "missing .L_loop label"
  if loopLbl.offset != 32 || loopLbl.offset % 32 != 0 then
    throw <| IO.userError s!".L_loop offset {loopLbl.offset} expected 32"
  let some fn2Lbl := lmLoop.labels.find? (fun l => l.name == "fn2")
    | throw <| IO.userError "missing fn2 label"
  if fn2Lbl.offset != 48 || fn2Lbl.offset % 16 != 0 then
    throw <| IO.userError s!"fn2 offset {fn2Lbl.offset} expected 48"
  -- Verify the 12B loop pad in lmLoop.bytes[20..32] matches Option-A `9B + 3B`
  let padSlice := lmLoop.bytes.extract 20 32
  if padSlice.data.toList != encodeNop 12 then
    throw <| IO.userError "loop header 12B pad does not match Option-A 9B + 3B"
  -- Entry alignment pad >9B check (5B code -> 11B pad `9B + 2B` -> offset 16)
  let lmEntry ← IO.ofExcept <|
    lowerDirectives ["first", "aligned_entry"] loopTestProgEntryPadM true true
  let some entryLbl := lmEntry.labels.find? (fun l => l.name == "aligned_entry")
    | throw <| IO.userError "missing aligned_entry label"
  if entryLbl.offset != 16 then
    throw <| IO.userError s!"expected aligned_entry offset 16, got {entryLbl.offset}"
  if lmEntry.bytes.size != 17 || (lmEntry.bytes.extract 5 16).data.toList != encodeNop 11 then
    throw <| IO.userError "unexpected entry alignment Option-A 11B NOP encoding in lmEntry"
  -- Verify `insertPadNops` + `assembleX64Aligned` parity
  let lmNoAlign ← IO.ofExcept <|
    lowerDirectives ["entry", "fn2"] loopTestProg10BM false true
  if lmNoAlign.loopAlign || !lmNoAlign.relocs.isEmpty then
    throw <| IO.userError "expected loopAlign=false and relocs=[] for lmNoAlign"
  let rcAlign : RelaxChoices := { shortBranches := #[true], alignLoopHeaders := false }
  let padMap : String → List Nat := fun
    | ".L_loop" => splitNopPad 12
    | "fn2" => splitNopPad 5
    | _ => []
  let blobDirect ← IO.ofExcept <|
    assembleX64Aligned rcAlign padMap loopTestProg10BM none
  if blobDirect.bytes != lmLoop.bytes then
    let bsz := blobDirect.bytes.size
    let lsz := lmLoop.bytes.size
    throw <| IO.userError s!"assembleX64Aligned mismatch vs lowerDirectives ({bsz} vs {lsz})"
  -- Verify A1 zero-fallthrough small-innermost-loop >12B pad (offset 9 -> 23B pad -> offset 32)
  let small23Prog : Program :=
    [ .label "entry"
    , insM .W64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 1)))
    , insM .W64 (.jmp (.rel (.sub (.label ".L_small_inner") .after_current_instruction)))
    , .label ".L_small_inner"
    , insM .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 1)))
    , insM .W64 (.jcc .nz ".L_small_inner")
    , insM .W64 .ret ]
  let lm23 ← IO.ofExcept <| lowerDirectives ["entry"] small23Prog true true
  let some smLbl := lm23.labels.find? (fun l => l.name == ".L_small_inner")
    | throw <| IO.userError "missing .L_small_inner label"
  if smLbl.offset != 32 || (lm23.bytes.extract 9 32).data.toList != encodeNop 23 then
    throw <| IO.userError s!"expected .L_small_inner 23B Option-A pad to 32, got {smLbl.offset}"

run_meta do
  checkNopRoundtrips
  checkLoopAlignLower
  checkAllowedAxioms
    [ ``LeanQbe.T.Amd64.AsmV2.encodeNop_sound
    , ``LeanQbe.T.Amd64.AsmV2.assembleX64Aligned_refines
    , ``LeanQbe.T.Amd64.AsmV2.lowerDirectives_closed_sound
    , ``LeanQbe.T.Amd64.AsmV2.lowerDirectives_closed_sound_aligned
    , ``LeanQbeTest.T.Amd64LoopAlignTest.alignedProg_sound
    , ``LeanQbeTest.T.Amd64LoopAlignTest.assembleAligned_example_sound
    , ``LeanQbeTest.T.Amd64LoopAlignTest.nop1to9_sound_rel
    ]
  let env ← getEnv
  checkNoForbiddenMods "Amd64LoopAlignTest" env.header.moduleNames
    (fun m => isForbiddenArmMod m || isForbiddenVllMod m)
  IO.println ("OK (Amd64LoopAlignTest): 1..9B NOP roundtrip, " ++
    "10..15B Option-A split, loopAlign=true & Sound PASS")

#assert_std3 lowerDirectives_closed_sound
#assert_std3 lowerDirectives_closed_sound_aligned
#assert_std3 assembleX64Aligned_refines
#assert_std3 encodeNop_sound

end LeanQbeTest.T.Amd64LoopAlignTest
