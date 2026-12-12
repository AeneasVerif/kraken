module

import Lean
import LeanQbe.T.Arm64.AsmV2.ArmXmlSpec
import LeanQbe.T.Arm64.AsmV2.ArmMatchesKraken
import LeanQbe.T.Arm64.AsmV2.Encode
import LeanQbe.T.Arm64.AsmV2.SoundCore
import LeanQbe.T.Arm64.AsmV2.Sound
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Programs
import LeanQbe.T.Examples.LratBytesProg
import LeanQbeTest.T.KissatSrcCorpusCommon
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ArmXmlSpec
meta import LeanQbe.T.Arm64.AsmV2.ArmMatchesKraken
meta import LeanQbe.T.Arm64.AsmV2.Encode
meta import LeanQbe.T.Arm64.AsmV2.SoundCore
meta import LeanQbe.T.Arm64.AsmV2.Sound
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Examples.Programs
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbeTest.T.KissatSrcCorpusCommon
meta import LeanQbeTest.T.Common.StrUtil
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Clean-Slate Option 2 AArch64 Assembler (`AsmV2`) Tests & GAS/LLVM Differential Suite

Verifies:
1. Constructive `<= std3` (0 `bv_decide`, 0 `native_decide`, 0 `sorry`) theorem witnesses:
   - End-to-end `assembleArm64_sound` (with arbitrary `RelaxChoices`),
   - Official Arm `ISA_A64_xml` table pairwise disjointness (173 rows across 19 groups),
   - All 5 documented Arm64 traps (`TBZ` width erasure, `LDRB` `S=1`, `.W32` negative logical
     bitmask `DecodeBitMasks`, `SP`/`XZR` register encoding, width/shift constraints),
   - Non-trivial `RelaxChoices` NOP-padding soundness.
2. Exhaustive 173/173 Arm XML encoding-row differential test vs `aarch64-linux-gnu-as` (or
   crosstool `clang --target=aarch64-linux-gnu -c` when GAS is unavailable) and `llvm-objdump -d`
   (verifying 100% row coverage across all 19 groups, byte-for-byte parity, 0 `<unknown>`).
3. Full compiled LeanQbe program differential test across 15 distinct closed `LeanQbe.T.programs`,
   `lratBytesFns`, and `KissatSrc` (60 functions) — both default layout and non-trivial
   `RelaxChoices` NOP-padded layout — verified against `aarch64-linux-gnu-as` / crosstool `clang`
   and 100% clean `decodeWord` + `llvm-objdump` disassembly.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64AsmV2Test

open Lean Meta
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2

/-! ## 1. Constructive `<= std3` Soundness Witnesses -/

/-- General end-to-end soundness witness for `assembleArm64` under any `RelaxChoices`. -/
theorem arm64_asmV2_blob_sound (dirs : List Directive) (choices : RelaxChoices)
    (blob : Arm64CodeBlob) (h : assembleArm64 dirs choices = .ok blob) :
    blob.bytes.size = blob.poolStart + 8 * blob.poolEntries.length ∧
    blob.codeEnd % 4 = 0 ∧
    (blob.poolEntries ≠ [] → blob.poolStart % 8 = 0) ∧
    (blob.labels.map Prod.fst).Nodup ∧
    DirsBytesSound choices blob.bytes (lookupLabel blob.labels) (lookupPoolAddr blob) dirs 0 ∧
    (∀ (s : Nat) (hs : s < blob.poolEntries.length),
      readU64LE blob.bytes (blob.poolStart + 8 * s) = blob.poolEntries[s]) := by
  have ⟨h1, h2, h3, h4, _, h6, h7⟩ := assembleArm64_sound dirs choices blob h
  exact ⟨h1, h2, h3, h4, h6, h7⟩

/-- All 173 official Arm XML rows in `armXmlTable` are pairwise disjoint (0 `bv_decide`). -/
theorem arm64_asmV2_table_disjoint :
    armXmlTable.Pairwise (fun r1 r2 => ∀ w : BitVec 32,
      ¬(matchFixed r1 w = true ∧ matchFixed r2 w = true)) :=
  armXmlTable_pairwise_disjoint

/-- Trap 1 (`TBZ` width erasure): `.W64` bit 5 and `.W32` bit 5 encode to the exact same 32-bit
word (`TBZ_only_testbranch`) and both satisfy `ArmMatchesKraken` via `encodeInstr_sound`. -/
theorem arm64_asmV2_trap1_tbz_width :
    let ins64 : Instr := ⟨.W64, .TBZ (.low (.reg .X5) .W64) 5 (.int64 (Int64.ofInt 16))⟩
    let ins32 : Instr := ⟨.W32, .TBZ (.low (.reg .X5) .W32) 5 (.int64 (Int64.ofInt 16))⟩
    let rLbl : String → Except String Int := fun _ => .error "none"
    let rPool : ConstExpr → Except String Int := fun _ => .error "none"
    encodeInstr rLbl rPool ins64 = encodeInstr rLbl rPool ins32 ∧
    ∃ w, encodeInstr rLbl rPool ins64 = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        dec.encId = "TBZ_only_testbranch" ∧
        ArmMatchesKraken dec ins64 0 (fun _ => none) (fun _ => none) := by
  let ins64 : Instr := ⟨.W64, .TBZ (.low (.reg .X5) .W64) 5 (.int64 (Int64.ofInt 16))⟩
  let rLbl : String → Except String Int := fun _ => .error "none"
  let rPool : ConstExpr → Except String Int := fun _ => .error "none"
  have henc : encodeInstr rLbl rPool ins64 = .ok 0x36280085#32 := rfl
  refine ⟨rfl, 0x36280085#32, henc, ?_⟩
  have ⟨dec, hdec, hm⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ins64 0x36280085#32 henc
  refine ⟨dec, hdec, ?_, hm⟩
  have h0 : decodeWord 0x36280085#32 =
      some { encId := "TBZ_only_testbranch", op := .tbz, width := .W64,
             vals := [(.b5, 0), (.b40, 5), (.imm14, 4), (.rt, 5)] } := rfl
  rw [h0] at hdec; cases hdec; rfl

/-- Trap 2 (`LDRB` `S`-bit): byte register-indexed `#0` encodes `S=1` under
`LDRB_32BL_ldst_regoff` and satisfies `ArmMatchesKraken`. -/
theorem arm64_asmV2_trap2_ldrb_sbit :
    let ins : Instr := ⟨.W32, .LDRB (.low (.reg .X0) .W32)
      { base := .low .SP .W64
        off := .reg { reg := ⟨.W32, .low (.reg .X2) .W32⟩
                      ext := { type := .UXTW, amount := .E0 } } }⟩
    let rLbl : String → Except String Int := fun _ => .error "none"
    let rPool : ConstExpr → Except String Int := fun _ => .error "none"
    ∃ w, encodeInstr rLbl rPool ins = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        dec.encId = "LDRB_32BL_ldst_regoff" ∧
        dec.vals.fget .sBit = 1 ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  let ins : Instr := ⟨.W32, .LDRB (.low (.reg .X0) .W32)
    { base := .low .SP .W64
      off := .reg { reg := ⟨.W32, .low (.reg .X2) .W32⟩
                    ext := { type := .UXTW, amount := .E0 } } }⟩
  let rLbl : String → Except String Int := fun _ => .error "none"
  let rPool : ConstExpr → Except String Int := fun _ => .error "none"
  have henc : encodeInstr rLbl rPool ins = .ok 0x38625be0#32 := rfl
  have ⟨dec, hdec, hm⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ins 0x38625be0#32 henc
  have h0 : decodeWord 0x38625be0#32 =
      some { encId := "LDRB_32BL_ldst_regoff", op := .ldrbReg, width := .W32,
             vals := [(.rm, 2), (.option, 2), (.sBit, 1), (.rn, 31), (.rt, 0)] } := rfl
  refine ⟨0x38625be0#32, henc, dec, hdec, ?_, ?_, hm⟩
  · rw [h0] at hdec; cases hdec; rfl
  · rw [h0] at hdec; cases hdec; rfl

/-- Trap 3 (Logical bitmask `DecodeBitMasks` on `.W32` negative mask): `AND_i .W32` with
`-16` (`0xfffffff0`) encodes `N=0` (`AND_32_log_imm`) and round-trips through `decodeBitMask`. -/
theorem arm64_asmV2_trap3_logimm_w32 :
    let ins : Instr := ⟨.W32, .AND_i (.low .SP .W32) (.low .XZR .W32) (.int64 (Int64.ofInt (-16)))⟩
    let rLbl : String → Except String Int := fun _ => .error "none"
    let rPool : ConstExpr → Except String Int := fun _ => .error "none"
    ∃ w, encodeInstr rLbl rPool ins = .ok w ∧
      ∃ dec, decodeWord w = some dec ∧
        dec.encId = "AND_32_log_imm" ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  let ins : Instr := ⟨.W32, .AND_i (.low .SP .W32) (.low .XZR .W32) (.int64 (Int64.ofInt (-16)))⟩
  let rLbl : String → Except String Int := fun _ => .error "none"
  let rPool : ConstExpr → Except String Int := fun _ => .error "none"
  have henc : encodeInstr rLbl rPool ins = .ok 0x121c6fff#32 := rfl
  have ⟨dec, hdec, hm⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ins 0x121c6fff#32 henc
  have h0 : decodeWord 0x121c6fff#32 =
      some { encId := "AND_32_log_imm", op := .andImm, width := .W32,
             vals := [(.immr, 28), (.imms, 27), (.rn, 31), (.rd, 31)] } := rfl
  refine ⟨0x121c6fff#32, henc, dec, hdec, ?_, hm⟩
  rw [h0] at hdec; cases hdec; rfl

/-- Trap 4 & 5 (`SP`/`XZR` and `RelaxChoices` NOP-padding seam): assembling with non-trivial
`padNopsBeforeLabel` produces a verified `Arm64CodeBlob` whose code/pool layout and every
instruction (including inserted NOPs) satisfy `assembleArm64_sound`. -/
theorem arm64_asmV2_relax_choices_sound (blob : Arm64CodeBlob) :
    let dirs : List Directive :=
      [ .label "entry"
      , .instr ⟨.W64, .ADD_e (.low .SP .W64) (.low .SP .W64)
          (.imm { imm := .int64 (Int64.ofInt 16), shift := .S0 })⟩
      , .label "loop"
      , .instr ⟨.W64, .LDR (.low (.reg .X0) .W64)
          (.lit (.pool { expr := .int64 (Int64.ofInt 0x123456789abcdef0) }))⟩
      , .instr ⟨.W64, .B (.label "loop")⟩
      , .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ ]
    let choices : RelaxChoices := { padNopsBeforeLabel := fun l => if l == "loop" then 2 else 0 }
    assembleArm64 dirs choices = .ok blob →
      blob.bytes.size = blob.poolStart + 8 * blob.poolEntries.length ∧
      (blob.poolEntries ≠ [] → blob.poolStart % 8 = 0) ∧
      DirsBytesSound choices blob.bytes (lookupLabel blob.labels) (lookupPoolAddr blob) dirs 0 := by
  intro dirs choices h
  have hsound := assembleArm64_sound dirs choices blob h
  exact ⟨hsound.1, hsound.2.2.1, hsound.2.2.2.2.2.1⟩

/-- Wave-2 P1-4 constructive `<= std3` witness across newly covered Arm XML classes (`ADR`,
`ADRP`, `ldstpair_pre`, `ldstpair_post`, and `ldst_unscaled`). -/
theorem arm64_asmV2_w2_23rows_sound :
    let rLbl : String → Except String Int := fun _ => .error "none"
    let rPool : ConstExpr → Except String Int := fun _ => .error "none"
    let iAdr : Instr := ⟨.W64, .ADR (.low (.reg .X0) .W64) (.int64 16)⟩
    let iAdrp : Instr := ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.int64 4096)⟩
    let iLdpPre : Instr := ⟨.W64, .LDP (.low (.reg .X0) .W64) (.low (.reg .X1) .W64)
      { base := .low .SP .W64, off := .imm { imm := .int64 (-16), index := some .Pre } }⟩
    let iStpPost : Instr := ⟨.W32, .STP (.low (.reg .X0) .W32) (.low (.reg .X1) .W32)
      { base := .low .SP .W64, off := .imm { imm := .int64 (-8), index := some .Post } }⟩
    let iLdur : Instr := ⟨.W64, .LDUR (.low (.reg .X0) .W64)
      { base := .low .SP .W64, imm := .int64 (-8) }⟩
    (∃ w d, encodeInstr rLbl rPool iAdr = .ok w ∧ decodeWord w = some d ∧
      d.encId = "ADR_only_pcreladdr" ∧ ArmMatchesKraken d iAdr 0 (fun _ => none) (fun _ => none)) ∧
    (∃ w d, encodeInstr rLbl rPool iAdrp = .ok w ∧ decodeWord w = some d ∧
      d.encId = "ADRP_only_pcreladdr" ∧
      ArmMatchesKraken d iAdrp 0 (fun _ => none) (fun _ => none)) ∧
    (∃ w d, encodeInstr rLbl rPool iLdpPre = .ok w ∧ decodeWord w = some d ∧
      d.encId = "LDP_64_ldstpair_pre" ∧
      ArmMatchesKraken d iLdpPre 0 (fun _ => none) (fun _ => none)) ∧
    (∃ w d, encodeInstr rLbl rPool iStpPost = .ok w ∧ decodeWord w = some d ∧
      d.encId = "STP_32_ldstpair_post" ∧
      ArmMatchesKraken d iStpPost 0 (fun _ => none) (fun _ => none)) ∧
    (∃ w d, encodeInstr rLbl rPool iLdur = .ok w ∧ decodeWord w = some d ∧
      d.encId = "LDUR_64_ldst_unscaled" ∧
      ArmMatchesKraken d iLdur 0 (fun _ => none) (fun _ => none)) := by
  let rLbl : String → Except String Int := fun _ => .error "none"
  let rPool : ConstExpr → Except String Int := fun _ => .error "none"
  let iAdr : Instr := ⟨.W64, .ADR (.low (.reg .X0) .W64) (.int64 16)⟩
  let iAdrp : Instr := ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.int64 4096)⟩
  let iLdpPre : Instr := ⟨.W64, .LDP (.low (.reg .X0) .W64) (.low (.reg .X1) .W64)
    { base := .low .SP .W64, off := .imm { imm := .int64 (-16), index := some .Pre } }⟩
  let iStpPost : Instr := ⟨.W32, .STP (.low (.reg .X0) .W32) (.low (.reg .X1) .W32)
    { base := .low .SP .W64, off := .imm { imm := .int64 (-8), index := some .Post } }⟩
  let iLdur : Instr := ⟨.W64, .LDUR (.low (.reg .X0) .W64)
    { base := .low .SP .W64, imm := .int64 (-8) }⟩
  have ha : encodeInstr rLbl rPool iAdr = .ok 0x10000080#32 := rfl
  have hap : encodeInstr rLbl rPool iAdrp = .ok 0xb0000000#32 := rfl
  have hlp : encodeInstr rLbl rPool iLdpPre = .ok 0xa9ff07e0#32 := rfl
  have hsp : encodeInstr rLbl rPool iStpPost = .ok 0x28bf07e0#32 := rfl
  have hlu : encodeInstr rLbl rPool iLdur = .ok 0xf85f83e0#32 := rfl
  have ⟨da, hda, ma⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) iAdr 0x10000080#32 ha
  have ⟨dap, hdap, map⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) iAdrp 0xb0000000#32 hap
  have ⟨dlp, hdlp, mlp⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) iLdpPre 0xa9ff07e0#32 hlp
  have ⟨dsp, hdsp, msp⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) iStpPost 0x28bf07e0#32 hsp
  have ⟨dlu, hdlu, mlu⟩ := encodeInstr_sound rLbl rPool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) iLdur 0xf85f83e0#32 hlu
  have daId : (decodeWord 0x10000080#32).map (·.encId) = some "ADR_only_pcreladdr" := rfl
  have dapId : (decodeWord 0xb0000000#32).map (·.encId) = some "ADRP_only_pcreladdr" := rfl
  have dlpId : (decodeWord 0xa9ff07e0#32).map (·.encId) = some "LDP_64_ldstpair_pre" := rfl
  have dspId : (decodeWord 0x28bf07e0#32).map (·.encId) = some "STP_32_ldstpair_post" := rfl
  have dluId : (decodeWord 0xf85f83e0#32).map (·.encId) = some "LDUR_64_ldst_unscaled" := rfl
  rw [hda] at daId; rw [hdap] at dapId; rw [hdlp] at dlpId
  rw [hdsp] at dspId; rw [hdlu] at dluId
  exact ⟨⟨0x10000080#32, da, ha, hda, Option.some.inj daId, ma⟩,
    ⟨0xb0000000#32, dap, hap, hdap, Option.some.inj dapId, map⟩,
    ⟨0xa9ff07e0#32, dlp, hlp, hdlp, Option.some.inj dlpId, mlp⟩,
    ⟨0x28bf07e0#32, dsp, hsp, hdsp, Option.some.inj dspId, msp⟩,
    ⟨0xf85f83e0#32, dlu, hlu, hdlu, Option.some.inj dluId, mlu⟩⟩

/-! ## 2. Exhaustive 173-Row Arm XML Sample Suite & GAS/LLVM Differential Verification -/

private meta def r0 (w : RegWidth) : RegOrZr w := .low (.reg .X0) w
private meta def r1 (w : RegWidth) : RegOrZr w := .low (.reg .X1) w
private meta def r2 (w : RegWidth) : RegOrZr w := .low (.reg .X2) w
private meta def r3 (w : RegWidth) : RegOrZr w := .low (.reg .X3) w
private meta def zr (w : RegWidth) : RegOrZr w := .low .XZR w
private meta def s0 (w : RegWidth) : RegOrSp w := .low (.reg .X0) w
private meta def s1 (w : RegWidth) : RegOrSp w := .low (.reg .X1) w
private meta def s3 (w : RegWidth) : RegOrSp w := .low (.reg .X3) w
private meta def sp (w : RegWidth) : RegOrSp w := .low .SP w

/-- Concrete `Kraken.AArch64.Instr` samples hitting ALL 173 official Arm `ISA_A64_xml` rows
across all 19 encoding groups (plus all 5 documented traps). -/
private meta def all173RowSamples : List (String × Instr) :=
  let c (n : Int) : ConstExpr := .int64 (Int64.ofInt n)
  let aPos (n : Int) : AddrExpr :=
    { base := sp .W64, off := .imm { imm := c n, index := none } }
  let uPos (n : Int) : UnscaledAddrExpr :=
    { base := sp .W64, imm := c n }
  let aReg0 : AddrExpr :=
    { base := s1 .W64
      off := .reg { reg := ⟨.W32, r2 .W32⟩, ext := { type := .UXTW, amount := .E0 } } }
  let aRegLsl0 : AddrExpr :=
    { base := s1 .W64
      off := .reg { reg := ⟨.W64, r2 .W64⟩, ext := { type := .UXTX, amount := .E0 } } }
  let aReg1 : AddrExpr :=
    { base := s1 .W64
      off := .reg { reg := ⟨.W32, r2 .W32⟩, ext := { type := .SXTW, amount := .E1 } } }
  let aReg2 : AddrExpr :=
    { base := s1 .W64
      off := .reg { reg := ⟨.W32, r2 .W32⟩, ext := { type := .SXTW, amount := .E2 } } }
  let aReg3 : AddrExpr :=
    { base := s1 .W64
      off := .reg { reg := ⟨.W64, r2 .W64⟩, ext := { type := .UXTX, amount := .E3 } } }
  let extW : ExtOrImmReg :=
    .ext { reg := ⟨.W32, r2 .W32⟩, ext := { type := .UXTW, amount := .E2 } }
  let extX : ExtOrImmReg :=
    .ext { reg := ⟨.W64, r2 .W64⟩, ext := { type := .UXTX, amount := .E0 } }
  let imm0 (n : Int) : ExtOrImmReg := .imm { imm := c n, shift := .S0 }
  let imm12 (n : Int) : ExtOrImmReg := .imm { imm := c n, shift := .S12 }
  let sr (w : RegWidth) (t : ShiftType) (a : Nat) : ShiftRegExpr w :=
    { reg := r2 w, shift := t, amount := Int64.ofInt (Int.ofNat a) }
  let pairA (n : Int) : AddrExpr :=
    { base := sp .W64, off := .imm { imm := c n, index := none } }
  let pairPre (n : Int) (base : RegOrSp .W64 := sp .W64) : AddrExpr :=
    { base, off := .imm { imm := c n, index := some .Pre } }
  let pairPost (n : Int) (base : RegOrSp .W64 := sp .W64) : AddrExpr :=
    { base, off := .imm { imm := c n, index := some .Post } }
  [ -- 1. addsub_imm (8 rows)
    ("ADD_32_addsub_imm", ⟨.W32, .ADD_e (sp .W32) (s1 .W32) (imm0 16)⟩)
  , ("ADD_64_addsub_imm", ⟨.W64, .ADD_e (sp .W64) (sp .W64) (imm12 32)⟩)
  , ("ADDS_32_addsub_imm", ⟨.W32, .ADDS_e (zr .W32) (s1 .W32) (imm0 1)⟩)
  , ("ADDS_64_addsub_imm", ⟨.W64, .ADDS_e (r0 .W64) (sp .W64) (imm12 4095)⟩)
  , ("SUB_32_addsub_imm", ⟨.W32, .SUB_e (s0 .W32) (sp .W32) (imm0 48)⟩)
  , ("SUB_64_addsub_imm", ⟨.W64, .SUB_e (sp .W64) (sp .W64) (imm0 64)⟩)
  , ("SUBS_32_addsub_imm", ⟨.W32, .SUBS_e (zr .W32) (s1 .W32) (imm0 10)⟩)
  , ("SUBS_64_addsub_imm", ⟨.W64, .SUBS_e (r0 .W64) (s1 .W64) (imm12 20)⟩)
    -- 2. log_imm (8 rows, including Trap 3 negative W32 mask & Trap 4 SP/XZR)
  , ("AND_32_log_imm", ⟨.W32, .AND_i (sp .W32) (zr .W32) (.int64 (-16))⟩)
  , ("AND_64_log_imm", ⟨.W64, .AND_i (sp .W64) (r1 .W64) (.int64 (-16))⟩)
  , ("ORR_32_log_imm", ⟨.W32, .ORR_i (s0 .W32) (zr .W32) (.int64 0x55555555)⟩)
  , ("ORR_64_log_imm", ⟨.W64, .ORR_i (s0 .W64) (zr .W64) (.int64 0x0f0f0f0f0f0f0f0f)⟩)
  , ("EOR_32_log_imm", ⟨.W32, .EOR_i (s0 .W32) (r1 .W32) (.int64 (-0x00ff0100))⟩)
  , ("EOR_64_log_imm", ⟨.W64, .EOR_i (s0 .W64) (r1 .W64) (.int64 0x00ff00ff00ff00ff)⟩)
  , ("ANDS_32_log_imm", ⟨.W32, .ANDS_i (zr .W32) (r1 .W32) (.int64 0x00ff00ff)⟩)
  , ("ANDS_64_log_imm", ⟨.W64, .ANDS_i (zr .W64) (r1 .W64) (.int64 0x0000ffff0000ffff)⟩)
    -- 3. movewide (6 rows)
  , ("MOVN_32_movewide", ⟨.W32, .MOVN (r0 .W32) (.int64 0x1234) .LSL16⟩)
  , ("MOVN_64_movewide", ⟨.W64, .MOVN (r0 .W64) (.int64 0xabcd) .LSL48⟩)
  , ("MOVZ_32_movewide", ⟨.W32, .MOVZ (r0 .W32) (.int64 0x42) .LSL0⟩)
  , ("MOVZ_64_movewide", ⟨.W64, .MOVZ (r0 .W64) (.int64 0xbeef) .LSL32⟩)
  , ("MOVK_32_movewide", ⟨.W32, .MOVK (r0 .W32) (.int64 0xcafe) .LSL16⟩)
  , ("MOVK_64_movewide", ⟨.W64, .MOVK (r0 .W64) (.int64 0xdead) .LSL48⟩)
    -- 4. bitfield_extract (6 rows)
  , ("SBFM_32M_bitfield", ⟨.W32, .SBFM (r0 .W32) (r1 .W32) 0 15⟩)
  , ("SBFM_64M_bitfield", ⟨.W64, .SBFM (r0 .W64) (r1 .W64) 8 39⟩)
  , ("UBFM_32M_bitfield", ⟨.W32, .UBFM (r0 .W32) (r1 .W32) 4 19⟩)
  , ("UBFM_64M_bitfield", ⟨.W64, .UBFM (r0 .W64) (r1 .W64) 0 63⟩)
  , ("EXTR_32_extract", ⟨.W32, .EXTR (r0 .W32) (r1 .W32) (r2 .W32) 7⟩)
  , ("EXTR_64_extract", ⟨.W64, .EXTR (r0 .W64) (r1 .W64) (r2 .W64) 37⟩)
    -- 5. branch_sys (13 rows + extra W32/W64 TBZ/TBNZ Trap 1 cases)
  , ("B_only_branch_imm", ⟨.W64, .B (.label "tgt")⟩)
  , ("BL_only_branch_imm", ⟨.W64, .BL (.label "tgt")⟩)
  , ("B_only_condbranch", ⟨.W64, .B_cond .GE (.label "tgt")⟩)
  , ("ADR_only_pcreladdr", ⟨.W64, .ADR (r0 .W64) (.label "tgt")⟩)
  , ("ADRP_only_pcreladdr", ⟨.W64, .ADRP (r0 .W64) (.int64 4096)⟩)
  , ("ADRP_only_pcreladdr_neg", ⟨.W64, .ADRP (r1 .W64) (.int64 (-4096))⟩)
  , ("CBZ_32_compbranch", ⟨.W32, .CBZ (r0 .W32) (.label "tgt")⟩)
  , ("CBZ_64_compbranch", ⟨.W64, .CBZ (r0 .W64) (.label "tgt")⟩)
  , ("CBNZ_32_compbranch", ⟨.W32, .CBNZ (r1 .W32) (.label "tgt")⟩)
  , ("CBNZ_64_compbranch", ⟨.W64, .CBNZ (r1 .W64) (.label "tgt")⟩)
  , ("TBZ_only_testbranch", ⟨.W32, .TBZ (r0 .W32) 5 (.label "tgt")⟩)
  , ("TBZ_only_testbranch_64hi", ⟨.W64, .TBZ (r0 .W64) 37 (.label "tgt")⟩)
  , ("TBNZ_only_testbranch", ⟨.W32, .TBNZ (r1 .W32) 31 (.label "tgt")⟩)
  , ("TBNZ_only_testbranch_64hi", ⟨.W64, .TBNZ (r1 .W64) 63 (.label "tgt")⟩)
  , ("BR_64_branch_reg", ⟨.W64, .BR (r2 .W64)⟩)
  , ("BLR_64_branch_reg", ⟨.W64, .BLR (r3 .W64)⟩)
  , ("RET_64R_branch_reg", ⟨.W64, .RET (.low (.reg .X30) .W64)⟩)
  , ("NOP_HI_hints", ⟨.W64, .NOP⟩)
    -- 6. loadlit (3 rows)
  , ("LDR_32_loadlit", ⟨.W32, .LDR (r0 .W32) (.lit (.addr { label := "tgt" }))⟩)
  , ("LDR_64_loadlit", ⟨.W64, .LDR (r0 .W64) (.lit (.pool { expr := .int64 0x1122334455667788 }))⟩)
  , ("LDRSW_64_loadlit", ⟨.W64, .LDRSW (r0 .W64) (.lit (.addr { label := "tgt" }))⟩)
    -- 7. ldstpair (12 rows: off, post, pre)
  , ("LDP_32_ldstpair_off", ⟨.W32, .LDP (r0 .W32) (r1 .W32) (pairA 8)⟩)
  , ("LDP_64_ldstpair_off", ⟨.W64, .LDP (r0 .W64) (r1 .W64) (pairA (-16))⟩)
  , ("STP_32_ldstpair_off", ⟨.W32, .STP (r0 .W32) (r1 .W32) (pairA 16)⟩)
  , ("STP_64_ldstpair_off", ⟨.W64, .STP (r0 .W64) (r1 .W64) (pairA (-32))⟩)
  , ("LDP_32_ldstpair_post", ⟨.W32, .LDP (r0 .W32) (r1 .W32) (pairPost 8)⟩)
  , ("LDP_64_ldstpair_post", ⟨.W64, .LDP (r0 .W64) (r1 .W64) (pairPost 16)⟩)
  , ("STP_32_ldstpair_post", ⟨.W32, .STP (r0 .W32) (r1 .W32) (pairPost (-8))⟩)
  , ("STP_64_ldstpair_post", ⟨.W64, .STP (r0 .W64) (r1 .W64) (pairPost (-16))⟩)
  , ("LDP_32_ldstpair_pre", ⟨.W32, .LDP (r0 .W32) (r1 .W32) (pairPre 8)⟩)
  , ("LDP_64_ldstpair_pre", ⟨.W64, .LDP (r0 .W64) (r1 .W64) (pairPre (-16))⟩)
  , ("LDP_64_ldstpair_pre_x3", ⟨.W64, .LDP (r0 .W64) (r1 .W64) (pairPre 16 (s3 .W64))⟩)
  , ("STP_32_ldstpair_pre", ⟨.W32, .STP (r0 .W32) (r1 .W32) (pairPre 16)⟩)
  , ("STP_64_ldstpair_pre", ⟨.W64, .STP (r0 .W64) (r1 .W64) (pairPre (-32))⟩)
    -- 8. ldst_unscaled (13 rows, incl. 9-bit signed boundaries -256..255)
  , ("STURB_32_ldst_unscaled", ⟨.W32, .STURB (r0 .W32) (uPos (-256))⟩)
  , ("LDURB_32_ldst_unscaled", ⟨.W32, .LDURB (r0 .W32) (uPos 255)⟩)
  , ("LDURSB_64_ldst_unscaled", ⟨.W64, .LDURSB (r0 .W64) (uPos (-5))⟩)
  , ("LDURSB_32_ldst_unscaled", ⟨.W32, .LDURSB (r0 .W32) (uPos 7)⟩)
  , ("STURH_32_ldst_unscaled", ⟨.W32, .STURH (r0 .W32) (uPos (-2))⟩)
  , ("LDURH_32_ldst_unscaled", ⟨.W32, .LDURH (r0 .W32) (uPos 6)⟩)
  , ("LDURSH_64_ldst_unscaled", ⟨.W64, .LDURSH (r0 .W64) (uPos (-10))⟩)
  , ("LDURSH_32_ldst_unscaled", ⟨.W32, .LDURSH (r0 .W32) (uPos 14)⟩)
  , ("STUR_32_ldst_unscaled", ⟨.W32, .STUR (r0 .W32) (uPos (-4))⟩)
  , ("LDUR_32_ldst_unscaled", ⟨.W32, .LDUR (r0 .W32) (uPos 12)⟩)
  , ("LDURSW_64_ldst_unscaled", ⟨.W64, .LDURSW (r0 .W64) (uPos (-8))⟩)
  , ("STUR_64_ldst_unscaled", ⟨.W64, .STUR (r0 .W64) (uPos (-16))⟩)
  , ("LDUR_64_ldst_unscaled", ⟨.W64, .LDUR (r0 .W64) (uPos 24)⟩)
    -- 9. ldst_pos (14 rows + extra PRFM)
  , ("STRB_32_ldst_pos", ⟨.W32, .STRB (r0 .W32) (aPos 7)⟩)
  , ("LDRB_32_ldst_pos", ⟨.W32, .LDRB (r0 .W32) (aPos 7)⟩)
  , ("LDRSB_64_ldst_pos", ⟨.W64, .LDRSB (r0 .W64) (aPos 5)⟩)
  , ("LDRSB_32_ldst_pos", ⟨.W32, .LDRSB (r0 .W32) (aPos 5)⟩)
  , ("STRH_32_ldst_pos", ⟨.W32, .STRH (r0 .W32) (aPos 14)⟩)
  , ("LDRH_32_ldst_pos", ⟨.W32, .LDRH (r0 .W32) (aPos 14)⟩)
  , ("LDRSH_64_ldst_pos", ⟨.W64, .LDRSH (r0 .W64) (aPos 12)⟩)
  , ("LDRSH_32_ldst_pos", ⟨.W32, .LDRSH (r0 .W32) (aPos 12)⟩)
  , ("STR_32_ldst_pos", ⟨.W32, .STR (r0 .W32) (aPos 16)⟩)
  , ("LDR_32_ldst_pos", ⟨.W32, .LDR (r0 .W32) (.addr (aPos 16))⟩)
  , ("LDRSW_64_ldst_pos", ⟨.W64, .LDRSW (r0 .W64) (.addr (aPos 24))⟩)
  , ("STR_64_ldst_pos", ⟨.W64, .STR (r0 .W64) (aPos 32)⟩)
  , ("LDR_64_ldst_pos", ⟨.W64, .LDR (r0 .W64) (.addr (aPos 32))⟩)
  , ("PRFM_P_ldst_pos", ⟨.W64, .PRFM .pldl1keep (aPos 64)⟩)
  , ("PRFM_P_ldst_pos_l2", ⟨.W64, .PRFM .pldl2keep (aPos 0)⟩)
    -- 9. ldst_regoff (14 rows + extra Trap 2 byte LSL #0 / UXTW #0 cases)
  , ("STRB_32BL_ldst_regoff", ⟨.W32, .STRB (r0 .W32) aReg0⟩)
  , ("LDRB_32BL_ldst_regoff", ⟨.W32, .LDRB (r0 .W32) aReg0⟩)
  , ("LDRB_32BL_ldst_regoff_lsl0", ⟨.W32, .LDRB (r0 .W32) aRegLsl0⟩)
  , ("LDRSB_64BL_ldst_regoff", ⟨.W64, .LDRSB (r0 .W64) aRegLsl0⟩)
  , ("LDRSB_32BL_ldst_regoff", ⟨.W32, .LDRSB (r0 .W32) aReg0⟩)
  , ("STRH_32_ldst_regoff", ⟨.W32, .STRH (r0 .W32) aReg1⟩)
  , ("LDRH_32_ldst_regoff", ⟨.W32, .LDRH (r0 .W32) aReg1⟩)
  , ("LDRSH_64_ldst_regoff", ⟨.W64, .LDRSH (r0 .W64) aReg1⟩)
  , ("LDRSH_32_ldst_regoff", ⟨.W32, .LDRSH (r0 .W32) aReg0⟩)
  , ("STR_32_ldst_regoff", ⟨.W32, .STR (r0 .W32) aReg2⟩)
  , ("LDR_32_ldst_regoff", ⟨.W32, .LDR (r0 .W32) (.addr aReg2)⟩)
  , ("LDRSW_64_ldst_regoff", ⟨.W64, .LDRSW (r0 .W64) (.addr aReg2)⟩)
  , ("STR_64_ldst_regoff", ⟨.W64, .STR (r0 .W64) aReg3⟩)
  , ("LDR_64_ldst_regoff", ⟨.W64, .LDR (r0 .W64) (.addr aReg3)⟩)
  , ("PRFM_P_ldst_regoff", ⟨.W64, .PRFM .pldl1keep aReg3⟩)
  , ("PRFM_P_ldst_regoff_l2", ⟨.W64, .PRFM .pldl2keep aReg3⟩)
    -- 10. addsub_reg (16 rows: 8 ext + 8 shift)
  , ("ADD_32_addsub_ext", ⟨.W32, .ADD_e (sp .W32) (s1 .W32) extW⟩)
  , ("ADD_64_addsub_ext", ⟨.W64, .ADD_e (sp .W64) (s1 .W64) extW⟩)
  , ("ADDS_32_addsub_ext", ⟨.W32, .ADDS_e (zr .W32) (sp .W32) extW⟩)
  , ("ADDS_64_addsub_ext", ⟨.W64, .ADDS_e (zr .W64) (sp .W64) extX⟩)
  , ("SUB_32_addsub_ext", ⟨.W32, .SUB_e (sp .W32) (s1 .W32) extW⟩)
  , ("SUB_64_addsub_ext", ⟨.W64, .SUB_e (sp .W64) (s1 .W64) extW⟩)
  , ("SUBS_32_addsub_ext", ⟨.W32, .SUBS_e (zr .W32) (sp .W32) extW⟩)
  , ("SUBS_64_addsub_ext", ⟨.W64, .SUBS_e (zr .W64) (sp .W64) extX⟩)
  , ("ADD_32_addsub_shift", ⟨.W32, .ADD_s (r0 .W32) (r1 .W32) (sr .W32 .LSL 5)⟩)
  , ("ADD_64_addsub_shift", ⟨.W64, .ADD_s (r0 .W64) (r1 .W64) (sr .W64 .LSL 5)⟩)
  , ("ADDS_32_addsub_shift", ⟨.W32, .ADDS_s (r0 .W32) (r1 .W32) (sr .W32 .ASR 13)⟩)
  , ("ADDS_64_addsub_shift", ⟨.W64, .ADDS_s (r0 .W64) (r1 .W64) (sr .W64 .ASR 13)⟩)
  , ("SUB_32_addsub_shift", ⟨.W32, .SUB_s (r0 .W32) (r1 .W32) (sr .W32 .LSR 7)⟩)
  , ("SUB_64_addsub_shift", ⟨.W64, .SUB_s (r0 .W64) (r1 .W64) (sr .W64 .LSR 7)⟩)
  , ("SUBS_32_addsub_shift", ⟨.W32, .SUBS_s (r0 .W32) (r1 .W32) (sr .W32 .LSL 1)⟩)
  , ("SUBS_64_addsub_shift", ⟨.W64, .SUBS_s (r0 .W64) (r1 .W64) (sr .W64 .LSL 1)⟩)
    -- 11. log_shift (10 rows)
  , ("AND_32_log_shift", ⟨.W32, .AND_s (r0 .W32) (r1 .W32) (sr .W32 .ROR 3)⟩)
  , ("AND_64_log_shift", ⟨.W64, .AND_s (r0 .W64) (r1 .W64) (sr .W64 .ROR 3)⟩)
  , ("ORR_32_log_shift", ⟨.W32, .ORR_s (r0 .W32) (r1 .W32) (sr .W32 .LSL 4)⟩)
  , ("ORR_64_log_shift", ⟨.W64, .ORR_s (r0 .W64) (r1 .W64) (sr .W64 .LSL 4)⟩)
  , ("ORN_32_log_shift", ⟨.W32, .ORN_s (r0 .W32) (r1 .W32) (sr .W32 .ASR 2)⟩)
  , ("ORN_64_log_shift", ⟨.W64, .ORN_s (r0 .W64) (r1 .W64) (sr .W64 .ASR 2)⟩)
  , ("EOR_32_log_shift", ⟨.W32, .EOR_s (r0 .W32) (r1 .W32) (sr .W32 .LSR 8)⟩)
  , ("EOR_64_log_shift", ⟨.W64, .EOR_s (r0 .W64) (r1 .W64) (sr .W64 .LSR 8)⟩)
  , ("ANDS_32_log_shift", ⟨.W32, .ANDS_s (zr .W32) (r1 .W32) (sr .W32 .ROR 17)⟩)
  , ("ANDS_64_log_shift", ⟨.W64, .ANDS_s (zr .W64) (r1 .W64) (sr .W64 .ROR 17)⟩)
    -- 12. addsub_carry (4 rows)
  , ("ADCS_32_addsub_carry", ⟨.W32, .ADCS (r0 .W32) (r1 .W32) (r2 .W32)⟩)
  , ("ADCS_64_addsub_carry", ⟨.W64, .ADCS (r0 .W64) (r1 .W64) (r2 .W64)⟩)
  , ("SBCS_32_addsub_carry", ⟨.W32, .SBCS (r0 .W32) (r1 .W32) (r2 .W32)⟩)
  , ("SBCS_64_addsub_carry", ⟨.W64, .SBCS (r0 .W64) (r1 .W64) (r2 .W64)⟩)
    -- 13. condcmp (6 rows)
  , ("CCMP_32_condcmp_reg", ⟨.W32, .CCMP_reg (r0 .W32) (r1 .W32) 4 .EQ⟩)
  , ("CCMP_64_condcmp_reg", ⟨.W64, .CCMP_reg (r0 .W64) (r1 .W64) 4 .EQ⟩)
  , ("CCMP_32_condcmp_imm", ⟨.W32, .CCMP_imm (r0 .W32) 7 2 .NE⟩)
  , ("CCMP_64_condcmp_imm", ⟨.W64, .CCMP_imm (r0 .W64) 7 2 .NE⟩)
  , ("CCMN_32_condcmp_imm", ⟨.W32, .CCMN_imm (r0 .W32) 3 0 .LT⟩)
  , ("CCMN_64_condcmp_imm", ⟨.W64, .CCMN_imm (r0 .W64) 3 0 .LT⟩)
    -- 14. condsel (8 rows)
  , ("CSEL_32_condsel", ⟨.W32, .CSEL (r0 .W32) (r1 .W32) (r2 .W32) .EQ⟩)
  , ("CSEL_64_condsel", ⟨.W64, .CSEL (r0 .W64) (r1 .W64) (r2 .W64) .EQ⟩)
  , ("CSINC_32_condsel", ⟨.W32, .CSINC (r0 .W32) (r1 .W32) (r2 .W32) .NE⟩)
  , ("CSINC_64_condsel", ⟨.W64, .CSINC (r0 .W64) (r1 .W64) (r2 .W64) .NE⟩)
  , ("CSINV_32_condsel", ⟨.W32, .CSINV (r0 .W32) (r1 .W32) (r2 .W32) .GE⟩)
  , ("CSINV_64_condsel", ⟨.W64, .CSINV (r0 .W64) (r1 .W64) (r2 .W64) .GE⟩)
  , ("CSNEG_32_condsel", ⟨.W32, .CSNEG (r0 .W32) (r1 .W32) (r2 .W32) .LT⟩)
  , ("CSNEG_64_condsel", ⟨.W64, .CSNEG (r0 .W64) (r1 .W64) (r2 .W64) .LT⟩)
    -- 15. dp_2src (12 rows)
  , ("UDIV_32_dp_2src", ⟨.W32, .UDIV (r0 .W32) (r1 .W32) (r2 .W32)⟩)
  , ("UDIV_64_dp_2src", ⟨.W64, .UDIV (r0 .W64) (r1 .W64) (r2 .W64)⟩)
  , ("SDIV_32_dp_2src", ⟨.W32, .SDIV (r0 .W32) (r1 .W32) (r2 .W32)⟩)
  , ("SDIV_64_dp_2src", ⟨.W64, .SDIV (r0 .W64) (r1 .W64) (r2 .W64)⟩)
  , ("LSLV_32_dp_2src", ⟨.W32, .LSLV (r0 .W32) (r1 .W32) (r2 .W32)⟩)
  , ("LSLV_64_dp_2src", ⟨.W64, .LSLV (r0 .W64) (r1 .W64) (r2 .W64)⟩)
  , ("LSRV_32_dp_2src", ⟨.W32, .LSRV (r0 .W32) (r1 .W32) (r2 .W32)⟩)
  , ("LSRV_64_dp_2src", ⟨.W64, .LSRV (r0 .W64) (r1 .W64) (r2 .W64)⟩)
  , ("ASRV_32_dp_2src", ⟨.W32, .ASRV (r0 .W32) (r1 .W32) (r2 .W32)⟩)
  , ("ASRV_64_dp_2src", ⟨.W64, .ASRV (r0 .W64) (r1 .W64) (r2 .W64)⟩)
  , ("RORV_32_dp_2src", ⟨.W32, .RORV (r0 .W32) (r1 .W32) (r2 .W32)⟩)
  , ("RORV_64_dp_2src", ⟨.W64, .RORV (r0 .W64) (r1 .W64) (r2 .W64)⟩)
    -- 16. dp_1src (10 rows)
  , ("RBIT_32_dp_1src", ⟨.W32, .RBIT (r0 .W32) (r1 .W32)⟩)
  , ("RBIT_64_dp_1src", ⟨.W64, .RBIT (r0 .W64) (r1 .W64)⟩)
  , ("REV16_32_dp_1src", ⟨.W32, .REV16 (r0 .W32) (r1 .W32)⟩)
  , ("REV16_64_dp_1src", ⟨.W64, .REV16 (r0 .W64) (r1 .W64)⟩)
  , ("REV_32_dp_1src", ⟨.W32, .REV (r0 .W32) (r1 .W32)⟩)
  , ("REV_64_dp_1src", ⟨.W64, .REV (r0 .W64) (r1 .W64)⟩)
  , ("CLZ_32_dp_1src", ⟨.W32, .CLZ (r0 .W32) (r1 .W32)⟩)
  , ("CLZ_64_dp_1src", ⟨.W64, .CLZ (r0 .W64) (r1 .W64)⟩)
  , ("CLS_32_dp_1src", ⟨.W32, .CLS (r0 .W32) (r1 .W32)⟩)
  , ("CLS_64_dp_1src", ⟨.W64, .CLS (r0 .W64) (r1 .W64)⟩)
    -- 17. dp_3src (8 rows)
  , ("MADD_32A_dp_3src", ⟨.W32, .MADD (r0 .W32) (r1 .W32) (r2 .W32) (r3 .W32)⟩)
  , ("MADD_64A_dp_3src", ⟨.W64, .MADD (r0 .W64) (r1 .W64) (r2 .W64) (r3 .W64)⟩)
  , ("MSUB_32A_dp_3src", ⟨.W32, .MSUB (r0 .W32) (r1 .W32) (r2 .W32) (r3 .W32)⟩)
  , ("MSUB_64A_dp_3src", ⟨.W64, .MSUB (r0 .W64) (r1 .W64) (r2 .W64) (r3 .W64)⟩)
  , ("SMADDL_64WA_dp_3src", ⟨.W64, .SMADDL (r0 .W64) (r1 .W32) (r2 .W32) (r3 .W64)⟩)
  , ("UMADDL_64WA_dp_3src", ⟨.W64, .UMADDL (r0 .W64) (r1 .W32) (r2 .W32) (r3 .W64)⟩)
  , ("SMULH_64_dp_3src", ⟨.W64, .SMULH (r0 .W64) (r1 .W64) (r2 .W64)⟩)
  , ("UMULH_64_dp_3src", ⟨.W64, .UMULH (r0 .W64) (r1 .W64) (r2 .W64)⟩)
  ]

open LeanQbeTest.T.Common.StrUtil (strContains)

private meta def runCmd (args : List String) : MetaM String := do
  let res ← IO.Process.output { cmd := "timeout", args := #["60"] ++ args.toArray }
  if res.exitCode != 0 then
    throwError "cmd failed ({res.exitCode}): {args}\nstdout:{res.stdout}\nstderr:{res.stderr}"
  pure res.stdout

private meta def expectOk {α : Type} (tag : String) : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError "{tag}: {e}"

private meta def toAsmWithRelax (choices : RelaxChoices) (dirs : List Directive) : String :=
  String.intercalate "\n" <| dirs.flatMap fun d =>
    match d with
    | .label l =>
      let pad := choices.padNopsBeforeLabel l
      let nops := List.replicate pad "nop"
      nops ++ [Print.directive d]
    | _ => [Print.directive d]

private meta def hexU32 (w : BitVec 32) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (n : Nat) (k : Nat) (acc : List Char) : String :=
    match k with
    | 0 => String.ofList acc
    | k' + 1 => go (n / 16) k' (digits[n % 16]! :: acc)
  "0x" ++ go w.toNat 8 []

private meta def findTool (candidates : List String) : MetaM (Option String) := do
  for c in candidates do
    try
      let res ← IO.Process.output { cmd := c, args := #["--version"] }
      if res.exitCode == 0 then return some c
    catch _ => pure ()
  return none

private meta inductive A64Toolchain where
  | gas (asCmd objcopyCmd objdumpCmd : String)
  | llvm (clangCmd objcopyCmd objdumpCmd : String)

private meta def discoverToolchain : MetaM A64Toolchain := do
  let llvmBin :=
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin/"
  let objdump? ← findTool ["llvm-objdump", llvmBin ++ "llvm-objdump"]
  let some objdump := objdump?
    | throwError "Arm64AsmV2Test: llvm-objdump not found in PATH or crosstool"
  match ← findTool ["aarch64-linux-gnu-as"], ← findTool ["aarch64-linux-gnu-objcopy"] with
  | some asCmd, some objcopyCmd => pure (.gas asCmd objcopyCmd objdump)
  | _, _ =>
    let clang? ← findTool [llvmBin ++ "clang", "clang"]
    let objcopy? ← findTool [llvmBin ++ "llvm-objcopy", "llvm-objcopy"]
    match clang?, objcopy? with
    | some clangCmd, some objcopyCmd => pure (.llvm clangCmd objcopyCmd objdump)
    | _, _ =>
      throwError "Arm64AsmV2Test: neither aarch64-linux-gnu-as nor crosstool clang found"

/-- Check `blob.bytes == gb` with a clean first-word-diff diagnostic. -/
private meta def assertBytesEqual (stem oracleTag : String) (ours gb : ByteArray) :
    MetaM Unit := do
  if ours != gb then
    let mut firstDiff := ""
    let minLen := min ours.size gb.size
    for i in [:minLen / 4] do
      let bw := readU32LE ours (4 * i)
      let gw := readU32LE gb (4 * i)
      if bw != gw && firstDiff.isEmpty then
        firstDiff := s!" first word diff at off={4 * i}: ours={hexU32 bw} {oracleTag}={hexU32 gw}"
    throwError "{stem}: byte mismatch vs {oracleTag} ({ours.size}B vs {gb.size}B){firstDiff}"

/-- Assemble `dirs` with `Arm64/AsmV2`, check 100% `decodeWord` coverage across all code words,
compare against `aarch64-linux-gnu-as` (or crosstool `clang` when GAS is unavailable), and verify
0 `<unknown>` / `.inst` in `llvm-objdump`. Returns `(nInsns, bytesSize, exactBytesMatched)`. -/
private meta def diffCheckDirs (tc : A64Toolchain) (outDir : System.FilePath) (stem : String)
    (dirs : List Directive) (choices : RelaxChoices := {})
    (requireClangExact : Bool := false) : MetaM (Nat × Nat × Bool) := do
  let blob ← expectOk s!"asmV2_{stem}" (assembleArm64 dirs choices)
  let nInsns := blob.codeEnd / 4
  for i in [:nInsns] do
    let w := readU32LE blob.bytes (4 * i)
    if (decodeWord w).isNone then
      throwError "{stem}: decodeWord returned none at pc={4 * i} word={hexU32 w}"
  let sPath := outDir / s!"{stem}.s"
  let refObj := outDir / s!"{stem}.ref.o"
  let refBin := outDir / s!"{stem}.ref.bin"
  let sTxt := ".text\n.p2align 2\n" ++ toAsmWithRelax choices dirs ++ "\n"
  IO.FS.writeFile sPath sTxt
  match tc with
  | .gas asCmd objcopyCmd objdumpCmd =>
    let _ ← runCmd [asCmd, sPath.toString, "-o", refObj.toString]
    let _ ← runCmd [objcopyCmd, "-O", "binary", "--only-section=.text",
      refObj.toString, refBin.toString]
    let gb ← IO.FS.readBinFile refBin
    assertBytesEqual stem "GAS" blob.bytes gb
    let dis ← runCmd [objdumpCmd, "-d", "--triple=aarch64-linux-gnu", refObj.toString]
    if strContains dis "<unknown>" || strContains dis ".inst" then
      throwError "{stem}: llvm-objdump reported unknown instruction:\n{dis}"
    pure (nInsns, blob.bytes.size, true)
  | .llvm clangCmd objcopyCmd objdumpCmd =>
    let _ ← runCmd [clangCmd, "--target=aarch64-linux-gnu", "-c",
      sPath.toString, "-o", refObj.toString]
    let _ ← runCmd [objcopyCmd, "-O", "binary", "--only-section=.text",
      refObj.toString, refBin.toString]
    let cb ← IO.FS.readBinFile refBin
    let hasPoolLit := strContains sTxt "="
    let exactMatch := blob.bytes == cb
    if requireClangExact || !hasPoolLit then
      assertBytesEqual stem "clang" blob.bytes cb
    let disRef ← runCmd [objdumpCmd, "-d", "--triple=aarch64-linux-gnu", refObj.toString]
    if strContains disRef "<unknown>" || strContains disRef ".inst" then
      throwError "{stem}: llvm-objdump reported unknown instruction in clang obj:\n{disRef}"
    let mapSyms : List LeanQbe.T.Asm.ElfMapSym :=
      if blob.poolEntries.isEmpty then [{ name := "$x", textOff := 0 }]
      else [{ name := "$x", textOff := 0 }, { name := "$d", textOff := blob.poolStart }]
    let ownElf ← expectOk s!"elf_{stem}"
      (LeanQbe.T.Asm.serializeElf64
        { mach := .aarch64, text := blob.bytes, syms := [], mapSyms })
    let ownObj := outDir / s!"{stem}.own.o"
    IO.FS.writeBinFile ownObj ownElf
    let disOwn ← runCmd [objdumpCmd, "-d", "--triple=aarch64-linux-gnu", ownObj.toString]
    if strContains disOwn "<unknown>" || strContains disOwn ".inst" then
      throwError "{stem}: llvm-objdump reported unknown instruction in own elf:\n{disOwn}"
    pure (nInsns, blob.bytes.size, exactMatch)

run_meta do
  let ts ← IO.monoMsNow
  let outDir := System.FilePath.mk s!"/tmp/leanqbe_asmv2_a64_{ts}"
  IO.FS.createDirAll outDir
  try
    let tc ← discoverToolchain
    -- 1. Exhaustive 173-row ArmXmlSpec coverage + GAS/LLVM differential check
    let sampleDirs : List Directive :=
      [Kraken.Directive.label "start"] ++
      all173RowSamples.map (fun (_, ins) => Kraken.Directive.instr ins) ++
      [Kraken.Directive.label "tgt", Kraken.Directive.instr ⟨.W64, .NOP⟩]
    let blobAll ← expectOk "asmV2_all173" (assembleArm64 sampleDirs)
    let mut seenEncs : Std.HashSet String := {}
    let mut idx := 0
    for (tag, _) in all173RowSamples do
      let w := readU32LE blobAll.bytes (4 * idx)
      let some dec := decodeWord w
        | throwError "all173[{tag}]: decodeWord failed on {hexU32 w}"
      seenEncs := seenEncs.insert dec.encId
      idx := idx + 1
    for row in armXmlTable do
      if !seenEncs.contains row.encId then
        throwError "all173: ArmXmlSpec row '{row.encId}' was NOT covered by all173RowSamples"
    if seenEncs.size != 173 || armXmlTable.length != 173 then
      throwError "all173: expected 173 rows, got seen={seenEncs.size}, table={armXmlTable.length}"
    let (allInsns, allBytes, allExact) ←
      diffCheckDirs tc outDir "all173_rows" sampleDirs (requireClangExact := true)
    if !allExact then
      throwError "all173_rows: expected exact byte parity"

    -- 2. Full compiled closed `LeanQbe.T.programs` (15 distinct closed programs)
    let closedProgs : List String :=
      [ "tracer", "ifelse", "sumto", "evenodd", "nested", "swap", "spill10"
      , "callinc", "sumcall", "uf", "lrat_bytes"
      , "bignum_mul4x4", "bignum_add25519", "bignum_sub25519", "chacha20" ]
    let mut totalProgs := 0
    let mut totalFns := 0
    let mut totalInsns := allInsns
    let mut totalBytes := allBytes
    let mut exactSuites := 1
    for nm in closedProgs do
      let some fs := LeanQbe.T.programs.lookup nm | throwError "missing program {nm}"
      let inl := (Module.optInline { fns := fs }).fns
      let dirs ← expectOk s!"compile_{nm}" (Driver.compileFns armIsa armLegalTarget inl)
      let (ni, nb, ex) ← diffCheckDirs tc outDir s!"prog_{nm}" dirs
      totalProgs := totalProgs + 1
      totalFns := totalFns + inl.length
      totalInsns := totalInsns + ni
      totalBytes := totalBytes + nb
      if ex then exactSuites := exactSuites + 1

    -- 3. KissatSrc closed slice (60 functions)
    let kissatFns := LeanQbeTest.T.KissatSrcCorpusCommon.srcClosedModule.fns
    let kissatDirs ← expectOk "compile_kissat_src"
      (Driver.compileFns armIsa armLegalTarget kissatFns)
    let (kInsns, kBytes, kExact) ← diffCheckDirs tc outDir "kissat_src" kissatDirs
    totalProgs := totalProgs + 1
    totalFns := totalFns + kissatFns.length
    totalInsns := totalInsns + kInsns
    totalBytes := totalBytes + kBytes
    if kExact then exactSuites := exactSuites + 1

    -- 4. Non-trivial `RelaxChoices` NOP-padding differential check on `lrat_bytes`
    let lratDirs ← expectOk "compile_lrat_relax"
      (Driver.compileFns armIsa armLegalTarget Examples.LratBytes.lratBytesFns)
    let relaxChoices : RelaxChoices :=
      { padNopsBeforeLabel := fun l =>
          if l.startsWith ".L" then (l.length % 3) + 1 else 0 }
    let (rInsns, rBytes, rExact) ←
      diffCheckDirs tc outDir "lrat_relax" lratDirs relaxChoices
    if rExact then exactSuites := exactSuites + 1

    let tcMode := match tc with
      | .gas _ _ _ => "GAS"
      | .llvm _ _ _ => "crosstool-clang"
    IO.println (s!"OK (Arm64AsmV2Test): {seenEncs.size}/{armXmlTable.length} ArmXmlSpec rows, " ++
      s!"{totalProgs} programs ({totalFns} fns), {totalInsns} insns ({totalBytes}B) + " ++
      s!"relax-padded lrat ({rInsns} insns, {rBytes}B) — {exactSuites}/{totalProgs + 2} " ++
      s!"byte-exact vs {tcMode}, 100% decodeWord & 0 unknown")
  finally
    try IO.FS.removeDirAll outDir catch _ => pure ()


#assert_std3 arm64_asmV2_blob_sound
#assert_std3 arm64_asmV2_table_disjoint
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``arm64_asmV2_trap1_tbz_width, ``arm64_asmV2_trap2_ldrb_sbit, ``arm64_asmV2_trap3_logimm_w32,
  ``arm64_asmV2_relax_choices_sound, ``arm64_asmV2_w2_23rows_sound]

end LeanQbeTest.T.Arm64AsmV2Test
