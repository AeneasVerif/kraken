/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.StaticCertsMlDsaOther
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa.All
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Parameterized Single-BIO ML-DSA Command Protocol & Dispatch Specification
(`BioCrypto.Pqc.MlDsa1Bio.CommandSpec`)

Unified parameterized protocol, `CodeTemplate` certification, FIFO command codecs, and static
layout specification for ALL **12 single-BIO / Batch-4 / BIO-only ML-DSA (FIPS 204) binaries**:
1. **`w6_shrink_batch_1bio` — Danger-Zone Family (`w6_dz_1bio_c{0..3}`, 4 binaries):**
   Parameterized by `c : Fin 4` (private FIFO `x16+c`, private HW FIFO-empty event
   `ev[24 + 2*c]`, zero `x28`/`x29` writes). Reuses landed `w6Dz1BioTemplate` &
   `w6_dz_1bio_matches_template` (`Pqc.Subr.MlDsa.Templates`).
2. **`w6_shrink_batch_1bio` — Resident 1-BIO Engine (`resident_1bio_v6_c{0..3}`, 4 binaries):**
   Parameterized by `c : Fin 4` (23 instruction patch sites across 2,380 B `.text`, identical
   532 B `.rodata`, private FIFO `x16+c`, private HW FIFO-empty event `ev[24 + 2*c]`, zero
   `x28`/`x29` writes). Certified here via `resident1BioV6Template` &
   `resident_1bio_v6_matches_template`, reusing landed `residentNttEntries` &
   `mldsa_ntt_butterflies_subimages`.
3. **`mldsa_w7_bio_only` — BIO-Only Mode B (`w7_k0`, `w7_k1`, `w6_p0`, `w6_p1`, 4 binaries):**
   Zero Host Keccak (`w7_k0`/`w7_k1` on `C0`/`C1` via `x16`/`x17`) + 2-core split poly engine
   (`w6_p0`/`w6_p1` on `C2`/`C3` via `x18` + `ev2` handshake, zero IMEM reloads).

All top-level definitions are pure Lean/BitVec/BioIsa (zero Kraken TCB in protocol specs).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa

@[expose] public section

/-! ## 1. Parameterized 12-Binary Family Enumeration & Metadata -/

/-- The 4 cores of the `mldsa_w7_bio_only` BIO-only Mode B suite. -/
inductive BioOnlyRole where
  | k0
  | k1
  | p0
  | p1
  deriving DecidableEq, Repr

/-- Complete parameterized family covering all 12 binaries across `w6_shrink_batch_1bio` (8)
and `w7_bio_only` (4). -/
inductive MlDsa1BioBinary where
  | resident (c : Fin 4)
  | dz (c : Fin 4)
  | bioOnly (r : BioOnlyRole)
  deriving DecidableEq, Repr

/-- Indexed lookup for the 4 `resident_1bio_v6_c{0..3}` binaries. -/
def resident1BioV6Img : Fin 4 → BioCryptoImage
  | ⟨0, _⟩ => resident_1bio_v6_c0
  | ⟨1, _⟩ => resident_1bio_v6_c1
  | ⟨2, _⟩ => resident_1bio_v6_c2
  | ⟨3, _⟩ => resident_1bio_v6_c3

/-- Indexed lookup for the 4 `mldsa_w7_bio_only` binaries. -/
def bioOnlyImg : BioOnlyRole → BioCryptoImage
  | .k0 => w7_k0
  | .k1 => w7_k1
  | .p0 => w6_p0
  | .p1 => w6_p1

/-- Canonical `BioCryptoImage` for any member of the 12-binary ML-DSA 1-BIO family. -/
def MlDsa1BioBinary.image : MlDsa1BioBinary → BioCryptoImage
  | .resident c => resident1BioV6Img c
  | .dz c => w6Dz1BioImg c
  | .bioOnly r => bioOnlyImg r

/-- Core ID assigned to each member of the 12-binary family. -/
def MlDsa1BioBinary.coreId : MlDsa1BioBinary → CoreId
  | .resident c => c
  | .dz c => c
  | .bioOnly .k0 => ⟨0, by decide⟩
  | .bioOnly .k1 => ⟨1, by decide⟩
  | .bioOnly .p0 => ⟨2, by decide⟩
  | .bioOnly .p1 => ⟨3, by decide⟩

/-- Primary command FIFO (`FifoId`) used by each member of the 12-binary family. -/
def MlDsa1BioBinary.cmdFifo : MlDsa1BioBinary → FifoId
  | .resident c => c
  | .dz c => c
  | .bioOnly .k0 => ⟨0, by decide⟩
  | .bioOnly .k1 => ⟨1, by decide⟩
  | .bioOnly .p0 => ⟨2, by decide⟩
  | .bioOnly .p1 => ⟨2, by decide⟩

/-- Architectural initial stack pointer `sp = 0x1000 - peakStackBytes` after `_start`. -/
def MlDsa1BioBinary.initSp : MlDsa1BioBinary → BitVec 32
  | .resident _ => 0x00000bc8#32
  | .dz _ => 0x00000360#32
  | .bioOnly .k0 => 0x00000b30#32
  | .bioOnly .k1 => 0x00000b30#32
  | .bioOnly .p0 => 0x00000bd0#32
  | .bioOnly .p1 => 0x00000bd0#32

/-- Architectural `.Lcmd_loop` entry PC of each member of the 12-binary family. -/
def MlDsa1BioBinary.cmdLoopPc : MlDsa1BioBinary → BitVec 32
  | .resident _ => 0x000001cc#32
  | .dz _ => 0x0000000c#32
  | .bioOnly .k0 => 0x0000000c#32
  | .bioOnly .k1 => 0x0000000c#32
  | .bioOnly .p0 => 0x0000001c#32
  | .bioOnly .p1 => 0x0000001c#32

/-- Architectural `.Lcmd_halt` trap PC (`.word 0x00000000`) of each member. -/
def MlDsa1BioBinary.haltPc : MlDsa1BioBinary → BitVec 32
  | .resident _ => 0x00000228#32
  | .dz _ => 0x0000002c#32
  | .bioOnly .k0 => 0x00000358#32
  | .bioOnly .k1 => 0x000002c4#32
  | .bioOnly .p0 => 0x000000c4#32
  | .bioOnly .p1 => 0x00000090#32

/-- Complete enumeration of all 12 parameterized family members. -/
def allMlDsa1BioBinaries : List MlDsa1BioBinary :=
  [ .resident 0, .resident 1, .resident 2, .resident 3,
    .dz 0, .dz 1, .dz 2, .dz 3,
    .bioOnly .k0, .bioOnly .k1, .bioOnly .p0, .bioOnly .p1 ]

private theorem fin4_cases_cmd (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

/-- Every member of the 12-binary family passes `checkPqcCryptoImage` (reusing landed
`StaticCertsMlDsaOther` certificates) and fits in the 4 KiB private IMEM SRAM without stack
overlap (`imageBytes ≤ initSp.toNat`). -/
theorem all_mldsa_1bio_static_cert (b : MlDsa1BioBinary) :
    checkPqcCryptoImage b.image = true ∧
    b.image.imageBytes ≤ b.initSp.toNat := by
  cases b with
  | resident c =>
    rcases fin4_cases_cmd c with rfl | rfl | rfl | rfl
    · exact ⟨resident_1bio_v6_c0_cert, by decide⟩
    · exact ⟨resident_1bio_v6_c1_cert, by decide⟩
    · exact ⟨resident_1bio_v6_c2_cert, by decide⟩
    · exact ⟨resident_1bio_v6_c3_cert, by decide⟩
  | dz c =>
    rcases fin4_cases_cmd c with rfl | rfl | rfl | rfl
    · exact ⟨w6_dz_1bio_c0_cert, by decide⟩
    · exact ⟨w6_dz_1bio_c1_cert, by decide⟩
    · exact ⟨w6_dz_1bio_c2_cert, by decide⟩
    · exact ⟨w6_dz_1bio_c3_cert, by decide⟩
  | bioOnly r =>
    cases r with
    | k0 => exact ⟨w7_k0_cert, by decide⟩
    | k1 => exact ⟨w7_k1_cert, by decide⟩
    | p0 => exact ⟨w6_p0_cert, by decide⟩
    | p1 => exact ⟨w6_p1_cert, by decide⟩

/-! ## 2. Exact Full-Binary Parameterization for `resident_1bio_v6_c{0..3}` -/

/-- The 27 halfword patch offsets (`(halfIdx, patchedHalf)`) across all 1,190 halfwords (2,380 B)
of `resident_1bio_v6_c{0..3}`: every diff is strictly private FIFO `x16+c` or private HW
FIFO-empty event `ev[24 + 2*c]`. -/
def resident1BioHalfPatches (c : Fin 4) : List (Nat × BitVec 16) :=
  let c16 : BitVec 16 := BitVec.ofNat 16 c.val
  let lo15 : BitVec 16 := if c.val % 2 == 1 then 0x8000#16 else 0#16
  let hi15 : BitVec 16 := if c.val >= 2 then 1#16 else 0#16
  let evHi : BitVec 16 := 0x0100#16 <<< (2 * c.val)
  [ (0x0028, 0x883a#16 + (c16 <<< 7))
  , (0x002e, 0x882e#16 + (c16 <<< 7))
  , (0x0032, 0x8832#16 + (c16 <<< 7))
  , (0x00ea, 0x0513#16 ||| lo15)
  , (0x00eb, 0x0008#16 + hi15)
  , (0x010b, 0x882a#16 + (c16 <<< 7))
  , (0x010d, evHi)
  , (0x0134, 0x881e#16 + (c16 <<< 7))
  , (0x0158, 0x880e#16 + (c16 <<< 7))
  , (0x0167, 0x84c2#16 + (c16 <<< 2))
  , (0x019c, 0x8813#16 + (c16 <<< 7))
  , (0x01a0, 0x882a#16 + (c16 <<< 7))
  , (0x024c, 0x0613#16 ||| lo15)
  , (0x024d, 0x0008#16 + hi15)
  , (0x024e, 0x86c2#16 + (c16 <<< 2))
  , (0x024f, 0x85c2#16 + (c16 <<< 2))
  , (0x0280, 0x0713#16 ||| lo15)
  , (0x0281, 0x0008#16 + hi15)
  , (0x02a4, 0x0813#16 + (c16 <<< 7))
  , (0x02de, 0x0513#16 ||| lo15)
  , (0x02df, 0x0008#16 + hi15)
  , (0x0432, 0x8742#16 + (c16 <<< 2))
  , (0x0433, 0x87c2#16 + (c16 <<< 2))
  , (0x0446, 0x8742#16 + (c16 <<< 2))
  , (0x0447, 0x87c2#16 + (c16 <<< 2))
  , (0x0460, 0x8742#16 + (c16 <<< 2))
  , (0x0461, 0x87c2#16 + (c16 <<< 2)) ]

/-- Linear-time single-pass halfword patch comparison for `resident_1bio_v6_c{0..3}`. -/
def checkHalfPatchedEq (patches : List (Nat × BitVec 16)) :
    Nat → List (BitVec 16) → List (BitVec 16) → Bool
  | _, [], [] => true
  | idx, h0 :: r0, h1 :: r1 =>
    let expected := match patches.lookup idx with | some p => p | none => h0
    (h1 == expected) && checkHalfPatchedEq patches (idx + 1) r0 r1
  | _, _, _ => false

/-- Exact 96-byte `CodeTemplate (Fin 4)` for `resident_1bio_v6_c{0..3}`'s `.Lcmd_loop` +
`.Lcmd_done` + `.Lcmd_halt` dispatch kernel (`0x01cc..0x022c`, 3 patch sites). -/
def resident1BioCmdLoopTemplate : CodeTemplate (Fin 4) :=
  { base := bioTextSliceBytes resident_1bio_v6_c0 0x01cc 0x022c
    patches := fun c =>
      let c32 : BitVec 32 := BitVec.ofNat 32 c.val
      let c16 : BitVec 16 := BitVec.ofNat 16 c.val
      [ patchWord32 0x08 (0x00080513#32 + (c32 <<< 15))
      , patchHalf16 0x4a (0x882a#16 + (c16 <<< 7))
      , patchWord32 0x4c ((1#32 <<< (24 + 2 * c.val)) ||| 0x00000737#32) ] }

/-- Exact full-binary parameterization + `resident1BioCmdLoopTemplate` + identical `.rodata` +
landed NTT/Montgomery sub-image certification for ALL 4 `resident_1bio_v6_c{0..3}` binaries. -/
theorem resident_1bio_v6_matches_template (c : Fin 4) :
    checkHalfPatchedEq (resident1BioHalfPatches c) 0
      resident_1bio_v6_c0.textHalfwords (resident1BioV6Img c).textHalfwords = true ∧
    CodeMatchesTemplate (bioImageTextBytes (resident1BioV6Img c)) 0#32 0x01cc#32
      resident1BioCmdLoopTemplate c ∧
    (resident1BioV6Img c).rodataWords = resident_1bio_v6_c0.rodataWords ∧
    SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentR4Ct3Subr 0#32 0x034c#32 ∧
    SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentR4Gs3Subr 0#32 0x03d4#32 ∧
    SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentMontRedOneSubr 0#32 0x0940#32 := by
  have hSub :
      SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentR4Ct3Subr 0#32 0x034c#32 ∧
      SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentR4Gs3Subr 0#32 0x03d4#32 ∧
      SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentMontRedOneSubr 0#32
        0x0940#32 := by
    have hMem : (resident1BioV6Img c, 0x034c, 0x03d4, 0x0940) ∈ residentNttEntries := by
      rcases fin4_cases_cmd c with rfl | rfl | rfl | rfl <;> simp [resident1BioV6Img,
        residentNttEntries]
    exact mldsa_ntt_butterflies_subimages.2.2 _ hMem
  rcases fin4_cases_cmd c with rfl | rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, codeMatchesTemplate_of_checkBio (by decide +kernel),
      by decide +kernel, hSub⟩

/-! ## 3. Parameterized FIFO Command Protocols & Dispatch Tables -/

/-- FIFO command vocabulary for `w6_dz_1bio_c{0..3}` (32-bit command word on `x16+c`). -/
inductive Dz1BioCmd where
  | loadU (numPolys : BitVec 24)
  | loadC (posCnt : BitVec 8) (negCnt : BitVec 16)
  | evalDz (op : BitVec 8) (bound : BitVec 19) (numBatches : BitVec 5)
  | halt (arg : BitVec 24)
  deriving DecidableEq, Repr

/-- Encode a `Dz1BioCmd` into the 32-bit FIFO word popped at `.Lcmd_loop` (`0x000c`). -/
def encodeDz1BioCmd : Dz1BioCmd → BitVec 32
  | .loadU n => (n.zeroExtend 32) <<< 8
  | .loadC pos neg => 1#32 ||| ((pos.zeroExtend 32) <<< 8) ||| ((neg.zeroExtend 32) <<< 16)
  | .evalDz op bound batches =>
    (op.zeroExtend 32) ||| ((bound.zeroExtend 32) <<< 8) ||| ((batches.zeroExtend 32) <<< 27)
  | .halt arg => 255#32 ||| ((arg.zeroExtend 32) <<< 8)

/-- Decode a 32-bit FIFO command word according to `w6_dz_1bio_c{0..3}` dispatch logic. -/
def decodeDz1BioCmd (w : BitVec 32) : Dz1BioCmd :=
  let op : BitVec 8 := w.extractLsb' 0 8
  let arg : BitVec 24 := w.extractLsb' 8 24
  if op == 255#8 then .halt arg
  else if op == 0#8 then .loadU arg
  else if op == 1#8 then .loadC (arg.extractLsb' 0 8) (arg.extractLsb' 8 16)
  else .evalDz op (arg.extractLsb' 0 19) (arg.extractLsb' 19 5)

/-- Exact dispatch target PC in `w6_dz_1bio_c{0..3}` for each `Dz1BioCmd`. -/
def dz1BioDispatchPc : Dz1BioCmd → BitVec 32
  | .loadU _ => 0x00000030#32
  | .loadC _ _ => 0x00000040#32
  | .evalDz _ _ _ => 0x0000006e#32
  | .halt _ => 0x0000002c#32

/-- Exact round-trip soundness of the `w6_dz_1bio_c{0..3}` FIFO command codec. -/
theorem decode_encode_dz1BioCmd (cmd : Dz1BioCmd)
    (hOp : ∀ op b n, cmd = .evalDz op b n → op ≠ 0#8 ∧ op ≠ 1#8 ∧ op ≠ 255#8) :
    decodeDz1BioCmd (encodeDz1BioCmd cmd) = cmd := by
  cases cmd with
  | loadU n =>
    have h0 : ((n.zeroExtend 32) <<< 8).extractLsb' 0 8 = 0#8 := by wnf_bv
    have h1 : ((n.zeroExtend 32) <<< 8).extractLsb' 8 24 = n := by wnf_bv
    simp [decodeDz1BioCmd, encodeDz1BioCmd, h0, h1]
  | loadC pos neg =>
    have h0 : (encodeDz1BioCmd (.loadC pos neg)).extractLsb' 0 8 = 1#8 := by
      unfold encodeDz1BioCmd
      wnf_bv
    have h1 : ((encodeDz1BioCmd (.loadC pos neg)).extractLsb' 8 24).extractLsb' 0 8 = pos := by
      unfold encodeDz1BioCmd
      wnf_bv
    have h2 : ((encodeDz1BioCmd (.loadC pos neg)).extractLsb' 8 24).extractLsb' 8 16 = neg := by
      unfold encodeDz1BioCmd
      wnf_bv
    unfold decodeDz1BioCmd
    dsimp only
    rw [h0, h1, h2]
    rfl
  | evalDz op b n =>
    obtain ⟨hn0, hn1, hn255⟩ := hOp op b n rfl
    have h0 : (encodeDz1BioCmd (.evalDz op b n)).extractLsb' 0 8 = op := by
      unfold encodeDz1BioCmd
      wnf_bv
    have h1 : ((encodeDz1BioCmd (.evalDz op b n)).extractLsb' 8 24).extractLsb' 0 19 = b := by
      unfold encodeDz1BioCmd
      wnf_bv
    have h2 : ((encodeDz1BioCmd (.evalDz op b n)).extractLsb' 8 24).extractLsb' 19 5 = n := by
      unfold encodeDz1BioCmd
      wnf_bv
    unfold decodeDz1BioCmd
    dsimp only
    rw [h0, h1, h2]
    simp [hn0, hn1, hn255]
  | halt arg =>
    have h0 : (255#32 ||| ((arg.zeroExtend 32) <<< 8)).extractLsb' 0 8 = 255#8 := by wnf_bv
    have h1 : (255#32 ||| ((arg.zeroExtend 32) <<< 8)).extractLsb' 8 24 = arg := by wnf_bv
    simp [decodeDz1BioCmd, encodeDz1BioCmd, h0, h1]

/-- FIFO command vocabulary for `resident_1bio_v6_c{0..3}` (32-bit command word on `x16+c`). -/
inductive Resident1BioCmd where
  | load (arg : BitVec 24)
  | ntt (arg : BitVec 24)
  | intt (arg : BitVec 24)
  | macMulti (arg : BitVec 24)
  | addChkPackZ (arg : BitVec 24)
  | subR0Chk (arg : BitVec 24)
  | chk3MakeHint (arg : BitVec 24)
  | noop (op : BitVec 8) (arg : BitVec 24)
  | halt (arg : BitVec 24)
  deriving DecidableEq, Repr

/-- Opcode byte (`cmd & 0xff`) for `Resident1BioCmd`. -/
def Resident1BioCmd.opcode : Resident1BioCmd → BitVec 8
  | .load _ => 0#8
  | .ntt _ => 2#8
  | .intt _ => 3#8
  | .macMulti _ => 4#8
  | .addChkPackZ _ => 5#8
  | .subR0Chk _ => 6#8
  | .chk3MakeHint _ => 7#8
  | .noop op _ => op
  | .halt _ => 255#8

/-- Payload upper 24 bits (`cmd >>> 8`) for `Resident1BioCmd`. -/
def Resident1BioCmd.arg : Resident1BioCmd → BitVec 24
  | .load a | .ntt a | .intt a | .macMulti a | .addChkPackZ a
  | .subR0Chk a | .chk3MakeHint a | .noop _ a | .halt a => a

/-- Encode a `Resident1BioCmd` into the 32-bit FIFO word popped at `.Lcmd_loop` (`0x01d4`). -/
def encodeResident1BioCmd (cmd : Resident1BioCmd) : BitVec 32 :=
  cmd.opcode.zeroExtend 32 ||| ((cmd.arg.zeroExtend 32) <<< 8)

/-- Decode a 32-bit FIFO command word according to `resident_1bio_v6_c{0..3}` dispatch logic. -/
def decodeResident1BioCmd (w : BitVec 32) : Resident1BioCmd :=
  let op : BitVec 8 := w.extractLsb' 0 8
  let arg : BitVec 24 := w.extractLsb' 8 24
  if op == 255#8 then .halt arg
  else if op == 0#8 then .load arg
  else if op == 2#8 then .ntt arg
  else if op == 3#8 then .intt arg
  else if op == 4#8 then .macMulti arg
  else if op == 5#8 then .addChkPackZ arg
  else if op == 6#8 then .subR0Chk arg
  else if op == 7#8 then .chk3MakeHint arg
  else .noop op arg

/-- Exact dispatch target PC in `resident_1bio_v6_c{0..3}` for each `Resident1BioCmd`. -/
def resident1BioDispatchPc : Resident1BioCmd → BitVec 32
  | .load _ => 0x00000224#32
  | .ntt _ => 0x00000070#32
  | .intt _ => 0x000005b0#32
  | .macMulti _ => 0x00000848#32
  | .addChkPackZ _ => 0x0000022c#32
  | .subR0Chk _ => 0x0000027e#32
  | .chk3MakeHint _ => 0x000002b4#32
  | .noop _ _ => 0x00000210#32
  | .halt _ => 0x00000228#32

/-- Exact round-trip soundness of the `resident_1bio_v6_c{0..3}` FIFO command codec. -/
theorem decode_encode_resident1BioCmd (cmd : Resident1BioCmd)
    (hNoop : ∀ op a, cmd = .noop op a →
      op ≠ 0#8 ∧ op ≠ 2#8 ∧ op ≠ 3#8 ∧ op ≠ 4#8 ∧ op ≠ 5#8 ∧ op ≠ 6#8 ∧ op ≠ 7#8 ∧ op ≠ 255#8) :
    decodeResident1BioCmd (encodeResident1BioCmd cmd) = cmd := by
  have hOp : (encodeResident1BioCmd cmd).extractLsb' 0 8 = cmd.opcode := by
    unfold encodeResident1BioCmd
    wnf_bv
  have hArg : (encodeResident1BioCmd cmd).extractLsb' 8 24 = cmd.arg := by
    unfold encodeResident1BioCmd
    wnf_bv
  unfold decodeResident1BioCmd
  rw [hOp, hArg]
  cases cmd with
  | load _ | ntt _ | intt _ | macMulti _ | addChkPackZ _ | subR0Chk _ | chk3MakeHint _ | halt _ =>
    simp [Resident1BioCmd.opcode, Resident1BioCmd.arg]
  | noop op a =>
    obtain ⟨h0, h2, h3, h4, h5, h6, h7, h255⟩ := hNoop op a rfl
    simp [Resident1BioCmd.opcode, Resident1BioCmd.arg, h0, h2, h3, h4, h5, h6, h7, h255]

/-- FIFO command vocabulary for `w7_k0`/`w7_k1` (`mldsa_w7_bio_only` Keccak-f[1600] cores). -/
inductive BioOnlyKeccakCmd where
  | sponge (op : BitVec 3) (inBytes outBytes : BitVec 14) (flag31 : Bool)
  | getCyc
  | halt
  deriving DecidableEq, Repr

/-- Encode a `BioOnlyKeccakCmd` into the 32-bit FIFO word popped on `x16` (`k0`) / `x17` (`k1`). -/
def encodeBioOnlyKeccakCmd : BioOnlyKeccakCmd → BitVec 32
  | .sponge op inB outB f31 =>
    op.zeroExtend 32 ||| ((inB.zeroExtend 32) <<< 3) ||| ((outB.zeroExtend 32) <<< 17) |||
      (if f31 then 0x80000000#32 else 0#32)
  | .getCyc => 5#32
  | .halt => 7#32

/-- Decode a 32-bit command word according to `w7_k0`/`w7_k1` `.Lcmd_loop`. -/
def decodeBioOnlyKeccakCmd (w : BitVec 32) : BioOnlyKeccakCmd :=
  let op : BitVec 3 := w.extractLsb' 0 3
  if op == 7#3 then .halt
  else if op == 5#3 then .getCyc
  else .sponge op (w.extractLsb' 3 14) (w.extractLsb' 17 14) (w.getLsbD 31)

/-- Exact round-trip soundness for `BioOnlyKeccakCmd`. -/
theorem decode_encode_bioOnlyKeccakCmd (cmd : BioOnlyKeccakCmd)
    (hSp : ∀ op i o f, cmd = .sponge op i o f → op ≠ 5#3 ∧ op ≠ 7#3) :
    decodeBioOnlyKeccakCmd (encodeBioOnlyKeccakCmd cmd) = cmd := by
  cases cmd with
  | getCyc => decide
  | halt => decide
  | sponge op i o f =>
    obtain ⟨h5, h7⟩ := hSp op i o f rfl
    have hop : (encodeBioOnlyKeccakCmd (.sponge op i o f)).extractLsb' 0 3 = op := by
      cases f <;> simp only [encodeBioOnlyKeccakCmd, Bool.false_eq_true, ↓reduceIte] <;> wnf_bv
    have hi : (encodeBioOnlyKeccakCmd (.sponge op i o f)).extractLsb' 3 14 = i := by
      cases f <;> simp only [encodeBioOnlyKeccakCmd, Bool.false_eq_true, ↓reduceIte] <;> wnf_bv
    have ho : (encodeBioOnlyKeccakCmd (.sponge op i o f)).extractLsb' 17 14 = o := by
      cases f <;> simp only [encodeBioOnlyKeccakCmd, Bool.false_eq_true, ↓reduceIte] <;> wnf_bv
    have hf : (encodeBioOnlyKeccakCmd (.sponge op i o f)).getLsbD 31 = f := by
      cases f <;> simp only [encodeBioOnlyKeccakCmd, Bool.false_eq_true, ↓reduceIte] <;> wnf_bv
    unfold decodeBioOnlyKeccakCmd
    rw [hop, hi, ho, hf]
    simp [h5, h7]

/-- FIFO command vocabulary for `w6_p0`/`w6_p1` (`mldsa_w7_bio_only` 2-core split poly engines
on `x18` + `ev2` handshake). -/
inductive BioOnlyPolyCmd where
  | ntt (arg : BitVec 28)
  | intt (arg : BitVec 28)
  | mac (arg : BitVec 28)
  | unpackYNtt (arg : BitVec 28)
  | recvSibNtt (arg : BitVec 28)
  | aux (arg : BitVec 28)
  | load (arg : BitVec 28)
  | store (arg : BitVec 28)
  | getCyc (arg : BitVec 28)
  | halt (op : BitVec 4) (arg : BitVec 28)
  deriving DecidableEq, Repr

/-- Opcode nibble (`cmd & 0xf`) for `BioOnlyPolyCmd`. -/
def BioOnlyPolyCmd.opcode : BioOnlyPolyCmd → BitVec 4
  | .ntt _ => 0#4
  | .intt _ => 1#4
  | .mac _ => 2#4
  | .unpackYNtt _ => 3#4
  | .recvSibNtt _ => 4#4
  | .aux _ => 5#4
  | .load _ => 6#4
  | .store _ => 7#4
  | .getCyc _ => 8#4
  | .halt op _ => op

/-- Payload upper 28 bits (`cmd >>> 4`) for `BioOnlyPolyCmd`. -/
def BioOnlyPolyCmd.arg : BioOnlyPolyCmd → BitVec 28
  | .ntt a | .intt a | .mac a | .unpackYNtt a | .recvSibNtt a
  | .aux a | .load a | .store a | .getCyc a | .halt _ a => a

/-- Encode a `BioOnlyPolyCmd` into the 32-bit command word on `x18` (`w6_p0` echoes to `w6_p1`
via `x18` + `ev2`). -/
def encodeBioOnlyPolyCmd (cmd : BioOnlyPolyCmd) : BitVec 32 :=
  cmd.opcode.zeroExtend 32 ||| ((cmd.arg.zeroExtend 32) <<< 4)

/-- Decode a 32-bit command word according to `w6_p0`/`w6_p1` `.Lcmd_loop`. -/
def decodeBioOnlyPolyCmd (w : BitVec 32) : BioOnlyPolyCmd :=
  let op : BitVec 4 := w.extractLsb' 0 4
  let arg : BitVec 28 := w.extractLsb' 4 28
  if op == 0#4 then .ntt arg
  else if op == 1#4 then .intt arg
  else if op == 2#4 then .mac arg
  else if op == 3#4 then .unpackYNtt arg
  else if op == 4#4 then .recvSibNtt arg
  else if op == 5#4 then .aux arg
  else if op == 6#4 then .load arg
  else if op == 7#4 then .store arg
  else if op == 8#4 then .getCyc arg
  else .halt op arg

/-- Exact round-trip soundness for `BioOnlyPolyCmd`. -/
theorem decode_encode_bioOnlyPolyCmd (cmd : BioOnlyPolyCmd)
    (hHalt : ∀ op a, cmd = .halt op a → 9 ≤ op.toNat) :
    decodeBioOnlyPolyCmd (encodeBioOnlyPolyCmd cmd) = cmd := by
  have hOp : (encodeBioOnlyPolyCmd cmd).extractLsb' 0 4 = cmd.opcode := by
    unfold encodeBioOnlyPolyCmd
    wnf_bv
  have hArg : (encodeBioOnlyPolyCmd cmd).extractLsb' 4 28 = cmd.arg := by
    unfold encodeBioOnlyPolyCmd
    wnf_bv
  unfold decodeBioOnlyPolyCmd
  rw [hOp, hArg]
  cases cmd with
  | ntt _ | intt _ | mac _ | unpackYNtt _ | recvSibNtt _ | aux _ | load _ | store _ | getCyc _ =>
    simp [BioOnlyPolyCmd.opcode, BioOnlyPolyCmd.arg]
  | halt op a =>
    have h9 := hHalt op a rfl
    have hne : ∀ k : Nat, k < 9 → op ≠ BitVec.ofNat 4 k := fun k hk heq => by
      have := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt (by omega : k < 16)] at this
      omega
    simp [BioOnlyPolyCmd.opcode, BioOnlyPolyCmd.arg, hne 0 (by omega), hne 1 (by omega),
      hne 2 (by omega), hne 3 (by omega), hne 4 (by omega), hne 5 (by omega),
      hne 6 (by omega), hne 7 (by omega), hne 8 (by omega)]

/-! ## 4. Shared HW Event & Constants Specification -/

/-- ML-DSA prime `q = 8380417 = 0x007fe001`, pinned in `x26` by `resident_1bio_v6_c{0..3}` and
`w6_p0`/`w6_p1`. -/
def mldsaQ32 : BitVec 32 := 0x007fe001#32

/-- ML-DSA Montgomery inverse `q⁻¹ mod 2³² = 58728449 = 0x03802001`, pinned in `x27` during
NTT/INTT execution by `resident_1bio_v6_c{0..3}` and `w6_p0`/`w6_p1`. -/
def mldsaQInv32 : BitVec 32 := 0x03802001#32

theorem mldsaQ32_eq_math : mldsaQ32.toNat = mldsaQ := by decide

theorem mldsaQInv32_mul_q : mldsaQ32 * mldsaQInv32 = 1#32 := by decide

/-- Software event bit `ev2` (`mask = 4#32`) used by `w6_p0` (`mv x28, 4`) to wake `w6_p1`
(`mv x27, 4; mv x14, x30; mv x29, 4`). -/
def bioOnlySyncEvBit : Fin 24 := ⟨2, by decide⟩

theorem bioOnlySyncEvMask_eq : eventBitMask32 bioOnlySyncEvBit = 4#32 := by decide

/-- Hardware FIFO2-empty event mask (`ev28 = 0x10000000`) awaited by `w6_p0`'s
`wait_f2_empty_restore` after echoing a command to `w6_p1` on `x18`. -/
theorem bioOnlyFifo2EmptyMask_eq :
    batch4FifoEmptyMask32 ⟨2, by decide⟩ = 0x10000000#32 := by decide

/-- Concrete canonical `Imem` initialized with `b.image`'s exact linked `.text` and `.rodata`
words (reusing landed `BioFullImemLoaded` from `Pqc.Subr.MlDsa.Templates`). -/
def mkMlDsa1BioImem (b : MlDsa1BioBinary) : Imem :=
  (({} : Imem).loadWords 0#10 (bioImageTextWords b.image)).loadWords
    (BitVec.ofNat 10 (b.image.rodataBase / 4)) b.image.rodataWords

private theorem mldsa1Bio_imem_bounds (b : MlDsa1BioBinary) :
    (bioImageTextWords b.image).length ≤ 1024 ∧
    (b.image.rodataWords = [] ∨ (bioImageTextWords b.image).length ≤ b.image.rodataBase / 4) ∧
    b.image.rodataBase / 4 + b.image.rodataWords.length ≤ 1024 := by
  have hCheck : allMlDsa1BioBinaries.all (fun x =>
      decide ((bioImageTextWords x.image).length ≤ 1024 ∧
        (x.image.rodataWords = [] ∨ (bioImageTextWords x.image).length ≤ x.image.rodataBase / 4) ∧
        x.image.rodataBase / 4 + x.image.rodataWords.length ≤ 1024)) = true := by
    decide +kernel
  have hMem : b ∈ allMlDsa1BioBinaries := by
    cases b with
    | resident c =>
      rcases fin4_cases_cmd c with rfl | rfl | rfl | rfl <;> simp [allMlDsa1BioBinaries]
    | dz c => rcases fin4_cases_cmd c with rfl | rfl | rfl | rfl <;> simp [allMlDsa1BioBinaries]
    | bioOnly r => cases r <;> simp [allMlDsa1BioBinaries]
  exact of_decide_eq_true (List.all_eq_true.mp hCheck b hMem)

/-- `mkMlDsa1BioImem b` satisfies `BioFullImemLoaded b.image` (both `.text` and `.rodata`) for
ALL 12 binaries in the ML-DSA 1-BIO family. -/
theorem mkMlDsa1BioImem_loaded (b : MlDsa1BioBinary) :
    BioFullImemLoaded b.image (mkMlDsa1BioImem b) := by
  obtain ⟨hTxtFit, hDisj, hFit⟩ := mldsa1Bio_imem_bounds b
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hno : ∀ k, k < b.image.rodataWords.length →
        BitVec.ofNat 10 i ≠ BitVec.ofNat 10 (b.image.rodataBase / 4) + BitVec.ofNat 10 k := by
      intro k hk heq
      rcases hDisj with hEmpty | hLe
      · simp [hEmpty] at hk
      · have htn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add] at htn
        rw [Nat.mod_eq_of_lt (by omega : i < 1024),
          Nat.mod_eq_of_lt (by omega : b.image.rodataBase / 4 < 1024),
          Nat.mod_eq_of_lt (by omega : k < 1024),
          Nat.mod_eq_of_lt (by omega : b.image.rodataBase / 4 + k < 1024)] at htn
        omega
    rw [mkMlDsa1BioImem, wordMem_readWord_loadWords_disjoint _ _ _ _ hno]
    have hr := wordMem_readWord_loadWords_in ({} : Imem) 0#10 (bioImageTextWords b.image)
      hTxtFit hi
    simpa [BitVec.zero_add] using hr
  · have hr := wordMem_readWord_loadWords_in
      (({} : Imem).loadWords 0#10 (bioImageTextWords b.image))
      (BitVec.ofNat 10 (b.image.rodataBase / 4)) b.image.rodataWords (by omega) hi
    have hadd : BitVec.ofNat 10 (b.image.rodataBase / 4) + BitVec.ofNat 10 i =
        BitVec.ofNat 10 (b.image.rodataBase / 4 + i) := by
      rw [← BitVec.ofNat_add]
    simpa [mkMlDsa1BioImem, hadd] using hr

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
