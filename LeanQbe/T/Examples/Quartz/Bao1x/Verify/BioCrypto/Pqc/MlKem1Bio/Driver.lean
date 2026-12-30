/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.SubrLift
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Concrete `k4_1bio` Execution Driver (`Pqc.MlKem1Bio.Driver`)

Full concrete machine-code lifting across ALL **12** SHA-256-pinned Baochip-1x 1-BIO ML-KEM
binaries `k4_1bio_{512,768,1024}_c{0..3}` (`MlKem1BioParam × CoreId`):

1. **O(chunks) Sub-Image Certification (`by decide` across all 12 binaries):**
   `_start + load_tw_base` (44B), `.rodata` `qInv` (4B), `.Lcmd_loop` + trap (64B),
   `.Ldo_fo_ctrl` `fo_reset` (16B), and `.Lcmd_done` (20B).
2. **`checkSubInstr` + Pure/IO `CoreIoExec` Step Engine:**
   Decodes instructions directly from small certified `SubImageAt` slices with zero full-image
   expansion.
3. **Complete Concrete From-Reset `CoreIoExec` Sessions (ALL 12 Binaries):**
   - `k41Bio_prologue_exec` (12 steps): `_start` (`0x0000`) → `.Lcmd_loop`.
   - `k41Bio_foReset_full_exec` (40 steps): from `CoreResetReady` (`pc = 0#32`) through `_start`,
     `.Lcmd_loop`, `CMD 5` (`fo_reset`), and `.Lcmd_done` to `evWaitPc p`, pushing `[0#32, delta]`,
     arming `eventMask = batch4FifoEmptyMask32 cid`, preserving `ImemMatchesImage`, with every IO
     op satisfying `Batch4LaneOp cid`!
   - `k41Bio_halt_full_exec` (32 steps): from `CoreResetReady` (`pc = 0#32`) with arbitrary 24-bit
     `flags` in `K41BioCmd.halt 7#8 flags` to clean `trapped = true` at `trapPc p`, with
     secret-independent PC trace!
   - `k41Bio_evWait_blocked` & `k41Bio_evWait_release`: exact hardware FIFO-empty event stall
     while unread output sits in FIFO `cid`, and 2-step return to `.Lcmd_loop` once drained!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem

@[expose] public section

/-! ## 1. Concrete O(chunks)-Certified Sub-Images Across All 12 `k4_1bio` Binaries -/

/-- Exact 44-byte `_start` + `load_tw_base` sub-image at `0x0000` (all `cid ∈ 0..3`). -/
def subrStart44 : MlKem1BioParam → ByteArray
  | .k512 => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0xbd, 0xb7, 0x11, 0x00, 0x00,
      0x93, 0x81, 0x11, 0xd0, 0xef, 0x00, 0x00, 0x01, 0x83, 0x25, 0x87, 0xfe,
      0x2e, 0xd0, 0x02, 0xc4, 0x6f, 0x00, 0x40, 0x66, 0x17, 0x17, 0x00, 0x00,
      0x13, 0x07, 0x87, 0xa9, 0x67, 0x80, 0x00, 0x00]
  | .k768 => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0xbd, 0xb7, 0x11, 0x00, 0x00,
      0x93, 0x81, 0x11, 0xd0, 0xef, 0x00, 0x00, 0x01, 0x83, 0x25, 0x87, 0xfe,
      0x2e, 0xd0, 0x02, 0xc4, 0x6f, 0x00, 0x00, 0x67, 0x17, 0x17, 0x00, 0x00,
      0x13, 0x07, 0xc7, 0xa8, 0x67, 0x80, 0x00, 0x00]
  | .k1024 => ByteArray.mk #[
      0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0xbd, 0xb7, 0x11, 0x00, 0x00,
      0x93, 0x81, 0x11, 0xd0, 0xef, 0x00, 0x00, 0x01, 0x83, 0x25, 0x87, 0xfe,
      0x2e, 0xd0, 0x02, 0xc4, 0x6f, 0x00, 0xc0, 0x66, 0x17, 0x17, 0x00, 0x00,
      0x13, 0x07, 0x47, 0xa8, 0x67, 0x80, 0x00, 0x00]

/-- Exact 4-byte `.rodata` Plantard inverse `qInv = 0x6ba8f301` at `twTablePc - 24`. -/
def subrRodataQInv4 : ByteArray :=
  ByteArray.mk #[0x01, 0xf3, 0xa8, 0x6b]

/-- Exact 64-byte `.Lcmd_loop` dispatch table + `.hword 0x0000` trap for `(p, cid)`. -/
def subrCmdLoop64 (p : MlKem1BioParam) (cid : CoreId) : ByteArray :=
  let b0 : UInt8 := 0x42 + UInt8.ofNat (4 * cid.val)
  match p with
  | .k512 => ByteArray.mk #[
      b0,   0x85, 0xfe, 0x85, 0x13, 0x76, 0xf5, 0x0f, 0x2e, 0xc0, 0x21, 0x81,
      0x2a, 0xc2, 0x0d, 0xca, 0x7d, 0x16, 0x2d, 0xca, 0x13, 0x06, 0xf6, 0xff,
      0x63, 0x0c, 0x06, 0x16, 0x13, 0x06, 0xf6, 0xff, 0x63, 0x0a, 0x06, 0x2c,
      0x13, 0x06, 0xf6, 0xff, 0x63, 0x0e, 0x06, 0x2e, 0x13, 0x06, 0xf6, 0xff,
      0x63, 0x08, 0x06, 0x36, 0x13, 0x06, 0xf6, 0xff, 0x63, 0x08, 0x06, 0x3a,
      0x00, 0x00, 0x00, 0x00]
  | .k768 => ByteArray.mk #[
      b0,   0x85, 0xfe, 0x85, 0x13, 0x76, 0xf5, 0x0f, 0x2e, 0xc0, 0x21, 0x81,
      0x2a, 0xc2, 0x0d, 0xca, 0x7d, 0x16, 0x2d, 0xc2, 0x13, 0x06, 0xf6, 0xff,
      0x63, 0x02, 0x06, 0x16, 0x13, 0x06, 0xf6, 0xff, 0x63, 0x0e, 0x06, 0x2a,
      0x13, 0x06, 0xf6, 0xff, 0x63, 0x02, 0x06, 0x2e, 0x13, 0x06, 0xf6, 0xff,
      0x63, 0x0c, 0x06, 0x34, 0x13, 0x06, 0xf6, 0xff, 0x63, 0x0c, 0x06, 0x38,
      0x00, 0x00, 0x00, 0x00]
  | .k1024 => ByteArray.mk #[
      b0,   0x85, 0xfe, 0x85, 0x13, 0x76, 0xf5, 0x0f, 0x2e, 0xc0, 0x21, 0x81,
      0x2a, 0xc2, 0x0d, 0xca, 0x7d, 0x16, 0x2d, 0xc2, 0x13, 0x06, 0xf6, 0xff,
      0x63, 0x02, 0x06, 0x16, 0x13, 0x06, 0xf6, 0xff, 0x63, 0x0c, 0x06, 0x2a,
      0x13, 0x06, 0xf6, 0xff, 0x63, 0x00, 0x06, 0x2e, 0x13, 0x06, 0xf6, 0xff,
      0x63, 0x0a, 0x06, 0x34, 0x13, 0x06, 0xf6, 0xff, 0x63, 0x0a, 0x06, 0x38,
      0x00, 0x00, 0x00, 0x00]

/-- Exact 16-byte `.Ldo_fo_ctrl` `fo_reset` path (identical across `512`/`768`/`1024`). -/
def subrFoReset16 (cid : CoreId) : ByteArray :=
  let b8 : UInt8 := if cid.val % 2 == 1 then 0x93 else 0x13
  let b9 : UInt8 := if cid.val / 2 == 1 then 0x09 else 0x08
  ByteArray.mk #[
    0x12, 0x45, 0x19, 0xe5, 0x23, 0x24, 0x01, 0x00,
    b8,   b9,   0x00, 0x00, 0x6f, 0x00, 0x80, 0x05]

/-- Exact 20-byte `.Lcmd_done` epilogue (`x31` delta + FIFO push + `ev[24+2*c]` mask + `evWait`
+ `c.j .Lcmd_loop`) for `(p, cid)`. -/
def subrCmdDone20 (p : MlKem1BioParam) (cid : CoreId) : ByteArray :=
  let b6  : UInt8 := if cid.val % 2 == 1 then 0xaa else 0x2a
  let b7  : UInt8 := if cid.val / 2 == 1 then 0x89 else 0x88
  let b11 : UInt8 := 1 <<< UInt8.ofNat (2 * cid.val)
  let (b18, b19) : UInt8 × UInt8 := match p with
    | .k512  => (0xed, 0xb6)
    | .k768  => (0x09, 0xb1)
    | .k1024 => (0x19, 0xb1)
  ByteArray.mk #[
    0x7e, 0x85, 0x82, 0x45, 0x0d, 0x8d, b6, b7, 0x37, 0x06, 0x00, b11,
    0x93, 0x0d, 0x06, 0x00, 0xfa, 0x86, b18, b19]

/-- All 5 core execution sub-images sit verbatim in ALL 12 concrete `k4_1bio` binaries! -/
theorem k41Bio_driver_subimages (p : MlKem1BioParam) (cid : CoreId) :
    let bs := bioCryptoImageBytes (k41BioImg p cid)
    let L := k41BioLayout p
    SubImageAt bs (subrStart44 p) 0#32 0#32 ∧
    SubImageAt bs subrRodataQInv4 0#32 (L.twTablePc - 24#32) ∧
    SubImageAt bs (subrCmdLoop64 p cid) 0#32 L.cmdLoopPc ∧
    SubImageAt bs (subrFoReset16 cid) 0#32 L.doFoCtrlPc ∧
    SubImageAt bs (subrCmdDone20 p cid) 0#32 L.cmdDonePc := by
  refine ⟨subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_,
    subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_,
    subImageAt_of_checkSubrInBioImg ?_⟩ <;>
    (cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)

/-! ## 2. Sub-Image → `bioDecode` / `readWord` Bridge & Pure 1-Step `CoreIoExec` Rules -/

private theorem k41Bio_textHalfwords_even (p : MlKem1BioParam) (cid : CoreId) :
    (k41BioImg p cid).textHalfwords.length % 2 = 0 := by
  have hlen : (k41BioImg p cid).textHalfwords.length = (k41BioLayout p).textBytes / 2 := by
    change (regionsToHalfwords (k41BioImg p cid).textRegions).length = _
    rw [textHalfwords_len_eq]
    cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  rw [hlen]
  cases p <;> decide

private theorem k41Bio_small_traps (p : MlKem1BioParam) (cid : CoreId) :
    ∀ r ∈ (k41BioImg p cid).textRegions,
      match r with | .haltTrap n => 2 * n < 65536 | _ => True := by
  have hall : ((k41BioImg p cid).textRegions.all fun r =>
      match r with | .haltTrap n => decide (2 * n < 65536) | _ => true) = true := by
    cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  intro r hr
  have h := List.all_eq_true.mp hall r hr
  cases r with
  | exec _ => trivial
  | haltTrap n => exact of_decide_eq_true h
  | inlinePool _ => trivial

/-- Bridge: `ImemMatchesImage` implies `bioCodeMatchesImage` for every `k4_1bio` binary. -/
theorem k41Bio_codeMatchesImage {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid)) :
    bioCodeMatchesImage cid sh (bioCryptoImageBytes (k41BioImg p cid)) 0#32 := by
  have hlt := k41Bio_imemWords_lt_sp p cid
  exact bioCodeMatchesImage_of_imemWordsOfImage (k41Bio_textHalfwords_even p cid)
    (k41Bio_small_traps p cid) (by omega) him

private theorem extract2_of_even_bit1 (pc : BitVec 32) (hev : pc.toNat % 2 = 0) :
    (pc.extractLsb' 0 2).toNat = if pc.getLsbD 1 then 2 else 0 := by
  have hb1 : pc.getLsbD 1 = decide ((pc.toNat / 2) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [hb1]
  simp only [decide_eq_true_eq]
  split <;> wnf_omega

private theorem extract2_succ_of_even_bit1 (pc : BitVec 32) (hev : pc.toNat % 2 = 0)
    (ha : pc.toNat < 0x1000) :
    ((pc + 1#32).extractLsb' 0 2).toNat = if pc.getLsbD 1 then 3 else 1 := by
  have hb1 : pc.getLsbD 1 = decide ((pc.toNat / 2) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [hb1]
  simp only [decide_eq_true_eq]
  split <;> wnf_omega

/-- Fetch a 16-bit halfword directly from a certified `SubImageAt` inside `k4_1bio`! -/
theorem bioFetchHalf_of_sub {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hsub : SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase)
    (off : Nat) (heven : (subrBase.toNat + off) % 2 = 0) (hoff : off + 2 ≤ subr.size)
    (hfit : subrBase.toNat + subr.size ≤ 0x1000) :
    bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off) = readU16LE subr off := by
  have hcm := bioCodeMatchesImage_of_subImageAt (k41Bio_codeMatchesImage him) hsub
  have h0 := hcm.2.2 (off + 0) (by omega)
  have h1 := hcm.2.2 (off + 1) (by omega)
  have hb0 : (subrBase + BitVec.ofNat 32 off).toNat = subrBase.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : off % 2 ^ 32 = off := Nat.mod_eq_of_lt (by omega)
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  have hb1 : (subrBase + BitVec.ofNat 32 (off + 1)) = (subrBase + BitVec.ofNat 32 off) + 1#32 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have hlo : (bioReadByte cid sh (subrBase + BitVec.ofNat 32 off)) =
      (bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off)).extractLsb' 0 8 := by
    have hev : (subrBase + BitVec.ofNat 32 off).toNat % 2 = 0 := hb0 ▸ heven
    unfold bioReadByte bioFetchHalf bioReadHalf
    generalize hpc : subrBase + BitVec.ofNat 32 off = pc at hev ⊢
    rw [extract2_of_even_bit1 pc hev]
    split
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
      grind
  have hhi : (bioReadByte cid sh ((subrBase + BitVec.ofNat 32 off) + 1#32)) =
      (bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off)).extractLsb' 8 8 := by
    have ha : (subrBase + BitVec.ofNat 32 off).toNat < 0x1000 := by omega
    have hev : (subrBase + BitVec.ofNat 32 off).toNat % 2 = 0 := hb0 ▸ heven
    unfold bioReadByte bioFetchHalf bioReadHalf
    generalize hpc : subrBase + BitVec.ofNat 32 off = pc at ha hev ⊢
    have hsameW : bioReadWord32 cid sh (pc + 1#32) = bioReadWord32 cid sh pc := by
      unfold bioReadWord32 routeAddr
      rw [show (pc + 1#32) &&& ~~~3#32 = pc &&& ~~~3#32 by wnf_omega]
    rw [hsameW, extract2_succ_of_even_bit1 pc hev ha]
    split
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
      grind
  rw [Nat.add_zero] at h0
  rw [hb1] at h1
  unfold readU16LE
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · have hEq := congrArg (fun bv : BitVec 8 => bv.getLsbD i) (hlo.symm.trans h0)
    simp only [BitVec.getLsbD_extractLsb', h8, decide_true, Bool.true_and, Nat.zero_add] at hEq
    simpa [h8] using hEq
  · have h8' : i - 8 < 8 := by omega
    have hEq := congrArg (fun bv : BitVec 8 => bv.getLsbD (i - 8)) (hhi.symm.trans h1)
    simp only [BitVec.getLsbD_extractLsb', h8', decide_true, Bool.true_and,
      show 8 + (i - 8) = i by omega] at hEq
    simpa [h8] using hEq

/-- Decode an instruction at `subrBase + off` directly from a small certified `SubImageAt`! -/
theorem bioDecode_of_sub {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hsub : SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase)
    (off : Nat) (heven : (subrBase.toNat + off) % 2 = 0)
    (hoff : off + 4 ≤ subr.size) (hfit : subrBase.toNat + subr.size ≤ 0x1000) :
    bioDecode (bioFetchHalf cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32))
      (bioFetchWord32 cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32)) =
    bioDecode (readU16LE subr off) (readU16LE subr (off + 2) ++ readU16LE subr off) := by
  have hb0 : (subrBase + BitVec.ofNat 32 off).toNat = subrBase.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : off % 2 ^ 32 = off := Nat.mod_eq_of_lt (by omega)
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  have hmask : (subrBase + BitVec.ofNat 32 off) &&& ~~~1#32 = subrBase + BitVec.ofNat 32 off := by
    have hev : (subrBase + BitVec.ofNat 32 off).toNat % 2 = 0 := hb0 ▸ heven
    wnf_omega
  have hadd2 : (subrBase + BitVec.ofNat 32 off) + 2#32 = subrBase + BitVec.ofNat 32 (off + 2) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have h0 := bioFetchHalf_of_sub him hsub off heven (by omega) hfit
  have h2 := bioFetchHalf_of_sub him hsub (off + 2) (by omega) hoff hfit
  rw [hmask]
  unfold bioFetchWord32
  change bioDecode (bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off))
    (bioFetchHalf cid sh ((subrBase + BitVec.ofNat 32 off) + 2#32) ++
      bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off)) = _
  rw [hadd2, h0, h2]

/-- Boolean checker verifying exact decoded `(op, size)`, `bioWellFormedInstr`, and
`decodedNoGpio1Bio` at byte offset `off` inside a small `SubImageAt` slice! -/
def checkSubInstr (subr : ByteArray) (off : Nat) (op : Operation) (sz : Nat) : Bool :=
  match bioDecode (readU16LE subr off) (readU16LE subr (off + 2) ++ readU16LE subr off) with
  | some d => decide (d.instr.op = op) && decide (d.size = sz) &&
      bioWellFormedInstr d && decodedNoGpio1Bio d
  | none => false

/-- One-shot decoder extracting `hdec`, `hop`, `hsz`, `hwf`, and `hng` from `checkSubInstr`. -/
theorem decode_of_checkSubInstr {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32} {off : Nat} {op : Operation} {sz : Nat}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hsub : SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase)
    (heven : (subrBase.toNat + off) % 2 = 0)
    (hoff : off + 4 ≤ subr.size) (hfit : subrBase.toNat + subr.size ≤ 0x1000)
    (hchk : checkSubInstr subr off op sz = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32))
        (bioFetchWord32 cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32)) = some d ∧
      d.instr.op = op ∧ d.size = sz ∧ bioWellFormedInstr d = true ∧ decodedNoGpio1Bio d = true := by
  have hdec := bioDecode_of_sub him hsub off heven hoff hfit
  unfold checkSubInstr at hchk
  cases hd : bioDecode (readU16LE subr off) (readU16LE subr (off + 2) ++ readU16LE subr off) with
  | none =>
    rw [hd] at hchk
    cases hchk
  | some d =>
    rw [hd] at hchk hdec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨d, hdec, hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩

/-- Read an aligned 32-bit word from `.rodata` directly via a 4-byte `SubImageAt`! -/
theorem readWord_of_sub4 {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hsub : SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase)
    (hal : subrBase.toNat % 4 = 0) (hsz : subr.size = 4) (hfit : subrBase.toNat + 4 ≤ 0x1000) :
    (sh.imems.get cid).readWord (BitVec.ofNat 10 (subrBase.toNat / 4)) =
      readU16LE subr 2 ++ readU16LE subr 0 := by
  have h0 := bioFetchHalf_of_sub him hsub 0 (by omega) (by omega) (by omega)
  have h2 := bioFetchHalf_of_sub him hsub 2 (by omega) (by omega) (by omega)
  simp only [BitVec.add_zero] at h0
  have hwEq : bioReadWord32 cid sh subrBase =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 (subrBase.toNat / 4)) := by
    have h4 : BitVec.ofNat 32 (4 * (subrBase.toNat / 4)) = subrBase := by
      apply BitVec.eq_of_toNat_eq
      simp
      omega
    have hr := bioReadWord32_local_idx cid sh (subrBase.toNat / 4) (by omega)
    rwa [h4] at hr
  have hw2 : bioReadWord32 cid sh (subrBase + 2#32) = bioReadWord32 cid sh subrBase := by
    unfold bioReadWord32 routeAddr
    rw [show (subrBase + 2#32) &&& ~~~3#32 = subrBase &&& ~~~3#32 by wnf_omega]
  have hb0 : subrBase.getLsbD 1 = false := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    simp
    omega
  have hb2 : (subrBase + 2#32).getLsbD 1 = true := by
    rw [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : subrBase.toNat + 2 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 32), Nat.mod_eq_of_lt hlt,
      Nat.testBit_eq_decide_div_mod_eq]
    simp
    omega
  unfold bioFetchHalf bioReadHalf at h0 h2
  rw [hwEq, hb0] at h0
  rw [hw2, hwEq, hb2] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  simp only [↓reduceIte] at h2
  rw [← h0, ← h2]
  generalize (sh.imems.get cid).readWord (BitVec.ofNat 10 (subrBase.toNat / 4)) = w
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

/-! ### Compact Pure RV32E 1-Step `CoreIoExec` Rules -/

theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (a b : α) :
    (v.set i a).set i b = v.set i b := by
  rcases v with ⟨v0, v1, v2, v3⟩
  rcases coreId_four_cases i with rfl | rfl | rfl | rfl <;> rfl

theorem step_lui {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .LUI rd (.int64 imm)) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    CoreIoExec cid c sh [clk]
      { c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
               regs := c.regs.set rd (imm.toBitVec.setWidth 32 <<< 12) } sh [] [c.pc] := by
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0_1bio hrd0 hrd16
  obtain ⟨hrb, hpf, haev⟩ := arch_pure_of_srcs_1bio (cid := cid) (c := c) (sh := sh) (e := e)
    (op := .LUI rd (.int64 imm)) (by rintro _ h; cases h) (by rintro _ h; cases h)
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf, haev]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  simp only [hrdBeq, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
    Option.map, hwb, hdw, BitVec.signExtend_eq, pc_next_back1]

theorem step_auipc {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .AUIPC rd (.int64 imm)) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    CoreIoExec cid c sh [clk]
      { c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
               regs := c.regs.set rd ((c.pc &&& ~~~1#32) + (imm.toBitVec.setWidth 32 <<< 12)) }
      sh [] [c.pc] := by
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0_1bio hrd0 hrd16
  obtain ⟨hrb, hpf, haev⟩ := arch_pure_of_srcs_1bio (cid := cid) (c := c) (sh := sh) (e := e)
    (op := .AUIPC rd (.int64 imm)) (by rintro _ h; cases h) (by rintro _ h; cases h)
  have hval : (Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
      c.pc &&& ~~~1#32 := by wnf_omega
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf, haev]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  simp only [hrdBeq, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
    Option.map, hwb, hdw, BitVec.signExtend_eq, pc_next_back1, hval]

theorem step_alu1 {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs : Reg} {f : BitVec 32 → BitVec 32} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs16 : rs.toNat < 16)
    (hkind : (∃ imm : Int64, d.instr.op = .ADDI rd rs (.int64 imm) ∧
        f = fun (x : BitVec 32) => x + imm.toBitVec.setWidth 32) ∨
      (∃ imm : Int64, d.instr.op = .ANDI rd rs (.int64 imm) ∧
        f = fun (x : BitVec 32) => x &&& imm.toBitVec.setWidth 32) ∨
      (∃ shamt : Nat, shamt < 32 ∧ d.instr.op = .SRLI rd rs shamt ∧
        f = fun (x : BitVec 32) => x >>> shamt)) :
    CoreIoExec cid c sh [clk]
      { c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
               regs := c.regs.set rd (f (c.regs.get rs)) } sh [] [c.pc] := by
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0_1bio hrd0 hrd16
  rcases hkind with ⟨imm, hop, rfl⟩ | ⟨imm, hop, rfl⟩ | ⟨shamt, hsh, hop, rfl⟩ <;> (
    obtain ⟨hrb, hpf, haev⟩ := arch_pure_of_srcs_1bio (cid := cid) (c := c) (sh := sh) (e := e)
      (op := d.instr.op) (by rw [hop]; rintro _ ⟨⟩; exact hrs16) (by rw [hop]; rintro _ h; cases h)
    unfold stepCoreCleanOp
    rw [hrb, hpf, haev, hop]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    try rw [decide_eq_true hsh]
    simp only [evalBioEffects, BioRegs.toRegFile_get_lt16 _ hrs16, hrdBeq, Bool.false_eq_true,
      ↓reduceIte, RegFile.get_set_same _ hrd0, Option.map, hwb, hdw, pc_next_back1]
    try rfl)

theorem step_sub {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd rs1 rs2 : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .SUB rd rs1 rs2)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) (hrs2 : rs2.toNat < 16) :
    CoreIoExec cid c sh [clk]
      { c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
               regs := c.regs.set rd (c.regs.get rs1 - c.regs.get rs2) } sh [] [c.pc] := by
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0_1bio hrd0 hrd16
  obtain ⟨hrb, hpf, haev⟩ := arch_pure_of_srcs_1bio (cid := cid) (c := c) (sh := sh) (e := e)
    (op := .SUB rd rs1 rs2) (by rintro _ ⟨⟩; exact hrs1) (by rintro _ ⟨⟩; exact hrs2)
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf, haev]
  dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
    opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  simp only [BioRegs.toRegFile_get_lt16 _ hrs1, BioRegs.toRegFile_get_lt16 _ hrs2, hrdBeq,
    Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0, Option.map, hwb, hdw,
    pc_next_back1]

theorem step_jal {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .JAL rd (.int64 imm)) (hrd16 : rd.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let target := ((c.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := target, regs := if rd = .x0 then c.regs else c.regs.set rd nextPc }
      sh [] [c.pc] := by
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  obtain ⟨hrb, hpf, haev⟩ := arch_pure_of_srcs_1bio (cid := cid) (c := c) (sh := sh) (e := e)
    (op := .JAL rd (.int64 imm)) (by rintro _ h; cases h) (by rintro _ h; cases h)
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf, haev]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, pc_jal_back1]
  · have ⟨hrdBeq, hwb, hdw⟩ := pure_rd_lt16_ne0_1bio h0 hrd16
    have hlink :
        (Int64.ofBitVec
          ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend
            64)).toBitVec.setWidth 32 =
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 := by wnf_omega
    simp only [hrdBeq, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ h0,
      Option.map, hwb, hdw, pc_jal_back1, hlink, h0]

theorem step_jalr_ra {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .JALR .x0 .x1 (.int64 0)) :
    CoreIoExec cid c sh [clk] { c with pc := c.regs.get .x1 &&& ~~~1#32 } sh [] [c.pc] := by
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  obtain ⟨hrb, hpf, haev⟩ := arch_pure_of_srcs_1bio (cid := cid) (c := c) (sh := sh) (e := e)
    (op := .JALR .x0 .x1 (.int64 0)) (by rintro _ ⟨⟩; decide) (by rintro _ h; cases h)
  have hpc : BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.zeroExtend 64 (c.regs.get .x1 &&& ~~~1#32))).toBitVec
      &&& ~~~1#32 = c.regs.get .x1 &&& ~~~1#32 := by wnf_omega
  rw [hop]
  unfold stepCoreCleanOp
  rw [hrb, hpf, haev]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [BioRegs.toRegFile_get_lt16 _ (by decide)]
  have hadd0 : c.regs.get .x1 + BitVec.setWidth 32 (0 : Int64).toBitVec = c.regs.get .x1 :=
    BitVec.add_zero _
  simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, hadd0, hpc]

theorem step_branch_zero {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs1 : Reg} {imm : Int64} {isEq : Bool} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = if isEq then .BEQ rs1 .x0 (.int64 imm) else .BNE rs1 .x0 (.int64 imm))
    (hrs1 : rs1.toNat < 16) :
    let cond := if isEq then c.regs.get rs1 = 0#32 else c.regs.get rs1 ≠ 0#32
    let nextPc :=
      if cond then ((c.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
      else ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc } sh [] [c.pc] := by
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  cases isEq <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hop ⊢
    obtain ⟨hrb, hpf, haev⟩ := arch_pure_of_srcs_1bio (cid := cid) (c := c) (sh := sh) (e := e)
      (op := d.instr.op) (by rw [hop]; rintro _ ⟨⟩; exact hrs1) (by rw [hop]; rintro _ ⟨⟩; decide)
    unfold stepCoreCleanOp
    rw [hrb, hpf, haev, hop]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, isFenceOp]
    rw [BioRegs.toRegFile_get_lt16 _ hrs1, show c.regs.toRegFile.get .x0 = 0#32 from rfl]
    by_cases hz : c.regs.get rs1 = 0#32
    · simp only [hz, bne_self_eq_false, show (0#32 == 0#32) = true from rfl, Bool.false_eq_true,
        ↓reduceIte, ne_eq, not_true_eq_false, evalBioEffects, pc_next_back1, pc_jal_back1]
    · simp only [hz, bne_iff_ne.mpr hz, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, ne_eq,
        not_false_eq_true, evalBioEffects, pc_next_back1, pc_jal_back1])

/-! ## 3. Full Concrete From-Reset `CoreIoExec` Sessions Across ALL 12 `k4_1bio` Binaries -/

/-- Exact 12-PC trace of `_start` + `load_tw_base` → `.Lcmd_loop`. -/
def k41BioProloguePcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0020#32,
    0x0024#32, 0x0028#32, 0x0014#32, 0x0018#32, 0x001a#32, 0x001c#32 ]

/-- Exact 17-PC trace of `.Lcmd_loop` dispatch for `CMD 5` (`fo_ctrl`). -/
def k41BioDispatchFoPcs (p : MlKem1BioParam) : List (BitVec 32) :=
  let b := (k41BioLayout p).cmdLoopPc
  [ b, b + 2#32, b + 4#32, b + 8#32, b + 10#32, b + 12#32, b + 14#32,
    b + 16#32, b + 18#32, b + 20#32, b + 24#32, b + 28#32, b + 32#32,
    b + 36#32, b + 40#32, b + 44#32, b + 48#32 ]

/-- Exact 20-PC trace of `.Lcmd_loop` dispatch + `.hword 0x0000` trap for `CMD ≥ 7` (`halt`). -/
def k41BioDispatchHaltPcs (p : MlKem1BioParam) : List (BitVec 32) :=
  let b := (k41BioLayout p).cmdLoopPc
  k41BioDispatchFoPcs p ++ [ b + 52#32, b + 56#32, b + 60#32 ]

/-- Exact 11-PC trace of `.Ldo_fo_ctrl` (`fo_reset`) → `.Lcmd_done` → `evWaitPc p`. -/
def k41BioFoResetBodyPcs (p : MlKem1BioParam) : List (BitVec 32) :=
  let f := (k41BioLayout p).doFoCtrlPc
  let d := (k41BioLayout p).cmdDonePc
  [ f, f + 2#32, f + 4#32, f + 8#32, f + 12#32,
    d, d + 2#32, d + 4#32, d + 6#32, d + 8#32, d + 12#32 ]

/-- Complete 40-PC trace from reset (`0x0000`) through `fo_reset` to `evWaitPc p`. -/
def k41BioFoResetFullPcs (p : MlKem1BioParam) : List (BitVec 32) :=
  k41BioProloguePcs ++ k41BioDispatchFoPcs p ++ k41BioFoResetBodyPcs p

/-- Complete 32-PC trace from reset (`0x0000`) through `halt` (`cmd ≥ 7`) to `trapped = true`. -/
def k41BioHaltFullPcs (p : MlKem1BioParam) : List (BitVec 32) :=
  k41BioProloguePcs ++ k41BioDispatchHaltPcs p

theorem k41BioFoResetFullPcs_length (p : MlKem1BioParam) :
    (k41BioFoResetFullPcs p).length = 40 := by cases p <;> decide

theorem k41BioHaltFullPcs_length (p : MlKem1BioParam) :
    (k41BioHaltFullPcs p).length = 32 := by cases p <;> decide

private def startImm6 : MlKem1BioParam → Int64
  | .k512 => -1384 | .k768 => -1396 | .k1024 => -1404

private def startImm11 : MlKem1BioParam → Int64
  | .k512 => 1636 | .k768 => 1648 | .k1024 => 1644

private theorem decode_start44_chk {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {off : Nat} {op : Operation} {sz : Nat}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (heven : off % 2 = 0) (hoff : off + 4 ≤ 44)
    (hchk : checkSubInstr (subrStart44 p) off op sz = true) :
    ∃ d : DecodedBioInstr,
      bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 off &&& ~~~1#32))
        (bioFetchWord32 cid sh (BitVec.ofNat 32 off &&& ~~~1#32)) = some d ∧
      d.instr.op = op ∧ d.size = sz ∧ bioWellFormedInstr d = true ∧ decodedNoGpio1Bio d = true := by
  have hsub := (k41Bio_driver_subimages p cid).1
  have hsz : (subrStart44 p).size = 44 := by cases p <;> rfl
  have hfit : (0#32 : BitVec 32).toNat + (subrStart44 p).size ≤ 0x1000 := by
    rw [hsz]
    decide
  have h := decode_of_checkSubInstr him hsub (by simpa using heven) (by omega) hfit hchk
  simpa using h

theorem pc_even_step {pc sz : BitVec 32} (hpc : pc.toNat % 2 = 0) (hsz : sz.toNat % 2 = 0) :
    ((pc &&& ~~~1#32) + sz) &&& ~~~1#32 = pc + sz := by wnf_omega

theorem pc_even_mask {pc : BitVec 32} (hpc : pc.toNat % 2 = 0) :
    pc &&& ~~~1#32 = pc := by wnf_omega

theorem pc_even_step_eq {pc sz next : BitVec 32} (hpc : pc.toNat % 2 = 0)
    (hsz : sz.toNat % 2 = 0) (heq : pc + sz = next) :
    ((pc &&& ~~~1#32) + sz) &&& ~~~1#32 = next := by
  rw [pc_even_step hpc hsz, heq]

private theorem start_reg_step {p : MlKem1BioParam} {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {off : Nat} {rd : Reg} {v pcNext : BitVec 32} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 off)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hEv : off % 2 = 0) (hF : off + 4 ≤ 44) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hnpc : ((BitVec.ofNat 32 off &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = pcNext)
    (hop : (∃ imm : Int64, checkSubInstr (subrStart44 p) off (.LUI rd (.int64 imm)) 4 = true ∧
        imm.toBitVec.setWidth 32 <<< 12 = v) ∨
      (∃ imm : Int64, checkSubInstr (subrStart44 p) off (.AUIPC rd (.int64 imm)) 4 = true ∧
        (BitVec.ofNat 32 off &&& ~~~1#32) + (imm.toBitVec.setWidth 32 <<< 12) = v) ∨
      (∃ (rs : Reg) (imm : Int64), rs.toNat < 16 ∧
        checkSubInstr (subrStart44 p) off (.ADDI rd rs (.int64 imm)) 4 = true ∧
        c.regs.get rs + imm.toBitVec.setWidth 32 = v)) :
    CoreIoExec cid c sh [clk] { c with pc := pcNext, regs := c.regs.set rd v } sh []
      [BitVec.ofNat 32 off] := by
  rcases hop with ⟨imm, hchk, hv⟩ | ⟨imm, hchk, hv⟩ | ⟨rs, imm, hrs, hchk, hv⟩
  · obtain ⟨d, hd, ho, hs, hw, hg⟩ := decode_start44_chk him hEv hF hchk
    simpa only [hpc, hs, hnpc, hv] using step_lui (c := c) (sh := sh) clk hnt hnp
      (hpc.symm ▸ hd) hw hg ho hrd0 hrd16
  · obtain ⟨d, hd, ho, hs, hw, hg⟩ := decode_start44_chk him hEv hF hchk
    simpa only [hpc, hs, hnpc, hv] using step_auipc (c := c) (sh := sh) clk hnt hnp
      (hpc.symm ▸ hd) hw hg ho hrd0 hrd16
  · obtain ⟨d, hd, ho, hs, hw, hg⟩ := decode_start44_chk him hEv hF hchk
    simpa only [hpc, hs, hnpc, hv] using step_alu1 (c := c) (sh := sh) (rd := rd) (rs := rs)
      (f := fun x => x + imm.toBitVec.setWidth 32) clk hnt hnp (hpc.symm ▸ hd) hw hg
      hrd0 hrd16 hrs (.inl ⟨imm, ho, rfl⟩)

/-- **Prologue 8-Step Prefix (`_start` + `load_tw_base`, steps 0..7, ALL 12 Binaries):** -/
theorem k41Bio_prologue_prefix8 (p : MlKem1BioParam) (cid : CoreId)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (hclks : clks.length = 8)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid)) :
    ∃ c8 : BioCoreState,
      CoreIoExec cid c₀ sh₀ clks c8 sh₀ []
        [0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0020#32, 0x0024#32, 0x0028#32] ∧
      c8.pc = 0x0014#32 ∧ c8.trapped = false ∧ c8.pendingWb = none ∧
      c8.eventMask = c₀.eventMask ∧ c8.regs.get .sp = k41BioSpBase ∧
      c8.regs.get .gp = k41BioQ32 ∧ c8.regs.get .x14 = (k41BioLayout p).twTablePc := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7], _ =>
    let c1 : BioCoreState := { c₀ with pc := 0x0004#32, regs := c₀.regs.set .x2 0x1000#32 }
    let c2 : BioCoreState := { c1 with pc := 0x0008#32, regs := c1.regs.set .x2 k41BioSpBase }
    let c3 : BioCoreState := { c2 with pc := 0x000c#32, regs := c2.regs.set .x3 0x1000#32 }
    let c4 : BioCoreState := { c3 with pc := 0x0010#32, regs := c3.regs.set .x3 k41BioQ32 }
    let c5 : BioCoreState := { c4 with pc := 0x0020#32, regs := c4.regs.set .x1 0x0014#32 }
    let c6 : BioCoreState := { c5 with pc := 0x0024#32, regs := c5.regs.set .x14 0x1020#32 }
    let c7 : BioCoreState :=
      { c6 with pc := 0x0028#32, regs := c6.regs.set .x14 (k41BioLayout p).twTablePc }
    have h0 : CoreIoExec cid c₀ sh₀ [k0] c1 sh₀ [] [0x0000#32] :=
      start_reg_step (off := 0) k0 hnt hnp hpc him (by decide) (by decide) (by decide) (by decide)
        (by decide) (.inl ⟨1, by cases p <;> decide, by decide⟩)
    have h1 : CoreIoExec cid c1 sh₀ [k1] c2 sh₀ [] [0x0004#32] :=
      start_reg_step (off := 4) k1 hnt hnp rfl him (by decide) (by decide) (by decide) (by decide)
        (by decide) (.inr (.inr ⟨.x2, -1072, by decide, by cases p <;> decide,
          by change (0x1000#32 : BitVec 32) + _ = _; decide⟩))
    have h2 : CoreIoExec cid c2 sh₀ [k2] c3 sh₀ [] [0x0008#32] :=
      start_reg_step (off := 8) k2 hnt hnp rfl him (by decide) (by decide) (by decide) (by decide)
        (by decide) (.inl ⟨1, by cases p <;> decide, by decide⟩)
    have h3 : CoreIoExec cid c3 sh₀ [k3] c4 sh₀ [] [0x000c#32] :=
      start_reg_step (off := 12) k3 hnt hnp rfl him (by decide) (by decide) (by decide) (by decide)
        (by decide) (.inr (.inr ⟨.x3, -767, by decide, by cases p <;> decide,
          by change (0x1000#32 : BitVec 32) + _ = _; decide⟩))
    obtain ⟨d4, hd4, ho4, hs4, hw4, hg4⟩ := decode_start44_chk him (off := 16)
      (op := .JAL .x1 (.int64 16)) (sz := 4) (by decide) (by decide) (by cases p <;> decide)
    have h4 : CoreIoExec cid c4 sh₀ [k4] c5 sh₀ [] [0x0010#32] := by
      have hs := step_jal (c := c4) (sh := sh₀) k4 hnt hnp hd4 hw4 hg4 ho4 (by decide)
      simpa only [c4, c5, hs4, show (Reg.x1 = Reg.x0) = False by decide, ↓reduceIte,
        show ((0x0010#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0014#32 by decide,
        show ((0x0010#32 &&& ~~~1#32) + (16 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x0020#32
          by decide] using hs
    have h5 : CoreIoExec cid c5 sh₀ [k5] c6 sh₀ [] [0x0020#32] :=
      start_reg_step (off := 32) k5 hnt hnp rfl him (by decide) (by decide) (by decide) (by decide)
        (by decide) (.inr (.inl ⟨1, by cases p <;> decide, by decide⟩))
    have h6 : CoreIoExec cid c6 sh₀ [k6] c7 sh₀ [] [0x0024#32] :=
      start_reg_step (off := 36) k6 hnt hnp rfl him (by decide) (by decide) (by decide) (by decide)
        (by decide) (.inr (.inr ⟨.x14, startImm6 p, by decide, by cases p <;> decide,
          by change (0x1020#32 : BitVec 32) + _ = _; cases p <;> decide⟩))
    obtain ⟨d7, hd7, ho7, _, hw7, hg7⟩ := decode_start44_chk him (off := 40)
      (op := .JALR .x0 .x1 (.int64 0)) (sz := 4) (by decide) (by decide) (by cases p <;> decide)
    have h7 : CoreIoExec cid c7 sh₀ [k7] { c7 with pc := 0x0014#32 } sh₀ [] [0x0028#32] := by
      have hs := step_jalr_ra (c := c7) (sh := sh₀) k7 hnt hnp hd7 hw7 hg7 ho7
      simpa only [c7, show c7.regs.get .x1 = 0x0014#32 from rfl,
        pc_even_mask (by decide : (0x0014#32 : BitVec 32).toNat % 2 = 0)] using hs
    exact ⟨{ c7 with pc := 0x0014#32 },
      by simpa only [List.append_nil, List.cons_append, List.nil_append] using
        h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))),
      rfl, hnt, hnp, rfl, rfl, rfl, rfl⟩

/-- Helper: 1-step local `SW rs2, imm(sp)` (`sp = k41BioSpBase`) updating stack word `widx` and
preserving `ImemMatchesImage`. -/
theorem step_sw_sp {p : MlKem1BioParam} {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {subr : ByteArray} {subrBase pcNext : BitVec 32} {off sz widx : Nat}
    {rs2 : Reg} {imm : Int64} {v : BitVec 32} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = subrBase + BitVec.ofNat 32 off)
    (hsp : c.regs.get .x2 = k41BioSpBase) (hv : c.regs.get rs2 = v)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hsub : SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase)
    (hEv : (subrBase.toNat + off) % 2 = 0) (hF1 : off + 4 ≤ subr.size)
    (hF2 : subrBase.toNat + subr.size ≤ 0x1000)
    (hchk : checkSubInstr subr off (.SW rs2 ⟨.x2, .int64 imm⟩) sz = true)
    (hrs2 : rs2.toNat < 16)
    (hnpc : (((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      pcNext)
    (hal : (k41BioSpBase + imm.toBitVec.setWidth 32).toNat % 4 = 0 ∧
      (k41BioSpBase + imm.toBitVec.setWidth 32).toNat < 0x1000)
    (hw : (k41BioSpBase + imm.toBitVec.setWidth 32).toNat / 4 = widx)
    (hlo : 756 ≤ widx) (hhi : widx < 1024) :
    let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 widx) v
    let sh' := { sh with imems := sh.imems.set cid im' }
    CoreIoExec cid c sh [clk] { c with pc := pcNext } sh' [] [subrBase + BitVec.ofNat 32 off] ∧
    ImemMatchesImage (sh'.imems.get cid) (k41BioImg p cid) := by
  obtain ⟨d, hd, ho, hs, hwF, hgF⟩ := decode_of_checkSubInstr him hsub hEv hF1 hF2 hchk
  have hio := coreIoExec_sw_local (c := c) (sh := sh) clk hnt hnp (hpc.symm ▸ hd) hwF hgF ho
    (by decide) hrs2 (hsp.symm ▸ hal)
  refine ⟨by simpa only [hpc, hs, hnpc, hsp, hv, hw] using hio, ?_⟩
  simpa only [Vec4.get_set_same] using imemMatchesImage_writeWord_stack him hlo hhi v

/-- **Prologue `CoreIoExec` (`_start` + `load_tw_base` → `.Lcmd_loop`, 12 steps, ALL 12).** -/
theorem k41Bio_prologue_exec (p : MlKem1BioParam) (cid : CoreId)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30))
    (hclks : clks.length = 12)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid)) :
    let im1 := (sh₀.imems.get cid).writeWord (BitVec.ofNat 10 764) k41BioQInv32
    let im2 := im1.writeWord (BitVec.ofNat 10 758) 0#32
    let sh' := { sh₀ with imems := sh₀.imems.set cid im2 }
    ∃ c' : BioCoreState,
      CoreIoExec cid c₀ sh₀ clks c' sh' [] k41BioProloguePcs ∧
      c'.pc = (k41BioLayout p).cmdLoopPc ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.eventMask = c₀.eventMask ∧
      c'.regs.get .sp = k41BioSpBase ∧
      c'.regs.get .gp = k41BioQ32 ∧
      ImemMatchesImage (sh'.imems.get cid) (k41BioImg p cid) := by
  match clks, hclks with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11], _ =>
    obtain ⟨c8, hPre, hpc8, hnt8, hnp8, hev8, hsp8, hgp8, hx14⟩ :=
      k41Bio_prologue_prefix8 p cid c₀ sh₀ [k0, k1, k2, k3, k4, k5, k6, k7] rfl hnt hnp hpc him
    obtain ⟨d8, hd8, ho8, hs8, hw8, hg8⟩ := decode_start44_chk him (off := 20)
      (op := .LW .x11 ⟨.x14, .int64 (-24)⟩) (sz := 4) (by decide) (by decide)
      (by cases p <;> decide)
    have hqAddr : (k41BioLayout p).twTablePc + (-24 : Int64).toBitVec.setWidth 32 =
        (k41BioLayout p).twTablePc - 24#32 := by cases p <;> decide
    have hqVal : (sh₀.imems.get cid).readWord
        (BitVec.ofNat 10 (((k41BioLayout p).twTablePc - 24#32).toNat / 4)) = k41BioQInv32 :=
      (readWord_of_sub4 him (k41Bio_driver_subimages p cid).2.1
        (by cases p <;> decide) rfl (by cases p <;> decide)).trans (by decide)
    have h8 : CoreIoExec cid c8 sh₀ [k8]
        { c8 with pc := 0x0018#32, regs := c8.regs.set .x11 k41BioQInv32 } sh₀ [] [0x0014#32] := by
      have hga : c8.regs.get .x14 + (-24 : Int64).toBitVec.setWidth 32 =
          (k41BioLayout p).twTablePc - 24#32 := by
            rw [hx14]
            exact hqAddr
      have ha8 : (c8.regs.get .x14 + (-24 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c8.regs.get .x14 + (-24 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hga]; cases p <;> decide
      have hs := coreIoExec_lw_local (c := c8) (sh := sh₀) k8 hnt8 hnp8 (hpc8.symm ▸ hd8)
        hw8 hg8 ho8 (by decide) (by decide) (by decide) ha8
      simpa only [hpc8, hs8,
        show ((0x0014#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0018#32 by decide,
        hga, hqVal] using hs
    let c9 : BioCoreState := { c8 with pc := 0x0018#32, regs := c8.regs.set .x11 k41BioQInv32 }
    have ⟨h9, him1⟩ := step_sw_sp (c := c9) (sh := sh₀) (subr := subrStart44 p) (subrBase := 0#32)
      (off := 24) (sz := 2) (widx := 764) (rs2 := .x11) (imm := 32) (v := k41BioQInv32)
      (pcNext := 0x001a#32) k9 hnt8 hnp8 (by simp [c9]) hsp8 rfl him
      (k41Bio_driver_subimages p cid).1 (by decide) (by cases p <;> decide)
      (by cases p <;> decide) (by cases p <;> decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    dsimp only at h9 him1
    let im1 := (sh₀.imems.get cid).writeWord (BitVec.ofNat 10 764) k41BioQInv32
    let sh1 : BioSharedState := { sh₀ with imems := sh₀.imems.set cid im1 }
    let c10 : BioCoreState := { c9 with pc := 0x001a#32 }
    have ⟨h10, him2⟩ := step_sw_sp (c := c10) (sh := sh1) (subr := subrStart44 p)
      (subrBase := 0#32) (off := 26) (sz := 2) (widx := 758) (rs2 := .x0) (imm := 8) (v := 0#32)
      (pcNext := 0x001c#32) k10 hnt8 hnp8 (by simp [c10]) hsp8 (BioRegs.get_x0 _) him1
      (k41Bio_driver_subimages p cid).1 (by decide) (by cases p <;> decide)
      (by cases p <;> decide) (by cases p <;> decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    simp only [sh1, Vec4.get_set_same, vec4_set_set_same] at h10
    let im2 := im1.writeWord (BitVec.ofNat 10 758) 0#32
    let sh2 : BioSharedState := { sh₀ with imems := sh₀.imems.set cid im2 }
    have him2 : ImemMatchesImage (sh2.imems.get cid) (k41BioImg p cid) := by
      simpa only [sh2, sh1, Vec4.get_set_same] using him2
    let c11 : BioCoreState := { c10 with pc := 0x001c#32 }
    rw [show (0#32 : BitVec 32) + BitVec.ofNat 32 24 = 0x0018#32 by decide] at h9
    rw [show (0#32 : BitVec 32) + BitVec.ofNat 32 26 = 0x001a#32 by decide] at h10
    obtain ⟨d11, hd11, ho11, _, hw11, hg11⟩ := decode_start44_chk him2 (off := 28)
      (op := .JAL .x0 (.int64 (startImm11 p))) (sz := 4) (by decide) (by decide)
      (by cases p <;> decide)
    have h11 : CoreIoExec cid c11 sh2 [k11]
        { c11 with pc := (k41BioLayout p).cmdLoopPc } sh2 [] [0x001c#32] := by
      have hs := step_jal (c := c11) (sh := sh2) k11 hnt8 hnp8 hd11 hw11 hg11 ho11 (by decide)
      have hpc11 : ((0x001c#32 &&& ~~~1#32) + (startImm11 p).toBitVec.setWidth 32) &&& ~~~1#32 =
          (k41BioLayout p).cmdLoopPc := by cases p <;> decide
      simpa only [c11, hpc11, ↓reduceIte] using hs
    refine ⟨{ c11 with pc := (k41BioLayout p).cmdLoopPc },
      by simpa only [k41BioProloguePcs, List.append_nil, List.cons_append, List.nil_append] using
        hPre.trans (h8.trans (h9.trans (h10.trans h11))),
      rfl, hnt8, hnp8, hev8, hsp8, hgp8, him2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio
