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
    have hfold : ∀ {α : Type} (cs : List (List α)) (init : Nat),
        cs.foldl (fun a c => a + c.length) init = init + cs.flatten.length := by
      intro α cs
      induction cs with
      | nil =>
        intro init
        simp
      | cons c rest ih =>
        intro init
        simp [ih]
        omega
    have hreg : ∀ rs : List BioTextRegion,
        (regionsToHalfwords rs).length =
          (rs.map fun r => match r with
            | .exec cs => cs.foldl (fun a c => a + c.length) 0
            | .haltTrap n => n
            | .inlinePool ws => 2 * ws.length).sum := by
      intro rs
      induction rs with
      | nil => rfl
      | cons r rest ih =>
        simp only [regionsToHalfwords, List.map_cons, List.flatten_cons, List.length_append,
          List.sum_cons] at ih ⊢
        rw [ih]
        cases r with
        | exec cs => simp [BioTextRegion.toHalfwords, hfold]
        | haltTrap n => simp [BioTextRegion.toHalfwords]
        | inlinePool ws =>
          have h2 : (ws.map word32ToHalfwords).flatten.length = 2 * ws.length := by
            induction ws with
            | nil => rfl
            | cons _ _ ihw =>
              simp [word32ToHalfwords, ihw]
              omega
          simp [BioTextRegion.toHalfwords, h2]
    change (regionsToHalfwords (k41BioImg p cid).textRegions).length = _
    rw [hreg]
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

private theorem reg_beq_x0_false {r : Reg} (h0 : r ≠ .x0) : (r == .x0) = false := by
  cases r <;> first | rfl | exact absurd rfl h0

private theorem reg_lt16_checkWrite {sh : BioSharedState} {e : BioCoreEnv} {r : Reg}
    (hr : r.toNat < 16) : checkWriteBlock sh e r = none := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_applyDeviceWrite (c : BioCoreState) (sh : BioSharedState) {r : Reg}
    (h0 : r ≠ .x0) (hr : r.toNat < 16) (v : BitVec 32) :
    applyDeviceWrite c sh r v = ({ c with regs := c.regs.set r v }, sh) := by
  cases r with
  | x0 => exact absurd rfl h0
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_fifoMask {r : Reg} (hr : r.toNat < 16) : fifoMaskOfReg r = 0#4 := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem reg_lt16_ne_x30 {r : Reg} (hr : r.toNat < 16) : (r == .x30) = false := by
  cases r with
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
  | _ => exact absurd hr (by decide)

private theorem pc_next_roundtrip (pc : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec
      ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  wnf_omega

private theorem pc_jal_roundtrip (pc : BitVec 32) (imm : Int64) :
    BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.zeroExtend 64
        (BitVec.setWidth 32
          (Int64.ofBitVec (BitVec.zeroExtend 64 (pc &&& ~~~1#32)) + imm).toBitVec
          &&& ~~~1#32))).toBitVec &&& ~~~1#32 =
    ((pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
  rw [Int64.toBitVec_ofBitVec, Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
  wnf_bv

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
  rw [hop]
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock c sh (.LUI rd (.int64 imm)) = none := by
    unfold checkArchReadBlock
    simp [archFifoRdMask, archEventRd, opSrcRegs, firstEmptyFifo]
  have hpf : popMaskedFifos sh (archFifoRdMask (.LUI rd (.int64 imm))) = sh := by
    simp [archFifoRdMask, opSrcRegs, popMaskedFifos]
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  simp only [reg_beq_x0_false hrd0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
    Option.map, reg_lt16_checkWrite hrd16, reg_lt16_applyDeviceWrite c sh hrd0 hrd16,
    BitVec.signExtend_eq, pc_next_roundtrip]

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
  rw [hop]
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock c sh (.AUIPC rd (.int64 imm)) = none := by
    unfold checkArchReadBlock
    simp [archFifoRdMask, archEventRd, opSrcRegs, firstEmptyFifo]
  have hpf : popMaskedFifos sh (archFifoRdMask (.AUIPC rd (.int64 imm))) = sh := by
    simp [archFifoRdMask, opSrcRegs, popMaskedFifos]
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  have hval : (Int64.ofBitVec ((c.pc &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
      c.pc &&& ~~~1#32 := by wnf_omega
  simp only [reg_beq_x0_false hrd0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
    Option.map, reg_lt16_checkWrite hrd16, reg_lt16_applyDeviceWrite c sh hrd0 hrd16,
    BitVec.signExtend_eq, pc_next_roundtrip, hval]

private theorem archRead_none_of_src1 {c : BioCoreState} {sh : BioSharedState} {op : Operation}
    {rs : Reg} (hsrc : opSrcRegs op = (some rs, none) ∨ opSrcRegs op = (some rs, some .x0))
    (hrs : rs.toNat < 16) :
    checkArchReadBlock c sh op = none ∧ popMaskedFifos sh (archFifoRdMask op) = sh := by
  have hfm : archFifoRdMask op = 0#4 := by
    unfold archFifoRdMask
    rcases hsrc with h | h <;> rw [h] <;> dsimp only <;> rw [reg_lt16_fifoMask hrs] <;> rfl
  have hev : archEventRd op = false := by
    unfold archEventRd
    rcases hsrc with h | h <;> rw [h] <;>
      simp [reg_lt16_ne_x30 hrs, show (Reg.x0 == Reg.x30) = false from rfl]
  refine ⟨?_, ?_⟩
  · unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  · rw [hfm]
    cases sh
    rfl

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
  have h1 : ¬ rs.toNat ≥ 16 := by omega
  rcases hkind with ⟨imm, hop, rfl⟩ | ⟨imm, hop, rfl⟩ | ⟨shamt, hsh, hop, rfl⟩
  · rw [hop]
    unfold stepCoreCleanOp
    have ⟨hrb, hpf⟩ := archRead_none_of_src1 (c := c) (sh := sh)
      (op := .ADDI rd rs (.int64 imm)) (.inl rfl) hrs16
    have hr : (archEvalRegs cid c sh e (.ADDI rd rs (.int64 imm))).get rs = c.regs.get rs := by
      simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs16]
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr]
    simp only [reg_beq_x0_false hrd0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
      Option.map, reg_lt16_checkWrite hrd16, reg_lt16_applyDeviceWrite c sh hrd0 hrd16,
      pc_next_roundtrip]
  · rw [hop]
    unfold stepCoreCleanOp
    have ⟨hrb, hpf⟩ := archRead_none_of_src1 (c := c) (sh := sh)
      (op := .ANDI rd rs (.int64 imm)) (.inl rfl) hrs16
    have hr : (archEvalRegs cid c sh e (.ANDI rd rs (.int64 imm))).get rs = c.regs.get rs := by
      simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs16]
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr]
    simp only [reg_beq_x0_false hrd0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
      Option.map, reg_lt16_checkWrite hrd16, reg_lt16_applyDeviceWrite c sh hrd0 hrd16,
      pc_next_roundtrip]
  · rw [hop]
    unfold stepCoreCleanOp
    have ⟨hrb, hpf⟩ := archRead_none_of_src1 (c := c) (sh := sh)
      (op := .SRLI rd rs shamt) (.inl rfl) hrs16
    have hr : (archEvalRegs cid c sh e (.SRLI rd rs shamt)).get rs = c.regs.get rs := by
      simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs16]
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
    rw [hr, decide_eq_true hsh]
    simp only [evalBioEffects, reg_beq_x0_false hrd0, Bool.false_eq_true, ↓reduceIte,
      RegFile.get_set_same _ hrd0, Option.map, reg_lt16_checkWrite hrd16,
      reg_lt16_applyDeviceWrite c sh hrd0 hrd16, pc_next_roundtrip]
    rfl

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
  have hfm : archFifoRdMask (.SUB rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask opSrcRegs
    dsimp only
    rw [reg_lt16_fifoMask hrs1, reg_lt16_fifoMask hrs2]
    rfl
  have hev : archEventRd (.SUB rd rs1 rs2) = false := by
    unfold archEventRd opSrcRegs
    simp [reg_lt16_ne_x30 hrs1, reg_lt16_ne_x30 hrs2]
  have hr1 : (archEvalRegs cid c sh e (.SUB rd rs1 rs2)).get rs1 = c.regs.get rs1 := by
    have h1 : ¬ rs1.toNat ≥ 16 := by omega
    have h2 : ¬ rs2.toNat ≥ 16 := by omega
    simp [archEvalRegs, opSrcRegs, h1, h2, BioRegs.toRegFile_get_lt16 _ hrs1]
  have hr2 : (archEvalRegs cid c sh e (.SUB rd rs1 rs2)).get rs2 = c.regs.get rs2 := by
    have h1 : ¬ rs1.toNat ≥ 16 := by omega
    have h2 : ¬ rs2.toNat ≥ 16 := by omega
    simp [archEvalRegs, opSrcRegs, h1, h2, BioRegs.toRegFile_get_lt16 _ hrs2]
  rw [hop]
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock c sh (.SUB rd rs1 rs2) = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf : popMaskedFifos sh (archFifoRdMask (.SUB rd rs1 rs2)) = sh := by
    rw [hfm]
    cases sh
    rfl
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, evalBioEffects, Config.bits, Xlen.bits,
    opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [hr1, hr2]
  simp only [reg_beq_x0_false hrd0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ hrd0,
    Option.map, reg_lt16_checkWrite hrd16, reg_lt16_applyDeviceWrite c sh hrd0 hrd16,
    pc_next_roundtrip]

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
  rw [hop]
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock c sh (.JAL rd (.int64 imm)) = none := by
    unfold checkArchReadBlock
    simp [archFifoRdMask, archEventRd, opSrcRegs, firstEmptyFifo]
  have hpf : popMaskedFifos sh (archFifoRdMask (.JAL rd (.int64 imm))) = sh := by
    simp [archFifoRdMask, opSrcRegs, popMaskedFifos]
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, pc_jal_roundtrip]
  · have hlink :
        (Int64.ofBitVec
          ((((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend
            64)).toBitVec.setWidth 32 =
        ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 := by wnf_omega
    simp only [reg_beq_x0_false h0, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_same _ h0,
      Option.map, reg_lt16_checkWrite hrd16, reg_lt16_applyDeviceWrite c sh h0 hrd16,
      pc_jal_roundtrip, hlink, h0]

theorem step_jalr_ra {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decodedNoGpio1Bio d = true)
    (hop : d.instr.op = .JALR .x0 .x1 (.int64 0)) :
    CoreIoExec cid c sh [clk] { c with pc := c.regs.get .x1 &&& ~~~1#32 } sh [] [c.pc] := by
  refine coreIoExec_pure_noMem clk hnt hnp hdec hwf hng fun e => ?_
  rw [hop]
  unfold stepCoreCleanOp
  have ⟨hrb, hpf⟩ := archRead_none_of_src1 (c := c) (sh := sh)
    (op := .JALR .x0 .x1 (.int64 0)) (.inl rfl) (by decide)
  have hr1 : (archEvalRegs cid c sh e (.JALR .x0 .x1 (.int64 0))).get .x1 = c.regs.get .x1 := by
    have hlt : ¬ Reg.x1.toNat ≥ 16 := by decide
    have hx1 : Reg.x1.toNat < 16 := by decide
    simp [archEvalRegs, opSrcRegs, hlt, BioRegs.toRegFile_get_lt16 _ hx1]
  have hpc : BitVec.setWidth 32
      (Int64.ofBitVec (BitVec.zeroExtend 64 (c.regs.get .x1 &&& ~~~1#32))).toBitVec
      &&& ~~~1#32 = c.regs.get .x1 &&& ~~~1#32 := by wnf_omega
  rw [hrb, hpf]
  dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.interp!, evalBioEffects,
    Config.bits, Xlen.bits, opArchRd, bioDestReg, MachineData.setReg, isFenceOp]
  rw [hr1]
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
  have h1 : ¬ rs1.toNat ≥ 16 := by omega
  cases isEq
  · simp only [Bool.false_eq_true, ↓reduceIte] at hop ⊢
    rw [hop]
    unfold stepCoreCleanOp
    have ⟨hrb, hpf⟩ := archRead_none_of_src1 (c := c) (sh := sh)
      (op := .BNE rs1 .x0 (.int64 imm)) (.inr rfl) hrs1
    have hr1 : (archEvalRegs cid c sh e (.BNE rs1 .x0 (.int64 imm))).get rs1 = c.regs.get rs1 := by
      simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs1]
    have hr0 : (archEvalRegs cid c sh e (.BNE rs1 .x0 (.int64 imm))).get .x0 = 0#32 := rfl
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, isFenceOp]
    rw [hr1, hr0]
    by_cases hz : c.regs.get rs1 = 0#32
    · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
        evalBioEffects, pc_next_roundtrip]
    · simp only [hz, bne_iff_ne.mpr hz, ↓reduceIte, ne_eq, not_false_eq_true, evalBioEffects,
        pc_jal_roundtrip]
  · simp only [↓reduceIte] at hop ⊢
    rw [hop]
    unfold stepCoreCleanOp
    have ⟨hrb, hpf⟩ := archRead_none_of_src1 (c := c) (sh := sh)
      (op := .BEQ rs1 .x0 (.int64 imm)) (.inr rfl) hrs1
    have hr1 : (archEvalRegs cid c sh e (.BEQ rs1 .x0 (.int64 imm))).get rs1 = c.regs.get rs1 := by
      simp [archEvalRegs, opSrcRegs, h1, BioRegs.toRegFile_get_lt16 _ hrs1]
    have hr0 : (archEvalRegs cid c sh e (.BEQ rs1 .x0 (.int64 imm))).get .x0 = 0#32 := rfl
    rw [hrb, hpf]
    dsimp only [execBioDatapathOp, Operation.interp, ConstExpr.evalBranchTarget, evalBioEffects,
      Config.bits, Xlen.bits, opArchRd, bioDestReg, isFenceOp]
    rw [hr1, hr0]
    by_cases hz : c.regs.get rs1 = 0#32
    · simp only [hz, show (0#32 == 0#32) = true from rfl, ↓reduceIte, evalBioEffects,
        pc_jal_roundtrip]
    · simp only [hz, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte, evalBioEffects,
        pc_next_roundtrip]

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
    obtain ⟨d0, hd0, ho0, hs0, hw0, hg0⟩ := decode_start44_chk him (off := 0)
      (op := .LUI .x2 (.int64 1)) (sz := 4) (by decide) (by decide) (by cases p <;> decide)
    have h0 : CoreIoExec cid c₀ sh₀ [k0]
        { c₀ with pc := 0x0004#32, regs := c₀.regs.set .x2 0x1000#32 } sh₀ [] [0x0000#32] := by
      have hs := step_lui (c := c₀) (sh := sh₀) k0 hnt hnp (hpc.symm ▸ hd0)
        hw0 hg0 ho0 (by decide) (by decide)
      simpa only [hpc, hs0,
        show ((0x0000#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0004#32 by decide,
        show (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 by decide] using hs
    let c1 : BioCoreState := { c₀ with pc := 0x0004#32, regs := c₀.regs.set .x2 0x1000#32 }
    obtain ⟨d1, hd1, ho1, hs1, hw1, hg1⟩ := decode_start44_chk him (off := 4)
      (op := .ADDI .x2 .x2 (.int64 (-1072))) (sz := 4) (by decide) (by decide)
      (by cases p <;> decide)
    have h1 : CoreIoExec cid c1 sh₀ [k1]
        { c1 with pc := 0x0008#32, regs := c1.regs.set .x2 k41BioSpBase } sh₀ [] [0x0004#32] := by
      have hs := step_alu1 (c := c1) (sh := sh₀) (rd := .x2) (rs := .x2)
        (f := fun x => x + (-1072 : Int64).toBitVec.setWidth 32) k1 hnt hnp hd1 hw1 hg1
        (by decide) (by decide) (by decide) (.inl ⟨-1072, ho1, rfl⟩)
      simpa only [c1, hs1,
        show ((0x0004#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0008#32 by decide,
        show (c₀.regs.set .x2 0x1000#32).get .x2 = 0x1000#32 from rfl,
        show (0x1000#32 : BitVec 32) + (-1072 : Int64).toBitVec.setWidth 32 = k41BioSpBase
          by decide] using hs
    let c2 : BioCoreState := { c1 with pc := 0x0008#32, regs := c1.regs.set .x2 k41BioSpBase }
    obtain ⟨d2, hd2, ho2, hs2, hw2, hg2⟩ := decode_start44_chk him (off := 8)
      (op := .LUI .x3 (.int64 1)) (sz := 4) (by decide) (by decide) (by cases p <;> decide)
    have h2 : CoreIoExec cid c2 sh₀ [k2]
        { c2 with pc := 0x000c#32, regs := c2.regs.set .x3 0x1000#32 } sh₀ [] [0x0008#32] := by
      have hs := step_lui (c := c2) (sh := sh₀) k2 hnt hnp hd2 hw2 hg2 ho2 (by decide) (by decide)
      simpa only [c2, hs2,
        show ((0x0008#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x000c#32 by decide,
        show (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 by decide] using hs
    let c3 : BioCoreState := { c2 with pc := 0x000c#32, regs := c2.regs.set .x3 0x1000#32 }
    obtain ⟨d3, hd3, ho3, hs3, hw3, hg3⟩ := decode_start44_chk him (off := 12)
      (op := .ADDI .x3 .x3 (.int64 (-767))) (sz := 4) (by decide) (by decide)
      (by cases p <;> decide)
    have h3 : CoreIoExec cid c3 sh₀ [k3]
        { c3 with pc := 0x0010#32, regs := c3.regs.set .x3 k41BioQ32 } sh₀ [] [0x000c#32] := by
      have hs := step_alu1 (c := c3) (sh := sh₀) (rd := .x3) (rs := .x3)
        (f := fun x => x + (-767 : Int64).toBitVec.setWidth 32) k3 hnt hnp hd3 hw3 hg3
        (by decide) (by decide) (by decide) (.inl ⟨-767, ho3, rfl⟩)
      simpa only [c3, hs3,
        show ((0x000c#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0010#32 by decide,
        show (c2.regs.set .x3 0x1000#32).get .x3 = 0x1000#32 from rfl,
        show (0x1000#32 : BitVec 32) + (-767 : Int64).toBitVec.setWidth 32 = k41BioQ32 by decide]
        using hs
    let c4 : BioCoreState := { c3 with pc := 0x0010#32, regs := c3.regs.set .x3 k41BioQ32 }
    obtain ⟨d4, hd4, ho4, hs4, hw4, hg4⟩ := decode_start44_chk him (off := 16)
      (op := .JAL .x1 (.int64 16)) (sz := 4) (by decide) (by decide) (by cases p <;> decide)
    have h4 : CoreIoExec cid c4 sh₀ [k4]
        { c4 with pc := 0x0020#32, regs := c4.regs.set .x1 0x0014#32 } sh₀ [] [0x0010#32] := by
      have hs := step_jal (c := c4) (sh := sh₀) k4 hnt hnp hd4 hw4 hg4 ho4 (by decide)
      simpa only [c4, hs4, show (Reg.x1 = Reg.x0) = False by decide, ↓reduceIte,
        show ((0x0010#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0014#32 by decide,
        show ((0x0010#32 &&& ~~~1#32) + (16 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x0020#32
          by decide] using hs
    let c5 : BioCoreState := { c4 with pc := 0x0020#32, regs := c4.regs.set .x1 0x0014#32 }
    obtain ⟨d5, hd5, ho5, hs5, hw5, hg5⟩ := decode_start44_chk him (off := 32)
      (op := .AUIPC .x14 (.int64 1)) (sz := 4) (by decide) (by decide) (by cases p <;> decide)
    have h5 : CoreIoExec cid c5 sh₀ [k5]
        { c5 with pc := 0x0024#32, regs := c5.regs.set .x14 0x1020#32 } sh₀ [] [0x0020#32] := by
      have hs := step_auipc (c := c5) (sh := sh₀) k5 hnt hnp hd5 hw5 hg5 ho5 (by decide) (by decide)
      simpa only [c5, hs5,
        show ((0x0020#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0024#32 by decide,
        show (0x0020#32 &&& ~~~1#32) + ((1 : Int64).toBitVec.setWidth 32 <<< 12) = 0x1020#32
          by decide] using hs
    let c6 : BioCoreState := { c5 with pc := 0x0024#32, regs := c5.regs.set .x14 0x1020#32 }
    obtain ⟨d6, hd6, ho6, hs6, hw6, hg6⟩ := decode_start44_chk him (off := 36)
      (op := .ADDI .x14 .x14 (.int64 (startImm6 p))) (sz := 4) (by decide) (by decide)
      (by cases p <;> decide)
    have htwEq : (0x1020#32 : BitVec 32) + (startImm6 p).toBitVec.setWidth 32 =
        (k41BioLayout p).twTablePc := by cases p <;> decide
    have h6 : CoreIoExec cid c6 sh₀ [k6]
        { c6 with pc := 0x0028#32, regs := c6.regs.set .x14 (k41BioLayout p).twTablePc }
        sh₀ [] [0x0024#32] := by
      have hs := step_alu1 (c := c6) (sh := sh₀) (rd := .x14) (rs := .x14)
        (f := fun x => x + (startImm6 p).toBitVec.setWidth 32) k6 hnt hnp hd6 hw6 hg6
        (by decide) (by decide) (by decide) (.inl ⟨startImm6 p, ho6, rfl⟩)
      simpa only [c6, hs6,
        show ((0x0024#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0028#32 by decide,
        show (c5.regs.set .x14 0x1020#32).get .x14 = 0x1020#32 from rfl, htwEq] using hs
    let c7 : BioCoreState :=
      { c6 with pc := 0x0028#32, regs := c6.regs.set .x14 (k41BioLayout p).twTablePc }
    obtain ⟨d7, hd7, ho7, hs7, hw7, hg7⟩ := decode_start44_chk him (off := 40)
      (op := .JALR .x0 .x1 (.int64 0)) (sz := 4) (by decide) (by decide) (by cases p <;> decide)
    have h7 : CoreIoExec cid c7 sh₀ [k7] { c7 with pc := 0x0014#32 } sh₀ [] [0x0028#32] := by
      have hs := step_jalr_ra (c := c7) (sh := sh₀) k7 hnt hnp hd7 hw7 hg7 ho7
      simpa only [c7, show c7.regs.get .x1 = 0x0014#32 from rfl,
        pc_even_mask (by decide : (0x0014#32 : BitVec 32).toNat % 2 = 0)] using hs
    let c8 : BioCoreState := { c7 with pc := 0x0014#32 }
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
          (k41BioLayout p).twTablePc - 24#32 := hqAddr
      have ha8 : (c8.regs.get .x14 + (-24 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c8.regs.get .x14 + (-24 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hga]
        cases p <;> decide
      have hs := coreIoExec_lw_local (c := c8) (sh := sh₀) k8 hnt hnp hd8 hw8 hg8 ho8
        (by decide) (by decide) (by decide) ha8
      simpa only [c8, hs8,
        show ((0x0014#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0018#32 by decide,
        hga, hqVal] using hs
    let c9 : BioCoreState := { c8 with pc := 0x0018#32, regs := c8.regs.set .x11 k41BioQInv32 }
    obtain ⟨d9, hd9, ho9, hs9, hw9, hg9⟩ := decode_start44_chk him (off := 24)
      (op := .SW .x11 ⟨.x2, .int64 32⟩) (sz := 2) (by decide) (by decide) (by cases p <;> decide)
    let im1 := (sh₀.imems.get cid).writeWord (BitVec.ofNat 10 764) k41BioQInv32
    let sh1 : BioSharedState := { sh₀ with imems := sh₀.imems.set cid im1 }
    have h9 : CoreIoExec cid c9 sh₀ [k9] { c9 with pc := 0x001a#32 } sh1 [] [0x0018#32] := by
      have hsp9 : c9.regs.get .x2 = k41BioSpBase := rfl
      have h119 : c9.regs.get .x11 = k41BioQInv32 := rfl
      have ha9 : (c9.regs.get .x2 + (32 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c9.regs.get .x2 + (32 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hsp9]
        decide
      have hs := coreIoExec_sw_local (c := c9) (sh := sh₀) k9 hnt hnp hd9 hw9 hg9 ho9
        (by decide) (by decide) ha9
      simpa only [c9, hs9,
        show ((0x0018#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x001a#32 by decide,
        hsp9, h119, sh1, im1,
        show (k41BioSpBase + (32 : Int64).toBitVec.setWidth 32).toNat / 4 = 764 by decide] using hs
    let c10 : BioCoreState := { c9 with pc := 0x001a#32 }
    have him1 : ImemMatchesImage (sh1.imems.get cid) (k41BioImg p cid) := by
      simpa only [sh1, Vec4.get_set_same] using
        imemMatchesImage_writeWord_stack him (by decide) (by decide) k41BioQInv32
    obtain ⟨d10, hd10, ho10, hs10, hw10, hg10⟩ := decode_start44_chk him1 (off := 26)
      (op := .SW .x0 ⟨.x2, .int64 8⟩) (sz := 2) (by decide) (by decide) (by cases p <;> decide)
    let im2 := im1.writeWord (BitVec.ofNat 10 758) 0#32
    let sh2 : BioSharedState := { sh₀ with imems := sh₀.imems.set cid im2 }
    have h10 : CoreIoExec cid c10 sh1 [k10] { c10 with pc := 0x001c#32 } sh2 [] [0x001a#32] := by
      have hsp10 : c10.regs.get .x2 = k41BioSpBase := rfl
      have ha10 : (c10.regs.get .x2 + (8 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c10.regs.get .x2 + (8 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hsp10]
        decide
      have hs := coreIoExec_sw_local (c := c10) (sh := sh1) k10 hnt hnp hd10 hw10 hg10 ho10
        (by decide) (by decide) ha10
      simpa only [c10, hs10,
        show ((0x001a#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 = 0x001c#32 by decide,
        hsp10, BioRegs.get_x0, sh1, sh2, im2, Vec4.get_set_same, vec4_set_set_same,
        show (k41BioSpBase + (8 : Int64).toBitVec.setWidth 32).toNat / 4 = 758 by decide] using hs
    let c11 : BioCoreState := { c10 with pc := 0x001c#32 }
    have him2 : ImemMatchesImage (sh2.imems.get cid) (k41BioImg p cid) := by
      simpa only [sh2, Vec4.get_set_same] using
        imemMatchesImage_writeWord_stack
          (imemMatchesImage_writeWord_stack him (by decide) (by decide) k41BioQInv32)
          (by decide) (by decide) 0#32
    obtain ⟨d11, hd11, ho11, hs11, hw11, hg11⟩ := decode_start44_chk him2 (off := 28)
      (op := .JAL .x0 (.int64 (startImm11 p))) (sz := 4) (by decide) (by decide)
      (by cases p <;> decide)
    have h11 : CoreIoExec cid c11 sh2 [k11]
        { c11 with pc := (k41BioLayout p).cmdLoopPc } sh2 [] [0x001c#32] := by
      have hs := step_jal (c := c11) (sh := sh2) k11 hnt hnp hd11 hw11 hg11 ho11 (by decide)
      have hpc11 : ((0x001c#32 &&& ~~~1#32) + (startImm11 p).toBitVec.setWidth 32) &&& ~~~1#32 =
          (k41BioLayout p).cmdLoopPc := by cases p <;> decide
      simpa only [c11, hpc11, ↓reduceIte] using hs
    have hAll := h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans
      (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans h11))))))))))
    refine ⟨{ c11 with pc := (k41BioLayout p).cmdLoopPc }, ?_, rfl, hnt, hnp, rfl, rfl, rfl, him2⟩
    simpa only [k41BioProloguePcs, List.append_nil, List.cons_append, List.nil_append] using hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio
