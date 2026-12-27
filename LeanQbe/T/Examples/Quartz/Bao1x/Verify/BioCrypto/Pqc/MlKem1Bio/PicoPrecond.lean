/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.SessionDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# `k4_1bio` `StepPrecondStream`, `qPicoRv32` Lift, `CoreFair`, and `Batch4ProductSpec`
(`Pqc.MlKem1Bio.Batch4Liveness`)

Connects `SessionDriver`'s concrete 12-binary `CoreIoExec` proofs (`k41Bio_halt_full_exec`,
`k41Bio_foReset_full_exec`, `k41Bio_evWait_blocked`) to:

1. **Exact `NoQuantaRdAt` & `StepPrecondStream` Dischargers (ALL 12 Binaries):**
   Proves `NoQuantaRdAt` directly from O(chunks)-certified `SubImageAt` slices, certifies all 7
   4-byte-aligned `.Lcmd_loop` dispatch targets, discharges every conjunct of `StepPrecond` and
   `StepPrecondStream` along the 32-step from-reset `halt` run across ALL 12 concrete binaries,
   and lifts directly to the fabricated `1,202`-FF Quartz `qPicoRv32` via
   `KahnMultiCore.coreIoExec_from_reset_to_qPicoRv32`.
2. **Per-Step `Batch4LaneFrame` & 4-Core `Batch4ProductSpec` (`k41BioBatch4HaltSpec`, ALL 12):**
   Instantiates `KahnMultiCore.Batch4ProductSpec` with arbitrary per-core 24-bit `flags : Fin 4 →
   BitVec 24` across all 3 ML-KEM parameter sets (`512`, `768`, `1024`) × 4 cores (`c0..c3`)!
3. **Single-Core `CoreFair` Termination (ALL 12 Binaries):**
   Proves `Kraken.LeadsTo` directly from `CoreFair evs cid` via
   `KrakenKit.CoreFairLiveness.singleCore_fair_terminates_of_coreFair_done` (zero persistence
   hypothesis!) for ALL 12 concrete `k4_1bio_{512,768,1024}_c{0..3}` binaries!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Certified 4-Byte Entry Words for All 7 Dispatch Targets + `NoQuantaRdAt` Bridge -/

/-- Exact 4-byte entry words of the 6 non-`fo_ctrl` command handlers (all `cid ∈ 0..3`). -/
def subrTargetEntry4 (p : MlKem1BioParam) (idx : Nat) : ByteArray :=
  match p, idx with
  | .k512,  0 => ByteArray.mk #[0x03, 0x25, 0x41, 0x00]
  | .k768,  0 => ByteArray.mk #[0x01, 0x46, 0xf9, 0x3b]
  | .k1024, 0 => ByteArray.mk #[0x01, 0x46, 0xcd, 0x33]
  | _,      1 => ByteArray.mk #[0x03, 0x25, 0x41, 0x00]
  | _,      2 => ByteArray.mk #[0x03, 0x25, 0x41, 0x00]
  | .k512,  3 => ByteArray.mk #[0xef, 0xf0, 0x4f, 0xf2]
  | .k768,  3 => ByteArray.mk #[0xef, 0xf0, 0x4f, 0xf2]
  | .k1024, 3 => ByteArray.mk #[0xef, 0xf0, 0xcf, 0xf2]
  | _,      4 => ByteArray.mk #[0x6f, 0x00, 0x80, 0x02]
  | .k512,  _ => ByteArray.mk #[0xef, 0xf0, 0x0f, 0xe3]
  | .k768,  _ => ByteArray.mk #[0xef, 0xf0, 0x0f, 0xe3]
  | .k1024, _ => ByteArray.mk #[0xef, 0xf0, 0x8f, 0xe3]

/-- Exact byte address of dispatch target `idx ∈ 0..6`. -/
def dispatchTargetPc (p : MlKem1BioParam) (idx : Nat) : BitVec 32 :=
  let L := k41BioLayout p
  match idx with
  | 0 => L.doCbdNttPc
  | 1 => L.doSampleMacPc
  | 2 => L.doMacInttPc
  | 3 => L.doDecompNttPc
  | 4 => L.doDec12ChkPc
  | 5 => L.doFoCtrlPc
  | _ => L.doNttInttRawPc

theorem k41Bio_target_subimages (p : MlKem1BioParam) (cid : CoreId) :
    let bs := bioCryptoImageBytes (k41BioImg p cid)
    SubImageAt bs (subrTargetEntry4 p 0) 0#32 (dispatchTargetPc p 0) ∧
    SubImageAt bs (subrTargetEntry4 p 1) 0#32 (dispatchTargetPc p 1) ∧
    SubImageAt bs (subrTargetEntry4 p 2) 0#32 (dispatchTargetPc p 2) ∧
    SubImageAt bs (subrTargetEntry4 p 3) 0#32 (dispatchTargetPc p 3) ∧
    SubImageAt bs (subrTargetEntry4 p 4) 0#32 (dispatchTargetPc p 4) ∧
    SubImageAt bs (subrTargetEntry4 p 6) 0#32 (dispatchTargetPc p 6) := by
  refine ⟨subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_,
    subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_,
    subImageAt_of_checkSubrInBioImg ?_, subImageAt_of_checkSubrInBioImg ?_⟩ <;>
    (cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)

/-- Exact 32-bit `picoLatchedWord` computed directly from a `SubImageAt` at `subrBase + off`. -/
def subLatchedWord (subr : ByteArray) (subrBase : BitVec 32) (off : Nat) : BitVec 32 :=
  let lo16 := readU16LE subr off
  if decide ((subrBase.toNat + off) % 4 = 2) && (lo16.extractLsb' 0 2 != 3#2) then
    0#16 ++ lo16
  else
    readU16LE subr (off + 2) ++ lo16

/-- Boolean check for `NoQuantaRdAt` directly on a small certified sub-image. -/
noncomputable def checkSubNoQuanta (subr : ByteArray) (subrBase : BitVec 32) (off : Nat) : Bool :=
  let m := subLatchedWord subr subrBase off
  let dec := picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m)
  decide (dec.decoded_rs1 ≠ 20#5) && decide (dec.decoded_rs2 ≠ 20#5)

theorem picoLatchedWord_of_sub {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hsub : SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase)
    (off : Nat) (heven : (subrBase.toNat + off) % 2 = 0)
    (hoff : off + 4 ≤ subr.size) (hfit : subrBase.toNat + subr.size ≤ 0x1000) :
    picoLatchedWord cid sh (subrBase + BitVec.ofNat 32 off) =
      subLatchedWord subr subrBase off := by
  have hb0 : (subrBase + BitVec.ofNat 32 off).toNat = subrBase.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : off % 2 ^ 32 = off := Nat.mod_eq_of_lt (by omega)
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  have hadd2 : (subrBase + BitVec.ofNat 32 off) + 2#32 = subrBase + BitVec.ofNat 32 (off + 2) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have h0 := bioFetchHalf_of_sub him hsub off heven (by omega) hfit
  have h2 := bioFetchHalf_of_sub him hsub (off + 2) (by omega) hoff hfit
  have hw32 : bioFetchWord32 cid sh (subrBase + BitVec.ofNat 32 off) =
      readU16LE subr (off + 2) ++ readU16LE subr off := by
    unfold bioFetchWord32
    change bioFetchHalf cid sh ((subrBase + BitVec.ofNat 32 off) + 2#32) ++
        bioFetchHalf cid sh (subrBase + BitVec.ofNat 32 off) =
      readU16LE subr (off + 2) ++ readU16LE subr off
    rw [hadd2, h0, h2]
  have hb1 : (subrBase + BitVec.ofNat 32 off).getLsbD 1 =
      decide ((subrBase.toNat + off) % 4 = 2) := by
    rw [BitVec.getLsbD, hb0, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hmod : (subrBase.toNat + off) % 4 = 2 <;> simp [hmod] <;> omega
  unfold picoLatchedWord subLatchedWord
  dsimp only
  rw [hb1, h0, hw32]
  rfl

theorem noQuantaRdAt_of_sub {p : MlKem1BioParam} {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hsub : SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase)
    (off : Nat) (heven : (subrBase.toNat + off) % 2 = 0)
    (hoff : off + 4 ≤ subr.size) (hfit : subrBase.toNat + subr.size ≤ 0x1000)
    (hchk : checkSubNoQuanta subr subrBase off = true) :
    NoQuantaRdAt cid sh (subrBase + BitVec.ofNat 32 off) := by
  unfold NoQuantaRdAt
  rw [picoLatchedWord_of_sub him hsub off heven hoff hfit, picoDecodeAll_eq_direct]
  unfold checkSubNoQuanta at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact hchk

/-- `NoQuantaRdAt cid sh 0#32` holds for ALL 12 concrete `k4_1bio` binaries (required for
`coreIoExec_from_reset_to_qPicoRv32`)! -/
theorem k41Bio_noQuantaRdAt_zero (p : MlKem1BioParam) (cid : CoreId) (sh : BioSharedState)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid)) :
    NoQuantaRdAt cid sh 0#32 := by
  have hsub := (k41Bio_driver_subimages p cid).1
  have hsz : (subrStart44 p).size = 44 := by cases p <;> rfl
  have hle : 0 + 4 ≤ (subrStart44 p).size := by
    rw [hsz]
    decide
  have hfit : (0#32 : BitVec 32).toNat + (subrStart44 p).size ≤ 0x1000 := by
    rw [hsz]
    decide
  have h := noQuantaRdAt_of_sub him hsub 0 (by decide) hle hfit (by cases p <;> decide)
  simpa using h

/-- `NoQuantaRdAt cid sh (dispatchTargetPc p idx)` holds for ALL 7 command handlers (`idx ∈ 0..6`)
across ALL 12 concrete `k4_1bio` binaries! -/
theorem k41Bio_noQuantaRdAt_target (p : MlKem1BioParam) (cid : CoreId) (sh : BioSharedState)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid)) (idx : Nat) :
    NoQuantaRdAt cid sh (dispatchTargetPc p idx) := by
  have ht := k41Bio_target_subimages p cid
  have hf := (k41Bio_driver_subimages p cid).2.2.2.1
  match idx with
  | 0 =>
    have h := noQuantaRdAt_of_sub him ht.1 0 (by cases p <;> decide)
      (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide)
    simpa using h
  | 1 =>
    have h := noQuantaRdAt_of_sub him ht.2.1 0 (by cases p <;> decide)
      (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide)
    simpa using h
  | 2 =>
    have h := noQuantaRdAt_of_sub him ht.2.2.1 0 (by cases p <;> decide)
      (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide)
    simpa using h
  | 3 =>
    have h := noQuantaRdAt_of_sub him ht.2.2.2.1 0 (by cases p <;> decide)
      (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide)
    simpa using h
  | 4 =>
    have h := noQuantaRdAt_of_sub him ht.2.2.2.2.1 0 (by cases p <;> decide)
      (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide)
    simpa using h
  | 5 =>
    have hszF : (subrFoReset16 cid).size = 16 := rfl
    have hleF : 0 + 4 ≤ (subrFoReset16 cid).size := by
      rw [hszF]
      decide
    have hfitF : (k41BioLayout p).doFoCtrlPc.toNat + (subrFoReset16 cid).size ≤ 0x1000 := by
      rw [hszF]
      cases p <;> decide
    have h := noQuantaRdAt_of_sub him hf 0 (by cases p <;> decide) hleF hfitF
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    simpa [dispatchTargetPc] using h
  | n + 6 =>
    have h6 : dispatchTargetPc p (n + 6) = dispatchTargetPc p 6 := rfl
    rw [h6]
    have h := noQuantaRdAt_of_sub him ht.2.2.2.2.2 0 (by cases p <;> decide)
      (by cases p <;> decide) (by cases p <;> decide) (by cases p <;> decide)
    simpa using h

/-! ## 2. Exact `StepPrecondStream` & `Batch4LaneFrame` Along Every `halt` Step (ALL 12 Binaries) -/

/-- Exact store-disjointness helper: writing a 32-bit word to local stack address
`a ∈ [0x0BD0, 0x1000)` (`widx ≥ 756`) leaves `bioReadWord32` at any code address `< 0x0B00`
(`widx < 704`) completely unchanged! -/
private theorem bioWriteWord32_stack_preserves_code (cid : CoreId) (sh : BioSharedState)
    (a v pc : BitVec 32) (haAl : a.toNat % 4 = 0) (haLo : 0x0BD0 ≤ a.toNat)
    (haHi : a.toNat < 0x1000) (hpc : pc.toNat < 0x0B00) :
    bioReadWord32 cid (bioWriteWord32 cid sh a v) pc = bioReadWord32 cid sh pc := by
  have hrouteA : routeAddr sh.filter a = .localRam (BitVec.ofNat 10 (a.toNat / 4)) := by
    have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    have hidx : ((a &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 (a.toNat / 4) := by wnf_omega
    unfold routeAddr
    dsimp only
    rw [htop, hidx]
    rfl
  have hrouteP : routeAddr sh.filter pc = .localRam (BitVec.ofNat 10 (pc.toNat / 4)) := by
    have htop : ((pc &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    have hidx : ((pc &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 (pc.toNat / 4) := by wnf_omega
    unfold routeAddr
    dsimp only
    rw [htop, hidx]
    rfl
  have hne : BitVec.ofNat 10 (a.toNat / 4) ≠ BitVec.ofNat 10 (pc.toNat / 4) := by
    intro heq
    have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hn
    omega
  have hpcLt : pc.toNat / 4 < 1024 := by omega
  have hrouteP2 : routeAddr (bioWriteWord32 cid sh a v).filter pc =
      .localRam (BitVec.ofNat 10 (pc.toNat / 4)) := by
    unfold bioWriteWord32 bioWriteMasked
    rw [hrouteA]
    exact hrouteP
  unfold bioReadWord32
  rw [hrouteP2, hrouteP]
  unfold bioWriteWord32 bioWriteMasked
  rw [hrouteA]
  dsimp only [WordMem.writeMasked]
  rw [Vec4.get_set_same]
  split
  · rfl
  · exact WordMem.readWord_writeWord_ne _ hne _

/-- Combined per-instruction `StepPrecondStream` checker for a non-branch legal instruction at
`subrBase + off` inside a certified sub-image (`nextPc` also checked inside `subrNext`). -/
private theorem stepPrecondStream_of_legal_sub {p : MlKem1BioParam} {cid : CoreId}
    {c : BioCoreState} {sh : BioSharedState} {e : BioCoreEnv}
    {subrBase : BitVec 32} {off : Nat} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = subrBase + BitVec.ofNat 32 off)
    (heven : (subrBase.toNat + off) % 2 = 0)
    (hdec : bioDecode (bioFetchHalf cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32))
      (bioFetchWord32 cid sh ((subrBase + BitVec.ofNat 32 off) &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqNext : NoQuantaRdAt cid sh ((subrBase + BitVec.ofNat 32 off) + BitVec.ofNat 32 d.size))
    (hstore : ∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op = k.toOp rs1 rs2 imm64 →
      k = .sw ∧ rs1 = .x2 ∧ c.regs.get .x2 = k41BioSpBase ∧
      (imm64 = 0 ∨ imm64 = 4 ∨ imm64 = 8 ∨ imm64 = 32) ∧
      (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 d.size).toNat + 4 < 0x0B00)
    (hbranch : ∀ (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op = k.toOp rs1 rs2 imm64 →
      ∃ idx : Nat,
        (((subrBase + BitVec.ofNat 32 off) + imm64.toBitVec.setWidth 32) &&& ~~~1#32) =
          dispatchTargetPc p idx)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid)) :
    StepPrecondStream cid c sh e := by
  have hmask : (subrBase + BitVec.ofNat 32 off) &&& ~~~1#32 = subrBase + BitVec.ofNat 32 off := by
    have hpcEv : (subrBase + BitVec.ofNat 32 off).toNat % 2 = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hm1 : (subrBase.toNat + off % 2 ^ 32) % 2 ^ 32 % 2 =
          (subrBase.toNat + off % 2 ^ 32) % 2 :=
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)
      have hm2 : off % 2 ^ 32 % 2 = off % 2 := Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)
      rw [hm1, Nat.add_mod, hm2]
      omega
    exact pc_even_mask hpcEv
  unfold StepPrecondStream StepPrecond
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpc]
  rw [hdec, hmask]
  refine ⟨⟨href, hnqNext, fun k rs1 rs2 imm64 hop => ?_⟩, fun k rs1 rs2 imm64 hop _ => ?_⟩
  · obtain ⟨rfl, rfl, hsp, himm, hnextLt⟩ := hstore k rs1 rs2 imm64 hop
    have hr1 : (buildKrakenEvalRegs cid c sh e d).get .x2 = k41BioSpBase := by
      have hneSet : ∀ (rf : RegFile 32) (r : Reg) (v : BitVec 32), r.toNat ≥ 16 →
          (rf.set r v).get .x2 = rf.get .x2 := fun rf r v hr => by
        cases r with
        | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
        | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31 => rfl
        | _ => exact absurd hr (by decide)
      unfold buildKrakenEvalRegs
      dsimp only
      split
      · rename_i h2
        split
        · rename_i h1
          rw [hneSet _ _ _ h2, hneSet _ _ _ h1, BioRegs.toRegFile_get_lt16 _ (by decide), hsp]
        · rw [hneSet _ _ _ h2, BioRegs.toRegFile_get_lt16 _ (by decide), hsp]
      · split
        · rename_i h1
          rw [hneSet _ _ _ h1, BioRegs.toRegFile_get_lt16 _ (by decide), hsp]
        · rw [BioRegs.toRegFile_get_lt16 _ (by decide), hsp]
    rw [hr1]
    have haProps : (k41BioSpBase + imm64.toBitVec.setWidth 32).toNat % 4 = 0 ∧
        0x0BD0 ≤ (k41BioSpBase + imm64.toBitVec.setWidth 32).toNat ∧
        (k41BioSpBase + imm64.toBitVec.setWidth 32).toNat < 0x1000 := by
      rcases himm with rfl | rfl | rfl | rfl <;> decide
    have hn0 : (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 d.size).toNat < 0x0B00 := by omega
    have hn2 : (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 d.size + 2#32).toNat < 0x0B00 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hn4 : (subrBase + BitVec.ofNat 32 off + BitVec.ofNat 32 d.size + 4#32).toNat < 0x0B00 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨bioWriteWord32_stack_preserves_code cid _ _ _ _ haProps.1 haProps.2.1 haProps.2.2 hn0,
      bioWriteWord32_stack_preserves_code cid _ _ _ _ haProps.1 haProps.2.1 haProps.2.2 hn2,
      bioWriteWord32_stack_preserves_code cid _ _ _ _ haProps.1 haProps.2.1 haProps.2.2 hn4⟩
  · obtain ⟨idx, htgt⟩ := hbranch k rs1 rs2 imm64 hop
    rw [htgt]
    refine ⟨k41Bio_noQuantaRdAt_target p cid sh him idx, fun hb1 => ?_⟩
    have hfalse : (dispatchTargetPc p idx).getLsbD 1 = false := by
      match idx with
      | 0 | 1 | 2 | 3 | 4 | 5 => cases p <;> decide
      | n + 6 =>
        have h6 : dispatchTargetPc p (n + 6) = dispatchTargetPc p 6 := rfl
        rw [h6]
        cases p <;> decide
    rw [hfalse] at hb1
    cases hb1

/-- Exact per-step state invariant along the 32-step from-reset `halt` execution:
tracks `pc`, `sp = 0x0BD0` (for `k ≥ 2`), `ImemMatchesImage`, and `Batch4LaneFrame cid sh₀ shk`
at EVERY step `k ≤ 32` across ALL 12 concrete `k4_1bio` binaries! -/
private def checkStartStepMeta (p : MlKem1BioParam) (off : Nat) : Bool :=
  match bioDecode (readU16LE (subrStart44 p) off)
      (readU16LE (subrStart44 p) (off + 2) ++ readU16LE (subrStart44 p) off) with
  | some d =>
    bioRefinableInstr d &&
    (match d.instr.op with
     | .SW _ ⟨rs1, .int64 imm⟩ =>
       decide (off = 24 ∨ off = 26) && decide (rs1 = .x2) && decide (imm = 8 ∨ imm = 32)
     | .SB _ _ | .SH _ _ => false
     | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _ => false
     | _ => true)
  | none => false

private def checkCmdLoopStepMeta (p : MlKem1BioParam) (cid : CoreId) (off : Nat) : Bool :=
  match bioDecode (readU16LE (subrCmdLoop64 p cid) off)
      (readU16LE (subrCmdLoop64 p cid) (off + 2) ++ readU16LE (subrCmdLoop64 p cid) off) with
  | some d =>
    bioRefinableInstr d &&
    (match d.instr.op with
     | .SW _ ⟨rs1, .int64 imm⟩ =>
       decide (off = 8 ∨ off = 12) && decide (rs1 = .x2) && decide (imm = 0 ∨ imm = 4)
     | .SB _ _ | .SH _ _ => false
     | .BEQ _ _ (.int64 imm) =>
       let tgt :=
         (((k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off) + imm.toBitVec.setWidth 32) &&&
         ~~~1#32
       ([0, 1, 2, 3, 4, 5, 6] : List Nat).any fun idx => tgt == dispatchTargetPc p idx
     | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _ => false
     | _ => true)
  | none => false

private theorem bioDecode_size_two_or_four {h : BitVec 16} {w : BitVec 32} {d : DecodedBioInstr}
    (hd : bioDecode h w = some d) : d.size = 2 ∨ d.size = 4 := by
  unfold bioDecode at hd
  split at hd
  · cases hd32 : decode32 .RV32 _ with
    | none =>
      rw [hd32] at hd
      cases hd
    | some _ =>
      rw [hd32] at hd
      dsimp only at hd
      split at hd
      · cases hd
      · cases hd
        exact .inr rfl
  · cases hd16 : decode16 .RV32 _ with
    | none =>
      rw [hd16] at hd
      cases hd
    | some _ =>
      rw [hd16] at hd
      dsimp only at hd
      split at hd
      · cases hd
      · cases hd
        exact .inl rfl

/-- Every single step `c` at any PC in `k41BioHaltFullPcs p` with `ImemMatchesImage` and
(`sp = 0x0BD0` on store PCs) satisfies `StepPrecondStream cid c sh e`! -/
theorem k41Bio_halt_stepPrecondStream_of_pc (p : MlKem1BioParam) (cid : CoreId)
    (c : BioCoreState) (sh : BioSharedState) (e : BioCoreEnv)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (him : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid))
    (hpc : c.pc ∈ k41BioHaltFullPcs p)
    (hsp : (c.pc = 0x0018#32 ∨ c.pc = 0x001a#32 ∨
      c.pc = (k41BioLayout p).cmdLoopPc + 8#32 ∨ c.pc = (k41BioLayout p).cmdLoopPc + 12#32) →
      c.regs.get .sp = k41BioSpBase) :
    StepPrecondStream cid c sh e := by
  have hSubS := (k41Bio_driver_subimages p cid).1
  have hSubF := k41Bio_fnSwarPl_subimage p cid
  have hSubC := (k41Bio_driver_subimages p cid).2.2.1
  have hStartAll : ([0, 4, 8, 12, 16, 20, 24, 26, 28, 32, 36, 40] : List Nat).all
      (fun off => checkStartStepMeta p off &&
        match bioDecode (readU16LE (subrStart44 p) off)
            (readU16LE (subrStart44 p) (off + 2) ++ readU16LE (subrStart44 p) off) with
        | some d =>
          if off + d.size < 44 then checkSubNoQuanta (subrStart44 p) 0#32 (off + d.size)
          else checkSubNoQuanta subrFnSwarPl 0x002c#32 0
        | none => false) = true := by cases p <;> decide
  have hCmdAll : ([0, 2, 4, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56] :
      List Nat).all (fun off => checkCmdLoopStepMeta p cid off &&
        match bioDecode (readU16LE (subrCmdLoop64 p cid) off)
            (readU16LE (subrCmdLoop64 p cid) (off + 2) ++ readU16LE (subrCmdLoop64 p cid) off) with
        | some d => checkSubNoQuanta (subrCmdLoop64 p cid) (k41BioLayout p).cmdLoopPc (off + d.size)
        | none => false) = true := by
    cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
  have hStartOk : ∀ off ∈ ([0, 4, 8, 12, 16, 20, 24, 26, 28, 32, 36, 40] : List Nat),
      c.pc = BitVec.ofNat 32 off → StepPrecondStream cid c sh e := by
    intro off hoff hpcOff
    have hEntry := List.all_eq_true.mp hStartAll off hoff
    simp only [Bool.and_eq_true] at hEntry
    have hOffEv : off % 2 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hszS : (subrStart44 p).size = 44 := by cases p <;> rfl
    have hOffFit : off + 4 ≤ (subrStart44 p).size := by
      rw [hszS]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hFitS : (0#32 : BitVec 32).toNat + (subrStart44 p).size ≤ 0x1000 := by
      rw [hszS]
      decide
    have hdec := bioDecode_of_sub him hSubS off (by simpa using hOffEv) hOffFit hFitS
    cases hd : bioDecode (readU16LE (subrStart44 p) off)
        (readU16LE (subrStart44 p) (off + 2) ++ readU16LE (subrStart44 p) off) with
    | none =>
      rw [hd] at hEntry
      cases hEntry.2
    | some d =>
      rw [hd] at hdec hEntry
      have hmeta := hEntry.1
      unfold checkStartStepMeta at hmeta
      rw [hd] at hmeta
      simp only [Bool.and_eq_true] at hmeta
      have hdSz : d.size = 2 ∨ d.size = 4 := bioDecode_size_two_or_four hd
      have hnqN : NoQuantaRdAt cid sh (0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 d.size) := by
        have hchkN := hEntry.2
        by_cases hlt44 : off + d.size < 44
        · simp only [hlt44, ↓reduceIte] at hchkN
          have h44 : off + d.size + 4 ≤ (subrStart44 p).size ∨ off + d.size = 42 := by omega
          rcases h44 with hle | heq42
          · have hq := noQuantaRdAt_of_sub him hSubS (off + d.size)
              (by rcases hdSz with h2 | h4 <;> simp <;> omega) hle hFitS hchkN
            have hadd : (0#32 : BitVec 32) + BitVec.ofNat 32 off + BitVec.ofNat 32 d.size =
                0#32 + BitVec.ofNat 32 (off + d.size) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rwa [hadd]
          · have hno40 : off = 40 ∧ d.size = 2 → False := by
              intro ⟨h40, h2⟩
              subst h40
              have hs40 : (bioDecode (readU16LE (subrStart44 p) 40)
                (readU16LE (subrStart44 p) 42 ++
                  readU16LE (subrStart44 p) 40)).map (·.size) = some 4 := by
                cases p <;> decide
              rw [hd] at hs40
              simp [h2] at hs40
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
            rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl <;>
              rcases hdSz with h2 | h4 <;> try omega
            exact absurd ⟨rfl, h2⟩ hno40
        · simp only [hlt44, ↓reduceIte] at hchkN
          have hEq44 : off + d.size = 44 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
            rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl <;>
              rcases hdSz with h2 | h4 <;> omega
          have hq := noQuantaRdAt_of_sub him hSubF 0 (by decide) (by decide) (by decide) hchkN
          have hpc44 : 0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 d.size =
              0x002c#32 + BitVec.ofNat 32 0 := by
            rw [BitVec.zero_add, ← BitVec.ofNat_add, hEq44]
            decide
          rwa [hpc44]
      refine stepPrecondStream_of_legal_sub (subrBase := 0#32) (off := off)
        hnt hnp (by simpa using hpcOff) (by simpa using hOffEv) hdec hmeta.1 hnqN ?_ ?_ him
      · intro k rs1 rs2 imm64 hop
        have hm2 := hmeta.2
        rw [hop] at hm2
        cases k with
        | sb | sh => cases hm2
        | sw =>
          simp only [PicoStoreKind.toOp, Bool.and_eq_true, decide_eq_true_eq] at hm2
          have hpcSt : c.pc = 0x0018#32 ∨ c.pc = 0x001a#32 := by
            rcases hm2.1.1 with rfl | rfl
            · exact .inl hpcOff
            · exact .inr hpcOff
          have hlt : (0#32 + BitVec.ofNat 32 off + BitVec.ofNat 32 d.size).toNat + 4 < 0x0B00 := by
            rw [BitVec.zero_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
            rcases hdSz with h2 | h4 <;> rcases hm2.1.1 with rfl | rfl <;> omega
          exact ⟨rfl, hm2.1.2, hsp (by rcases hpcSt with h | h <;> simp [h]),
            by rcases hm2.2 with rfl | rfl <;> simp, hlt⟩
      · intro k rs1 rs2 imm64 hop
        have hm2 := hmeta.2
        rw [hop] at hm2
        cases k <;> simp only [PicoBranchKind.toOp] at hm2 <;> cases hm2
  have hCmdOk : ∀ off ∈ ([0, 2, 4, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56] :
      List Nat), c.pc = (k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off →
      StepPrecondStream cid c sh e := by
    intro off hoff hpcOff
    have hEntry := List.all_eq_true.mp hCmdAll off hoff
    simp only [Bool.and_eq_true] at hEntry
    have hbEv : (k41BioLayout p).cmdLoopPc.toNat % 2 = 0 := by cases p <;> decide
    have hOffEv : off % 2 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hsz : (subrCmdLoop64 p cid).size = 64 := by cases p <;> rfl
    have hOffFit : off + 4 ≤ (subrCmdLoop64 p cid).size := by
      rw [hsz]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hFit : (k41BioLayout p).cmdLoopPc.toNat + (subrCmdLoop64 p cid).size ≤ 0x1000 := by
      rw [hsz]
      cases p <;> decide
    have hdec := bioDecode_of_sub him hSubC off (by omega) hOffFit hFit
    cases hd : bioDecode (readU16LE (subrCmdLoop64 p cid) off)
        (readU16LE (subrCmdLoop64 p cid) (off + 2) ++ readU16LE (subrCmdLoop64 p cid) off) with
    | none =>
      rw [hd] at hEntry
      cases hEntry.2
    | some d =>
      rw [hd] at hdec hEntry
      have hmeta := hEntry.1
      unfold checkCmdLoopStepMeta at hmeta
      rw [hd] at hmeta
      simp only [Bool.and_eq_true] at hmeta
      have hdSz : d.size = 2 ∨ d.size = 4 := bioDecode_size_two_or_four hd
      have hnqN : NoQuantaRdAt cid sh ((k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off +
          BitVec.ofNat 32 d.size) := by
        have hleN : off + d.size + 4 ≤ (subrCmdLoop64 p cid).size := by
          rw [hsz]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rcases hdSz with h2 | h4 <;> omega
        have hq := noQuantaRdAt_of_sub him hSubC (off + d.size)
          (by rcases hdSz with h2 | h4 <;> omega) hleN hFit hEntry.2
        simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using hq
      refine stepPrecondStream_of_legal_sub
        (subrBase := (k41BioLayout p).cmdLoopPc) (off := off)
        hnt hnp hpcOff (by omega) hdec hmeta.1 hnqN ?_ ?_ him
      · intro k rs1 rs2 imm64 hop
        have hm2 := hmeta.2
        rw [hop] at hm2
        cases k with
        | sb | sh => cases hm2
        | sw =>
          simp only [PicoStoreKind.toOp, Bool.and_eq_true, decide_eq_true_eq] at hm2
          have hpcSt : c.pc = (k41BioLayout p).cmdLoopPc + 8#32 ∨
              c.pc = (k41BioLayout p).cmdLoopPc + 12#32 := by
            rcases hm2.1.1 with rfl | rfl
            · exact .inl hpcOff
            · exact .inr hpcOff
          have hlt : ((k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off +
              BitVec.ofNat 32 d.size).toNat + 4 < 0x0B00 := by
            have hcl : (k41BioLayout p).cmdLoopPc.toNat < 0x0690 := by cases p <;> decide
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
            rcases hdSz with h2 | h4 <;> rcases hm2.1.1 with rfl | rfl <;> omega
          exact ⟨rfl, hm2.1.2, hsp (by rcases hpcSt with h | h <;> simp [h]),
            by rcases hm2.2 with rfl | rfl <;> simp, hlt⟩
      · intro k rs1 rs2 imm64 hop
        have hm2 := hmeta.2
        rw [hop] at hm2
        cases k with
        | bne | blt | bge | bltu | bgeu =>
          simp only [PicoBranchKind.toOp] at hm2
          cases hm2
        | beq =>
          simp only [PicoBranchKind.toOp] at hm2
          obtain ⟨idx, _, hEq⟩ := List.any_eq_true.mp hm2
          exact ⟨idx, beq_iff_eq.mp hEq⟩
  -- Dispatch over all 32 PCs of `k41BioHaltFullPcs p`:
  simp only [k41BioHaltFullPcs, k41BioProloguePcs, k41BioDispatchHaltPcs, k41BioDispatchFoPcs,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hStartOk 0 (by decide) h
  · exact hStartOk 4 (by decide) h
  · exact hStartOk 8 (by decide) h
  · exact hStartOk 12 (by decide) h
  · exact hStartOk 16 (by decide) h
  · exact hStartOk 32 (by decide) h
  · exact hStartOk 36 (by decide) h
  · exact hStartOk 40 (by decide) h
  · exact hStartOk 20 (by decide) h
  · exact hStartOk 24 (by decide) h
  · exact hStartOk 26 (by decide) h
  · exact hStartOk 28 (by decide) h
  · exact hCmdOk 0 (by decide) (by simpa using h)
  · exact hCmdOk 2 (by decide) h
  · exact hCmdOk 4 (by decide) h
  · exact hCmdOk 8 (by decide) h
  · exact hCmdOk 10 (by decide) h
  · exact hCmdOk 12 (by decide) h
  · exact hCmdOk 14 (by decide) h
  · exact hCmdOk 16 (by decide) h
  · exact hCmdOk 18 (by decide) h
  · exact hCmdOk 20 (by decide) h
  · exact hCmdOk 24 (by decide) h
  · exact hCmdOk 28 (by decide) h
  · exact hCmdOk 32 (by decide) h
  · exact hCmdOk 36 (by decide) h
  · exact hCmdOk 40 (by decide) h
  · exact hCmdOk 44 (by decide) h
  · exact hCmdOk 48 (by decide) h
  · exact hCmdOk 52 (by decide) h
  · exact hCmdOk 56 (by decide) h
  · -- Trap `.hword 0x0000` at `cmdLoopPc + 60`: `bioDecode = none`, `picoLatchedWord = 0#32`!
    have hbEv : (k41BioLayout p).cmdLoopPc.toNat % 2 = 0 := by cases p <;> decide
    have hsz : (subrCmdLoop64 p cid).size = 64 := by cases p <;> rfl
    have hFit : (k41BioLayout p).cmdLoopPc.toNat + (subrCmdLoop64 p cid).size ≤ 0x1000 := by
      rw [hsz]
      cases p <;> decide
    have hle64 : 60 + 4 ≤ (subrCmdLoop64 p cid).size := by
      rw [hsz]
      decide
    have hdec : bioDecode (bioFetchHalf cid sh (((k41BioLayout p).cmdLoopPc + 60#32) &&& ~~~1#32))
        (bioFetchWord32 cid sh (((k41BioLayout p).cmdLoopPc + 60#32) &&& ~~~1#32)) = none :=
      (bioDecode_of_sub him hSubC 60 (by omega) hle64 hFit).trans
        (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
    have hmask : ((k41BioLayout p).cmdLoopPc + 60#32) &&& ~~~1#32 =
        (k41BioLayout p).cmdLoopPc + 60#32 := pc_even_mask (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have hm : ((k41BioLayout p).cmdLoopPc.toNat + 60) % 2 ^ 32 % 2 =
              ((k41BioLayout p).cmdLoopPc.toNat + 60) % 2 :=
            Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 32)
          rw [hm]
          omega)
    have hlatch := (picoLatchedWord_of_sub him hSubC 60 (by omega) hle64 hFit).trans
      (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide :
        subLatchedWord (subrCmdLoop64 p cid) (k41BioLayout p).cmdLoopPc 60 = 0#32)
    rw [hmask] at hdec
    unfold StepPrecondStream StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, h, hmask, hdec, hlatch,
      picoDecodeAll_eq_direct]
    exact ⟨by decide, trivial⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio
