/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.SubrLift2
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA 1-BIO Resident Engine (`resident_1bio_v6_c{0..3}`) Boot/Halt `CoreIoExec` Lift
(`BioCrypto.Pqc.MlDsa1Bio.ResidentLift`)

Parameterized machine-code verification of ALL 4 `resident_1bio_v6_c{0..3}` binaries (`c : Fin 4`):
full 14-step `_start → .Lcmd_loop → pop(x16+c) → andi → decode → sw arg, 4(sp) → .Lcmd_halt`
`CoreIoExec c` execution along `residentBootHaltPcs`, pinning `sp = 0x0bc8`, `x26 = mldsaQ32`,
`x27 = mldsaQInv32`, writing `arg.zeroExtend 32` to stack slot `0x0bcc`, preserving
`BioFullImemLoaded` (`.text` + `.rodata`), and trapping cleanly at `pc = 0x0228`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-- Exact 20-byte `_start` prologue (`0x0000..0x0014`) shared identically by all 4
`resident_1bio_v6_c{0..3}` cores. -/
def residentStartSubr : ByteArray :=
  ByteArray.mk #[0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x81, 0xbc, 0x37, 0xed, 0x7f, 0x00,
                 0x13, 0x0d, 0x1d, 0x00, 0x6f, 0x00, 0xc0, 0x1b]

/-- Exact 8-byte `.Lcmd_loop` `x27 := q⁻¹` setup (`0x01cc..0x01d4`) shared identically by all 4
`resident_1bio_v6_c{0..3}` cores. -/
def residentLoopPreSubr : ByteArray :=
  ByteArray.mk #[0xb7, 0x2d, 0x80, 0x03, 0x93, 0x8d, 0x1d, 0x00]

/-- Exact 12-byte command shift + `sw arg, 4(sp)` + halt branch (`0x01dc..0x01e8`) shared
identically by all 4 `resident_1bio_v6_c{0..3}` cores. -/
def residentHaltDecSubr : ByteArray :=
  ByteArray.mk #[0x21, 0x81, 0x2a, 0xc2, 0x13, 0x06, 0xf0, 0x0f, 0x63, 0x82, 0xc5, 0x04]

/-- Exact 14-step secret-independent PC trace for `resident_1bio_v6_c{0..3}` boot → pop halt →
store arg to `0x0bcc` → trap at `0x0228`. -/
def residentBootHaltPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32,
    0x01cc#32, 0x01d0#32, 0x01d4#32,
    0x01d8#32, 0x01dc#32, 0x01de#32, 0x01e0#32, 0x01e4#32,
    0x0228#32 ]

private theorem resident_subimages_all (c : Fin 4) :
    SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentStartSubr 0#32 0x0000#32 ∧
    SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentLoopPreSubr 0#32 0x01cc#32 ∧
    SubImageAt (bioImageTextBytes (resident1BioV6Img c)) residentHaltDecSubr 0#32 0x01dc#32 := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact ⟨subImageAt_of_checkBio (by decide +kernel),
           subImageAt_of_checkBio (by decide +kernel),
           subImageAt_of_checkBio (by decide +kernel)⟩

private theorem residentStartSubr_pure :
    BioImagePureRv32eScratch residentStartSubr 0x0000#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem residentLoopPreSubr_pure :
    BioImagePureRv32eScratch residentLoopPreSubr 0x01cc#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem residentHaltDecSubr_pure :
    BioImagePureRv32eScratch residentHaltDecSubr 0x01dc#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem resident_word_pop (c : Fin 4) :
    ∃ h : 117 < (bioImageTextWords (resident1BioV6Img c)).length,
      (bioImageTextWords (resident1BioV6Img c))[117] =
        0x00080513#32 + (BitVec.ofNat 32 c.val <<< 15) := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact bioImageTextWord_of_getElem? (by decide +kernel)

private theorem resident_word_andi (c : Fin 4) :
    ∃ h : 118 < (bioImageTextWords (resident1BioV6Img c)).length,
      (bioImageTextWords (resident1BioV6Img c))[118] = 0x0ff57593#32 := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact bioImageTextWord_of_getElem? (by decide +kernel)

private theorem resident_word_halt (c : Fin 4) :
    ∃ h : 138 < (bioImageTextWords (resident1BioV6Img c)).length,
      (bioImageTextWords (resident1BioV6Img c))[138] = 0#32 := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact bioImageTextWord_of_getElem? (by decide +kernel)

private theorem residentStart_ev (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x residentStartSubr 0#32)
      (fun st => st.ms.pc = 0x01cc ∧
        st.ms.data.regs = (rf.set .sp 0x0bc8#32).set .x26 mldsaQ32 ∧
        st.leak = [] ++ [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
          .fetch 0x000c#32 4, .fetch 0x0010#32 4, .jump])
      ⟨⟨⟨rf, ∅, {}⟩, 0⟩, []⟩ := by
  have h1 : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) = 0x1000#32 := by
    decide
  have h2 : (0x1000#32 : BitVec 32) + BitVec.setWidth 32 (-1080 : Int64).toBitVec = 0x0bc8#32 := by
    decide
  have h3 : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 2046) <<< 12) =
      0x007fe000#32 := by decide
  have h4 : (0x007fe000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) = mldsaQ32 := by
    decide
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  kstep_bct ⟨.LUI .sp (.int64 1)⟩
  rw [h1]
  change Eventually _ _ (⟨⟨_, 0x04⟩, [.fetch 0x0000#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .sp .sp (.int64 (-1080))⟩
  rw [h2]
  change Eventually _ _ (⟨⟨_, 0x08⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.LUI .x26 (.int64 2046)⟩
  rw [h3]
  change Eventually _ _ (⟨⟨_, 0x0c⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4,
    .fetch 0x0008#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x26 .x26 (.int64 1)⟩
  rw [h4]
  change Eventually _ _ (⟨⟨_, 0x10⟩, [.fetch 0x0000#32 4, .fetch 0x0004#32 4,
    .fetch 0x0008#32 4, .fetch 0x000c#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.JAL .x0 (.int64 444)⟩
  split
  · exact .done _ ⟨by dsimp only; decide, rfl, rfl⟩
  · rename_i hne
    exact absurd (by decide) hne

private theorem residentLoopPre_ev (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x residentLoopPreSubr 0x01cc#32)
      (fun st => st.ms.pc = 0x01d4 ∧ st.ms.data.regs = rf.set .x27 mldsaQInv32 ∧
        st.leak = [] ++ [.fetch 0x01cc#32 4, .fetch 0x01d0#32 4])
      ⟨⟨⟨rf, ∅, {}⟩, 0x01cc⟩, []⟩ := by
  have h1 : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 14338) <<< 12) =
      0x03802000#32 := by decide
  have h2 : (0x03802000#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 1) =
      mldsaQInv32 := by decide
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  kstep_bct ⟨.LUI .x27 (.int64 14338)⟩
  rw [h1]
  change Eventually _ _ (⟨⟨_, 0x01d0⟩, [.fetch 0x01cc#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .x27 .x27 (.int64 1)⟩
  rw [h2]
  exact .done _ ⟨by dsimp only; decide, rfl, rfl⟩

/-- Exact halfword count equality `regionsHwCount rs = (regionsToHalfwords rs).length`. -/
theorem regionsHwCount_eq_length (rs : List BioTextRegion) :
    regionsHwCount rs = (regionsToHalfwords rs).length := by
  have h1 : ∀ r : BioTextRegion, regionHwCount r = r.toHalfwords.length := by
    intro r
    cases r with
    | exec chunks =>
      unfold regionHwCount BioTextRegion.toHalfwords
      have hfold : ∀ (cs : List (List (BitVec 16))) (acc : Nat),
          cs.foldl (fun a c => a + c.length) acc = acc + cs.flatten.length := by
        intro cs
        induction cs with
        | nil =>
          intro acc
          simp
        | cons c rest ih =>
          intro acc
          simp only [List.foldl_cons, List.flatten_cons, List.length_append, ih]
          omega
      simpa using hfold chunks 0
    | haltTrap n => simp [regionHwCount, BioTextRegion.toHalfwords]
    | inlinePool ws =>
      simp only [regionHwCount, BioTextRegion.toHalfwords, List.length_flatten, List.map_map]
      have hsum : ∀ xs : List (BitVec 32),
          (xs.map (List.length ∘ word32ToHalfwords)).sum = 2 * xs.length := by
        intro xs
        induction xs with
        | nil => rfl
        | cons _ t iht =>
          simp [word32ToHalfwords, iht]
          omega
      exact (hsum ws).symm
  have hfold : ∀ (xs : List BioTextRegion) (acc : Nat),
      xs.foldl (fun a r => a + regionHwCount r) acc = acc + (regionsToHalfwords xs).length := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      simp [regionsToHalfwords]
    | cons r rest ih =>
      intro acc
      simp only [List.foldl_cons, regionsToHalfwords, List.map_cons, List.flatten_cons,
        List.length_append, ih, h1 r]
      omega
  simpa [regionsHwCount] using hfold rs 0

/-- Exact byte size of `bioImageTextBytes img` via `regionsHwCount` (O(chunks), never unfolds
halfword lists). -/
theorem bioImageTextBytes_size_eq (img : BioCryptoImage) :
    (bioImageTextBytes img).size = 2 * regionsHwCount img.textRegions := by
  have hpush : ∀ (hws : List (BitVec 16)) (ba : ByteArray),
      (hws.foldl (fun acc hw =>
        (acc.push (UInt8.ofBitVec (hw.extractLsb' 0 8))).push
          (UInt8.ofBitVec (hw.extractLsb' 8 8))) ba).size = ba.size + 2 * hws.length := by
    intro hws
    induction hws with
    | nil =>
      intro ba
      simp
    | cons hw rest ih =>
      intro ba
      simp only [List.foldl_cons, List.length_cons, ih, ByteArray.size_push]
      omega
  unfold bioImageTextBytes bioHalfwordsToBytes BioCryptoImage.textHalfwords
  rw [hpush, ByteArray.size_empty, Nat.zero_add, ← regionsHwCount_eq_length]

private theorem bioHalfwordsToWords_length_le :
    ∀ hws : List (BitVec 16), (bioHalfwordsToWords hws).length ≤ (hws.length + 1) / 2
  | [] => by simp [bioHalfwordsToWords]
  | [_] => by simp [bioHalfwordsToWords]
  | _ :: _ :: rest => by
    simp only [bioHalfwordsToWords, List.length_cons]
    have ih := bioHalfwordsToWords_length_le rest
    omega

/-- Word count of `bioImageTextWords img` in terms of `regionsHwCount`. -/
theorem bioImageTextWords_length_le (img : BioCryptoImage) :
    (bioImageTextWords img).length ≤ (regionsHwCount img.textRegions + 1) / 2 := by
  unfold bioImageTextWords BioCryptoImage.textHalfwords
  rw [regionsHwCount_eq_length]
  exact bioHalfwordsToWords_length_le _

/-- Equivalence between `words32ToBytes [v]` and `(UInt32.ofBitVec v).toBytes`. -/
theorem words32ToBytes_singleton_eq_toBytes (v : BitVec 32) :
    words32ToBytes [v] = (UInt32.ofBitVec v).toBytes := by
  have hvLt : v.toNat < 2 ^ 32 := v.isLt
  have hbyte : ∀ (k : Nat) (x : Int),
      (v.toNat / 2 ^ k) % 256 = (x % 256).toNat % 256 →
      UInt8.ofBitVec (v.extractLsb' k 8) = (x.take 8).toNat.toUInt8 := by
    intro k x hx
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.toUInt8, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Int.take]
    exact hx
  simp only [words32ToBytes, u32ToLEBytes, List.append_nil, UInt32.toBytes, Int.toBytes]
  have h0 : UInt8.ofBitVec (v.extractLsb' 0 8) = (v.toInt.take 8).toNat.toUInt8 :=
    hbyte 0 v.toInt (by simp only [BitVec.toInt]; split <;> omega)
  have h1 : UInt8.ofBitVec (v.extractLsb' 8 8) = ((v.toInt / 256).take 8).toNat.toUInt8 :=
    hbyte 8 (v.toInt / 256) (by simp only [BitVec.toInt]; split <;> omega)
  have h2 : UInt8.ofBitVec (v.extractLsb' 16 8) = ((v.toInt / 256 / 256).take 8).toNat.toUInt8 :=
    hbyte 16 (v.toInt / 256 / 256) (by simp only [BitVec.toInt]; split <;> omega)
  have h3 : UInt8.ofBitVec (v.extractLsb' 24 8) =
      ((v.toInt / 256 / 256 / 256).take 8).toNat.toUInt8 :=
    hbyte 24 (v.toInt / 256 / 256 / 256) (by simp only [BitVec.toInt]; split <;> omega)
  simp only [h0, h1, h2, h3]

/-- Equivalence between `(words32ToBytes [v]).At a` and `(UInt32.ofBitVec v).At a`. -/
theorem words32ToBytes_singleton_at (v a : BitVec 32) :
    (words32ToBytes [v]).At a = (UInt32.ofBitVec v).At a := by
  unfold UInt32.At
  rw [words32ToBytes_singleton_eq_toBytes]

/-- Any `Mem 32` satisfies `m =⋆ Eq m ⋆ emp`. -/
theorem mem_sep_emp (m : Mem 32) : m =⋆ Eq m ⋆ Std.ExtHashMap.emp := by
  rw [Std.ExtHashMap.sep_emp]

private theorem residentHaltDec_ev (rf : RegFile 32) (oldW : BitVec 32) (arg : BitVec 24)
    (ha0 : rf.get .a0 = encodeResident1BioCmd (.halt arg)) (ha1 : rf.get .a1 = 255#32)
    (hsp : rf.get .sp = 0x0bc8#32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x residentHaltDecSubr 0x01dc#32)
      (fun st => st.ms.pc = 0x0228 ∧
        (st.ms.data.regs.get .sp = 0x0bc8#32 ∧
         st.ms.data.regs.get .x26 = rf.get .x26 ∧
         st.ms.data.regs.get .x27 = rf.get .x27 ∧
         (st.ms.data.dmem =⋆ Eq ((words32ToBytes [arg.zeroExtend 32]).At 0x0bcc#32) ⋆
           Std.ExtHashMap.emp)) ∧
        st.leak = [] ++ [.fetch 0x01dc#32 2, .fetch 0x01de#32 2,
          .store 0x0bcc#32 .W32, .fetch 0x01e0#32 4, .fetch 0x01e4#32 4, .branch true])
      ⟨⟨⟨rf, (words32ToBytes [oldW]).At 0x0bcc#32, {}⟩, 0x01dc⟩, []⟩ := by
  have hHi : encodeResident1BioCmd (.halt arg) >>> 8 = arg.zeroExtend 32 := by
    unfold encodeResident1BioCmd Resident1BioCmd.opcode Resident1BioCmd.arg
    wnf_omega
  have hmem0 : (words32ToBytes [oldW]).At 0x0bcc#32 =⋆
      Eq ((UInt32.ofBitVec oldW).At 0x0bcc#32) ⋆ Std.ExtHashMap.emp := by
    rw [words32ToBytes_singleton_at]
    exact mem_sep_emp _
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  dsimp only [RegFile.get] at ha0 ha1 hsp
  subst ha0
  subst ha1
  subst hsp
  kstep_bct ⟨.SRLI .a0 .a0 8⟩
  rw [show (encodeResident1BioCmd (.halt arg)).ushiftRight (8 % 32) = arg.zeroExtend 32 by
    simpa [BitVec.ushiftRight_eq'] using hHi]
  change Eventually _ _ (⟨⟨_, 0x01de⟩, [.fetch 0x01dc#32 2]⟩ : MachineStateCT 32)
  kstep_bct ⟨.SW .a0 ⟨.sp, .int64 4⟩⟩
  change (MachineData.store _ 0x0bcc#32 (mw := .W32) _ _).All _
  refine store_all_u32_sep_cont (old := UInt32.ofBitVec oldW) hmem0 (by decide) fun dm1 hdm1 => ?_
  kstep_bct_norm
  change Eventually _ _ (⟨⟨{ regs := _, dmem := dm1, csrs := {} }, 0x01e0⟩,
    [.fetch 0x01dc#32 2, .fetch 0x01de#32 2, .store 0x0bcc#32 .W32]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .a2 .x0 (.int64 255)⟩
  rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 255) = 255#32 by decide]
  change Eventually _ _ (⟨⟨_, 0x01e4⟩, [.fetch 0x01dc#32 2, .fetch 0x01de#32 2,
    .store 0x0bcc#32 .W32, .fetch 0x01e0#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.BEQ .a1 .a2 (.int64 68)⟩
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [show UInt32.ofBitVec ((arg.zeroExtend 32).setWidth 32) =
      UInt32.ofBitVec (arg.zeroExtend 32) by simp [BitVec.setWidth_eq],
    ← words32ToBytes_singleton_at] at hdm1
  exact .done _ ⟨by dsimp only; decide, ⟨rfl, rfl, rfl, hdm1⟩, rfl⟩

/-- Extract a single stored word in local SRAM from `BioKrakenRelScratch` and a 1-word separation
postcondition `dmem =⋆ Eq ((words32ToBytes [v]).At (4 * widx)) ⋆ R`. -/
theorem imem_readWord_of_rel_oneWord {cid : CoreId} {img : ByteArray} {c : BioCoreState}
    {sh : BioSharedState} {ks : MachineState 32} {widx : Nat} {v : BitVec 32}
    {R : Mem 32 → Prop} (hw1024 : widx < 1024)
    (hrel : BioKrakenRelScratch cid img 0#32 c sh ks)
    (hdm : ks.data.dmem =⋆ Eq ((words32ToBytes [v]).At (BitVec.ofNat 32 (4 * widx))) ⋆ R) :
    (sh.imems.get cid).readWord (BitVec.ofNat 10 widx) = v := by
  have hal : (BitVec.ofNat 32 (4 * widx)).toNat % 4 = 0 := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * widx < 2 ^ 32)]
    omega
  have hfit : (BitVec.ofNat 32 (4 * widx)).toNat + 4 * ([v] : List (BitVec 32)).length ≤ 0x1000 :=
    by
    simp only [BitVec.toNat_ofNat, List.length_singleton,
      Nat.mod_eq_of_lt (by omega : 4 * widx < 2 ^ 32)]
    omega
  have hr := bioMemAgrees_readBioWords_sep hal hfit hrel.memEq hdm
  have hhead : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * widx)) = v := by
    simpa [readBioWords] using congrArg List.head? hr
  have h4 : BitVec.ofNat 32 (4 * widx) = (BitVec.ofNat 10 widx).zeroExtend 32 <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.zeroExtend,
      BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : widx < 2 ^ 10),
      Nat.mod_eq_of_lt (by omega : widx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 4 * widx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : widx * 2 ^ 2 < 2 ^ 32)]
    omega
  rw [h4] at hhead
  let w : BitVec 10 := BitVec.ofNat 10 widx
  change bioReadWord32 cid sh (w.zeroExtend 32 <<< 2) = v at hhead
  unfold bioReadWord32 routeAddr at hhead
  have htop : ((w.zeroExtend 32 <<< 2) &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
  have hwd : ((w.zeroExtend 32 <<< 2) &&& ~~~3#32).extractLsb' 2 10 = w := by wnf_omega
  dsimp only at hhead
  rw [htop, hwd] at hhead
  simpa using hhead

/-- **Parameterized `resident_1bio_v6_c{0..3}` Boot + Halt-Command Dispatch (`CoreIoExec c`):**
For ANY core `c : Fin 4` and ANY halt argument `arg : BitVec 24`, executing the exact linked
bytes of `resident_1bio_v6_c{0..3}` from `CoreResetReady` with
`encodeResident1BioCmd (.halt arg)` on private FIFO `c` runs 14 steps along `residentBootHaltPcs`,
emits strictly `Batch4LaneOp c` ops `[.fifoPop c (encodeResident1BioCmd (.halt arg)), .halt]`,
pins `sp = 0x0bc8`, `x26 = mldsaQ32`, `x27 = mldsaQInv32`, writes `arg.zeroExtend 32` to stack
slot `0x0bcc`, preserves `BioFullImemLoaded` (`.text` + `.rodata`), and traps cleanly at
`pc = 0x0228`. -/
theorem resident_1bio_v6_boot_halt_coreIoExec (c : Fin 4) (arg : BitVec 24)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (clks : List (BitVec 30)) (hclks : clks.length = 14)
    (hReady : CoreResetReady c₀)
    (hIm : BioFullImemLoaded (resident1BioV6Img c) (sh₀.imems.get c))
    (hFifo : (sh₀.fifos.get c).entries = encodeResident1BioCmd (.halt arg) :: rest) :
    ∃ c₁ sh₁,
      CoreIoExec c c₀ sh₀ clks c₁ sh₁ [.fifoPop c (encodeResident1BioCmd (.halt arg)), .halt]
        residentBootHaltPcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x0228#32 ∧ c₁.regs.get .sp = 0x0bc8#32 ∧
      c₁.gpioMask = mldsaQ32 ∧ c₁.eventMask = mldsaQInv32 ∧
      (sh₁.imems.get c).readWord (BitVec.ofNat 10 0x2f3) = arg.zeroExtend 32 ∧
      (sh₁.fifos.get c).entries = rest ∧
      BioFullImemLoaded (resident1BioV6Img c) (sh₁.imems.get c) := by
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | ⟨k8, _ | ⟨k9, _ | ⟨k10, _ | ⟨k11, _ | ⟨k12, _ | ⟨k13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hclks
  have hcode0 := mldsa1Bio_codeMatches_of_imemLoaded c sh₀ (.resident c) hIm.1
  have hsub := resident_subimages_all c
  have hrel0 := mkRelEmpty hReady.2.1 hReady.2.2.1 (by rw [hReady.1]; decide) hcode0
  rw [hReady.1, show Int64.ofBitVec ((0#32 : BitVec 32).zeroExtend 64) = 0 by decide] at hrel0
  obtain ⟨cA, shA, ksA, hIoA, hrelA, hpcA, hregA, _, hoffA⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = (c₀.toScratchRegFile.set .sp 0x0bc8#32).set .x26 mldsaQ32)
      hsub.1 residentStartSubr_pure hrel0 (fun _ ha => by simp at ha)
      (residentStart_ev c₀.toScratchRegFile)
  have hcApc : cA.pc = 0x01cc#32 := pc_of_rel_eq hrelA hpcA
  have hrelA' := mkRelEmpty hrelA.notTrapped hrelA.noPending (by rw [hcApc]; decide) hrelA.codeEq
  rw [hcApc,
    show Int64.ofBitVec ((0x01cc#32 : BitVec 32).zeroExtend 64) = 0x01cc by decide] at hrelA'
  obtain ⟨cB, shB, ksB, hIoB, hrelB, hpcB, hregB, _, hoffB⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = cA.toScratchRegFile.set .x27 mldsaQInv32)
      hsub.2.1 residentLoopPreSubr_pure hrelA' (fun _ ha => by simp at ha)
      (residentLoopPre_ev cA.toScratchRegFile)
  have hcBpc : cB.pc = 0x01d4#32 := pc_of_rel_eq hrelB hpcB
  have hImB : BioFullImemLoaded (resident1BioV6Img c) (shB.imems.get c) :=
    ⟨fun i hi =>
      ((hoffB.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans
        (hoffA.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h)).trans (hIm.1 i hi),
     fun i hi =>
      ((hoffB.2.1 (BitVec.ofNat 10 ((resident1BioV6Img c).rodataBase / 4 + i))
          fun _ _ h => by simp at h).trans
        (hoffA.2.1 (BitVec.ofNat 10 ((resident1BioV6Img c).rodataBase / 4 + i))
          fun _ _ h => by simp at h)).trans (hIm.2 i hi)⟩
  obtain ⟨hwPop, hvalPop⟩ := resident_word_pop c
  obtain ⟨dPop, hPopDec, hPopWf, hPopOp, hPopSz⟩ :
      ∃ d, bioDecode (bioFetchHalf c shB (cB.pc &&& ~~~1#32))
        (bioFetchWord32 c shB (cB.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADDI .a0 (fifoReg c) (.int64 0) ∧
        d.size = 4 := by
    rw [hcBpc, show (0x01d4#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 117) by decide,
      bioFetchHalf_of_imemLoaded_0 hImB.1 hwPop (by decide),
      bioFetchWord32_of_imemLoaded_0 hImB.1 hwPop (by decide), hvalPop]
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hFB : (shB.fifos.get c).entries = encodeResident1BioCmd (.halt arg) :: rest := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get c).entries) (hIoB [k5, k6] rfl).comm_eq.1
    have h2 := congrArg (fun f : Vec4 BioFifo => (f.get c).entries)
      (hIoA [k0, k1, k2, k3, k4] rfl).comm_eq.1
    simpa [applyBioIoOps] using (h1.trans h2).trans hFifo
  have hIoPop := coreIoExec_fifoPop (cid := c) (c := cB) (sh := shB) (fid := c) (rd := .a0) k7
    hrelB.notTrapped hrelB.noPending hPopDec hPopWf hPopOp (by decide) (by decide) hFB
  dsimp only at hIoPop
  let cC0 : BioCoreState :=
    { cB with pc := ((cB.pc &&& ~~~1#32) + BitVec.ofNat 32 dPop.size) &&& ~~~1#32,
              regs := cB.regs.set .a0 (encodeResident1BioCmd (.halt arg)) }
  let shC0 : BioSharedState := { shB with fifos := shB.fifos.set c (shB.fifos.get c).pop.2 }
  have hcC0pc : cC0.pc = 0x01d8#32 := by simp [cC0, hcBpc, hPopSz]
  have hImC0 : BioFullImemLoaded (resident1BioV6Img c) (shC0.imems.get c) := hImB
  obtain ⟨hwAndi, hvalAndi⟩ := resident_word_andi c
  obtain ⟨dAndi, hAndiDec, hAndiWf, hAndiOp, hAndiSz⟩ :
      ∃ d, bioDecode (bioFetchHalf c shC0 (cC0.pc &&& ~~~1#32))
        (bioFetchWord32 c shC0 (cC0.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ANDI .a1 .a0 (.int64 255) ∧
        d.size = 4 := by
    rw [hcC0pc, show (0x01d8#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 118) by decide,
      bioFetchHalf_of_imemLoaded_0 hImC0.1 hwAndi (by decide),
      bioFetchWord32_of_imemLoaded_0 hImC0.1 hwAndi (by decide), hvalAndi]
    exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hIoAndi := coreIoExec_andi (cid := c) (c := cC0) (sh := shC0) k8
    hrelB.notTrapped hrelB.noPending hAndiDec hAndiWf hAndiOp (by decide) (by decide) (by decide)
  dsimp only at hIoAndi
  let cC : BioCoreState :=
    { cC0 with pc := ((cC0.pc &&& ~~~1#32) + BitVec.ofNat 32 dAndi.size) &&& ~~~1#32,
               regs := cC0.regs.set .a1 (cC0.regs.get .a0 &&& (255 : Int64).toBitVec.setWidth 32) }
  have hcCpc : cC.pc = 0x01dc#32 := by simp [cC, hcC0pc, hAndiSz]
  have hcodeC := bioCodeMatchesImage_of_coreIoExec_imemEq hrelB.codeEq (hIoPop.trans hIoAndi) rfl
  have hHwCnt : regionsHwCount (resident1BioV6Img c).textRegions ≤ 1190 := by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> decide
  have hTxtSz : (bioImageTextBytes (resident1BioV6Img c)).size ≤ (0x0bcc#32 : BitVec 32).toNat := by
    rw [bioImageTextBytes_size_eq]
    simp only [BitVec.toNat_ofNat]
    omega
  obtain ⟨hrelC, hlocC⟩ := mkRelWords (c := cC) (sh := shC0) (addr := 0x0bcc#32) (n := 1)
    hrelB.notTrapped hrelB.noPending (by rw [hcCpc]; decide) hcodeC
    (by decide) (by decide) hTxtSz
  rw [hcCpc,
    show Int64.ofBitVec ((0x01dc#32 : BitVec 32).zeroExtend 64) = 0x01dc by decide] at hrelC
  have hSpB : cB.regs.get .sp = 0x0bc8#32 := by
    have h1 := hrelB.regsEq .sp (by decide)
    have h2 := hrelA.regsEq .sp (by decide)
    have h3 : cA.toScratchRegFile.get .sp = cA.regs.get .sp :=
      cA.toScratchRegFile_get_lt16 (by decide)
    rw [← h1, hregB, show (cA.toScratchRegFile.set .x27 mldsaQInv32).get .sp =
      cA.toScratchRegFile.get .sp from rfl, h3, ← h2, hregA]
    rfl
  have hQ26B : cB.gpioMask = mldsaQ32 := by
    have h1 := hrelB.x26Eq
    have h2 := hrelA.x26Eq
    rw [← h1, hregB, show (cA.toScratchRegFile.set .x27 mldsaQInv32).get .x26 =
      cA.toScratchRegFile.get .x26 from rfl, cA.toScratchRegFile_get_x26, ← h2, hregA]
    rfl
  have hQ27B : cB.eventMask = mldsaQInv32 := by rw [← hrelB.x27Eq, hregB]; rfl
  have ha0C0 : cC0.regs.get .a0 = encodeResident1BioCmd (.halt arg) :=
    BioRegs.get_set_same (r := .a0) cB.regs (by decide) (by decide) _
  have ha0C : cC.toScratchRegFile.get .a0 = encodeResident1BioCmd (.halt arg) := by
    have h := hrelC.regsEq .a0 (by decide); dsimp only at h
    rw [h, BioRegs.get_set_of_ne (r₁ := .a1) (r₂ := .a0) cC0.regs (by decide) _, ha0C0]
  have ha1C : cC.toScratchRegFile.get .a1 = 255#32 := by
    have h := hrelC.regsEq .a1 (by decide); dsimp only at h
    rw [h, BioRegs.get_set_same (r := .a1) cC0.regs (by decide) (by decide) _, ha0C0]
    unfold encodeResident1BioCmd Resident1BioCmd.opcode Resident1BioCmd.arg
    rw [show (255 : Int64).toBitVec.setWidth 32 = 255#32 by decide]
    wnf_omega
  have hspC : cC.toScratchRegFile.get .sp = 0x0bc8#32 := by
    have h := hrelC.regsEq .sp (by decide); dsimp only at h
    rw [h, BioRegs.get_set_of_ne (r₁ := .a1) (r₂ := .sp) cC0.regs (by decide) _,
      BioRegs.get_set_of_ne (r₁ := .a0) (r₂ := .sp) cB.regs (by decide) _, hSpB]
  let oldW : BitVec 32 := bioReadWord32 c shC0 0x0bcc#32
  have hRbw : readBioWords c shC0 0x0bcc#32 1 = [oldW] := rfl
  rw [hRbw] at hrelC hlocC
  obtain ⟨cD, shD, ksD, hIoD, hrelD, hpcD, hPostD, _, hoffD⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs.get .sp = 0x0bc8#32 ∧
        ms.data.regs.get .x26 = cC.toScratchRegFile.get .x26 ∧
        ms.data.regs.get .x27 = cC.toScratchRegFile.get .x27 ∧
        (ms.data.dmem =⋆ Eq ((words32ToBytes [arg.zeroExtend 32]).At 0x0bcc#32) ⋆
          Std.ExtHashMap.emp))
      hsub.2.2 residentHaltDecSubr_pure hrelC hlocC
      (residentHaltDec_ev cC.toScratchRegFile oldW arg ha0C ha1C hspC)
  have hcDpc : cD.pc = 0x0228#32 := pc_of_rel_eq hrelD hpcD
  have hOffNot : ∀ i : Nat, i < 0x2f3 →
      ∀ b < 4, BitVec.ofNat 32 (4 * i + b) ∉ (words32ToBytes [oldW]).At 0x0bcc#32 := by
    intro i hi b hb hmem
    rw [_root_.mem_At_iff] at hmem
    rcases hmem with ⟨k, hk, hEq⟩
    have hk4 : k < 4 := by simpa [words32ToBytes, u32ToLEBytes] using hk
    have htn := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    omega
  have hWAddr : ∀ (k : Nat), k < 1024 → ∀ b < 4,
      0#20 ++ BitVec.ofNat 10 k ++ 0#2 + BitVec.ofNat 32 b = BitVec.ofNat 32 (4 * k + b) := by
    intro k hk b hb
    have hbase : (0#20 ++ BitVec.ofNat 10 k ++ 0#2).toNat = 4 * k := by
      simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hk,
        Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, hbase, BitVec.toNat_ofNat]
    omega
  have hImD : BioFullImemLoaded (resident1BioV6Img c) (shD.imems.get c) := by
    have hTxtLen : (bioImageTextWords (resident1BioV6Img c)).length ≤ 0x2f3 := by
      have := bioImageTextWords_length_le (resident1BioV6Img c)
      omega
    have hRoLen : (resident1BioV6Img c).rodataBase / 4 +
        (resident1BioV6Img c).rodataWords.length ≤ 0x2f3 := by
      rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> decide +kernel
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · exact (hoffD.2.1 (BitVec.ofNat 10 i) fun b hb => by
        dsimp only
        rw [hWAddr i (by omega) b hb]
        exact hOffNot i (by omega) b hb).trans (hImB.1 i hi)
    · exact (hoffD.2.1 (BitVec.ofNat 10 ((resident1BioV6Img c).rodataBase / 4 + i)) fun b hb => by
        dsimp only
        rw [hWAddr ((resident1BioV6Img c).rodataBase / 4 + i) (by omega) b hb]
        exact hOffNot ((resident1BioV6Img c).rodataBase / 4 + i) (by omega) b hb).trans (hImB.2 i
          hi)
  obtain ⟨hwHalt, hvalHalt⟩ := resident_word_halt c
  have hHaltDec : bioDecode (bioFetchHalf c shD (cD.pc &&& ~~~1#32))
      (bioFetchWord32 c shD (cD.pc &&& ~~~1#32)) = none := by
    rw [hcDpc, show (0x0228#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 138) by decide,
      bioFetchHalf_of_imemLoaded_0 hImD.1 hwHalt (by decide),
      bioFetchWord32_of_imemLoaded_0 hImD.1 hwHalt (by decide), hvalHalt]
    decide
  have hIoHalt := coreIoExec_halt_trap (cid := c) (c := cD) (sh := shD) k13
    hrelD.notTrapped hrelD.noPending hHaltDec
  have hIoAll := (((((hIoA [k0, k1, k2, k3, k4] rfl).trans (hIoB [k5, k6] rfl)).trans hIoPop).trans
    hIoAndi).trans (hIoD [k9, k10, k11, k12] rfl)).trans hIoHalt
  have hPcs :
      fetchPcsOfLeak [.fetch 0x0000#32 4, .fetch 0x0004#32 4, .fetch 0x0008#32 4,
        .fetch 0x000c#32 4, .fetch 0x0010#32 4, .jump] ++
      fetchPcsOfLeak [.fetch 0x01cc#32 4, .fetch 0x01d0#32 4] ++ [cB.pc] ++ [cC0.pc] ++
      fetchPcsOfLeak [.fetch 0x01dc#32 2, .fetch 0x01de#32 2, .store 0x0bcc#32 .W32,
        .fetch 0x01e0#32 4, .fetch 0x01e4#32 4, .branch true] ++
      [cD.pc] = residentBootHaltPcs := by
    simp [fetchPcsOfLeak, residentBootHaltPcs, hcBpc, hcC0pc, hcDpc]
  have hOps : (((([] ++ []) ++ [BioIoOp.fifoPop c (encodeResident1BioCmd (.halt arg))]) ++ []) ++
      []) ++ [.halt] = [BioIoOp.fifoPop c (encodeResident1BioCmd (.halt arg)), .halt] := rfl
  rw [hPcs, hOps] at hIoAll
  have hFifoFinal : (shD.fifos.get c).entries = rest := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get c).entries)
      (hIoD [k9, k10, k11, k12] rfl).comm_eq.1
    rw [h1]
    change ((shB.fifos.set c (shB.fifos.get c).pop.2).get c).entries = rest
    rw [Vec4.get_set_same]
    cases hf : shB.fifos.get c with
    | mk es lr =>
      rw [hf] at hFB
      dsimp only at hFB
      subst hFB
      rfl
  exact ⟨{ cD with trapped := true }, shD, hIoAll, rfl, hcDpc,
    (hrelD.regsEq .sp (by decide)).symm.trans hPostD.1,
    (hrelD.x26Eq.symm.trans hPostD.2.1).trans (hrelC.x26Eq.trans hQ26B),
    (hrelD.x27Eq.symm.trans hPostD.2.2.1).trans (hrelC.x27Eq.trans hQ27B),
    imem_readWord_of_rel_oneWord (widx := 0x2f3) (by decide) hrelD hPostD.2.2.2,
    hFifoFinal, hImD⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
