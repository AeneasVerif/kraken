module

import LeanQbe.T.Arm64.Native.ByteSem
import LeanQbe.T.Arm64.Native.ByteSemDecode
import LeanQbe.T.Arm64.AsmV2.ArmXmlSpec
import LeanQbe.T.Arm64.AsmV2.ArmMatchesKraken
import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
import LeanQbe.T.Arm64.AsmV2.Encode
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Native.Std3Guard

/-!
# AArch64 Soundness P0 ISA / `byteSem` / ELF Regression Suite (`SoundnessP0Arm64`)

Verifies `S2-04`, `S2-05`, `S2-08`, `S2-09`, `S2-10`, and AArch64 `S2-11` (`<= std3`), exporting
arch-free opaque `Bool`/`Prop` witnesses so `LeanQbeTest.T.SoundnessP0IsaByteSemTest` can import
both ISAs cleanly.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.SoundnessP0Arm64

open LeanQbe.T.Native
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.Native

private def armNopImg : CodeImage :=
  { arch := .aarch64
    text := pushU32LE .empty 0xD503201F#32
    entries := [("f", 0)] }

private def armTwoNopImg : CodeImage :=
  { arch := .aarch64
    text := pushU32LE (pushU32LE .empty 0xD503201F#32) 0xD503201F#32
    entries := [("f", 0)] }

private def armTail6Img : CodeImage :=
  { arch := .aarch64
    text := (pushU32LE .empty 0xD503201F#32).push 0 |>.push 0
    entries := [("f", 0)] }

private def armMovzX18Img : CodeImage :=
  { arch := .aarch64
    text := pushU32LE .empty 0xD2800032#32
    entries := [("f", 0)] }

private def armStepIsUnimpl (img : CodeImage) (baseAddr pc : Int64) : Bool :=
  match stepB img baseAddr ⟨{}, pc⟩ .done with
  | .unimplemented _ => true
  | _ => false

private def armStepPcEq (img : CodeImage) (baseAddr pc wantPc : Int64) : Bool :=
  match stepB img baseAddr ⟨{}, pc⟩ .done with
  | .done st' => st'.pc == wantPc
  | .require_exec_access _ cont =>
    match cont () with
    | .done st' => st'.pc == wantPc
    | _ => false
  | _ => false

public def armDecodeWordIsNone (w : BitVec 32) : Bool := (decodeWord w).isNone
public def armDecodeWordIsSome (w : BitVec 32) : Bool := (decodeWord w).isSome

/-! ## S2-04: Mandatory 4-Byte PC & Image-Base Alignment Fault (`EC = 0x22`) -/

public def s2_04_unaligned_base_ok : Bool := armStepIsUnimpl armNopImg 0x400001 0x400001
public def s2_04_unaligned_pc_ok : Bool := armStepIsUnimpl armTwoNopImg 0x400000 0x400002
public def s2_04_tail_partial_ok : Bool := armStepIsUnimpl armTail6Img 0x400000 0x400004
public def s2_04_aligned_nop_ok : Bool := armStepPcEq armNopImg 0x400000 0x400000 0x400004

public theorem s2_04_unaligned_base_faults : s2_04_unaligned_base_ok = true := by t_kernel_rfl
public theorem s2_04_unaligned_pc_in_aligned_img_faults :
    s2_04_unaligned_pc_ok = true := by t_kernel_rfl
public theorem s2_04_tail_partial_word_faults :
    s2_04_tail_partial_ok = true := by t_kernel_rfl
public theorem s2_04_aligned_nop_steps : s2_04_aligned_nop_ok = true := by t_kernel_rfl
#assert_std3 s2_04_unaligned_base_faults
#assert_std3 s2_04_unaligned_pc_in_aligned_img_faults
#assert_std3 s2_04_tail_partial_word_faults
#assert_std3 s2_04_aligned_nop_steps

/-! ## S2-05: CONSTRAINED UNPREDICTABLE `LDP`/`STP` Overlap -/

public theorem s2_05_decode_rejects_ldp_rt_eq_rt2 :
    armDecodeWordIsNone 0xA94003E0#32 = true := by t_kernel_rfl
public theorem s2_05_decode_rejects_ldp_pre_wb_overlap :
    armDecodeWordIsNone 0xA9C10400#32 = true := by t_kernel_rfl
public theorem s2_05_decode_rejects_stp_pre_wb_overlap :
    armDecodeWordIsNone 0xA9810400#32 = true := by t_kernel_rfl
public theorem s2_05_decode_rejects_ldp_post_rt_eq_rt2 :
    armDecodeWordIsNone 0xA8C10020#32 = true := by t_kernel_rfl
public theorem s2_05_decode_rejects_stp_post_wb_overlap :
    armDecodeWordIsNone 0xA8810421#32 = true := by t_kernel_rfl
public theorem s2_05_decode_accepts_stp_same_src :
    armDecodeWordIsSome 0xA90003E0#32 = true := by t_kernel_rfl
public theorem s2_05_decode_accepts_stp_xzr_sp_pre :
    armDecodeWordIsSome 0xA9BF7FFF#32 = true := by t_kernel_rfl
public theorem s2_05_decode_accepts_valid_ldp_sp_post :
    armDecodeWordIsSome 0xA8C107E0#32 = true := by t_kernel_rfl

public def s2_05_encode_ldp_alias_ok : Bool :=
  (selectEncoding (fun _ => .error "") (fun _ => .error "")
    ⟨.W64, .LDP (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
      { base := .low .SP .W64, off := .imm { imm := .int64 0, index := none } }⟩).isOk

public theorem s2_05_encode_rejects_ldp_rt_eq_rt2 :
    s2_05_encode_ldp_alias_ok = false := by t_kernel_rfl

public def s2_05_encode_stp_wb_ok : Bool :=
  (selectEncoding (fun _ => .error "") (fun _ => .error "")
    ⟨.W64, .STP (.low (.reg .X0) .W64) (.low (.reg .X1) .W64)
      { base := .low (.reg .X0) .W64,
        off := .imm { imm := .int64 16, index := some .Pre } }⟩).isOk

public theorem s2_05_encode_rejects_stp_wb_overlap :
    s2_05_encode_stp_wb_ok = false := by t_kernel_rfl
#assert_std3 s2_05_decode_rejects_ldp_rt_eq_rt2
#assert_std3 s2_05_decode_rejects_ldp_pre_wb_overlap
#assert_std3 s2_05_decode_rejects_stp_pre_wb_overlap
#assert_std3 s2_05_decode_rejects_ldp_post_rt_eq_rt2
#assert_std3 s2_05_decode_rejects_stp_post_wb_overlap
#assert_std3 s2_05_decode_accepts_stp_same_src
#assert_std3 s2_05_decode_accepts_stp_xzr_sp_pre
#assert_std3 s2_05_decode_accepts_valid_ldp_sp_post
#assert_std3 s2_05_encode_rejects_ldp_rt_eq_rt2
#assert_std3 s2_05_encode_rejects_stp_wb_overlap

/-! ## S2-08: `ArmMatchesKraken.adrpTargetMatches` Rejects `.label` Targets -/

public def s2_08_adrp_label_prop : Prop :=
  adrpTargetMatches 0 0 0 (fun _ => some 0x800) (.label "L")

public theorem s2_08_adrp_rejects_label : ¬ s2_08_adrp_label_prop := by
  intro h; exact h

public def s2_08_adrp_int64_prop : Prop :=
  adrpTargetMatches 0 1 0 (fun _ => none) (.int64 4096)

public theorem s2_08_adrp_accepts_aligned_int64 : s2_08_adrp_int64_prop := by
  unfold s2_08_adrp_int64_prop adrpTargetMatches signedAdrDelta; decide

public def s2_08_adrp_page_label_prop : Prop :=
  adrpTargetPageMatches 0 0 0 (fun _ => some 0x800) (.label "L")

public theorem s2_08_adrp_page_accepts_label : s2_08_adrp_page_label_prop :=
  ⟨0x800, rfl, by decide⟩

public def s2_08_page_decodeRel_unaligned_prop : Prop :=
  ∀ labelsNat poolAddr bs sz ins pc labels,
    ¬ NativeBridge.ArmXmlKrakenPageDecodeRel 0x1004 labelsNat poolAddr bs sz ins pc labels

public theorem s2_08_page_decodeRel_rejects_unaligned_base :
    s2_08_page_decodeRel_unaligned_prop := by
  intro _ _ _ _ _ _ _ h
  have hmod := h.1
  revert hmod; decide
#assert_std3 s2_08_adrp_rejects_label
#assert_std3 s2_08_adrp_accepts_aligned_int64
#assert_std3 s2_08_adrp_page_accepts_label
#assert_std3 s2_08_page_decodeRel_rejects_unaligned_base

/-! ## S2-09: `ArmXmlSpec.decodeBitMask` Accepts Valid Non-Canonical `immr >= e` Encodings -/

public def s2_09_bitmask_immr32 : Option (BitVec 64) :=
  decodeBitMask .W32 0#1 32#6 0#6

public theorem s2_09_decodeBitMask_accepts_immr_ge_e :
    s2_09_bitmask_immr32 = some 1#64 := by t_kernel_rfl

public def s2_09_noncanon_and_ok : Bool :=
  let text := pushU32LE .empty 0x12200020#32
  match (decodeWord 0x12200020#32).bind (decodeToKraken text 0) with
  | some ⟨.W32, .AND_i (.low (.reg .X0) .W32) (.low (.reg .X1) .W32) (.int64 1)⟩ => true
  | _ => false

public theorem s2_09_decodeWord_accepts_noncanonical_and_w0_w1_1 :
    s2_09_noncanon_and_ok = true := by t_kernel_rfl

public def s2_09_bitmask_all_ones : Option (BitVec 64) :=
  decodeBitMask .W32 0#1 0#6 31#6

public theorem s2_09_decodeBitMask_still_rejects_all_ones :
    s2_09_bitmask_all_ones = none := by t_kernel_rfl
#assert_std3 s2_09_decodeBitMask_accepts_immr_ge_e
#assert_std3 s2_09_decodeWord_accepts_noncanonical_and_w0_w1_1
#assert_std3 s2_09_decodeBitMask_still_rejects_all_ones

/-! ## S2-10: `Arm64/AsmV2/ElfLower` Retains Relocated Defined Local Block Labels (`.L*`) -/

private def localAdrpDirs : List Kraken.AArch64.Directive :=
  [ .label "f"
  , .instr ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.label ".Ltbl")⟩
  , .instr ⟨.W64, .ADD_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
      (.imm { imm := .lo12 (.label ".Ltbl"), shift := .S0 })⟩
  , .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩
  , .label ".Ltbl"
  , .instr ⟨.W64, .NOP⟩ ]

public def s2_10_local_adrp_ok : Bool :=
  match lowerDirectives ["f"] localAdrpDirs false false with
  | .ok lm =>
    let syms := (toElf64Input lm).syms
    syms.any (fun s => s.name == ".Ltbl" && s.isDefined && !s.isGlobal) &&
    syms.all (fun s => s.isDefined)
  | .error _ => false

#guard s2_10_local_adrp_ok == true

public def s2_10_local_adrp_no_undef_prop : Prop :=
  ∀ (lm : ElfLoweredModule) (r : LeanQbe.T.Asm.ElfReloc) (off : Nat),
    lowerDirectives ["f"] localAdrpDirs false false = .ok lm →
    r ∈ lm.relocs → (r.sym, off) ∈ lm.blob.labels →
    (∃ s ∈ (toElf64Input lm).syms,
      s.name = r.sym ∧ s.textOff = off ∧ s.isDefined = true) ∧
    (∀ s ∈ (toElf64Input lm).syms, s.name = r.sym → s.isDefined = true)

public theorem s2_10_elfLower_local_block_adrp_defined_not_undef :
    s2_10_local_adrp_no_undef_prop :=
  fun lm _ _ h hr hdef => toElf64Input_defined_reloc_not_undef ["f"] localAdrpDirs false false lm h
    none hr hdef
#assert_std3 s2_10_elfLower_local_block_adrp_defined_not_undef
#assert_std3 LeanQbe.T.Arm64.AsmV2.toElf64Input_defined_reloc_not_undef

/-! ## S2-11: AArch64 `abiClean` Actively Enforced in `stepB` -/

public def s2_11_arm64_x18_unimpl : Bool := armStepIsUnimpl armMovzX18Img 0x400000 0x400000

public theorem s2_11_arm64_stepB_rejects_x18_write :
    s2_11_arm64_x18_unimpl = true := by t_kernel_rfl

public def s2_11_noLitAddr_x18 : Bool :=
  noLitAddrProg [.instr ⟨.W64, .MOVZ (.low (.reg .X18) .W64) (.int64 1) .LSL0⟩]

public theorem s2_11_arm64_noLitAddrProg_rejects_x18_write :
    s2_11_noLitAddr_x18 = false := by t_kernel_rfl
#assert_std3 s2_11_arm64_stepB_rejects_x18_write
#assert_std3 s2_11_arm64_noLitAddrProg_rejects_x18_write
#assert_std3 LeanQbe.T.Arm64.Native.spec_byteSem_of_pinned

end LeanQbeTest.T.Common.SoundnessP0Arm64
