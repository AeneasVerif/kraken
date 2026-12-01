module

import LeanQbe.T.Arm64.Native.ByteSem
import LeanQbe.T.Arm64.Native.ByteSemDecode
import LeanQbe.T.Arm64.AsmV2.ArmXmlSpec
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.Examples.NativeCollatz
import LeanQbe.T.Arm64.Examples.NativeLratBytes
import LeanQbe.T.Native.Portable
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainCertElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Tests for Host-Free AArch64 Byte-Fetching Semantics (`Arm64ByteSemTest`)

1. Concrete `stepB` fetch/decode/execute unit checks (`MOVZ X0, 42; RET`) and
   `armXmlKrakenDecodeRel_deterministic` check.
2. Closed `NativeCollatz` (`collatz_check`) and `NativeLratBytes` (`lrat_check_bytes`) lifts via
   `spec_byteSem_of_pinned`, `realize_byteSem`, `returns_byteSem_of_pinned`, and
   `returns_pinned_of_byteSem`, exercising full RUP+del accept, non-RUP RAT accept, and invalid
   proof reject traces under `byteSem`.
3. `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Arm64ByteSemTest

open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.Examples.NativeCollatz
open LeanQbe.T.Arm64.Examples.NativeLratBytes
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.LratBytes

/-! ## 1. Direct `stepB` Byte-Fetch/Decode/Execute Check -/

private def tinyBytes : ByteArray :=
  pushU32LE (pushU32LE .empty (0xD2800540#32)) (0xD65F03C0#32)

def tinyImg : CodeImage :=
  { arch := .aarch64, text := tinyBytes, entries := [("f", 0)] }

def tinyData (ra : Int64) : MachineData :=
  { regs := { X30 := ra.toUInt64 } }

theorem stepB_tiny_movz_word :
    (decodeWord (readU32LE tinyImg.text 0)).bind (decodeToKraken tinyImg.text 0) =
      some ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 (Int64.ofNat 42)) .LSL0⟩ := by
  decide

theorem stepB_tiny_ret_word :
    (decodeWord (readU32LE tinyImg.text 4)).bind (decodeToKraken tinyImg.text 4) =
      some ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ := by
  decide

theorem stepB_tiny_two_steps :
    ByteSteps tinyImg 0x400000 ⟨tinyData 0x1234, 0x400000⟩
      ⟨{ (tinyData 0x1234) with regs := { X0 := 42, X30 := (0x1234 : Int64).toUInt64 } },
        0x1234⟩ := by
  let st1 : MachineState :=
    ⟨{ (tinyData 0x1234) with regs := { X0 := 42, X30 := (0x1234 : Int64).toUInt64 } }, 0x400004⟩
  let st2 : MachineState :=
    ⟨{ (tinyData 0x1234) with regs := { X0 := 42, X30 := (0x1234 : Int64).toUInt64 } }, 0x1234⟩
  have hs1 : stepB tinyImg 0x400000 ⟨tinyData 0x1234, 0x400000⟩ .done =
      .require_exec_access (0x400000...0x400000 + Int64.ofNat 4) (fun _ => .done st1) := by
    have hdec : (decodeWord (readU32LE tinyImg.text 0)).bind (decodeToKraken tinyImg.text 0) =
        some ⟨.W64, .MOVZ (.low (.reg .X0) .W64) (.int64 (Int64.ofNat 42)) .LSL0⟩ :=
      stepB_tiny_movz_word
    unfold stepB
    dsimp only
    split
    · rw [Option.bind_eq_some_iff] at hdec
      rcases hdec with ⟨dec, hd1, hd2⟩
      simp only [show (0x400000 : Int64).toUInt64.toNat - (0x400000 : Int64).toUInt64.toNat = 0
        by decide, hd1, hd2]
      rfl
    · rename_i hr; exfalso; exact hr (by decide)
  have hs2 : stepB tinyImg 0x400000 st1 .done =
      .require_exec_access (0x400004...0x400004 + Int64.ofNat 4) (fun _ => .done st2) := by
    have hdec : (decodeWord (readU32LE tinyImg.text 4)).bind (decodeToKraken tinyImg.text 4) =
        some ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ :=
      stepB_tiny_ret_word
    unfold stepB
    dsimp only [st1]
    split
    · rw [Option.bind_eq_some_iff] at hdec
      rcases hdec with ⟨dec, hd1, hd2⟩
      simp only [show (0x400004 : Int64).toUInt64.toNat - (0x400000 : Int64).toUInt64.toNat = 4
        by decide, hd1, hd2]
      rfl
    · rename_i hr; exfalso; exact hr (by decide)
  have h1 : byteStepRel tinyImg 0x400000 ⟨tinyData 0x1234, 0x400000⟩ st1 := by
    unfold byteStepRel; rw [hs1]; rfl
  have h2 : byteStepRel tinyImg 0x400000 st1 st2 := by
    unfold byteStepRel; rw [hs2]; rfl
  exact .step h1 (.step h2 (.refl _))

#assert_std3 stepB_tiny_movz_word
#assert_std3 stepB_tiny_ret_word
#assert_std3 stepB_tiny_two_steps

/-! ## 2. Decode Determinism Check -/

theorem decodeRel_det_sample {base : Int64} {labelsNat : String → Option Nat}
    {sz₁ sz₂ : Nat} {ins₁ ins₂ : _root_.Instr}
    {labels₁ labels₂ : Kraken.Label → Int64}
    (hno₁ : noLitAddrInstr ins₁ = true) (hno₂ : noLitAddrInstr ins₂ = true)
    (hrel₁ : ArmXmlKrakenDecodeRel base labelsNat (fun _ => none)
      ((tinyImg.text.extract 0 4).data.toList ++ []) sz₁ ins₁
      (base + Int64.ofNat 0) labels₁)
    (hrel₂ : ArmXmlKrakenDecodeRel base labelsNat (fun _ => none)
      ((tinyImg.text.extract 0 4).data.toList ++ []) sz₂ ins₂
      (base + Int64.ofNat 0) labels₂) :
    sz₁ = 4 ∧ sz₂ = 4 ∧ normInstr 0 labelsNat ins₁ = normInstr 0 labelsNat ins₂ :=
  armXmlKrakenDecodeRel_deterministic
    (text := tinyImg.text) (poolAddr := fun _ => none)
    (fun _ _ h => nomatch h) (by decide) (by decide)
    hno₁ hno₂ hrel₁ hrel₂

#assert_std3 decodeRel_det_sample

/-! ## 3. Closed `NativeCollatz` Realization & Reflection Under `byteSem` -/

theorem collatz_noLitAddr :
    ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + collatzImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (collatzReal.host baseAddr).prog = true := by
  intro baseAddr _
  change noLitAddrProg (imageHostOf collatzImg.core baseAddr).prog = true
  rw [imageHostOf_prog]
  decide

noncomputable def collatzByteReal : Realization (fun _ : Unit => byteSem) collatzUnit :=
  realize_byteSem collatzReal
    (ImageOk.of_checkValidNat (checkImageCore_validNat collatzImg.core)).size_lt
    collatz_noLitAddr

theorem collatz_byteSem_spec (n fuel : UInt64) :
    collatzImg.image.Spec byteSem (collatzDom n fuel) "collatz_check"
      (collatzAbi n fuel) (collatzPost n fuel) :=
  spec_byteSem_of_pinned
    (ImageOk.of_checkValidNat (checkImageCore_validNat collatzImg.core)).size_lt
    collatz_noLitAddr (collatz_arm64_spec n fuel)

theorem collatz_byteSem_consistent (n fuel : UInt64) :
    ¬ QbeCallSpec collatzUnit "collatz_check" (collatzAbi n fuel) (collatzDom n fuel)
        (fun _ _ => False) :=
  collatzByteReal.consistent (P := collatzProc n fuel) List.mem_cons_self
    (collatzDom_empty n fuel)

theorem collatz_byteSem_exists_returns (n fuel : UInt64) :
    ∃ obs, collatzImg.image.Returns byteSem "collatz_check" (collatzAbi n fuel) #[] obs ∧
      (collatzProc n fuel).Returns #[] obs ∧ collatzPost n fuel #[] obs :=
  collatzByteReal.exists_returns (P := collatzProc n fuel) List.mem_cons_self
    (collatzDom_empty n fuel)

theorem collatz_returns_pinned_of_byteSem (n fuel : UInt64) (obs : NativeObs)
    (hret : collatzImg.image.Returns byteSem "collatz_check" (collatzAbi n fuel) #[] obs) :
    collatzImg.image.Returns (pinnedSem collatzReal.host) "collatz_check"
      (collatzAbi n fuel) #[] obs :=
  returns_pinned_of_byteSem (collatz_arm64_spec n fuel) (collatzDom_empty n fuel)
    collatz_noLitAddr hret

#assert_std3 collatz_noLitAddr
#assert_std3 collatz_byteSem_spec
#assert_std3 collatz_byteSem_consistent
#assert_std3 collatz_byteSem_exists_returns
#assert_std3 collatz_returns_pinned_of_byteSem

/-! ## 4. Closed Full-RAT `NativeLratBytes` Realization & Reflection Under `byteSem` -/

theorem lrat_noLitAddr :
    ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + lratImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (lratReal.host baseAddr).prog = true := by
  intro baseAddr _
  change noLitAddrProg (imageHostOf lratImg.core baseAddr).prog = true
  rw [imageHostOf_prog]
  t_kernel_rfl

noncomputable def lratByteReal : Realization (fun _ : Unit => byteSem) lratUnit :=
  realize_byteSem lratReal
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)).size_lt
    lrat_noLitAddr

theorem lratArm64_byteSem_spec (workLen : Nat := 512) :
    lratImg.image.Spec byteSem (lratDom workLen) "lrat_check_bytes"
      (lratAbi workLen) lratPost :=
  spec_byteSem_of_pinned
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)).size_lt
    lrat_noLitAddr (lratArm64_spec workLen)

theorem lratArm64_byteSem_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) := by
  intro h
  have hfn : "lrat_check_bytes" ∈ lratByteReal.exports := List.mem_cons_self
  exact CodeImage.domOk_not_spec_false lratDom_nvAccept (lratByteReal.lift hfn h)

theorem lratArm64_byteSem_returns_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  returns_byteSem_of_pinned (lratArm64_spec 512)
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)).size_lt
    lratDom_nvAccept lrat_noLitAddr lratArm64_returns_accept

theorem lratArm64_byteSem_returns_rat_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  returns_byteSem_of_pinned (lratArm64_spec 1024)
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)).size_lt
    lratDom_nvRatAccept lrat_noLitAddr lratArm64_returns_rat_accept

theorem lratArm64_byteSem_returns_reject :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  returns_byteSem_of_pinned (lratArm64_spec 512)
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)).size_lt
    lratDom_nvReject lrat_noLitAddr lratArm64_returns_reject

theorem lratArm64_pinned_of_byteSem_rat_accept :
    lratImg.image.Returns (pinnedSem lratReal.host) "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  returns_pinned_of_byteSem (lratArm64_spec 1024) lratDom_nvRatAccept
    lrat_noLitAddr lratArm64_byteSem_returns_rat_accept

theorem lratProc_byteSem_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lratByteReal.returns (P := lratProc 1024) List.mem_cons_self
    lratDom_nvRatAccept lratArm64_byteSem_returns_rat_accept

#assert_std3 lrat_noLitAddr
#assert_std3 lratArm64_byteSem_spec
#assert_std3 lratArm64_byteSem_consistent
#assert_std3 lratArm64_byteSem_returns_accept
#assert_std3 lratArm64_byteSem_returns_rat_accept
#assert_std3 lratArm64_byteSem_returns_reject
#assert_std3 lratArm64_pinned_of_byteSem_rat_accept
#assert_std3 lratProc_byteSem_returns_rat_accept

end LeanQbeTest.T.Arm64ByteSemTest
