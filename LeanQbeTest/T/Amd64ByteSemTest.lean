module

import LeanQbe.T.Amd64.Native.ByteSem
import LeanQbe.T.Amd64.Native.ByteSemDecode
import LeanQbe.T.Amd64.Native.ByteSemInterp
import LeanQbe.T.Amd64.AsmV2.XedSpec
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeCollatz
import LeanQbe.T.Amd64.Examples.NativeLratBytes
import LeanQbe.T.Native.Portable
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LratBytes
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainCertElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Tests for Host-Free x86-64 Byte-Fetching Semantics (`Amd64ByteSemTest`)

1. Concrete `stepB` fetch/decode/execute unit checks (`MOV EAX, 42; RET` and `MOV EAX, 42; JMP +4`)
   and variable-length prefix-free `xedKrakenDecodeRel_deterministic` check.
2. Closed `NativeCollatz` (`collatz_check`) and full-RAT `NativeLratBytes` (`lrat_check_bytes`)
   lifts via `spec_byteSem_of_pinned`, `realize_byteSem`, `returns_byteSem_of_pinned`, and
   `returns_pinned_of_byteSem`, exercising full RUP+del accept, non-RUP RAT accept, and invalid
   proof reject traces under `byteSem`.
3. `#assert_std3` on every headline theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Amd64ByteSemTest

open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeCollatz
open LeanQbe.T.Amd64.Examples.NativeLratBytes
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.LratBytes

/-! ## 1. Direct `stepB` Byte-Fetch/Decode/Execute Check -/

private def tinyRetBytes : ByteArray :=
  ⟨#[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]⟩

def tinyRetImg : CodeImage :=
  { arch := .x86_64, text := tinyRetBytes, entries := [("f", 0)] }

private def tinyJmpBytes : ByteArray :=
  ⟨#[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xEB, 0x04]⟩

def tinyJmpImg : CodeImage :=
  { arch := .x86_64, text := tinyJmpBytes, entries := [("f", 0)] }

theorem stepB_tiny_mov_decode :
    ((decodeXed? tinyRetImg.text).bind decodeToKraken).map (fun d => (d.len, d.jccRel?)) =
      some (5, none) := by
  t_kernel_rfl

theorem stepB_tiny_ret_decode :
    ((decodeXed? (tinyRetImg.text.extract 5 6)).bind decodeToKraken).map
        (fun d => (d.len, d.jccRel?)) =
      some (1, none) := by
  t_kernel_rfl

private def tinyJmpSt0 : MachineState := ⟨{}, 0x400000⟩
private def tinyJmpSt1 : MachineState := ⟨{ regs := { rax := 42 } }, 0x400005⟩
private def tinyJmpSt2 : MachineState := ⟨{ regs := { rax := 42 } }, 0x40000b⟩

private theorem tinyJmp_hs1 :
    stepB tinyJmpImg 0x400000 tinyJmpSt0 .done =
      .require_exec_access (0x400000...0x400000 + Int64.ofNat 5) (fun _ => .done tinyJmpSt1) := by
  t_kernel_rfl

private theorem tinyJmp_hs2 :
    stepB tinyJmpImg 0x400000 tinyJmpSt1 .done =
      .require_exec_access (0x400005...0x400005 + Int64.ofNat 2) (fun _ => .done tinyJmpSt2) := by
  t_kernel_rfl

private theorem tinyJmp_h1 : byteStepRel tinyJmpImg 0x400000 tinyJmpSt0 tinyJmpSt1 := by
  unfold byteStepRel; rw [tinyJmp_hs1]; rfl

private theorem tinyJmp_h2 : byteStepRel tinyJmpImg 0x400000 tinyJmpSt1 tinyJmpSt2 := by
  unfold byteStepRel; rw [tinyJmp_hs2]; rfl

set_option maxRecDepth 2048 in
theorem stepB_tiny_two_steps :
    ByteSteps tinyJmpImg 0x400000 tinyJmpSt0 tinyJmpSt2 :=
  .step tinyJmp_h1 (.step tinyJmp_h2 (.refl tinyJmpSt2))

#assert_std3 stepB_tiny_mov_decode
#assert_std3 stepB_tiny_ret_decode
#assert_std3 stepB_tiny_two_steps

/-! ## 2. Prefix-Free Variable-Length Decode Determinism Check -/

theorem decodeRel_det_sample {sz₁ sz₂ : Nat} {ins₁ ins₂ : _root_.Instr}
    {pc : Int64} {labels₁ labels₂ : Kraken.Label → Int64}
    (hno₁ : noBareRelLabelInstr ins₁ = true) (hno₂ : noBareRelLabelInstr ins₂ = true)
    (hrel₁ : XedKrakenDecodeRel tinyRetImg.text.data.toList sz₁ ins₁ pc labels₁)
    (hrel₂ : XedKrakenDecodeRel tinyRetImg.text.data.toList sz₂ ins₂ pc labels₂) :
    sz₁ = 5 ∧ sz₂ = 5 ∧ ∀ st next jmp,
      @Instr.interp ⟨fun l => some (labels₁ l)⟩ ins₁ st ⟨pc, pc + Int64.ofNat 5⟩ next jmp =
      @Instr.interp ⟨fun l => some (labels₂ l)⟩ ins₂ st ⟨pc, pc + Int64.ofNat 5⟩ next jmp := by
  obtain ⟨x₁, dec₁, hx₁, hk₁, hl₁, _⟩ :=
    decodeToKraken_of_decodeRel ⟨fun l => some (labels₁ l)⟩ hno₁ hrel₁
  obtain ⟨hsz, hint⟩ := xedKrakenDecodeRel_deterministic hno₁ hno₂ hrel₁ hrel₂
  have hlen : dec₁.len = 5 := by
    have hdec : ((decodeXed? (ByteArray.mk tinyRetImg.text.data.toList.toArray)).bind
        decodeToKraken).map (fun d => (d.len, d.jccRel?)) = some (5, none) := by
      simpa [ByteArray.ext] using stepB_tiny_mov_decode
    rw [hx₁, Option.bind_some, hk₁] at hdec
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
    exact hdec.1
  have hsz1 : sz₁ = 5 := hl₁.symm.trans hlen
  have hsz2 : sz₂ = 5 := hsz.symm.trans hsz1
  refine ⟨hsz1, hsz2, fun st next jmp => ?_⟩
  have h := hint st next jmp
  simpa [hsz1, hsz2] using h

#assert_std3 decodeRel_det_sample

/-! ## 3. Closed `NativeCollatz` Realization & Reflection Under `byteSem` -/

theorem collatz_noBareRelLabel :
    ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + collatzImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (collatzImg.hostOf baseAddr).prog = true :=
  LeanQbe.T.Amd64.Examples.NativeCollatz.collatz_noBareRelLabel

noncomputable def collatzByteReal : Realization byteSem collatzUnit :=
  collatzReal

theorem collatz_byteSem_spec (n fuel : UInt64) :
    collatzImg.Spec byteSem (collatzDom n fuel) "collatz_check"
      (collatzAbi n fuel) (collatzPost n fuel) :=
  collatz_x64_spec n fuel

theorem collatz_byteSem_consistent (n fuel : UInt64) :
    ¬ QbeCallSpec collatzUnit "collatz_check" (collatzAbi n fuel) (collatzDom n fuel)
        (fun _ _ => False) :=
  collatz_x64_consistent n fuel

theorem collatz_byteSem_exists_returns (n fuel : UInt64) :
    ∃ obs, collatzImg.Returns byteSem "collatz_check" (collatzAbi n fuel) #[] obs ∧
      (collatzProc n fuel).Returns #[] obs ∧ collatzPost n fuel #[] obs :=
  collatz_x64_exists_returns n fuel

theorem collatz_returns_pinned_of_byteSem (n fuel : UInt64) (obs : NativeObs)
    (hret : collatzImg.Returns byteSem "collatz_check" (collatzAbi n fuel) #[] obs) :
    collatzImg.Returns (pinnedSem collatzImg.hostOf) "collatz_check"
      (collatzAbi n fuel) #[] obs :=
  returns_pinned_of_byteSem
    (spec_of_linkedCert collatzUnit collatzCert (by decide)
      (ImageOk.of_checkValidNat collatzImg.valid) collatzImg.loaded List.mem_cons_self
      (collatz_callSpec n fuel))
    (collatzDom_empty n fuel) collatz_noBareRelLabel hret

#assert_std3 collatz_noBareRelLabel
#assert_std3 collatz_byteSem_spec
#assert_std3 collatz_byteSem_consistent
#assert_std3 collatz_byteSem_exists_returns
#assert_std3 collatz_returns_pinned_of_byteSem

/-! ## 4. Closed Full-RAT `NativeLratBytes` Realization & Reflection Under `byteSem` -/

theorem lrat_noBareRelLabel :
    ∀ baseAddr : Int64, baseAddr.toUInt64.toNat + lratImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (lratImg.hostOf baseAddr).prog = true :=
  LeanQbe.T.Amd64.Examples.NativeLratBytes.lrat_noBareRelLabel

noncomputable def lratByteReal : Realization byteSem lratUnit :=
  lratReal

theorem lratX64_byteSem_spec (workLen : Nat := 512) :
    lratImg.Spec byteSem (lratDom workLen) "lrat_check_bytes"
      (lratAbi workLen) lratPost :=
  lratX64_spec workLen

theorem lratX64_byteSem_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) :=
  lratX64_consistent

theorem lratX64_byteSem_returns_accept :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  lratX64_returns_accept

theorem lratX64_byteSem_returns_rat_accept :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lratX64_returns_rat_accept

theorem lratX64_byteSem_returns_reject :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  lratX64_returns_reject

theorem lratX64_pinned_of_byteSem_rat_accept :
    lratImg.Returns (pinnedSem lratImg.hostOf) "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  returns_pinned_of_byteSem (lratX64_pinned_spec 1024) lratDom_nvRatAccept
    lrat_noBareRelLabel lratX64_returns_rat_accept

theorem lratProc_byteSem_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lratProc_x64_returns_rat_accept

#assert_std3 lrat_noBareRelLabel
#assert_std3 lratX64_byteSem_spec
#assert_std3 lratX64_byteSem_consistent
#assert_std3 lratX64_byteSem_returns_accept
#assert_std3 lratX64_byteSem_returns_rat_accept
#assert_std3 lratX64_byteSem_returns_reject
#assert_std3 lratX64_pinned_of_byteSem_rat_accept
#assert_std3 lratProc_byteSem_returns_rat_accept

end LeanQbeTest.T.Amd64ByteSemTest
