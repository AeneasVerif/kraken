module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.LratBytes
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.Native.NativeLratBytesCommon
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.LratBytes
meta import LeanQbe.T.Examples.Native.LratBytes

/-! # Closed AArch64 Realization of Full-RAT `LratBytes` (`Arm64.Examples.NativeLratBytes`) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeLratBytes

open LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Native.NativeLratBytesCommon
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

private theorem lratCert_code_labelsUnique :
    ∀ (i j : Nat) (l : LeanQbe.T.Sym),
      LeanQbe.T.Arm64.LratBytes.lratCert.code[i]? = some (LeanQbe.T.Arm64.armTarget.frame.label l) →
      LeanQbe.T.Arm64.LratBytes.lratCert.code[j]? = some (LeanQbe.T.Arm64.armTarget.frame.label l) →
      i = j := by
  have hpart := LeanQbe.T.checkLinkList_parts LeanQbe.T.Arm64.LratBytes.lratCert.linkCheck
  intro i j l hi hj
  have h := LeanQbe.T.compileModule_labelsUnique LeanQbe.T.Arm64.armLabelClean
    LeanQbe.T.Arm64.LratBytes.lratCert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lratImg := LeanQbe.T.Arm64.LratBytes.lratCert.code exports ["lrat_check_bytes"]
  unique lratCert_code_labelsUnique

public theorem lrat_abiClean :
    LeanQbe.T.Arm64.Native.abiClean LeanQbe.T.Arm64.LratBytes.lratCert.code = true := by
  t_kernel_rfl

public theorem lrat_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + lratImg.image.text.size < 2 ^ 64 →
      LeanQbe.T.Arm64.Native.noLitAddrProg (imageHostOf lratImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

@[expose, native_realization] public noncomputable def lratReal :
    Realization byteSem lratUnit :=
  realizeLinked lratUnit LeanQbe.T.Arm64.LratBytes.lratCert (by decide)
    lratImg.image ["lrat_check_bytes"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core))
    (imageHostOf lratImg.core) lratImg.hosts lrat_abiClean lrat_noLitAddr

private theorem lratReal_image : lratReal.image = lratImg.image := by
  unfold lratReal realizeLinked realize_byteSem realizeLinked_pinned NativeMachine.realizeLinked
  rfl

public theorem lratArm64_pinned_spec (workLen : Nat := 512) :
    lratImg.image.Spec (pinnedSem (imageHostOf lratImg.core)) (lratDom workLen)
      "lrat_check_bytes" (lratAbi workLen) lratPost :=
  spec_of_linkedCert lratUnit LeanQbe.T.Arm64.LratBytes.lratCert (by decide)
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)) lratImg.hosts
    List.mem_cons_self (lrat_callSpec workLen)

public theorem lratArm64_spec (workLen : Nat := 512) :
    lratImg.image.Spec byteSem (lratDom workLen) "lrat_check_bytes" (lratAbi workLen) lratPost :=
  lrat_real_spec lratReal lratReal_image (mem_of_exported rfl) workLen

public theorem lratArm64_returns_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  lrat_real_returns_accept lratReal lratReal_image (mem_of_exported rfl)

public theorem lratArm64_returns_rat_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lrat_real_returns_rat_accept lratReal lratReal_image (mem_of_exported rfl)

public theorem lratArm64_returns_reject :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  lrat_real_returns_reject lratReal lratReal_image (mem_of_exported rfl)

public theorem lratArm64_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) :=
  lrat_real_consistent lratReal (mem_of_exported rfl)

public theorem lratProc_arm64_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lratProc_real_returns_rat_accept lratReal lratReal_image (mem_of_exported rfl)
    lratArm64_returns_rat_accept

end LeanQbe.T.Arm64.Examples.NativeLratBytes
