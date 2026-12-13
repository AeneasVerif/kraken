module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.LratBytes
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Examples.Native.NativeLratBytesCommon
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Arm64.LratBytes
meta import LeanQbe.T.Examples.Native.LratBytes

/-! # Closed AArch64 Realization of Full-RAT `LratBytes` (`Arm64.Examples.NativeLratBytes`) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeLratBytes

open LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Native.NativeLratBytesCommon
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

qbe_realize lratUnit exports ["lrat_check_bytes"] (name := lrat)
  (cert := LeanQbe.T.Arm64.LratBytes.lratCert) (imageShards := 1)

private theorem lratReal_image : lratReal.image = lratImg.image := by
  unfold lratReal realizeLinked realize_byteSem realizeLinked_pinned NativeMachine.realizeLinked
  rfl

private theorem lratReal_mem : "lrat_check_bytes" ∈ lratReal.exports := by
  unfold lratReal realizeLinked realize_byteSem realizeLinked_pinned NativeMachine.realizeLinked
  exact List.mem_cons_self

public theorem lratArm64_pinned_spec (workLen : Nat := 512) :
    lratImg.image.Spec (pinnedSem (imageHostOf lratImg.core)) (lratDom workLen)
      "lrat_check_bytes" (lratAbi workLen) lratPost :=
  spec_of_linkedCert lratUnit LeanQbe.T.Arm64.LratBytes.lratCert (by decide)
    (ImageOk.of_checkValidNat (checkImageCore_validNat lratImg.core)) lratImg.hosts
    List.mem_cons_self (lrat_callSpec workLen)

public theorem lratArm64_spec (workLen : Nat := 512) :
    lratImg.image.Spec byteSem (lratDom workLen) "lrat_check_bytes" (lratAbi workLen) lratPost :=
  lrat_real_spec lratReal lratReal_image lratReal_mem workLen

public theorem lratArm64_returns_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  lrat_real_returns_accept lratReal lratReal_image lratReal_mem

public theorem lratArm64_returns_rat_accept :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lrat_real_returns_rat_accept lratReal lratReal_image lratReal_mem

public theorem lratArm64_returns_reject :
    lratImg.image.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  lrat_real_returns_reject lratReal lratReal_image lratReal_mem

public theorem lratArm64_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) :=
  lrat_real_consistent lratReal lratReal_mem

public theorem lratProc_arm64_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lratProc_real_returns_rat_accept lratReal lratReal_image lratReal_mem lratArm64_returns_rat_accept

end LeanQbe.T.Arm64.Examples.NativeLratBytes
