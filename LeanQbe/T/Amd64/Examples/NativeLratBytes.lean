module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.LratBytes
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.Native.NativeLratBytesCommon
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.LratBytes
meta import LeanQbe.T.Examples.Native.LratBytes

/-! # Closed x86-64 Realization of Full-RAT `LratBytes` (`Amd64.Examples.NativeLratBytes`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeLratBytes

open LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Native.NativeLratBytesCommon LeanQbe.T.Amd64.Native

open scoped LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_native_image lratImg := LeanQbe.T.Amd64.LratBytes.lratCert.code exports ["lrat_check_bytes"]

public theorem lrat_abiClean :
    LeanQbe.T.Amd64.Native.abiClean LeanQbe.T.Amd64.LratBytes.lratCert.code = true := by
  t_kernel_rfl

public theorem lrat_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + lratImg.text.size < 2 ^ 64 →
      LeanQbe.T.Amd64.Native.noBareRelLabelProg (lratImg.hostOf base).prog = true := by
  intro base hfit
  change LeanQbe.T.Amd64.Native.noBareRelLabelProg
    (LeanQbe.T.Amd64.AsmV2.ImageCheck.x64V2HostOfCheck lratImg.check base).prog = true
  rw [(LeanQbe.T.Amd64.AsmV2.ImageCheck.checkImage_loaded lratImg.check base hfit).1]
  t_kernel_rfl

@[expose, native_realization] public noncomputable def lratReal :
    Realization byteSem lratUnit :=
  realizeLinked lratUnit LeanQbe.T.Amd64.LratBytes.lratCert (by decide)
    lratImg ["lrat_check_bytes"] (ImageOk.of_checkValidNat lratImg.valid)
    lratImg.hostOf lratImg.loaded lrat_abiClean lrat_noBareRelLabel

private theorem lratReal_image : lratReal.image = lratImg := by
  unfold lratReal realizeLinked realize_byteSem realizeLinked_pinned NativeMachine.realizeLinked
  rfl

public theorem lratX64_pinned_spec (workLen : Nat := 512) :
    lratImg.Spec (pinnedSem lratImg.hostOf) (lratDom workLen) "lrat_check_bytes"
      (lratAbi workLen) lratPost :=
  spec_of_linkedCert lratUnit LeanQbe.T.Amd64.LratBytes.lratCert (by decide)
    (ImageOk.of_checkValidNat lratImg.valid) lratImg.loaded List.mem_cons_self
    (lrat_callSpec workLen)

public theorem lratX64_spec (workLen : Nat := 512) :
    lratImg.Spec byteSem (lratDom workLen) "lrat_check_bytes" (lratAbi workLen) lratPost :=
  lrat_real_spec lratReal lratReal_image (mem_of_exported rfl) workLen

public theorem lratX64_returns_accept :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  lrat_real_returns_accept lratReal lratReal_image (mem_of_exported rfl)

public theorem lratX64_returns_rat_accept :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lrat_real_returns_rat_accept lratReal lratReal_image (mem_of_exported rfl)

public theorem lratX64_returns_reject :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  lrat_real_returns_reject lratReal lratReal_image (mem_of_exported rfl)

public theorem lratX64_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) :=
  lrat_real_consistent lratReal (mem_of_exported rfl)

public theorem lratProc_x64_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lratProc_real_returns_rat_accept lratReal lratReal_image (mem_of_exported rfl)
    lratX64_returns_rat_accept

end LeanQbe.T.Amd64.Examples.NativeLratBytes
