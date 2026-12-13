module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.LratBytes
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Amd64.Native.RealizeElab
import LeanQbe.T.Examples.Native.NativeLratBytesCommon
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.Amd64.LratBytes
meta import LeanQbe.T.Examples.Native.LratBytes

/-! # Closed x86-64 Realization of Full-RAT `LratBytes` (`Amd64.Examples.NativeLratBytes`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeLratBytes

open LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.Native.NativeLratBytesCommon LeanQbe.T.Amd64.Native

qbe_realize lratUnit exports ["lrat_check_bytes"] (name := lrat)
  (cert := LeanQbe.T.Amd64.LratBytes.lratCert) (imageShards := 1)

private theorem lratReal_image : lratReal.image = lratImg := by
  unfold lratReal realizeLinked realize_byteSem realizeLinked_pinned NativeMachine.realizeLinked
  rfl

private theorem lratReal_mem : "lrat_check_bytes" ∈ lratReal.exports := by
  unfold lratReal realizeLinked realize_byteSem realizeLinked_pinned NativeMachine.realizeLinked
  exact List.mem_cons_self

public theorem lratX64_pinned_spec (workLen : Nat := 512) :
    lratImg.Spec (pinnedSem lratImg.hostOf) (lratDom workLen) "lrat_check_bytes"
      (lratAbi workLen) lratPost :=
  spec_of_linkedCert lratUnit LeanQbe.T.Amd64.LratBytes.lratCert (by decide)
    (ImageOk.of_checkValidNat lratImg.valid) lratImg.loaded List.mem_cons_self
    (lrat_callSpec workLen)

public theorem lratX64_spec (workLen : Nat := 512) :
    lratImg.Spec byteSem (lratDom workLen) "lrat_check_bytes" (lratAbi workLen) lratPost :=
  lrat_real_spec lratReal lratReal_image lratReal_mem workLen

public theorem lratX64_returns_accept :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratAcceptBytes] { rc := 1#64 } :=
  lrat_real_returns_accept lratReal lratReal_image lratReal_mem

public theorem lratX64_returns_rat_accept :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 1024)
      #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lrat_real_returns_rat_accept lratReal lratReal_image lratReal_mem

public theorem lratX64_returns_reject :
    lratImg.Returns byteSem "lrat_check_bytes" (lratAbi 512)
      #[nvDimacsBytes, nvLratRejectBytes] { rc := 0#64 } :=
  lrat_real_returns_reject lratReal lratReal_image lratReal_mem

public theorem lratX64_consistent :
    ¬ QbeCallSpec lratUnit "lrat_check_bytes" (lratAbi 512) (lratDom 512) (fun _ _ => False) :=
  lrat_real_consistent lratReal lratReal_mem

public theorem lratProc_x64_returns_rat_accept :
    (lratProc 1024).Returns #[nvRatDimacsBytes, nvRatAcceptBytes] { rc := 1#64 } :=
  lratProc_real_returns_rat_accept lratReal lratReal_image lratReal_mem lratX64_returns_rat_accept

end LeanQbe.T.Amd64.Examples.NativeLratBytes
