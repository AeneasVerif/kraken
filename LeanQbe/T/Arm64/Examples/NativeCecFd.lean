/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Chunks
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check0
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check1
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check2
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check3
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check4
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check5
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check6
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check7
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check8
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check9
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check10
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check11
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check12
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check13
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check14
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check15
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check16
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check17
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check18
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check19
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check20
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check21
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check22
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check23
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check24
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Check25
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check0
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check1
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check2
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check3
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check4
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check5
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check6
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check7
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check8
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check9
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check10
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check11
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check12
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check13
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check14
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check15
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check16
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check17
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check18
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check19
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check20
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check21
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check22
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check23
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check24
meta import LeanQbe.T.Arm64.Examples.NativeCecFd.Check25

/-!
# Closed AArch64 Realization of `CecFrontDoorProc` (`LeanQbe.T.Arm64.Examples.NativeCecFd`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `cecFdImg`: kernel-validated `ImageLit` of `cecFdNativeCert.code`
  (`577` functions, assembled from `26` sharded `ImageCheck` slices).
- `cecFdRealArm64 : Realization byteSem cecFdUnit`: closed host-free realization for
  `["cec_fd_check_bytes"]`, checked for `abiClean` (`x18`/`d8-d15`/raw-data cleanliness).
- Closed `cecFdArm64_pinned_spec`, `cecFdArm64_spec`, `cecFdArm64_consistent`, and
  `cecFdArm64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_chain_image cecFdImg := cecFdNativeCert.code
  from
    [ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4, NativeCec.ds5
    , NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9, NativeCec.ds10, NativeCec.ds11
    , NativeCec.ds12, NativeCec.ds13, NativeCec.ds14, NativeCec.ds15, NativeCec.ds16
    , NativeCec.ds17, NativeCec.ds18, NativeCec.ds19, NativeCec.ds20, NativeCec.ds21
    , NativeCec.ds22, NativeCec.ds23, NativeCec.ds24, NativeCec.ds25, NativeCec.ds26
    , NativeCec.ds27, NativeCec.ds28, NativeCec.ds29, NativeCec.ds30, NativeCec.ds31
    , NativeCec.ds32, NativeCec.ds33, NativeCec.ds34, NativeCec.ds35, NativeCec.ds36
    , NativeCec.ds37, NativeCec.ds38, NativeCec.ds39, NativeCec.ds40, NativeCec.ds41
    , NativeCec.ds42, NativeCec.ds43, NativeCec.ds44, NativeCec.ds45, NativeCec.ds46
    , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, ds50, ds51 ]
  with
    [ wk0, wk1, wk2, wk3, wk4, wk5, wk6, wk7, wk8, wk9, wk10, wk11, wk12, wk13, wk14, wk15, wk16
    , wk17, wk18, wk19, wk20, wk21, wk22, wk23, wk24, wk25, wk26, wk27, wk28, wk29, wk30, wk31
    , wk32, wk33, wk34, wk35, wk36, wk37, wk38, wk39, wk40, wk41, wk42, wk43, wk44, wk45, wk46
    , wk47, wk48, wk49, wk50, wk51 ]
  unique cecFdCode_unique
  proof cecFdCode_eq_flatten

public theorem cecFd_abiClean : abiClean cecFdNativeCert.code = true := by
  rw [cecFdCode_eq_flatten]
  refine abiClean_flatten fun ds hds => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact abiClean_ds0
  · exact abiClean_ds1
  · exact abiClean_ds2
  · exact abiClean_ds3
  · exact abiClean_ds4
  · exact abiClean_ds5
  · exact abiClean_ds6
  · exact abiClean_ds7
  · exact abiClean_ds8
  · exact abiClean_ds9
  · exact abiClean_ds10
  · exact abiClean_ds11
  · exact abiClean_ds12
  · exact abiClean_ds13
  · exact abiClean_ds14
  · exact abiClean_ds15
  · exact abiClean_ds16
  · exact abiClean_ds17
  · exact abiClean_ds18
  · exact abiClean_ds19
  · exact abiClean_ds20
  · exact abiClean_ds21
  · exact abiClean_ds22
  · exact abiClean_ds23
  · exact abiClean_ds24
  · exact abiClean_ds25
  · exact abiClean_ds26
  · exact abiClean_ds27
  · exact abiClean_ds28
  · exact abiClean_ds29
  · exact abiClean_ds30
  · exact abiClean_ds31
  · exact abiClean_ds32
  · exact abiClean_ds33
  · exact abiClean_ds34
  · exact abiClean_ds35
  · exact abiClean_ds36
  · exact abiClean_ds37
  · exact abiClean_ds38
  · exact abiClean_ds39
  · exact abiClean_ds40
  · exact abiClean_ds41
  · exact abiClean_ds42
  · exact abiClean_ds43
  · exact abiClean_ds44
  · exact abiClean_ds45
  · exact abiClean_ds46
  · exact abiClean_ds47
  · exact abiClean_ds48
  · exact abiClean_ds49
  · exact abiClean_ds50
  · exact abiClean_ds51

public theorem cecFd_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + cecFdImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf cecFdImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog, noLitAddrProg_append, cecFdCode_eq_flatten]
  simp only [Bool.and_eq_true]
  refine ⟨noLitAddrProg_flatten fun ds hds => ?_, noLitAddrProg_poolTail cecFdImg⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noLitAddr_ds0
  · exact noLitAddr_ds1
  · exact noLitAddr_ds2
  · exact noLitAddr_ds3
  · exact noLitAddr_ds4
  · exact noLitAddr_ds5
  · exact noLitAddr_ds6
  · exact noLitAddr_ds7
  · exact noLitAddr_ds8
  · exact noLitAddr_ds9
  · exact noLitAddr_ds10
  · exact noLitAddr_ds11
  · exact noLitAddr_ds12
  · exact noLitAddr_ds13
  · exact noLitAddr_ds14
  · exact noLitAddr_ds15
  · exact noLitAddr_ds16
  · exact noLitAddr_ds17
  · exact noLitAddr_ds18
  · exact noLitAddr_ds19
  · exact noLitAddr_ds20
  · exact noLitAddr_ds21
  · exact noLitAddr_ds22
  · exact noLitAddr_ds23
  · exact noLitAddr_ds24
  · exact noLitAddr_ds25
  · exact noLitAddr_ds26
  · exact noLitAddr_ds27
  · exact noLitAddr_ds28
  · exact noLitAddr_ds29
  · exact noLitAddr_ds30
  · exact noLitAddr_ds31
  · exact noLitAddr_ds32
  · exact noLitAddr_ds33
  · exact noLitAddr_ds34
  · exact noLitAddr_ds35
  · exact noLitAddr_ds36
  · exact noLitAddr_ds37
  · exact noLitAddr_ds38
  · exact noLitAddr_ds39
  · exact noLitAddr_ds40
  · exact noLitAddr_ds41
  · exact noLitAddr_ds42
  · exact noLitAddr_ds43
  · exact noLitAddr_ds44
  · exact noLitAddr_ds45
  · exact noLitAddr_ds46
  · exact noLitAddr_ds47
  · exact noLitAddr_ds48
  · exact noLitAddr_ds49
  · exact noLitAddr_ds50
  · exact noLitAddr_ds51

public theorem cecFdImg_ok : ImageOk cecFdImg.image ["cec_fd_check_bytes"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat cecFdImg.core)

/-- Closed host-free AArch64 realization of `cecFdUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def cecFdRealArm64 :
    Realization byteSem cecFdUnit :=
  realizeLinked cecFdUnit cecFdNativeCert (by decide)
    cecFdImg.image ["cec_fd_check_bytes"] cecFdImg_ok
    (imageHostOf cecFdImg.core) cecFdImg.hosts cecFd_abiClean cecFd_noLitAddr

/-- Host-pinned AArch64 `CodeImage.Spec` for `cec_fd_check_bytes`. -/
public theorem cecFdArm64_pinned_spec (workCap : Nat := cecFdWorkCapDefault) :
    cecFdImg.image.Spec (pinnedSem (imageHostOf cecFdImg.core)) (cecFdDom workCap)
      "cec_fd_check_bytes" (cecFdAbi workCap) cecFdPost :=
  spec_of_linkedCert cecFdUnit cecFdNativeCert (by decide)
    cecFdImg_ok cecFdImg.hosts List.mem_cons_self (cecFd_callSpec workCap)

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `cec_fd_check_bytes`. -/
public theorem cecFdArm64_spec (workCap : Nat := cecFdWorkCapDefault) :
    cecFdImg.image.Spec byteSem (cecFdDom workCap) "cec_fd_check_bytes"
      (cecFdAbi workCap) cecFdPost :=
  cecFdRealArm64.lift List.mem_cons_self (cecFd_callSpec workCap)

/-- Consistency: no contract of `cec_fd_check_bytes` is vacuous on admitted inputs. -/
public theorem cecFdArm64_consistent (workCap : Nat := cecFdWorkCapDefault)
    {ins : NativeInputs} (hdom : cecFdDom workCap ins = true) :
    ¬ QbeCallSpec cecFdUnit "cec_fd_check_bytes" (cecFdAbi workCap) (cecFdDom workCap)
        (fun _ _ => False) :=
  cecFdRealArm64.consistent (P := cecFdProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free AArch64 `byteSem` run satisfying
`cecFdPost`. -/
public theorem cecFdArm64_exists_returns (workCap : Nat := cecFdWorkCapDefault)
    {ins : NativeInputs} (hdom : cecFdDom workCap ins = true) :
    ∃ obs, cecFdImg.image.Returns byteSem "cec_fd_check_bytes"
        (cecFdAbi workCap) ins obs ∧
      (cecFdProc workCap).Returns ins obs ∧ cecFdPost ins obs :=
  cecFdRealArm64.exists_returns (P := cecFdProc workCap) List.mem_cons_self hdom

end LeanQbe.T.Arm64.Examples.NativeCecFd
