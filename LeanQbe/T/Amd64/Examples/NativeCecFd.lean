/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check0
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check1
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check2
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check3
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check4
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check5
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check6
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check7
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check8
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check9
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check10
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check11
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check12
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check13
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check14
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check15
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check16
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check17
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check18
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check19
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check20
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check21
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check22
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check23
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check24
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check25
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check26
public import LeanQbe.T.Amd64.Examples.NativeCecFd.Check27
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Meta
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Lit
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check0
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check1
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check2
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check3
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check4
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check5
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check6
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check7
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check8
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check9
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check10
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check11
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check12
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check13
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check14
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check15
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check16
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check17
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check18
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check19
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check20
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check21
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check22
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check23
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check24
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check25
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check26
meta import LeanQbe.T.Amd64.Examples.NativeCecFd.Check27

/-!
# Closed x86-64 Realization of `CecFrontDoorProc` (`LeanQbe.T.Amd64.Examples.NativeCecFd`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `cecFdImg`: kernel-validated `Nat`-literal image of `cecFdNativeCert.code`
  (`577` functions, assembled from `28` sharded `ImageCheck` slices).
- `cecFdRealX64 : Realization byteSem cecFdUnit`: closed host-free realization for
  `["cec_fd_check_bytes"]`, checked for `abiClean` (`DF`/`MXCSR`/raw-data cleanliness).
- Closed `cecFdX64_pinned_spec`, `cecFdX64_spec`, `cecFdX64_consistent`, and
  `cecFdX64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image cecFdImg := cecFdNativeCert.code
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
    , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, NativeCec.ds50, NativeCec.ds51
    , NativeCec.ds52, NativeCec.ds53, ds54, ds55 ]
  with
    [ chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13
    , chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22, chk23, chk24, chk25, chk26
    , chk27, chk28, chk29, chk30, chk31, chk32, chk33, chk34, chk35, chk36, chk37, chk38, chk39
    , chk40, chk41, chk42, chk43, chk44, chk45, chk46, chk47, chk48, chk49, chk50, chk51, chk52
    , chk53, chk54, chk55 ]
  using cecFdMeta
  (sorted := cecFdMetaSorted)
  proof cecFdCode_eq_flatten

public theorem cecFd_abiClean : abiClean cecFdNativeCert.code = true := by
  rw [cecFdCode_eq_flatten]
  refine abiClean_flatten fun ds hds => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact abiClean_ds52
  · exact abiClean_ds53
  · exact abiClean_ds54
  · exact abiClean_ds55

public theorem cecFd_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + cecFdImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (cecFdImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg cecFdNativeCert.code = true
  rw [cecFdCode_eq_flatten]
  refine noBareRelLabelProg_flatten fun ds hds => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noBareRel_ds0
  · exact noBareRel_ds1
  · exact noBareRel_ds2
  · exact noBareRel_ds3
  · exact noBareRel_ds4
  · exact noBareRel_ds5
  · exact noBareRel_ds6
  · exact noBareRel_ds7
  · exact noBareRel_ds8
  · exact noBareRel_ds9
  · exact noBareRel_ds10
  · exact noBareRel_ds11
  · exact noBareRel_ds12
  · exact noBareRel_ds13
  · exact noBareRel_ds14
  · exact noBareRel_ds15
  · exact noBareRel_ds16
  · exact noBareRel_ds17
  · exact noBareRel_ds18
  · exact noBareRel_ds19
  · exact noBareRel_ds20
  · exact noBareRel_ds21
  · exact noBareRel_ds22
  · exact noBareRel_ds23
  · exact noBareRel_ds24
  · exact noBareRel_ds25
  · exact noBareRel_ds26
  · exact noBareRel_ds27
  · exact noBareRel_ds28
  · exact noBareRel_ds29
  · exact noBareRel_ds30
  · exact noBareRel_ds31
  · exact noBareRel_ds32
  · exact noBareRel_ds33
  · exact noBareRel_ds34
  · exact noBareRel_ds35
  · exact noBareRel_ds36
  · exact noBareRel_ds37
  · exact noBareRel_ds38
  · exact noBareRel_ds39
  · exact noBareRel_ds40
  · exact noBareRel_ds41
  · exact noBareRel_ds42
  · exact noBareRel_ds43
  · exact noBareRel_ds44
  · exact noBareRel_ds45
  · exact noBareRel_ds46
  · exact noBareRel_ds47
  · exact noBareRel_ds48
  · exact noBareRel_ds49
  · exact noBareRel_ds50
  · exact noBareRel_ds51
  · exact noBareRel_ds52
  · exact noBareRel_ds53
  · exact noBareRel_ds54
  · exact noBareRel_ds55

public theorem cecFdImg_ok : ImageOk cecFdImg ["cec_fd_check_bytes"] :=
  ImageOk.of_checkValidNat cecFdImg.valid

/-- Closed host-free x86-64 realization of `cecFdUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def cecFdRealX64 :
    Realization byteSem cecFdUnit :=
  realizeLinked cecFdUnit cecFdNativeCert (by decide)
    cecFdImg ["cec_fd_check_bytes"] cecFdImg_ok
    cecFdImg.hostOf cecFdImg.loaded cecFd_abiClean cecFd_noBareRelLabel

/-- Host-pinned x86-64 `CodeImage.Spec` for `cec_fd_check_bytes`. -/
public theorem cecFdX64_pinned_spec (workCap : Nat := cecFdWorkCapDefault) :
    cecFdImg.Spec (pinnedSem cecFdImg.hostOf) (cecFdDom workCap) "cec_fd_check_bytes"
      (cecFdAbi workCap) cecFdPost :=
  spec_of_linkedCert cecFdUnit cecFdNativeCert (by decide)
    cecFdImg_ok cecFdImg.loaded List.mem_cons_self (cecFd_callSpec workCap)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `cec_fd_check_bytes`. -/
public theorem cecFdX64_spec (workCap : Nat := cecFdWorkCapDefault) :
    cecFdImg.Spec byteSem (cecFdDom workCap) "cec_fd_check_bytes"
      (cecFdAbi workCap) cecFdPost :=
  cecFdRealX64.lift List.mem_cons_self (cecFd_callSpec workCap)

/-- Consistency: no contract of `cec_fd_check_bytes` is vacuous on admitted inputs. -/
public theorem cecFdX64_consistent (workCap : Nat := cecFdWorkCapDefault)
    {ins : NativeInputs} (hdom : cecFdDom workCap ins = true) :
    ¬ QbeCallSpec cecFdUnit "cec_fd_check_bytes" (cecFdAbi workCap) (cecFdDom workCap)
        (fun _ _ => False) :=
  cecFdRealX64.consistent (P := cecFdProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying
`cecFdPost`. -/
public theorem cecFdX64_exists_returns (workCap : Nat := cecFdWorkCapDefault)
    {ins : NativeInputs} (hdom : cecFdDom workCap ins = true) :
    ∃ obs, cecFdImg.Returns byteSem "cec_fd_check_bytes" (cecFdAbi workCap) ins obs ∧
      (cecFdProc workCap).Returns ins obs ∧ cecFdPost ins obs :=
  cecFdRealX64.exists_returns (P := cecFdProc workCap) List.mem_cons_self hdom

end LeanQbe.T.Amd64.Examples.NativeCecFd
