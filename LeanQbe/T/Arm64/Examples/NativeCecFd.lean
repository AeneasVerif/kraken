/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Chunks
import LeanQbe.T.Arm64.Examples.NativeCecFd.Meta
public import LeanQbe.T.Arm64.Examples.NativeCecFd.Lit
import LeanQbe.T.Arm64.Examples.NativeCec.Check0
import LeanQbe.T.Arm64.Examples.NativeCec.Check1
import LeanQbe.T.Arm64.Examples.NativeCec.Check2
import LeanQbe.T.Arm64.Examples.NativeCec.Check3
import LeanQbe.T.Arm64.Examples.NativeCecFd.Check0
import LeanQbe.T.Arm64.Examples.NativeCecFd.Check1
import LeanQbe.T.Arm64.Examples.NativeCecFd.Check2
import LeanQbe.T.Arm64.Examples.NativeCecFd.Check3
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

/-!
# Closed AArch64 Realization of `CecFrontDoorProc` (`LeanQbe.T.Arm64.Examples.NativeCecFd`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `cecFdImg`: kernel-validated `ImageLit` of `cecFdNativeCert.code`
  (`577` functions, assembled from coalesced `ImageCheck` shards over `56` slices).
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
    , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, NativeCec.ds50, NativeCec.ds51
    , NativeCec.ds52, NativeCec.ds53, ds54, ds55 ]
  with
    [ wk0, wk1, wk2, wk3, wk4, wk5, wk6, wk7, wk8, wk9, wk10, wk11, wk12, wk13, wk14, wk15, wk16
    , wk17, wk18, wk19, wk20, wk21, wk22, wk23, wk24, wk25, wk26, wk27, wk28, wk29, wk30, wk31
    , wk32, wk33, wk34, wk35, wk36, wk37, wk38, wk39, wk40, wk41, wk42, wk43, wk44, wk45, wk46
    , wk47, wk48, wk49, wk50, wk51, wk52, wk53, wk54, wk55 ]
  unique cecFdCode_unique
  proof cecFdCode_eq_flatten

private theorem clean4 {p : _root_.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 d2 d3 : _root_.Program}
    {rest : List _root_.Program} (h0 : p d0 = true) (h1 : p d1 = true)
    (h2 : p d2 = true) (h3 : p d3 = true) (hr : p rest.flatten = true) :
    p (d0 :: d1 :: d2 :: d3 :: rest).flatten = true := by
  simp only [List.flatten_cons, happ, h0, h1, h2, h3, hr]; rfl

public theorem cecFd_abiClean : abiClean cecFdNativeCert.code = true := by
  rw [cecFdCode_eq_flatten]
  exact clean4 abiClean_append
    NativeCec.abiClean_ds0 NativeCec.abiClean_ds1 NativeCec.abiClean_ds2 NativeCec.abiClean_ds3
    (clean4 abiClean_append
    NativeCec.abiClean_ds4 NativeCec.abiClean_ds5 NativeCec.abiClean_ds6 NativeCec.abiClean_ds7
    (clean4 abiClean_append
    NativeCec.abiClean_ds8 NativeCec.abiClean_ds9 NativeCec.abiClean_ds10 NativeCec.abiClean_ds11
    (clean4 abiClean_append
    NativeCec.abiClean_ds12 NativeCec.abiClean_ds13 NativeCec.abiClean_ds14 NativeCec.abiClean_ds15
    (clean4 abiClean_append
    NativeCec.abiClean_ds16 NativeCec.abiClean_ds17 NativeCec.abiClean_ds18 NativeCec.abiClean_ds19
    (clean4 abiClean_append
    NativeCec.abiClean_ds20 NativeCec.abiClean_ds21 NativeCec.abiClean_ds22 NativeCec.abiClean_ds23
    (clean4 abiClean_append
    NativeCec.abiClean_ds24 NativeCec.abiClean_ds25 NativeCec.abiClean_ds26 NativeCec.abiClean_ds27
    (clean4 abiClean_append
    NativeCec.abiClean_ds28 NativeCec.abiClean_ds29 NativeCec.abiClean_ds30 NativeCec.abiClean_ds31
    (clean4 abiClean_append
    NativeCec.abiClean_ds32 NativeCec.abiClean_ds33 NativeCec.abiClean_ds34 NativeCec.abiClean_ds35
    (clean4 abiClean_append
    NativeCec.abiClean_ds36 NativeCec.abiClean_ds37 NativeCec.abiClean_ds38 NativeCec.abiClean_ds39
    (clean4 abiClean_append
    NativeCec.abiClean_ds40 NativeCec.abiClean_ds41 NativeCec.abiClean_ds42 NativeCec.abiClean_ds43
    (clean4 abiClean_append
    NativeCec.abiClean_ds44 NativeCec.abiClean_ds45 NativeCec.abiClean_ds46 NativeCec.abiClean_ds47
    (clean4 abiClean_append
    NativeCec.abiClean_ds48 NativeCec.abiClean_ds49 NativeCec.abiClean_ds50 NativeCec.abiClean_ds51
    (clean4 abiClean_append
    NativeCec.abiClean_ds52 NativeCec.abiClean_ds53 abiClean_ds54 abiClean_ds55
      abiClean_nil)))))))))))))

public theorem cecFd_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + cecFdImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf cecFdImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog, noLitAddrProg_append, cecFdCode_eq_flatten]
  simp only [Bool.and_eq_true]
  refine ⟨?_, noLitAddrProg_poolTail cecFdImg⟩
  exact clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds0 NativeCec.noLitAddr_ds1
    NativeCec.noLitAddr_ds2 NativeCec.noLitAddr_ds3
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds4 NativeCec.noLitAddr_ds5
    NativeCec.noLitAddr_ds6 NativeCec.noLitAddr_ds7
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds8 NativeCec.noLitAddr_ds9
    NativeCec.noLitAddr_ds10 NativeCec.noLitAddr_ds11
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds12 NativeCec.noLitAddr_ds13
    NativeCec.noLitAddr_ds14 NativeCec.noLitAddr_ds15
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds16 NativeCec.noLitAddr_ds17
    NativeCec.noLitAddr_ds18 NativeCec.noLitAddr_ds19
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds20 NativeCec.noLitAddr_ds21
    NativeCec.noLitAddr_ds22 NativeCec.noLitAddr_ds23
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds24 NativeCec.noLitAddr_ds25
    NativeCec.noLitAddr_ds26 NativeCec.noLitAddr_ds27
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds28 NativeCec.noLitAddr_ds29
    NativeCec.noLitAddr_ds30 NativeCec.noLitAddr_ds31
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds32 NativeCec.noLitAddr_ds33
    NativeCec.noLitAddr_ds34 NativeCec.noLitAddr_ds35
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds36 NativeCec.noLitAddr_ds37
    NativeCec.noLitAddr_ds38 NativeCec.noLitAddr_ds39
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds40 NativeCec.noLitAddr_ds41
    NativeCec.noLitAddr_ds42 NativeCec.noLitAddr_ds43
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds44 NativeCec.noLitAddr_ds45
    NativeCec.noLitAddr_ds46 NativeCec.noLitAddr_ds47
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds48 NativeCec.noLitAddr_ds49
    NativeCec.noLitAddr_ds50 NativeCec.noLitAddr_ds51
    (clean4 noLitAddrProg_append
    NativeCec.noLitAddr_ds52 NativeCec.noLitAddr_ds53
    noLitAddr_ds54 noLitAddr_ds55 rfl)))))))))))))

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
