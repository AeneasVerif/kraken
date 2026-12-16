/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Arm64.Examples.NativeBvSolve.Lit
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Meta
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Check0
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Check1
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Check2
import LeanQbe.T.Arm64.Examples.NativeBvSolve.Check3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Meta
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Lit
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Check0
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Check1
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Check2
meta import LeanQbe.T.Arm64.Examples.NativeBvSolve.Check3
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed AArch64 Realization of `NativeBvSolveProc` (`LeanQbe.T.Arm64.Examples.NativeBvSolve`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `0` `NativeCec` imports, `<= std3`, slim public
import closure (all `Chunks` / `Check*` / `Kissat.Build.*` imports are strictly private):
- `bvSolveImg`: kernel-validated `ImageLit` of `bvSolveNativeCert.code` (`483` functions, `54`
  balanced shards directly over `Bitblast.Build.Arm64.KLinked.kbCert`).
- `bvSolveRealArm64 : Realization byteSem bvSolveBufUnit`: closed host-free realization for
  `["bv_solve_bytes_buf"]`, checked for `abiClean` (`x18`/`d8-d15`/raw-data cleanliness) and
  guarded by `#assert_std3`.
- Closed `bvSolveArm64_spec`, `bvSolveArm64_consistent`, and `bvSolveArm64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_chain_image bvSolveImg := bvSolveNativeCert.code
  from
    [ ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13
    , ds14, ds15, ds16, ds17, ds18, ds19, ds20, ds21, ds22, ds23, ds24, ds25, ds26, ds27
    , ds28, ds29, ds30, ds31, ds32, ds33, ds34, ds35, ds36, ds37, ds38, ds39, ds40, ds41
    , ds42, ds43, ds44, ds45, ds46, ds47, ds48, ds49, ds50, ds51, ds52, ds53 ]
  with
    [ wk0, wk1, wk2, wk3, wk4, wk5, wk6, wk7, wk8, wk9, wk10, wk11, wk12, wk13
    , wk14, wk15, wk16, wk17, wk18, wk19, wk20, wk21, wk22, wk23, wk24, wk25, wk26, wk27
    , wk28, wk29, wk30, wk31, wk32, wk33, wk34, wk35, wk36, wk37, wk38, wk39, wk40, wk41
    , wk42, wk43, wk44, wk45, wk46, wk47, wk48, wk49, wk50, wk51, wk52, wk53 ]
  unique bvSolveCode_unique
  proof bvSolveCode_eq_flatten

private theorem bvSolve_abiClean : abiClean bvSolveNativeCert.code = true := by
  rw [bvSolveCode_eq_flatten]
  refine abiClean_flatten fun ds hds => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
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

private theorem bvSolve_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + bvSolveImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf bvSolveImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog, noLitAddrProg_append, bvSolveCode_eq_flatten]
  simp only [Bool.and_eq_true]
  refine ⟨noLitAddrProg_flatten fun ds hds => ?_, noLitAddrProg_poolTail bvSolveImg⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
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
  · exact noLitAddr_ds52
  · exact noLitAddr_ds53

private theorem bvSolveImg_ok : ImageOk bvSolveImg.image ["bv_solve_bytes_buf"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat bvSolveImg.core)

public theorem bvSolveRealArm64_lift :
    ∀ {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost},
      fn ∈ ["bv_solve_bytes_buf"] → QbeCallSpec bvSolveBufUnit fn abi dom post →
      bvSolveImg.image.Spec byteSem dom fn abi post :=
  (realizeLinked bvSolveBufUnit bvSolveNativeCert (by decide)
    bvSolveImg.image ["bv_solve_bytes_buf"] bvSolveImg_ok
    (imageHostOf bvSolveImg.core) bvSolveImg.hosts bvSolve_abiClean bvSolve_noLitAddr).lift

/-- Closed host-free AArch64 realization of `bvSolveBufUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery, slim public imports). -/
@[expose, native_realization] public noncomputable def bvSolveRealArm64 :
    Realization byteSem bvSolveBufUnit :=
  Realization.mk bvSolveImg.image ["bv_solve_bytes_buf"] bvSolveRealArm64_lift

#assert_std3 bvSolveRealArm64

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `bv_solve_bytes_buf`. -/
public theorem bvSolveArm64_spec (workCap : Nat := 262144) :
    bvSolveImg.image.Spec byteSem (bvSolveBufDom workCap) "bv_solve_bytes_buf"
      (bvSolveBufAbi workCap) bvSolveBufPost :=
  bvSolveRealArm64.lift List.mem_cons_self (bvSolveBuf_callSpec workCap)

/-- Consistency: no contract of `bv_solve_bytes_buf` is vacuous on admitted inputs. -/
public theorem bvSolveArm64_consistent (workCap : Nat := 262144)
    {ins : NativeInputs} (hdom : bvSolveBufDom workCap ins = true) :
    ¬ QbeCallSpec bvSolveBufUnit "bv_solve_bytes_buf" (bvSolveBufAbi workCap)
        (bvSolveBufDom workCap) (fun _ _ => False) :=
  bvSolveRealArm64.consistent (P := bvSolveBufProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free AArch64 `byteSem` run satisfying
`bvSolveBufPost`. -/
public theorem bvSolveArm64_exists_returns (workCap : Nat := 262144)
    {ins : NativeInputs} (hdom : bvSolveBufDom workCap ins = true) :
    ∃ obs, bvSolveImg.image.Returns byteSem "bv_solve_bytes_buf"
        (bvSolveBufAbi workCap) ins obs ∧
      (bvSolveBufProc workCap).Returns ins obs ∧ bvSolveBufPost ins obs :=
  bvSolveRealArm64.exists_returns (P := bvSolveBufProc workCap) List.mem_cons_self hdom

end LeanQbe.T.Arm64.Examples.NativeBvSolve
