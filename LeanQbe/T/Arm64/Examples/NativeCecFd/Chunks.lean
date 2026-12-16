/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Arm64.Examples.NativeCec.Chunks
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Native.CecFrontDoorProc

/-!
# Wrapper Cert, 577-Fn Linked Cert & Sharded Slices for Arm64 `NativeCecFd`
(`LeanQbe.T.Arm64.Examples.NativeCecFd.Chunks`)

Compiles the 1-fn wrapper `CecFrontDoorProc.cecFdWrapMod` (`cec_fd_check_bytes`) into
`cecFdWrapCert`, links it onto `FrontDoorLinked.cecFdCert` (`576` fns) via `LinkedCert.append`
to obtain the closed `577`-fn `cecFdNativeCert` (`maxBound = 4096`), appends slices
`ds54 .. ds55` onto `NativeCec.ds0 .. NativeCec.ds53`, and proves `cecFdCode_unique`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Cec.Build.Arm64
open LeanQbe.T.Examples.Native.CecFrontDoorProc

open scoped LeanQbe.T in
linked_seg_cert! cecFdWrapCert
  armTarget armLayout armLegalTarget armLabelClean cecFdWrapMod (hints := live)
  (ext := [(("cec_check_aiger_pair", [i64, i64, i64], [i64]), 2016)])
  (maxBound := 4096) (chunkSize := 1)

theorem h_cecFdNative_fns :
    cecFdUnit.mod.fns = FrontDoorLinked.cecFdMod.fns ++ cecFdWrapMod.fns :=
  rfl

theorem h_cecFdNative_link :
    checkLinkList armLayout []
      (FrontDoorLinked.cecFdCert.chunks ++ cecFdWrapCert.chunks) = true := by
  refine LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked.checkLinkList_append_disj
    FrontDoorLinked.cecFdCert.chunks cecFdWrapCert.chunks
    FrontDoorLinked.cecFdCert.linkCheck cecFdWrapCert.linkCheck
    (by t_kernel_rfl) ?_ (by t_kernel_rfl)
  · rw [← FrontDoorLinked.cecFdCert.fns_eq, ← cecFdWrapCert.fns_eq]
    change ∀ s ∈ ([cecFdCheckBytesFn] : List Fn).map Fn.name,
      s ∉ FrontDoorLinked.cecFdMod.fns.map Fn.name
    exact LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked.disj_singleton_of_not_contains
      (by t_kernel_rfl)

/-- Closed zero-recomp AAPCS64 Arm64 `LinkedCert` (`577` fns, `0` externs, `0` exits,
`maxBound = 4096`). -/
@[expose] noncomputable def cecFdNativeCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      cecFdUnit.mod [] [] 0 4096 :=
  FrontDoorLinked.cecFdCert.append cecFdWrapCert h_cecFdNative_fns h_cecFdNative_link

@[expose] noncomputable def ds54 : _root_.Program :=
  chunksCode FrontDoor.cecFdLC.chunks

@[expose] noncomputable def ds55 : _root_.Program :=
  cecFdWrapCert.code

theorem cecFdCode_eq_flatten :
    cecFdNativeCert.code =
      [ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4
      , NativeCec.ds5, NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9
      , NativeCec.ds10, NativeCec.ds11, NativeCec.ds12, NativeCec.ds13, NativeCec.ds14
      , NativeCec.ds15, NativeCec.ds16, NativeCec.ds17, NativeCec.ds18, NativeCec.ds19
      , NativeCec.ds20, NativeCec.ds21, NativeCec.ds22, NativeCec.ds23, NativeCec.ds24
      , NativeCec.ds25, NativeCec.ds26, NativeCec.ds27, NativeCec.ds28, NativeCec.ds29
      , NativeCec.ds30, NativeCec.ds31, NativeCec.ds32, NativeCec.ds33, NativeCec.ds34
      , NativeCec.ds35, NativeCec.ds36, NativeCec.ds37, NativeCec.ds38, NativeCec.ds39
      , NativeCec.ds40, NativeCec.ds41, NativeCec.ds42, NativeCec.ds43, NativeCec.ds44
      , NativeCec.ds45, NativeCec.ds46, NativeCec.ds47, NativeCec.ds48, NativeCec.ds49
      , NativeCec.ds50, NativeCec.ds51, NativeCec.ds52, NativeCec.ds53, ds54, ds55 ].flatten := by
  have h1 : cecFdNativeCert.code =
      (Linked.cecCert.code ++ FrontDoor.cecFdLC.code) ++ cecFdWrapCert.code := by
    change chunksCode ((Linked.cecCert.chunks ++ FrontDoor.cecFdLC.chunks) ++
      cecFdWrapCert.chunks) = _
    rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append]
    rfl
  rw [h1, NativeCec.cecCode_eq_flatten]
  change ([ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4
          , NativeCec.ds5, NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9
          , NativeCec.ds10, NativeCec.ds11, NativeCec.ds12, NativeCec.ds13, NativeCec.ds14
          , NativeCec.ds15, NativeCec.ds16, NativeCec.ds17, NativeCec.ds18, NativeCec.ds19
          , NativeCec.ds20, NativeCec.ds21, NativeCec.ds22, NativeCec.ds23, NativeCec.ds24
          , NativeCec.ds25, NativeCec.ds26, NativeCec.ds27, NativeCec.ds28, NativeCec.ds29
          , NativeCec.ds30, NativeCec.ds31, NativeCec.ds32, NativeCec.ds33, NativeCec.ds34
          , NativeCec.ds35, NativeCec.ds36, NativeCec.ds37, NativeCec.ds38, NativeCec.ds39
          , NativeCec.ds40, NativeCec.ds41, NativeCec.ds42, NativeCec.ds43, NativeCec.ds44
          , NativeCec.ds45, NativeCec.ds46, NativeCec.ds47, NativeCec.ds48, NativeCec.ds49
          , NativeCec.ds50, NativeCec.ds51, NativeCec.ds52, NativeCec.ds53 ].flatten ++ ds54) ++
      ds55 = _
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem cecFdCode_unique : ∀ (i j : Nat) (l : String),
    cecFdNativeCert.code[i]? = some (.label l) →
    cecFdNativeCert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts cecFdNativeCert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    cecFdNativeCert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩)
    i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

end LeanQbe.T.Arm64.Examples.NativeCecFd
