/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc

/-!
# Wrapper Cert, 483-Fn Linked Cert & Sharded Slices for Amd64 `NativeBvSolve`
(`LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks`)

Compiles the 1-fn 3-`ByteArray` wrapper `NativeBvSolveProc.bvSolveBufWrapMod` (`bv_solve_bytes_buf`)
into `bvSolveBufWrapCert`, links it onto `Bitblast.Build.Amd64.KLinked.kbCert` (`482` fns) via
`LinkedCert.append` to obtain the closed `483`-fn `bvSolveNativeCert` (`maxBound = 2048`), and
appends slices `ds52 .. ds53` onto `NativeCec.ds0 .. NativeCec.ds51` with zero Kissat/Bitblast
recompilation.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeBvSolve

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Native.NativeBvSolveProc

open scoped LeanQbe.T in
linked_seg_cert! bvSolveBufWrapCert
  x64Target x64Layout x64LegalTarget x64LabelClean bvSolveBufWrapMod (hints := live)
  (ext := [(("bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1816)])
  (maxBound := 2048) (chunkSize := 1)

theorem h_bvSolveNative_fns :
    bvSolveBufUnit.mod.fns = KLinked.kbMod.fns ++ bvSolveBufWrapMod.fns :=
  rfl

theorem h_bvSolveNative_link :
    checkLinkList x64Layout []
      (KLinked.kbCert.chunks ++ bvSolveBufWrapCert.chunks) = true := by
  refine KLinked.checkLinkList_append_disj
    KLinked.kbCert.chunks bvSolveBufWrapCert.chunks
    KLinked.kbCert.linkCheck bvSolveBufWrapCert.linkCheck
    (by t_kernel_rfl) ?_ (by t_kernel_rfl)
  · rw [← KLinked.kbCert.fns_eq, ← bvSolveBufWrapCert.fns_eq]
    change ∀ s ∈ ([bvSolveBufFn] : List Fn).map Fn.name,
      s ∉ KLinked.kbMod.fns.map Fn.name
    exact KLinked.disj_singleton_of_not_contains (by t_kernel_rfl)

/-- Closed zero-recomp SysV x86-64 `LinkedCert` (`483` fns, `0` externs, `0` exits,
`maxBound = 2048`). -/
@[expose] noncomputable def bvSolveNativeCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bvSolveBufUnit.mod [] [] 0 2048 :=
  KLinked.kbCert.append bvSolveBufWrapCert h_bvSolveNative_fns h_bvSolveNative_link

@[expose] noncomputable def ds52 : Kraken.X64.Program :=
  chunksCode KEntry.kEntryLC.chunks

@[expose] noncomputable def ds53 : Kraken.X64.Program :=
  bvSolveBufWrapCert.code

private theorem kbCoreCode_eq_flatten :
    chunksCode KLinked.kbCoreCert.chunks =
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
      ].flatten := by
  have hcec := NativeCec.cecCode_eq_flatten
  have hL : LeanQbe.T.Examples.Cec.Build.Amd64.Linked.cecCert.code =
      chunksCode KLinked.kbCoreCert.chunks ++
        chunksCode LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks := by
    change chunksCode (KLinked.kbCoreCert.chunks ++
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks) = _
    exact SegChunks.chunksCode_append _ _
  have hTail : chunksCode LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks =
      NativeCec.ds52 ++ NativeCec.ds53 := by
    have hch : LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks =
        LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert.chunks.take 20 ++
        LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert.chunks.drop 20 := by
      change SegChunks.allChunks [LeanQbe.T.Examples.Cec.Build.Amd64.Core.cert] = _
      simp only [SegChunks.allChunks, List.append_nil, List.take_append_drop]
    rw [hch, SegChunks.chunksCode_append]
    rfl
  rw [hL, hTail] at hcec
  have hR :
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
      , NativeCec.ds52, NativeCec.ds53 ].flatten =
      [ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4, NativeCec.ds5
      , NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9, NativeCec.ds10, NativeCec.ds11
      , NativeCec.ds12, NativeCec.ds13, NativeCec.ds14, NativeCec.ds15, NativeCec.ds16
      , NativeCec.ds17, NativeCec.ds18, NativeCec.ds19, NativeCec.ds20, NativeCec.ds21
      , NativeCec.ds22, NativeCec.ds23, NativeCec.ds24, NativeCec.ds25, NativeCec.ds26
      , NativeCec.ds27, NativeCec.ds28, NativeCec.ds29, NativeCec.ds30, NativeCec.ds31
      , NativeCec.ds32, NativeCec.ds33, NativeCec.ds34, NativeCec.ds35, NativeCec.ds36
      , NativeCec.ds37, NativeCec.ds38, NativeCec.ds39, NativeCec.ds40, NativeCec.ds41
      , NativeCec.ds42, NativeCec.ds43, NativeCec.ds44, NativeCec.ds45, NativeCec.ds46
      , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, NativeCec.ds50, NativeCec.ds51 ].flatten ++
      (NativeCec.ds52 ++ NativeCec.ds53) := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hR] at hcec
  exact List.append_cancel_right hcec

theorem bvSolveCode_eq_flatten :
    bvSolveNativeCert.code =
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
      , ds52, ds53 ].flatten := by
  have h1 : bvSolveNativeCert.code =
      (chunksCode KLinked.kbCoreCert.chunks ++ ds52) ++ ds53 := by
    change chunksCode ((KLinked.kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) ++
      bvSolveBufWrapCert.chunks) = _
    rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append]
    rfl
  rw [h1, kbCoreCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

end LeanQbe.T.Amd64.Examples.NativeBvSolve
